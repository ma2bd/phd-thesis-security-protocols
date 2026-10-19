import Tool.Sig

/-!
# Reading a problem

Layer 5 of `PLAN-TOOL.md`: the executable's input. The **signature** is fixed, and the input
nevertheless **declares its own symbols**: the one `Signature` of `Tool/Sig.lean` is big enough to
hold any of them, its `Op.user` constructor carrying a name, an arity and a kind, so a declaration
is read by this parser into the symbols it builds terms with and no instance the procedure needs
(`Kinds`, the decidability of being public, the fresh supply) depends on the input. This file used
to say that a signature parser was engineering with no proof content, left for later; the first
half was right and the second was the wrong conclusion — what the procedure asks of a symbol is
that its publicity be *decidable*, never that the public symbols be *enumerable*
(`headNotPub`, `Compute/Steps.lean`), so nothing had to be parameterised at all.

The format is one item per line, and a term is written as in the thesis:

```
fun   f/2                     a function symbol of arity 2, public unless `[private]`
pub   w3 <value>              the frame publishes a value, named by a parameter
ded   x3                      a deduction constraint: the attacker must build `x3`
eq    <value> <value>         an equality constraint
neq   <value> <value>         a disequality constraint
rule  <term> <term>           a rewrite rule of ℛ (also read as an equation of E)
```

The last five are chapter 3's items, so what a file describes is the system the thesis' question is
about, `Σ = Φ; 𝒞`. The procedure runs on its **encoding** (`ofCSystemW`), which gives each
constraint a fresh second-order name — the tool chooses them, since §4.1 only asks that they be
fresh and distinct (`Tool.wfresh_Wof`) — and turns a frame rule into a parameter and an
environment rule.

with terms `g(t,u)` for a declared `g` of arity 2, `n3` (a name), `p3` (a free public constant),
`x3` (a variable), `X3`/`w3` (the same variables, written as the thesis writes the second-order ones
and the parameters). `enc/2`, `dec/2` and `f/1` are predeclared — they are §3.6's signature, which
every file in `examples/` was written against — so a file that uses only those needs no `fun` line.
A line starting with `#` is a comment.

A line of three dashes or more separates **two** systems, and then the question is not
satisfiability but **S-equivalence**: the second system is the frame the equations the procedure
collects from the first are asked about (`Tool/Equiv.lean`). The rules are read from either side.
-/

namespace Tool

open Preliminaires Specification Compute

/-! ## Tokens -/

/-- Splitting a line into the tokens a term is written with. -/
def tokenize (s : String) : List String :=
  (s.replace "(" " ( " |>.replace ")" " ) " |>.replace "," " , ").splitOn " "
    |>.filter fun t => t ≠ ""

/-- **Reading a variable's index off a name like `x12`, `X12` or `w12`.** The three namings are the
thesis' three kinds of variable — a value's, a constraint's, a parameter — and §4.1 asks them to be
*disjoint*, which this encoding keeps them by construction: the development has one supply of
variables with a marking on it (`Procedure/Marking.lean`), so the three namings are packed into the
residues of 3 rather than left to the writer to keep apart. -/
def varIndex? (t : String) : Option ℕ :=
  if t.startsWith "x" then (t.drop 1).toNat?.map (3 * ·)
  else if t.startsWith "X" then (t.drop 1).toNat?.map (3 * · + 1)
  else if t.startsWith "w" then (t.drop 1).toNat?.map (3 * · + 2)
  else none

/-- And writing one back, which is the inverse. A variable a *rule* invented is written the same
way, so it may come out with a kind's letter the input never used; it is still the only variable
with that name. -/
def showVarName (n : ℕ) : String :=
  if n % 3 = 0 then s!"x{n / 3}" else if n % 3 = 1 then s!"X{n / 3}" else s!"w{n / 3}"

/-- And a name's index off `n12`. -/
def nameIndex? (t : String) : Option ℕ :=
  if t.startsWith "n" then (t.drop 1).toNat? else none

/-- And a public constant's off `p12`. -/
def constIndex? (t : String) : Option ℕ :=
  if t.startsWith "p" then (t.drop 1).toNat? else none

/-! ## Declared symbols

**ProVerif's own shape, with the sorts dropped.** A ProVerif script declares a constructor
`fun sencrypt(bitstring, key): bitstring.` and a private one with a trailing `[private]`; the
reduction rules of a destructor it writes `reduc forall x: bitstring, y: key;
sdecrypt(sencrypt(x,y),y) = x.`, which is this tool's `rule` line, and its free names
`free s: bitstring [private].`, which are this tool's `n3` and `p3`. The tool has **one sort**
(§3.1.1's: channels are messages too), so the sorts in a declaration carry no information and are
read for the shape only; what a declaration says is a symbol's **name**, its **arity** and whether
it is public.

```
fun f(bitstring, bitstring): bitstring.     ProVerif's own shape — the sorts are read, not used
fun f/2                                     the short form, naming the arity
fun f                                        a constant
fun f/2 [private]                            a private symbol, as in ProVerif
```

The signature does not depend on any of this: a declaration picks out symbols of the one fixed
`sig`, whose `Op.user` constructor carries exactly a name, an arity and a kind (`Tool/Sig.lean`).
-/

/-- **What a declaration says**: a symbol's name, its arity, and whether it is public. -/
structure Decl where
  /-- The name the input writes the symbol with. -/
  name : String
  /-- Its arity. -/
  ar : ℕ
  /-- Whether it is public — ProVerif's `[private]` makes it `false`. -/
  pub : Bool
  deriving DecidableEq, Inhabited

/-- **The symbols the tool predeclares**: §3.6's handshake signature, which is the one
`Tool/Sig.lean` is about and the one every file in `examples/` was written against. A file may
declare others and may not redeclare these with another arity or kind. -/
def predeclared : List Decl :=
  [⟨"enc", 2, true⟩, ⟨"dec", 2, true⟩, ⟨"f", 1, true⟩]

/-- Looking a symbol up by the name the input wrote. -/
def findDecl? (ds : List Decl) (t : String) : Option Decl :=
  ds.find? fun d => d.name = t

/-- **Whether a token is already spoken for** by one of the fixed namings: `x3`/`X3`/`w3` are the
three kinds of variable, `n3` a name, `p3` a public constant. A declaration may not take one of
these, or the printer would write a symbol the parser reads back as something else. -/
def isReservedToken (t : String) : Bool :=
  (varIndex? t).isSome || (nameIndex? t).isSome || (constIndex? t).isSome

/-- And whether it is a symbol's name at all: a letter, then letters, digits and underscores. -/
def isIdent (t : String) : Bool :=
  match t.toList with
  | [] => false
  | c :: cs => c.isAlpha && (c :: cs).all fun c => c.isAlphanum || c == '_'

/-- The two checks, with the declaration they let through. -/
def checkDecl (name : String) (ar : ℕ) (pub : Bool) : Except String Decl :=
  if isReservedToken name then
    .error s!"{name} is spoken for: x3, X3 and w3 are variables, n3 a name, p3 a public constant"
  else if !isIdent name then .error s!"this is not a symbol's name: {name}"
  else .ok ⟨name, ar, pub⟩

/-- **Counting the sorts between the parentheses of a declaration**, which is the arity. The sorts
themselves are not read: the signature has one. -/
def declArity : List String → Except String ℕ
  | [] => .error "a closing parenthesis was expected in the declaration"
  | ")" :: _ => .ok 0
  | _ :: ")" :: _ => .ok 1
  | _ :: "," :: rest =>
    match declArity rest with
    | .error e => .error e
    | .ok k => .ok (k + 1)
  | _ => .error "a comma or a closing parenthesis was expected in the declaration"

/-- **Reading one declaration**, in either shape, with ProVerif's `[private]` honoured. -/
def parseDecl (ts : List String) : Except String Decl :=
  let (ts, pub) :=
    match ts.reverse with
    | "[private]" :: rest => (rest.reverse, false)
    | _ => (ts, true)
  match ts with
  | [] => .error "fun takes a symbol, and its arity either as /<n> or as a list of sorts"
  | t :: rest =>
    match t.splitOn "/" with
    | [base, n] =>
      match n.toNat? with
      | none => .error s!"this is not an arity: {n}"
      | some k =>
        if rest.isEmpty then checkDecl base k pub
        else .error s!"fun {t} takes nothing further"
    | [base] =>
      match rest with
      | [] => checkDecl base 0 pub
      | "(" :: rest' =>
        match declArity rest' with
        | .error e => .error e
        | .ok k => checkDecl base k pub
      | _ => .error s!"an opening parenthesis or /<arity> was expected after fun {base}"
    | _ => .error s!"this is not a symbol's name: {t}"

/-- **Adding one**, rejecting a second declaration of the same name that does not agree with the
first — the arity being part of the symbol, two arities under one name would be two symbols. -/
def addDecl (ds : List Decl) (d : Decl) : Except String (List Decl) :=
  match findDecl? ds d.name with
  | some e => if e = d then .ok ds
    else .error s!"{d.name} is declared twice, with a different arity or kind"
  | none => .ok (ds ++ [d])

/-- **Collecting the declarations of a whole file**, before any term is read: a `fun` line is a
declaration wherever it stands, and both sides of the separator share them, as they share the
rewrite rules. -/
def scanDecls (lines : List String) : Except String (List Decl) :=
  lines.foldl (fun acc line =>
    match acc with
    | .error e => .error e
    | .ok ds =>
      match tokenize line with
      | [] => .ok ds
      | kw :: rest =>
        if kw.startsWith "#" then .ok ds
        else if kw = "fun" then
          match parseDecl rest with
          | .error e => .error e
          | .ok d => addDecl ds d
        else .ok ds) (.ok predeclared)

/-! ## The problem -/

/-- The problem a file describes. -/
structure Problem where
  /-- **The symbols the file declares**, the three the tool predeclares included: what the parser
  read the terms with, kept so that a report can name them. -/
  decls : List Decl := predeclared
  /-- The rewrite rules, read as `ℛ` and as `E` both. -/
  rules : List (Rule sig var) := []
  /-- **The system, as the thesis writes it**: `Σ = Φ; 𝒞`, a frame and some constraints, in the
  order a run produced them. The procedure runs on the *encoding* of this (`ofCSystemW`), which is
  what makes the verdict a statement about the system the question is about
  (`Tool.sol_of_searchFirst`). -/
  system : CSystem sig var Unit := []
  /-- **The second system**, if the file has one: the frame the first is compared against, which is
  what the S-equivalence mode asks the collected equations about. A line of three dashes or more
  starts it. -/
  other : CSystem sig var Unit := []
  deriving Inhabited

/-! ## Terms -/

/-! The two together: a term, and the arguments of an application. -/
mutual

/-- **Reading a term**, with the declarations in force and the tokens that are left. The recursion
is on a fuel rather than on the token list, the tokens a nested call consumes being part of an
*answer* rather than of the argument; every call consumes at least one token, so the caller passes
the token count, which bounds both a term's depth and the width of its applications. -/
def parseTerm (ds : List Decl) :
    Nat → List String → Except String (Term sig var () × List String)
  | 0, _ => .error "the term is nested too deeply"
  | _ + 1, [] => .error "a term was expected"
  | n + 1, t :: rest =>
    match nameIndex? t with
      | some i => .ok (nmT i, rest)
      | none => match constIndex? t with
        | some i => .ok (pcT i, rest)
        | none => match varIndex? t with
        | some i => .ok (Term.var i, rest)
        | none => match findDecl? ds t with
          | none =>
            .error s!"this is not a term: {t} — a symbol needs a declaration, `fun {t}/<arity>`"
          | some d =>
            if d.ar = 0 then
              match rest with
              | "(" :: _ => .error s!"{d.name} is declared a constant: it takes no argument"
              | _ => .ok (userT d.name d.pub [], rest)
            else match rest with
              | "(" :: rest₁ =>
                match parseArgs ds n d d.ar rest₁ with
                | .error e => .error e
                | .ok (as, rest₂) => .ok (userT d.name d.pub as, rest₂)
              | _ => .error s!"an opening parenthesis was expected after {d.name}"

/-- **And its arguments**: exactly as many as the declaration says, separated by commas and closed
by a parenthesis. A symbol used at the wrong arity is reported as such — naming the arity its
declaration gave it — rather than read as a different symbol of the same name, which is one of the
two things the declaration table is for. The count that shrinks is how many arguments are *left*;
the declaration travels along so that an error can state the whole arity. -/
def parseArgs (ds : List Decl) :
    Nat → Decl → ℕ → List String → Except String (List (Term sig var ()) × List String)
  | 0, _, _, _ => .error "the term is nested too deeply"
  | _ + 1, d, 0, _ => .error s!"{d.name} is a constant: it takes no argument"
  | n + 1, d, 1, ts =>
    match parseTerm ds n ts with
    | .error e => .error e
    | .ok (a, ")" :: rest) => .ok ([a], rest)
    | .ok (_, "," :: _) =>
      .error s!"{d.name} is declared of arity {d.ar} and is given more arguments than that"
    | .ok (_, left) =>
      .error s!"a closing parenthesis was expected after the last argument of {d.name}: {left}"
  | n + 1, d, k + 2, ts =>
    match parseTerm ds n ts with
    | .error e => .error e
    | .ok (a, "," :: rest) =>
      match parseArgs ds n d (k + 1) rest with
      | .error e => .error e
      | .ok (as, rest') => .ok (a :: as, rest')
    | .ok (_, ")" :: _) =>
      .error s!"{d.name} is declared of arity {d.ar} and is given fewer arguments than that"
    | .ok (_, left) => .error s!"a comma was expected inside {d.name}: {left}"

end

/-- A term read on its own, with nothing left over. -/
def parseTermAll (ds : List Decl) (ts : List String) : Except String (Term sig var ()) :=
  match parseTerm ds ts.length ts with
  | .error e => .error e
  | .ok (t, []) => .ok t
  | .ok (_, rest) => .error s!"these tokens are left over: {rest}"

/-- A term read as a value, there being one index. -/
def parseVal (ds : List Decl) (ts : List String) : Except String (Val sig var Unit ()) :=
  match parseTermAll ds ts with
  | .error e => .error e
  | .ok t => .ok fun _ => t

/-- Two terms read in a row, with nothing left over. -/
def parseTwo (ds : List Decl) (ts : List String) :
    Except String (Term sig var () × Term sig var ()) :=
  match parseTerm ds ts.length ts with
  | .error e => .error e
  | .ok (a, rest) =>
    match parseTerm ds rest.length rest with
    | .error e => .error e
    | .ok (b, []) => .ok (a, b)
    | .ok (_, left) => .error s!"these tokens are left over: {left}"

/-! ## Items -/

/-- **Reading one line** into the problem it extends. The items are chapter 3's four — a frame
rule, a constraint, an equality, a disequality — together with the rewrite rules. There is no
`know` and no `norm`: the frame publishes *parameters*, which is what `pub` writes, and the
normality conditions are the procedure's own bookkeeping, not part of a question. -/
def parseLine (ds : List Decl) (p : Problem) (line : String) : Except String Problem :=
  match tokenize line with
  | [] => .ok p
  | kw :: rest =>
    if kw.startsWith "#" then .ok p
    else if kw = "fun" then .ok p
    else if kw = "pub" then
      match rest with
      | w :: rest' =>
        match varIndex? w with
        | some i =>
          match parseVal ds rest' with
          | .error e => .error e
          | .ok t => .ok { p with system := p.system ++ [.pub (τ := ()) (i : var ()) t] }
        | none => .error s!"this is not a parameter: {w}"
      | _ => .error "pub takes a parameter and the value it publishes"
    else if kw = "ded" then
      match rest with
      | [x] =>
        match varIndex? x with
        | some i => .ok { p with system := p.system ++ [.ded (τ := ()) (i : var ())] }
        | none => .error s!"this is not a variable: {x}"
      | _ => .error "ded takes the variable the attacker must build"
    else if kw = "eq" then
      match parseTwo ds rest with
      | .error e => .error e
      | .ok (u, v) => .ok { p with system := p.system ++ [.eq (fun _ => u) fun _ => v] }
    else if kw = "neq" then
      match parseTwo ds rest with
      | .error e => .error e
      | .ok (u, v) => .ok { p with system := p.system ++ [.neq (fun _ => u) fun _ => v] }
    else if kw = "rule" then
      match parseTwo ds rest with
      | .error e => .error e
      | .ok (l, r) => .ok { p with rules := p.rules ++ [⟨(), l, r⟩] }
    else .error s!"this is not an item: {kw}"

/-- **Reading a block of lines.** -/
def parseLines (ds : List Decl) (lines : List String) : Except String Problem :=
  lines.foldl (fun acc line =>
    match acc with
    | .error e => .error e
    | .ok p => parseLine ds p line) (.ok { decls := ds })

/-- **Whether a line is the separator** between the two systems. -/
def isSeparator (line : String) : Bool :=
  let t := line.trimAscii
  t.toString.length ≥ 3 && t.toString.all fun c => c == '-'

/-- **Reading a whole file.** The two systems are separated by a line of dashes, and the rules are
read from either side — there being one rewrite system in the question S-equivalence asks. -/
def parseProblem (text : String) : Except String Problem :=
  let lines := text.splitOn "\n"
  match scanDecls lines with
  | .error e => .error e
  | .ok ds =>
    match lines.findIdx? isSeparator with
    | none => parseLines ds lines
    | some k =>
      match parseLines ds (lines.take k), parseLines ds (lines.drop (k + 1)) with
      | .error e, _ => .error e
      | _, .error e => .error e
      | .ok p, .ok q =>
        .ok { decls := ds, rules := p.rules ++ q.rules, system := p.system, other := q.system }

end Tool
