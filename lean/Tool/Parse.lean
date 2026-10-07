import Tool.Sig

/-!
# Reading a problem

Layer 5 of `PLAN-TOOL.md`: the executable's input. The signature is **fixed** — §3.6's handshake
example, which is the one the development's own pins run on — so what the input describes is the
frame, the constraints and the rewrite rules, not the symbols. A signature parser would make the
`Signature` value depend on the input, and then every instance the procedure needs (`Kinds`, the
decidability of being public, the fresh supply) would have to be built alongside it; that is
engineering with no proof content, and it is deliberately left for later.

The format is one item per line, and a term is written as in the thesis:

```
pub   w3 <value>              the frame publishes a value, named by a parameter
ded   x3                      a deduction constraint: the attacker must build `x3`
eq    <value> <value>         an equality constraint
neq   <value> <value>         a disequality constraint
rule  <term> <term>           a rewrite rule of ℛ (also read as an equation of E)
```

These are chapter 3's items, so what a file describes is the system the thesis' question is about,
`Σ = Φ; 𝒞`. The procedure runs on its **encoding** (`ofCSystemW`), which gives each constraint a
fresh second-order name — the tool chooses them, since §4.1 only asks that they be fresh and
distinct (`Tool.wfresh_Wof`) — and turns a frame rule into a parameter and an environment rule.

with terms `enc(t,u)`, `dec(t,u)`, `f(t)`, `n3` (a name), `p3` (a free public constant), `x3` (a
variable), `X3`/`w3` (the same variables, written as the thesis writes the second-order ones and the
parameters). A line starting with `#` is a comment.

A line of three dashes or more separates **two** systems, and then the question is not
satisfiability but **S-equivalence**: the second system is the frame the equations the procedure
collects from the first are asked about (`Tool/Equiv.lean`). The rules are read from either side.
-/

namespace Tool

open Preliminaires Specification Compute

/-- The problem a file describes. -/
structure Problem where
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

/-! ## Terms -/

/-- **Reading a term**, with the tokens that are left. The recursion is on a fuel rather than on
the token list, the tokens a nested call consumes being part of an *answer* rather than of the
argument; a term's depth is at most its token count, so the caller passes that. -/
def parseTerm : Nat → List String → Except String (Term sig var () × List String)
  | 0, _ => .error "the term is nested too deeply"
  | _ + 1, [] => .error "a term was expected"
  | n + 1, t :: rest =>
    match nameIndex? t with
      | some i => .ok (nmT i, rest)
      | none => match constIndex? t with
        | some i => .ok (pcT i, rest)
        | none => match varIndex? t with
        | some i => .ok (Term.var i, rest)
        | none =>
          if t = "enc" ∨ t = "dec" then
            match rest with
            | "(" :: rest₁ =>
              match parseTerm n rest₁ with
              | .error e => .error e
              | .ok (a, rest₂) =>
                match rest₂ with
                | "," :: rest₃ =>
                  match parseTerm n rest₃ with
                  | .error e => .error e
                  | .ok (b, rest₄) =>
                    match rest₄ with
                    | ")" :: rest₅ =>
                      .ok (if t = "enc" then encT a b else decT a b, rest₅)
                    | _ => .error s!"a closing parenthesis was expected after {t}"
                | _ => .error s!"a comma was expected inside {t}"
            | _ => .error s!"an opening parenthesis was expected after {t}"
          else if t = "f" then
            match rest with
            | "(" :: rest₁ =>
              match parseTerm n rest₁ with
              | .error e => .error e
              | .ok (a, rest₂) =>
                match rest₂ with
                | ")" :: rest₃ => .ok (fT a, rest₃)
                | _ => .error "a closing parenthesis was expected after f"
            | _ => .error "an opening parenthesis was expected after f"
          else .error s!"this is not a term: {t}"

/-- A term read on its own, with nothing left over. -/
def parseTermAll (ts : List String) : Except String (Term sig var ()) :=
  match parseTerm ts.length ts with
  | .error e => .error e
  | .ok (t, []) => .ok t
  | .ok (_, rest) => .error s!"these tokens are left over: {rest}"

/-- A term read as a value, there being one index. -/
def parseVal (ts : List String) : Except String (Val sig var Unit ()) :=
  match parseTermAll ts with
  | .error e => .error e
  | .ok t => .ok fun _ => t

/-- Two terms read in a row, with nothing left over. -/
def parseTwo (ts : List String) : Except String (Term sig var () × Term sig var ()) :=
  match parseTerm ts.length ts with
  | .error e => .error e
  | .ok (a, rest) =>
    match parseTerm rest.length rest with
    | .error e => .error e
    | .ok (b, []) => .ok (a, b)
    | .ok (_, left) => .error s!"these tokens are left over: {left}"

/-! ## Items -/

/-- **Reading one line** into the problem it extends. The items are chapter 3's four — a frame
rule, a constraint, an equality, a disequality — together with the rewrite rules. There is no
`know` and no `norm`: the frame publishes *parameters*, which is what `pub` writes, and the
normality conditions are the procedure's own bookkeeping, not part of a question. -/
def parseLine (p : Problem) (line : String) : Except String Problem :=
  match tokenize line with
  | [] => .ok p
  | kw :: rest =>
    if kw.startsWith "#" then .ok p
    else if kw = "pub" then
      match rest with
      | w :: rest' =>
        match varIndex? w with
        | some i =>
          match parseVal rest' with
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
      match parseTwo rest with
      | .error e => .error e
      | .ok (u, v) => .ok { p with system := p.system ++ [.eq (fun _ => u) fun _ => v] }
    else if kw = "neq" then
      match parseTwo rest with
      | .error e => .error e
      | .ok (u, v) => .ok { p with system := p.system ++ [.neq (fun _ => u) fun _ => v] }
    else if kw = "rule" then
      match parseTwo rest with
      | .error e => .error e
      | .ok (l, r) => .ok { p with rules := p.rules ++ [⟨(), l, r⟩] }
    else .error s!"this is not an item: {kw}"

/-- **Reading a block of lines.** -/
def parseLines (lines : List String) : Except String Problem :=
  lines.foldl (fun acc line =>
    match acc with
    | .error e => .error e
    | .ok p => parseLine p line) (.ok {})

/-- **Whether a line is the separator** between the two systems. -/
def isSeparator (line : String) : Bool :=
  let t := line.trimAscii
  t.toString.length ≥ 3 && t.toString.all fun c => c == '-'

/-- **Reading a whole file.** The two systems are separated by a line of dashes, and the rules are
read from either side — there being one rewrite system in the question S-equivalence asks. -/
def parseProblem (text : String) : Except String Problem :=
  let lines := text.splitOn "\n"
  match lines.findIdx? isSeparator with
  | none => parseLines lines
  | some k =>
    match parseLines (lines.take k), parseLines (lines.drop (k + 1)) with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok p, .ok q => .ok { rules := p.rules ++ q.rules, system := p.system, other := q.system }

end Tool
