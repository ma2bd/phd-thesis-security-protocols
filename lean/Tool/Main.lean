import Tool.Parse
import Tool.Witness
import Tool.Equiv
import Tool.Encode
import Tool.Decide
import Tool.Include
import Tool.Refute

/-!
# The executable

`lake exe decide-constraints <file>` — or with the problem on standard input. A file with **one**
system asks satisfiability; a file with **two**, separated by a line of dashes, asks
**S-equivalence** instead (`equivVerdict`, over `Tool/Equiv.lean`).

Satisfiability is answered by the **decision** (`Tool/Decide.lean`, `Compute/Decide.lean`): a
search whose recursion is justified by §4.5's termination measure rather than by bounds, so that it
runs to the end of the space. Three tests the input must pass come first — the system's
well-formedness, the rules' subterm property, and the publicity of their closed right-hand sides —
and then the verdict is one of three:

* **satisfiable**, with the resolved system printed: the search exhibited a standard derivation to
  it (`Tool.good_of_decideTool`), which is the right-hand side of `sol_iff_exists_resolved` — so
  the problem has a solution (`Tool.sol_of_decideTool`), *conditionally on the chapter's own
  hypotheses about the input* that no tool checks: `ℛ` convergent, and mentioning no public
  constant. §3.1.1's standing assumption is **not** among them: the tool's signature has the
  infinitely many free public constants, and `Tool.freeConstsInfinite_sig` proves it;
* **unsatisfiable**: every standard derivation was followed to its end or pruned by the stopping
  condition, and none reaches a resolved system. The system then has no solution
  (`Tool.not_sol_of_decideTool_unsat`): a solution would give an enumerated standard derivation
  to a resolved system (Proposition 4.30 at the enumerators' data, `Compute.exists_resolved_enum`),
  and the pruning loses none — `lem:comp_std` at the search (`Compute.decideSys_unsat`,
  `Compute/Prune.lean`) — *conditionally on the chapter's hypotheses about `ℛ`* that no tool
  checks: convergence, termination, no rule whose left side is a variable and none inventing a
  variable;
* **out of fuel**: the rewriting oracle, the one three-valued component left, ran dry. Nothing is
  claimed about the problem by the decision, so the **bounded search** of `Compute/Search.lean` is
  asked next, within the depth and phases given, and its positive answer is sound on its own
  (`Tool.sol_of_searchFirst`).

There is no fourth verdict. The `Context-1` phases used to leave one (`stuck`) where §4.5's
termination argument asked, with the measure's first three components unmoved, that the rule the
step added be discardable at the block's cut — a claim the thesis makes under a convention on the
unifier and which is false when a closed right-hand side carries a private symbol (`PLAN-CH4.md`,
findings 163 and 164). The development proves it under the third test (`PubRhs`,
`Procedure/Discardable.lean`), and the search's reading of clause (3) at the cut (`policyCut`,
`Compute/Decide.lean`) then always names the rule.

The bounded search also serves the S-equivalence question.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## Printing -/

/-- A term, as the thesis writes it. -/
def showTerm : ∀ {τ : sig.Srt}, Term sig var τ → String
  | _, .var x => showVarName x
  | _, .app f _ ts =>
    match f, ts with
    | .enc, ts => s!"enc({showTerm (ts 0)},{showTerm (ts 1)})"
    | .dec, ts => s!"dec({showTerm (ts 0)},{showTerm (ts 1)})"
    | .fn, ts => s!"f({showTerm (ts 0)})"
    | .nm i, _ => s!"n{i}"
    | .pc i, _ => s!"p{i}"

/-- A value, there being one index. -/
def showVal (t : Val sig var Unit ()) : String := showTerm (t ())

/-- One item of a system. -/
def showItem : Procedure.XItem sig var Unit → String
  | .pub w => s!"pub   {showVarName w}"
  | .ded X t => s!"ded   {showVarName X} ▷? {showVal t}"
  | .eq u v => s!"eq    {showVal u} =? {showVal v}"
  | .neq u v => s!"neq   {showVal u} ≠? {showVal v}"
  | .know M t => s!"know  {showTerm M} ▷ {showVal t}"
  | .eqn Zs M N => s!"eqn   ∀{Zs.length}. {showTerm M} ⋈ {showTerm N}"
  | .norm t => s!"norm  {showVal t} ∈ 𝒩"
  | .solFo x t => s!"σ     {showVarName x} ↦ {showVal t}"
  | .solSo X M => s!"σ     {showVarName X} ↦ {showTerm M}"

/-- A whole system, one item per line. -/
def showSystem (Γ : Procedure.XSystem sig var Unit) : String :=
  String.intercalate "\n" (Γ.map fun it => "  " ++ showItem it)

/-- **An equation's binders**, written as the thesis writes them — `∀Z. M ⋈ M'`. The tool closes
them off before it evaluates (`closeOf`), so what is printed is the equation the system collected
and not the instance the test refuted; a `Discard` equation has none, which is why the examples
print a bare `⋈`. -/
def showBinders : List (Sigma var) → String
  | [] => ""
  | Zs => "∀" ++ String.intercalate "," (Zs.map fun q => showVarName q.2) ++ ". "

/-- **The canonical solution, read at the system's own variables.** A variable the constraints
answer for gets a recipe, one the values mention gets a term, and a parameter nothing — the solution
keeps a parameter to itself. Which of the three a variable is, is decided rather than read off its
name: a rule invents variables, and the name it gives them need not match their kind. -/
def showSolution (Γ : Procedure.XSystem sig var Unit) (E : List (Rule sig var))
    (h : kindsTest Γ = true) : String :=
  let q := canonSol Γ E h
  String.intercalate "\n" ((xVarList Γ).filterMap fun n =>
    if (⟨(), n⟩ : Sigma var) ∈ xParsFinset Γ then none
    else if (⟨(), n⟩ : Sigma var) ∈ xSoVarsFinset Γ then
      some s!"  {showVarName n} ↦ {showTerm (q.1 () n)}"
    else some s!"  {showVarName n} ↦ {showTerm (q.2 () n ())}")

/-! ## The system the procedure runs on

What the file describes is the thesis' `Σ = Φ; 𝒞`; what the procedure runs on is its **encoding**,
with a fresh second-order name at each constraint. The tool chooses those names, §4.1 asking only
that they be fresh and distinct (`wfresh_Wof`), and that choice is what makes the verdict a
statement about `Σ` (`sol_of_searchFirst`).
-/

/-- The encoding of the system the file describes. -/
def encoded (p : Problem) : Procedure.XSystem sig var Unit :=
  ofCSystemW (Wof p.system) p.system

/-! ## The second verdict: S-equivalence -/

/-- **The positive verdict of the second mode**, asked once the scan has found no distinguishing
equation: the inclusion test of `Tool/Include.lean`, run **both ways**. A positive answer both
ways is S-equivalence (`Tool.sEquiv_of_includeTest`), under the chapter's hypotheses about `ℛ`;
the four finite conditions the theorem asks of the input — both systems well formed, the rules
with the subterm property and public closed right-hand sides, the two systems of the same shape
and positive — are tested first. -/
def inclusionVerdict (fuel : Nat) (p : Problem) : String :=
  if hwf : sysWFTest p.system = true then
    if hwf₂ : sysWFTest p.other = true then
      if hsub : subtermPropertyTest p.rules = true then
        if hpub : pubRhsTest p.rules = true then
          if shapeTest p.system p.other then
            if positiveTest p.system && positiveTest p.other then
              match includeTest? p.rules p.system p.other fuel hwf hsub hpub,
                  includeTest? p.rules p.other p.system fuel hwf₂ hsub hpub with
              | some true, some true =>
                "And the two systems are S-equivalent (Tool.sEquiv_of_includeTest): every leaf " ++
                  "of the pruned search from either system, stripped of its equations and with " ++
                  "them and the pending ones appended under its records, has its canonical " ++
                  "solution solving the other system and every equation holding there " ++
                  "(Tool.sol_of_includeTest, both ways) — under the chapter's own hypotheses " ++
                  "about ℛ: confluent, terminating, no rule whose left side is a variable, none " ++
                  "inventing a variable"
              | some false, _ =>
                "But a leaf of the pruned search from the first system fails the leaf test: its " ++
                  "canonical solution does not solve the second system, or one of the leaf's " ++
                  "own equations fails there. So the first system is not included in the " ++
                  "second, and the two are not S-equivalent (Tool.exists_sol_not_sol_of_" ++
                  "includeTest, Tool.not_sEquiv_of_includeTest) — under the chapter's own " ++
                  "hypotheses about ℛ, and its rules mentioning no symbol free for the theory"
              | _, some false =>
                "But a leaf of the pruned search from the second system fails the leaf test: " ++
                  "its canonical solution does not solve the first system, or one of the " ++
                  "leaf's own equations fails there. So the second system is not included in " ++
                  "the first, and the two are not S-equivalent (Tool.exists_sol_not_sol_of_" ++
                  "includeTest, Tool.not_sEquiv_of_includeTest) — under the chapter's own " ++
                  "hypotheses about ℛ, and its rules mentioning no symbol free for the theory"
              | _, _ =>
                "The inclusion test could not conclude: the rewriting oracle ran dry, or a " ++
                  "pending equation — one the pruning dropped at a twin of an ancestor of the " ++
                  "leaf — failed, which the development does not yet turn into a refutation " ++
                  "(the kinds test never fails at a leaf: Tool.kindsTest_leaf)"
            else
              "The inclusion test asks both systems to be positive — no disequality — which " ++
                "is where the backward half spends positivity, and one of them is not"
          else
            "The inclusion test asks the two systems to have the same shape — the same " ++
              "parameters and constraints in the same order — and they do not"
        else
          "The inclusion test asks every closed right-hand side of the rules to be public " ++
            "(PLAN-CH4.md, finding 164), and one is not"
      else
        "The inclusion test asks the rules to have the subterm property (Definition 2.2), " ++
          "and they do not"
    else "The inclusion test asks the second system to be well formed, and it is not"
  else "The inclusion test asks the first system to be well formed, and it is not"

/-- **What the tool answers when the file has two systems.** The question is Proposition 4.5(2)'s:
the procedure collects from the first system a set of visible equations between recipes, equations
that hold in its own frame, and inclusion fails exactly when one of them fails in the second
system's frame. Two things the first attempt got wrong, and both are facts about the criterion
rather than about the code: the equations have to be read off a system the derivation has *worked*
at — `Discard` and `Relate` are what collect them, and the first resolved system on the search's
list may be the input itself — so the scan is over every system the search reaches; and the test
§4.6 appends is what gives the procedure anything to do at a pair of frames, so the mode appends it
(appended at chapter 3's level, so that the encoding is Definition 4.7's form (a):
`xStdA_encodedTest`). So a positive answer
carries a **witness** — a pair of recipes that compute the same value in the one frame and
different values in the other — and that is a refutation by the
criterion's forward half, which is proved. The system it prints is in Definition 4.7's form (c),
and that is proved too (`xStdC_of_equivFind`): the test travels along the derivation
(`XStandard.stdStar`) and only form (c) survives resolution, so the criterion's hypothesis on `Σ`
is discharged rather than assumed. A negative answer is weaker than inclusion, and says so: the
backward half still rests on three of the thesis' own assumptions. -/
def equivVerdict (fuel depth phases : Nat) (p : Problem) : String :=
  if sysWFTest p.system = false || sysWFTest p.other = false then
    "not a well-formed system — some item binds a variable twice, or mentions one no earlier " ++
      "constraint asks for. `SysWF` is what the criterion asks of the input, and `sysWFTest` " ++
      "decides it, soundly and completely (Tool.sysWF_of_test, Tool.not_sysWF_of_test)"
  else
  match equivFind? fuel depth phases p.rules p.system p.other with
  | some (Λ, Zs, M, N) =>
    "a distinguishing equation — a standard derivation from the first system, with " ++
      "Definition 4.7's test appended, reaches\n" ++ showSystem Λ ++
      "\nwhich is in Definition 4.7's form (c) (Tool.xStdC_of_equivFind), and this equation it " ++
      "has collected fails in the second system's frame (Tool.equivTest?_sound):\n" ++
      s!"  {showBinders Zs}{showTerm M} ⋈ {showTerm N}" ++
      "\nprop:syst_resolus(2)'s forward half is instantiated at this system " ++
      "(Tool.exists_xSol_not_sol_of_equivFind). Where the recipe the witness puts on the λ side " ++
      "has to be legal is settled: Definition 4.7's arity clause holds at everything the search " ++
      "reaches (Tool.xStdArity_of_stdStar_encodedTest), so a recipe of the system is a recipe " ++
      "there. What is decided rather than assumed is that the frame derives it to a value in " ++
      "normal form, and that it is a recipe at all (Tool.dedNormTest?_sound, " ++
      "Tool.xRecipe_of_recipeTest). At this system " ++
      (if witnessTest p.rules Λ Zs M then
        "both hold of this equation's own first side, so inclusion fails, with nothing left " ++
          "over but the chapter's own hypotheses about ℛ " ++
          "(Tool.exists_xSol_not_sol_of_equivFind_of_tests)"
      else
        "they do not, and the search for a value is complete " ++
          "(Tool.not_normal_of_dedNormTest?_eq_none), so the refutation needs another member " ++
          "of this equation's ⋈-class — which is what a resolved system should provide, and is "
            ++ "the one condition this half still owes (PLAN-CH4.md, findings 148 and 154)")
  | none =>
    "no distinguishing equation — of the systems the search reached, every one whose collected " ++
      "equations could be read has them holding in the second system's frame too. " ++
      inclusionVerdict fuel p

/-! ## The verdict -/

/-- **What the tool answers**, after the two tests the input must pass.

`Fail` is not among the verdicts, and that is a consequence of reading the input as the thesis' own
system. A chapter-3 constraint is `X ▷? x` — it asks for a **variable** — so `Fail`'s premise, a
private head with no rule meeting it, cannot hold at the system the question is about. It becomes
available only once `Constrain` has instantiated a constraint's value, and there one failing branch
is not an answer about the problem until the search is complete.

Nor is it a **pruning** rule, which is where this development first put it: the search's one chance
to prune is where a phase starts, and a system there is pre-resolved, which already rules `Fail`
out (`Compute.stepFail_eq_false_of_preResolved`). The rule is enumerated and sound
(`Compute.stepFail_sound`) and the search never has occasion to consult it. -/
def verdict (fuel depth phases : Nat) (p : Problem) : String :=
  if hwf : sysWFTest p.system = true then
    if hsub : subtermPropertyTest p.rules = true then
      if hpub : pubRhsTest p.rules = true then
        match decideTool fuel p.rules p.system hwf hsub hpub with
        | .found Λ =>
          "satisfiable — the system is well formed and has a solution " ++
            "(Tool.sol_of_decideTool), and a standard derivation from its encoding reaches " ++
            "this resolved system:\n" ++
            showSystem Λ ++
            (if h : kindsTest Λ = true then
              "\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_decideTool):\n" ++
                showSolution Λ p.rules h
            else "")
        | .unsat =>
          "unsatisfiable — the system is well formed and has no solution " ++
            "(Tool.not_sol_of_decideTool_unsat): every standard derivation from its encoding " ++
            "was followed to its end or pruned by the stopping condition, whose completeness " ++
            "is lem:comp_std at the search (Compute.decideSys_unsat), and none reaches a " ++
            "resolved system"
        | .outOfFuel =>
          -- the decision claims nothing: the bounded search is asked, whose positive answer is
          -- sound on its own (`Tool.sol_of_searchFirst`)
          "the decision ran out of fuel — the rewriting oracle ran dry. " ++
          match searchFirst? fuel depth phases p.rules p.rules (encoded p) with
          | some Λ =>
            "The bounded search answers instead: satisfiable — the system has a solution " ++
              "(Tool.sol_of_searchFirst), and a standard derivation from its encoding reaches " ++
              "this resolved system:\n" ++ showSystem Λ ++
              (if h : kindsTest Λ = true then
                "\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec_searchFirst):\n" ++
                  showSolution Λ p.rules h
              else "")
          | none =>
            "The bounded search found no resolved system within its bounds (depth and phases) " ++
              "either, which says nothing about the problem"
      else
        "a rewrite rule has a closed right-hand side with a private symbol. The chapter proves " ++
          "its termination argument for closed right-hand sides that are public, the one " ++
          "restriction the first paper kept (PLAN-CH4.md, finding 164), and `pubRhsTest` " ++
          "decides it"
    else
      "the rewrite rules lack the subterm property (Definition 2.2): some right-hand side is " ++
        "neither a proper subterm of its left-hand side nor closed and irreducible. The " ++
        "procedure assumes it, and `subtermPropertyTest` decides it"
  else
    "not a well-formed system — some item binds a variable twice, or mentions one no earlier " ++
      "constraint asks for. `SysWF` is what the criterion asks of the input, and `sysWFTest` " ++
      "decides it, soundly and completely (Tool.sysWF_of_test, Tool.not_sysWF_of_test)"

/-- The bounds, which the command line may override: the oracles' fuel, the length of a run of
pre-resolution steps, and the number of phases. None of the three is a parameter of the *procedure*
— §4.5 proves it terminates — but each is what an executable needs in place of that proof. -/
structure Bounds where
  /-- The fuel the matcher, the normaliser and the unifier run on. -/
  fuel : Nat := 200
  /-- The length of a run of pre-resolution or `Discard` steps. -/
  depth : Nat := 6
  /-- The number of phases of a standard derivation. -/
  phases : Nat := 3

/-- Reading them off the command line, where they come after the file. -/
def readBounds : List String → Bounds
  | [] => {}
  | [f] => { fuel := f.toNat?.getD 200 }
  | [f, d] => { fuel := f.toNat?.getD 200, depth := d.toNat?.getD 6 }
  | f :: d :: p :: _ =>
    { fuel := f.toNat?.getD 200, depth := d.toNat?.getD 6, phases := p.toNat?.getD 3 }

/-- The entry point. **Two questions**, and the file says which: one system asks satisfiability,
two separated by a line of dashes ask S-equivalence. The bounds may follow the file:
`decide-constraints <file> [fuel] [depth] [phases]`. -/
def main (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  let b := readBounds (args.drop 1)
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    IO.println (if p.other.isEmpty then verdict b.fuel b.depth b.phases p
      else equivVerdict b.fuel b.depth b.phases p)
    return 0

end Tool
