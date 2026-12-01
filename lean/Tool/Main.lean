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
**S-equivalence** instead (`inclusionVerdict`, over `Tool/Include.lean`).

Satisfiability is answered by the **decision** (`Tool/Decide.lean`, `Compute/Decide.lean`): a
search whose recursion is justified by §4.5's termination measure rather than by bounds, so that it
runs to the end of the space. Two tests the input must pass come first — the system's
well-formedness and the rules' subterm property —
and then the verdict is one of two:

* **satisfiable**, with the resolved system printed: the search exhibited a standard derivation to
  it (`Tool.good_of_decideTool`), which is the right-hand side of `sol_iff_exists_resolved` — so
  the problem has a solution (`Tool.sol_of_decideTool`), *conditionally on the chapter's own
  hypotheses about the input* that no tool checks: `ℛ` convergent, and mentioning no public
  constant. §3.1.1's standing assumption is **not** among them: the tool's signature has the
  infinitely many free public constants, and `Tool.freeConstsInfinite_sig` proves it;
* **unsatisfiable**: every standard derivation was followed to its end or pruned by the stopping
  condition, and none reaches a resolved system. The system then has no solution
  (`Tool.not_sol_of_decideTool_unsat`): a solution would give an enumerated standard derivation to a
  resolved system (`prop:completude` at the enumerators' data, `Compute.exists_resolved_enum`), and
  the pruning loses none — `lem:comp_std` at the search (`Compute.decideSys_unsat`,
  `Compute/Prune.lean`) — and **unconditionally**, since 19 October 2026. Confluence was the last
  hypothesis about `ℛ` that the tool assumed rather than decided, and `confluenceTest` decides it
  (`Tool.confluent_of_confluenceTest`): termination follows from the subterm property, so
  convergence is local confluence, which the critical pairs decide at one unification per overlap.
  Termination, and the two conditions on the rules' shape — no rule whose left side is a variable,
  none inventing a variable — follow from the subterm property too, and are not assumed either.

There is no third verdict. The `Context-1` phases used to leave one (`stuck`) where §4.5's
termination argument asked, with the measure's first three components unmoved, that the rule the
step added be discardable at the block's cut — a claim the thesis makes under a convention on the
unifier (`PLAN-CH4.md`, finding 163) — and which would be false if a closed right-hand side could
carry a private symbol, which is why `def:theorie_st` asks every right-hand side to be a proper
subterm of its left-hand side (finding 164). The development proves it without the convention
(`Procedure/Discardable.lean`), and the search's reading of clause (3) at the cut (`policyCut`,
`Compute/Decide.lean`) then always names the rule.

The bounded search also serves the S-equivalence question.
-/

namespace Tool

open Preliminaires Specification Procedure Compute

/-! ## Printing -/

/-- A term, as the thesis writes it — and as the parser reads it back, a declared symbol being
written with the name its declaration gave it (`Tool.Decl`). -/
def showTerm : ∀ {τ : sig.Srt}, Term sig var τ → String
  | _, .var x => showVarName x
  | _, .app f _ ts =>
    match f, ts with
    | .user name 0 _, _ => name
    | .user name (k + 1) _, ts =>
      name ++ "(" ++
        String.intercalate "," ((List.finRange (k + 1)).map fun i => showTerm (ts i)) ++ ")"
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
statement about `Σ` (`sol_of_decideTool`).
-/

/-- The encoding of the system the file describes. -/
def encoded (p : Problem) : Procedure.XSystem sig var Unit :=
  ofCSystemW (Wof p.system) p.system

/-! ## The second verdict: S-equivalence -/

/-- **The leaf the inclusion test failed at, as the verdict reports it.** The leaf is a system the
**rules** reached — one end of a `Discard` run of a phase of the pruned search — and what failed
there is one of the two tests the leaf carries: its canonical solution does not solve the other
system, or one of its equations, its own or one the pruning left pending, fails in that system's
frame (`Tool.leafFail?_sound`). Either way the inclusion fails, by
`Tool.exists_sol_not_sol_of_includeFind` — the leaf the fused search stopped at carries the whole
witness — and with it S-equivalence (`Tool.not_sEquiv_of_decideEquiv`). -/
def failMessage (z : Bool × Procedure.XSystem sig var Unit × Procedure.XSystem sig var Unit ×
    Option (List (Sigma var) × Term sig var () × Term sig var ())) : String :=
  "But a leaf of the pruned search from the " ++ (if z.1 then "second" else "first") ++
    " system fails the leaf test. The leaf the rules reach is\n" ++ showSystem z.2.1 ++
    (match z.2.2.2 with
      | some (Zs, M, N) =>
        "\nand this equation it carries fails in the other system's frame " ++
          "(Tool.leafFail?_sound):\n  " ++ showBinders Zs ++ showTerm M ++ " ⋈ " ++ showTerm N
      | none => "\nand its canonical solution does not solve the other system") ++
    "\nSo that system is not included in the other, and the two are not S-equivalent " ++
    "(Tool.exists_sol_not_sol_of_includeFind, Tool.not_sEquiv_of_decideEquiv). What is left " ++
    "assumed of ℛ is nothing at all: the conditions on the rules' shape follow from the " ++
    "subterm property, and the free-symbol condition from interreducedness by Proposition 2.7"

/-- **One-way S-inclusion verdict**: runs `inclFail?` from the first system to the second only
(`Γ₁ ⊑_S Γ₂`). Unlike two-way S-equivalence, only the target (second) system must be positive
(`Tool.sol_of_includeTest`). -/
def oneWayInclusionVerdict (p : Problem) : String :=
  if hwf : sysWFTest p.system = true then
    if sysWFTest p.other = true then
      if hsub : subtermPropertyTest p.rules = true then
        if ¬ interreducedTest p.rules then
          "the rewrite rules are not interreduced, which is how §4.1's free-symbol condition " ++
            "is discharged (Proposition 2.7, Tool.noFree_of_tests)"
        else if ¬ confluenceTest p.rules (subtermProperty_of_test hsub) then
          "the rewrite rules have the subterm property but are **not** confluent " ++
            "(Tool.not_confluent_of_confluenceTest): a critical pair of theirs does not " ++
            "join, which the critical pairs decide exactly " ++
            "(Tool.confluenceTest_eq_true_iff)"
        else if shapeTest p.system p.other then
          if positiveTest p.other then
            match inclFail? p.rules p.system p.other hwf hsub with
            | some (Λ, _, fail) =>
              "Not S-included: a leaf of the pruned search from the first system fails the " ++
                "leaf test. The leaf the rules reach is\n" ++ showSystem Λ ++
                (match fail with
                  | some (Zs, M, N) =>
                    "\nand this equation it carries fails in the second system's frame " ++
                      "(Tool.leafFail?_sound):\n  " ++ showBinders Zs ++ showTerm M ++ " ⋈ " ++
                      showTerm N
                  | none => "\nand its canonical solution does not solve the second system") ++
                "\nSo the first system is not S-included in the second " ++
                "(Tool.not_includeFind_of_inclFail?_isSome, " ++
                "Tool.exists_sol_not_sol_of_includeFind). What is left assumed of ℛ is " ++
                "nothing at all: the conditions on the rules' shape follow from the subterm " ++
                "property, and the free-symbol condition from interreducedness by Proposition 2.7"
            | none =>
              "S-included (Tool.includeFind_of_inclFail?_eq_none, " ++
                "Tool.includeTest_of_includeFind, Tool.sol_of_includeTest): every leaf of the " ++
                "pruned search from the first system, stripped of its equations and with them " ++
                "and the pending ones appended under its records, has its canonical solution " ++
                "solving the second system and every equation holding there. What is left " ++
                "assumed of ℛ is nothing at all"
          else
            "The inclusion test asks the second (target) system to be positive — no " ++
              "disequality — which is where the backward half spends positivity, and it is not"
        else
          "The inclusion test asks the two systems to have the same shape — the same " ++
            "parameters and constraints in the same order — and they do not"
      else
        "The inclusion test asks the rules to have the subterm property (Definition 2.2), " ++
          "and they do not"
    else "The inclusion test asks the second system to be well formed, and it is not"
  else "The inclusion test asks the first system to be well formed, and it is not"

/-- **The second verdict**: the inclusion test of `Tool/Include.lean`, run **both ways**
(`decideEquiv`). A positive answer is S-equivalence (`Tool.sEquiv_of_decideEquiv`), a negative one
its failure (`Tool.not_sEquiv_of_decideEquiv`), under the chapter's hypotheses about `ℛ`; the four
finite conditions the theorem asks of the input — both systems well formed, the rules with the
subterm property, the two systems of the same shape and positive — are tested first. Nothing here
runs under a bound: the search is explored to its end, which §4.5's measure makes finite, with the
leaf test **inside** its recursion, so it stops at the first leaf the test fails at and a negative
answer names that leaf and what failed there (`inclFail?`). The verdict branches on `inclFail?`
itself rather than on `decideEquiv`, so each direction's search is run once
(`Tool.decideEquiv_eq_true_of_inclFail?`, `Tool.decideEquiv_eq_false_of_inclFail?`). -/
def inclusionVerdict (p : Problem) : String :=
  if hwf : sysWFTest p.system = true then
    if hwf₂ : sysWFTest p.other = true then
      if hsub : subtermPropertyTest p.rules = true then
        if ¬ interreducedTest p.rules then
          "the rewrite rules are not interreduced, which is how §4.1's free-symbol condition " ++
            "is discharged (Proposition 2.7, Tool.noFree_of_tests)"
        else if ¬ confluenceTest p.rules (subtermProperty_of_test hsub) then
          "the rewrite rules have the subterm property but are **not** confluent " ++
            "(Tool.not_confluent_of_confluenceTest): a critical pair of theirs does not " ++
            "join, which the critical pairs decide exactly " ++
            "(Tool.confluenceTest_eq_true_iff)"
        else if shapeTest p.system p.other then
          if positiveTest p.system && positiveTest p.other then
            match (inclFail? p.rules p.system p.other hwf hsub).map (fun z => (false, z)) with
            | some z => failMessage z
            | none =>
              match (inclFail? p.rules p.other p.system hwf₂ hsub).map (fun z => (true, z)) with
              | some z => failMessage z
              | none =>
                "And the two systems are S-equivalent (Tool.sEquiv_of_decideEquiv): every " ++
                  "leaf of the pruned search from either system, stripped of its equations " ++
                  "and with them and the pending ones appended under its records, has its " ++
                  "canonical solution solving the other system and every equation holding " ++
                  "there (Tool.sol_of_includeTest, both ways). The conditions on the rules' " ++
                  "shape follow from the subterm property, which is checked " ++
                  "(Preliminaires.lhs_ne_var_of_subtermProperty, " ++
                  "Preliminaires.rhs_varFinset_subset_of_subtermProperty), so what is left " ++
                  "assumed of ℛ is nothing at all"
          else
            "The inclusion test asks both systems to be positive — no disequality — which " ++
              "is where the backward half spends positivity, and one of them is not"
        else
          "The inclusion test asks the two systems to have the same shape — the same " ++
            "parameters and constraints in the same order — and they do not"
      else
        "The inclusion test asks the rules to have the subterm property (Definition 2.2), " ++
          "and they do not"
    else "The inclusion test asks the second system to be well formed, and it is not"
  else "The inclusion test asks the first system to be well formed, and it is not"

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
def verdict (p : Problem) : String :=
  if hwf : sysWFTest p.system = true then
    if hsub : subtermPropertyTest p.rules = true then
      if ¬ noPcTest p.rules then
        "some rewrite rule mentions one of §3.1.1's public constants. §4.1.1's construction " ++
          "invents those for the variables a derivation leaves unconstrained and needs them " ++
          "free for the theory, which asks that no rule name them; `noPcTest` decides it " ++
          "(Tool.noPc_of_test)"
      else if ¬ interreducedTest p.rules then
        "the rewrite rules are not interreduced: some right-hand side is reducible, or some " ++
          "left-hand side is reducible by the other rules. §4.1 asks that no symbol of ℛ be " ++
          "free for the theory (procedure.tex:77) and asks it *without loss of generality*, " ++
          "citing interreduction; a canonical system contains no free symbol " ++
          "(Preliminaires.not_freeSem_of_canonical, Proposition 2.7), so this is how that " ++
          "condition is discharged rather than assumed (Tool.noFree_of_tests)"
      else if ¬ confluenceTest p.rules (subtermProperty_of_test hsub) then
        "the rewrite rules have the subterm property but are **not** confluent " ++
          "(Tool.not_confluent_of_confluenceTest): a critical pair of theirs does not join. " ++
          "Termination follows from the subterm property (Proposition 2.8), so convergence is " ++
          "local confluence, which the critical pairs decide at one unification per overlap — " ++
          "exactly, in both directions (Tool.confluenceTest_eq_true_iff, over " ++
          "Preliminaires.confluent_iff_criticalPairsJoinable)"
      else
      match decideTool p.rules p.system hwf hsub with
      | .found Λ =>
        "satisfiable — the system is well formed and has a solution " ++
          "(Tool.sol_of_decideTool, assuming nothing of ℛ that is not tested), and a " ++
          "standard derivation from its encoding reaches this resolved system:\n" ++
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
    else
      "the rewrite rules lack the subterm property (Definition 2.2): some right-hand side is " ++
        "not a proper subterm of its left-hand side. The procedure assumes it, and " ++
        "`subtermPropertyTest` decides it"
  else
    "not a well-formed system — some item binds a variable twice, or mentions one no earlier " ++
      "constraint asks for. `SysWF` is what the criterion asks of the input, and `sysWFTest` " ++
      "decides it, soundly and completely (Tool.sysWF_of_test, Tool.not_sysWF_of_test)"

/-- One-way S-inclusion entry point: `decide-constraints --include [<file>]`. Expects a file
with two systems separated by a line of dashes, and checks S-inclusion from the first into the
second. -/
def includeMain (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    if p.other.isEmpty then
      IO.eprintln "input: --include expects two systems separated by a line of dashes"
      return 1
    IO.println (oneWayInclusionVerdict p)
    return 0

/-- The entry point. **Two questions**, and the file says which: one system asks satisfiability,
two separated by a line of dashes ask S-equivalence. Neither runs under a bound:
`decide-constraints <file>`. -/
def main (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    IO.println (if p.other.isEmpty then verdict p else inclusionVerdict p)
    return 0

end Tool
