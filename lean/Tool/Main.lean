import Tool.Parse
import Tool.Witness

/-!
# The executable

`lake exe decide-constraints <file>` — or with the problem on standard input. The verdict is one of
three, and the third is not a failure of the input but of the search's bounds:

* **satisfiable**, with the resolved system printed: the search exhibited a standard derivation to
  it (`Compute.searchFind_sound`), which is the right-hand side of `sol_iff_exists_resolved` — so
  the problem has a solution, *conditionally on the chapter's own hypotheses about the input*,
  which a tool cannot check: `ℛ` convergent and terminating, `ℛ` and `E` agreeing, the subterm
  property.
  §3.1.1's standing assumption is **not** among them here: the tool's signature has the infinitely
  many free public constants, and `Tool.freeConstsInfinite_sig` proves it;
* **unsatisfiable**: `Fail` applies — a constraint asks for a term whose head is private and no
  environment rule meets it — which is `XStep Γ none` (`Compute.stepFail_sound`);
* **not found**: neither, within the bounds given. One of the ten rules is not yet enumerated
  (`Context-1`, the branch that adds an environment rule) and the bound on a standard derivation's
  length is still open, so this verdict is the honest one and says nothing about the problem.
-/

namespace Tool

open Preliminaires Specification Compute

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

/-! ## The verdict -/

/-- **What the tool answers.** -/
def verdict (fuel depth phases : Nat) (p : Problem) : String :=
  match searchFind fuel depth phases p.rules p.rules p.system with
  | some Λ =>
    "satisfiable — a standard derivation reaches this resolved system:\n" ++ showSystem Λ ++
      (if h : kindsTest Λ = true then
        "\nwith this solution (prop:syst_resolus(1), Tool.canonSol_spec):\n" ++
          showSolution Λ p.rules h
      else "")
  | none =>
    if stepFail fuel p.system then
      "unsatisfiable — a constraint asks for a term whose head is private " ++
        "and no environment rule meets it"
    else
      "not found — no resolved system within the search bounds (depth and phases), " ++
        "which says nothing about the problem: one of the ten rules (Context-1) " ++
          "is not enumerated yet"

/-- The entry point. -/
def main (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    IO.println (verdict 200 6 3 p)
    return 0

end Tool

/-- `lake exe decide-constraints`. -/
def main (args : List String) : IO UInt32 := Tool.main args
