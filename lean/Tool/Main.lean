import Tool.Parse
import Tool.Witness
import Tool.Equiv

/-!
# The executable

`lake exe decide-constraints <file>` — or with the problem on standard input. A file with **one**
system asks satisfiability and the verdict is one of three, the third being not a failure of the
input but of the search's bounds; a file with **two**, separated by a line of dashes, asks
**S-equivalence** instead (`equivVerdict`, over `Tool/Equiv.lean`).

* **satisfiable**, with the resolved system printed: the search exhibited a standard derivation to
  it (`Compute.searchFind_sound`), which is the right-hand side of `sol_iff_exists_resolved` — so
  the problem has a solution, *conditionally on the chapter's own hypotheses about the input*,
  which a tool cannot check: `ℛ` convergent and terminating, `ℛ` and `E` agreeing, the subterm
  property.
  §3.1.1's standing assumption is **not** among them here: the tool's signature has the infinitely
  many free public constants, and `Tool.freeConstsInfinite_sig` proves it;
* **unsatisfiable**: `Fail` applies — a constraint asks for a term whose head is private and no
  environment rule meets it — which is `XStep Γ none` (`Compute.stepFail_sound`);
* **not found**: neither, within the bounds given. All ten rules are enumerated, but a *covering*
  statement per rule, the `Context` rules' positional condition and the bound on a standard
  derivation's length are still open, so this verdict is the honest one and says nothing about the
  problem.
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

/-! ## The second verdict: S-equivalence -/

/-- **What the tool answers when the file has two systems.** The question is Proposition 4.5(2)'s:
the procedure collects from the first system a set of visible equations between recipes, equations
that hold in its own frame, and inclusion fails exactly when one of them fails in the second
system's frame. The system it reads them off is a resolved one **at which `Discard` no longer
applies** (`searchFindSat`): `Discard` is the rule that collects the equations, so the first
resolved system on the search's list — which may be the input itself — is not the one the question
is about. So a positive answer carries a **witness** — a pair of recipes that compute the same
value in the one frame and different values in the other — and that is a refutation by the
criterion's forward half, which is proved. A negative answer is weaker than inclusion, and says so:
the backward half still rests on three of the thesis' own assumptions. -/
def equivVerdict (fuel depth phases : Nat) (p : Problem) : String :=
  match searchFindSat fuel depth phases p.rules p.rules p.system with
  | none =>
    "not found — no resolved system within the search bounds that Discard has nothing left " ++
      "to do at, so the equations the first system would collect are not known"
  | some Λ =>
    if h : kindsTest Λ = true then
      match equivTest fuel p.rules Λ h p.other with
      | some (M, N) =>
        "not included — this equation of Ψ holds in the first system's frame and fails in the " ++
          "second's (Tool.equivTest_sound, and prop:syst_resolus(2)'s forward half):
" ++
          s!"  {showTerm (M.subst (canonSol Λ p.rules h).1)} ⋈ " ++
          s!"{showTerm (N.subst (canonSol Λ p.rules h).1)}
" ++
          "evaluating in the second frame to
" ++
          s!"  {showTerm (evalIn p.other (canonSol Λ p.rules h).1 M)} ≠ " ++
          s!"{showTerm (evalIn p.other (canonSol Λ p.rules h).1 N)}"
      | none =>
        "no distinguishing equation — every equation the procedure collected holds in the " ++
          "second system's frame too. That is inclusion only through the criterion's backward " ++
          "half, three of whose hypotheses are still the thesis' own assumptions"
    else
      "not answered — the resolved system's two kinds of variable are not separated, which is " ++
        "what prop:syst_resolus(1)'s construction asks of it"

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
        "which says nothing about the problem: the search's completeness is still open"

/-- The entry point. **Two questions**, and the file says which: one system asks satisfiability,
two separated by a line of dashes ask S-equivalence. -/
def main (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    IO.println (if p.other.isEmpty then verdict 200 6 3 p else equivVerdict 200 6 3 p)
    return 0

end Tool

/-- `lake exe decide-constraints`. -/
def main (args : List String) : IO UInt32 := Tool.main args
