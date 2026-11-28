import Tool.Main

/-!
# Size statistics of the bounded search

An instrumentation mode, `decide-constraints --stats <file> [depth] [phases] [cap]`, for the
question `PLAN-CH4.md`'s finding 120 leaves open: whether the first-order dag size `|Σ|¹_st` of the
systems a standard derivation reaches stays polynomial in the input (§4.6's size bound). The
mode walks the **decision's** tree level by level — the systems reached by exactly `k` phases, a
phase being a main step at a pre-resolved system saturated by `Discard`, the pre-resolution rules to
saturation (`pendSat`), the stopping condition (`subsumesTest`, and clause (3)'s `policyPrune` after
`Context-1`), and `Discard` run to saturation — which is the thesis' standard derivation: its
priority order puts `Discard` above every main rule (procedure.tex:1921–1933), so a main rule fires
only where no `Discard` applies, and the bounded search of `Compute/Search.lean`, which lets a
`Discard` run stop anywhere, reaches systems the thesis' derivations do not. Per level the mode
reports how many systems there are, the largest dag among them, the largest number of environment
rules and of first-order variables, and how many main steps of each kind the level's systems admit,
splitting the steps that **refine** a variable of the system — the unifier binding a first-order
variable the system already had — from those that do not (at most `cap` systems per level, `200`
by default). The plan of 16 October 2026 reduces the size bound to a bound on the refining
`Context` phases, which is what this mode is for measuring. -/

namespace Tool

open Preliminaires Specification Procedure Compute

/-- **`|Σ|¹_st`, computed**: the distinct subterms of every value the system carries. -/
def dagSize (Γ : XSystem sig var Unit) : ℕ :=
  ((Γ.flatMap XItem.sysVals).foldr
    (fun (q : (τ : sig.Srt) × Val sig var Unit τ) (acc : Finset (STerm sig var)) =>
      acc ∪ Term.subtermsFinset (q.2 ())) ∅).card

/-- The narrow dag `st¹(Φ;𝒞)`, which `narr` and `nmatch` are read over. -/
def dagSizeNarrow (Γ : XSystem sig var Unit) : ℕ :=
  ((Γ.flatMap XItem.measVals).foldr
    (fun (q : (τ : sig.Srt) × Val sig var Unit τ) (acc : Finset (STerm sig var)) =>
      acc ∪ Term.subtermsFinset (q.2 ())) ∅).card

/-- **The size of `Ψ`**: how many recipe equations the system carries. A *sink* for `Ψ` — sound
when satisfiability is the question, by `Procedure.xSatisfiable_eqn_iff` — saves exactly these
items, so this is what the saving is measured in. -/
def psiSize (Γ : XSystem sig var Unit) : ℕ :=
  (Γ.filter fun it => match it with | .eqn _ _ _ => true | _ => false).length

/-- The first-order variables of the values. -/
def foVars (Γ : XSystem sig var Unit) : Finset (Sigma var) :=
  (Γ.flatMap XItem.sysVals).foldr
    (fun (q : (τ : sig.Srt) × Val sig var Unit τ) (acc : Finset (Sigma var)) =>
      acc ∪ (q.2 ()).varFinset) ∅

/-- The first-order variables the records of `σ` bind. -/
def recordVars (Γ : XSystem sig var Unit) : List (Sigma var) :=
  Γ.filterMap fun it =>
    match it with
    | .solFo (τ := τ) x _ => some ⟨τ, x⟩
    | _ => none

/-- **Whether a step from `Γ` to `Θ` refined a variable of `Γ`**: one of the records it appended
binds a first-order variable `Γ`'s values already had, rather than a variable of the rewrite rule
it imported. -/
def refines (Γ Θ : XSystem sig var Unit) : Bool :=
  let old := recordVars Γ
  (recordVars Θ).any fun p => decide (p ∉ old) && decide (p ∈ foVars Γ)

/-- The main steps a system admits, by rule, with the refining ones counted apart. -/
structure StepCounts where
  narrowing : ℕ := 0
  narrowingRef : ℕ := 0
  constrain : ℕ := 0
  relate : ℕ := 0
  ctx₁ : ℕ := 0
  ctx₁Ref : ℕ := 0
  ctx₂ : ℕ := 0
  ctx₂Ref : ℕ := 0

def StepCounts.add (a b : StepCounts) : StepCounts :=
  { narrowing := a.narrowing + b.narrowing, narrowingRef := a.narrowingRef + b.narrowingRef,
    constrain := a.constrain + b.constrain, relate := a.relate + b.relate,
    ctx₁ := a.ctx₁ + b.ctx₁, ctx₁Ref := a.ctx₁Ref + b.ctx₁Ref,
    ctx₂ := a.ctx₂ + b.ctx₂, ctx₂Ref := a.ctx₂Ref + b.ctx₂Ref }

section WithFresh

variable [Fresh sig var]

/-- **A system a main rule may fire at**: pre-resolved and saturated by `Discard`. -/
def phaseStart (Γ : XSystem sig var Unit) : Bool :=
  preResolvedTest Γ && (stepDiscard Γ).isEmpty

/-- The main steps from one system, counted by rule. -/
def stepCounts (R₀ : List (Rule sig var)) (Γ : XSystem sig var Unit) : StepCounts :=
  if phaseStart Γ then
    let nar := stepNarrow R₀ Γ
    let c₁ := (stepContext₁Data R₀ Γ).map (·.2.2)
    let c₂ := stepContext₂ R₀ Γ
    { narrowing := nar.length, narrowingRef := (nar.filter (refines Γ)).length,
      constrain := (stepConstrain Γ).length, relate := (stepRelate Γ).length,
      ctx₁ := c₁.length, ctx₁Ref := (c₁.filter (refines Γ)).length,
      ctx₂ := c₂.length, ctx₂Ref := (c₂.filter (refines Γ)).length }
  else {}

/-- **`Discard` run to saturation** from a pre-resolved system: the ends of its runs that no
`Discard` applies to. -/
def saturate (Δ : XSystem sig var Unit) : List (XSystem sig var Unit) :=
  (discardAll Δ).filter fun Λ => (stepDiscard Λ).isEmpty

/-- The same, among the runs respecting clause (3) at the cut `k`. -/
def saturateAt (k : ℕ) (Δ : XSystem sig var Unit) : List (XSystem sig var Unit) :=
  (policyAll k Δ).filter fun Λ => (stepDiscard Λ).isEmpty

/-- **The next level**: the decision's phases from `Γ` — `phaseFour` and `phaseCtx₁` with their
pruning — their `Discard` runs taken to saturation. -/
def nextLevel (R₀ : List (Rule sig var)) (Γ : XSystem sig var Unit) : List (XSystem sig var Unit) :=
  if phaseStart Γ then
    ((mainSteps₄ R₀ Γ).flatMap fun Θ =>
      (pendSat Θ).flatMap fun Δ => if subsumesTest Γ Δ then [] else saturate Δ) ++
    ((stepContext₁Data R₀ Γ).flatMap fun c =>
      (pendSat c.2.2).flatMap fun Δ =>
        if subsumesTest Γ Δ || policyPrune Γ (xFrameList c.1).length Δ then []
        else saturateAt (xFrameList c.1).length Δ)
  else []

/-- **The systems reached by exactly `k` phases**, the opening `Discard` run being level `0`. -/
def levels (R₀ : List (Rule sig var)) (Γ₀ : XSystem sig var Unit) :
    ℕ → List (XSystem sig var Unit)
  | 0 => saturate Γ₀
  | k + 1 => (levels R₀ Γ₀ k).flatMap (nextLevel R₀)

/-- One line of the report. -/
def levelReport (R₀ : List (Rule sig var)) (cap k : ℕ) (L : List (XSystem sig var Unit)) :
    String :=
  let maxOf (f : XSystem sig var Unit → ℕ) : ℕ := L.foldr (fun Γ m => max (f Γ) m) 0
  let sample := L.take cap
  let c := sample.foldr (fun Γ acc => (stepCounts R₀ Γ).add acc) {}
  s!"phases {k}: systems {L.length}, max dag {maxOf dagSize}, max narrow dag " ++
    s!"{maxOf dagSizeNarrow}, max rules {maxOf xKnowSize}, " ++
    s!"max fo-vars {maxOf fun Γ => (foVars Γ).card}, " ++
    s!"max items {maxOf List.length}, max Ψ {maxOf psiSize}" ++
    (if L.length > cap then s!"\n  steps (over the first {cap} systems): " else "\n  steps: ") ++
    s!"narrowing {c.narrowing} (refining {c.narrowingRef}), constrain {c.constrain}, " ++
    s!"relate {c.relate}, context-1 {c.ctx₁} (refining {c.ctx₁Ref}), " ++
    s!"context-2 {c.ctx₂} (refining {c.ctx₂Ref})"

end WithFresh

/-- The report, level by level. -/
def statsReport (phases cap : ℕ) (p : Problem) : List String :=
  letI : Fresh sig var := freshNatAbove (reserved p.rules p.system)
  let Γ₀ := encoded p
  (List.range (phases + 1)).map fun k => levelReport p.rules cap k (levels p.rules Γ₀ k)

/-- **How far the instrumentation looks**, which is a parameter of *this* mode and of nothing else:
the verdicts run the search to the end of the space, which §4.5's measure makes finite, where the
statistics stop at a level. -/
structure Bounds where
  /-- The length of a run of pre-resolution or `Discard` steps, read for the command line's
  shape. -/
  depth : Nat := 6
  /-- How many levels of the search the report covers. -/
  phases : Nat := 3

/-- Reading them off the command line, where they come after the file. -/
def readBounds : List String → Bounds
  | [] => {}
  | [d] => { depth := d.toNat?.getD 6 }
  | d :: p :: _ => { depth := d.toNat?.getD 6, phases := p.toNat?.getD 3 }

/-- `decide-constraints --stats <file> [depth] [phases] [cap]`: `depth` is read for the command
line's shape and not used, the runs being taken to saturation; `cap` is how many systems of a level
the main steps are counted at (default `200`, `0` for sizes only). -/
def statsMain (args : List String) : IO UInt32 := do
  let text ← match args with
    | [] => (← IO.getStdin).readToEnd
    | file :: _ => IO.FS.readFile file
  let b := readBounds (args.drop 1)
  let cap := ((args[3]?).bind String.toNat?).getD 200
  match parseProblem text with
  | .error e =>
    IO.eprintln s!"input: {e}"
    return 1
  | .ok p =>
    let syms := String.intercalate ", " (p.decls.map fun d =>
      s!"{d.name}/{d.ar}" ++ if d.pub then "" else " [private]")
    IO.println s!"input: dag {dagSize (encoded p)}, rules of ℛ {p.rules.length}"
    IO.println s!"symbols: {syms}"
    for line in statsReport b.phases cap p do
      IO.println line
    return 0

end Tool
