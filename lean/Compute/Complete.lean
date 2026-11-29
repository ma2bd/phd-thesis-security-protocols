import Compute.Steps
import Compute.Search
import Compute.PreSweep
import Procedure.TermPrinc
import Procedure.Resume

/-!
# The enumerators' coverings

Soundness says every system an enumerator lists is one the rule allows. **Completeness** says the
converse, and for the rules that *invent* variables it cannot be an equality: the rule allows any
fresh name and the enumerator mints one, so the two steps differ by a renaming. That is what
`XRenEq V` measures — an invertible renaming of the whole system, binders included, fixing every
variable of `V` — and the pairwise halves of the development's own finite covers are exactly the
statements that absorb the difference.

Three of the ten rules need no renaming at all and their completeness lives with them in
`Compute/Steps.lean`: `Coalesce`, `Constrain` and `Project` **branch on the nose**, an mgu being
determined by its support and by its images avoiding it (`Mgu.eq_of_suppIn`, both of whose
hypotheses are premises of those rules). This file is for the others.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## `Relate`

The rule appends a constraint, an equation and a normality condition read off a rule of the system,
and invents one variable for them. The enumerator reads the same rules and mints its variable from
the deterministic supply, so the two steps are the same step up to the transposition of the two
names (`xRenEq_relate`). What the renaming reserves is anything both names avoid — in particular
the system's own variables, which is the second statement.
-/

section Relate

variable [DecidableEq (Sigma α)] [Fresh S α]

/-- **Completeness at an environment rule**, up to the renaming that absorbs the invented name. -/
theorem relateAt_complete {V : Set (Sigma α)} {W : Finset (Sigma α)} {Γ : XSystem S α ι}
    {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hitΓ : XItem.know M₀ t₀ ∈ Γ) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hX₀V : (⟨τ, X₀⟩ : Sigma α) ∉ V) (hW : ∀ p ∈ xVars Γ, p ∈ W)
    (hWV : (⟨τ, Fresh.fresh W τ⟩ : Sigma α) ∉ V) :
    ∃ Δ₀ ∈ relateAt W Γ (XItem.know M₀ t₀),
      XRenEq V (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Δ₀ := by
  refine ⟨_, by rw [relateAt_know]; exact List.mem_singleton_self _, ?_⟩
  exact xRenEq_relate hitΓ hX₀ hX₀V (fun hc => Fresh.fresh_notMem W τ (hW _ hc)) hWV

variable [Fintype ι]

/-- **And of the enumerator**: every `Relate` step the rule allows is one the enumerator makes, up
to a renaming that fixes the system's own variables. -/
theorem stepRelate_complete {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hitΓ : XItem.know M₀ t₀ ∈ Γ)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    ∃ Δ₀ ∈ stepRelate Γ,
      XRenEq (xVars Γ)
        (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Δ₀ := by
  obtain ⟨Δ₀, hmem, hren⟩ := relateAt_complete (V := xVars Γ) (W := xVarsFinset Γ) hitΓ hX₀ hX₀
    (fun p hp => mem_xVarsFinset.mpr hp)
    (fun hc => Fresh.fresh_notMem (xVarsFinset Γ) τ (mem_xVarsFinset.mpr hc))
  exact ⟨Δ₀, List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hitΓ, hmem⟩, hren⟩

end Relate

/-! ## `Imitate`

The same shape, with a *family* in place of a single name: the rule applies a public symbol to fresh
variables of the argument sorts, and the enumerator takes the family from `freshFam`, which mints
them against the set grown by the ones before — so the family is fresh for the system and injective,
which is exactly what the rule asks of its own. The two steps then correspond under the renaming
between the families (`xRenEq_imitate`).

One adjustment: the enumerator reads the constraint's value **diagonally**, as `Fin n` terms rather
than `Fin n` values, there being one index in the chapter's setting. So the family of values it
rebuilds is the rule's, read at `default` and made constant again.
-/

section Imitate

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq (Sigma α)] [Fintype ι]
  [Fresh S α] [Inhabited ι] [Subsingleton ι]

/-- **Completeness of `Imitate`'s enumerator**, up to the renaming that absorbs the family it
invents. -/
theorem stepImitate_complete {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f)
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hsplit : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ)
    (hinj : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    ∃ Δ₀ ∈ stepImitate Γ, XRenEq (xVars Γ)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) Δ₀ := by
  subst hsplit
  have hts : (fun i (_ : ι) => ts i (default : ι)) = ts :=
    funext fun i => (val_eq_diag (ts i) default).symm
  set Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  set Ys : (i : Fin (S.arity f)) → α (S.argSort f i) :=
    freshFam (xVarsFinset Γ) (fun i => S.argSort f i) with hYs
  refine ⟨xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Ys i)))
    (Γ₁ ++ (List.ofFn fun i => XItem.ded (Ys i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Ys i)) :: Γ₂), ?_, ?_⟩
  · rw [stepImitate, List.mem_flatMap]
    refine ⟨(Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂),
      mem_splits_of_eq .., ?_⟩
    rw [imitateAt_ded_app, hts, imitateOne]
    split
    · exact List.mem_singleton_self _
    · next hc => exact absurd hpub hc
  · refine xRenEq_imitate rfl hfresh hfresh hinj ?_ ?_ ?_
    · exact fun i hc =>
        freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Γ) i (mem_xVarsFinset.mpr hc)
    · exact fun i hc =>
        freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Γ) i (mem_xVarsFinset.mpr hc)
    · exact fun i j h => freshFam_inj (fun i => S.argSort f i) (xVarsFinset Γ) i j h

end Imitate

/-! ## The runs

A derivation is runs of steps, and the search is the same recursion; so each run's completeness is
the step's, chained. `Discard` is the one that needs no renaming at all — it invents nothing and its
covering is an equality — so its run is the clean case, and it is the one the opening of a standard
derivation consists of.
-/

section Discarding

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι]

/-- A run of length zero is in every run. -/
theorem self_mem_discardReach : ∀ (n : Nat) (Γ : XSystem S α ι), Γ ∈ discardReach n Γ
  | 0, Γ => by rw [discardReach]; exact List.mem_singleton_self Γ
  | _ + 1, Γ => by rw [discardReach]; exact List.mem_cons_self ..

/-- And one step more is one level more. -/
theorem mem_discardReach_succ : ∀ (n : Nat) {Γ Δ Θ : XSystem S α ι},
    Δ ∈ discardReach n Γ → Θ ∈ stepDiscard Δ → Θ ∈ discardReach (n + 1) Γ
  | 0, Γ, Δ, Θ, hΔ, hΘ => by
    rw [discardReach, List.mem_singleton] at hΔ
    subst hΔ
    rw [discardReach]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, self_mem_discardReach 0 Θ⟩)
  | n + 1, Γ, Δ, Θ, hΔ, hΘ => by
    rw [discardReach, List.mem_cons] at hΔ
    rcases hΔ with rfl | hΔ
    · rw [discardReach]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, ?_⟩)
      exact self_mem_discardReach (n + 1) Θ
    · obtain ⟨Θ', hΘ', hmem⟩ := List.mem_flatMap.mp hΔ
      rw [discardReach]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨Θ', hΘ', mem_discardReach_succ n hmem hΘ⟩)

/-- A run of `n` steps is one of `m ≥ n`. -/
theorem discardReach_mono : ∀ (n : Nat) {Γ Λ : XSystem S α ι}, Λ ∈ discardReach n Γ →
    Λ ∈ discardReach (n + 1) Γ
  | 0, Γ, Λ, h => by
    rw [discardReach, List.mem_singleton] at h
    subst h
    exact self_mem_discardReach 1 Λ
  | n + 1, Γ, Λ, h => by
    rw [discardReach, List.mem_cons] at h
    rcases h with rfl | h
    · exact self_mem_discardReach (n + 2) Λ
    · obtain ⟨Θ, hΘ, hmem⟩ := List.mem_flatMap.mp h
      rw [discardReach]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, discardReach_mono n hmem⟩)

theorem discardReach_mono_le {n m : Nat} (hnm : n ≤ m) {Γ Λ : XSystem S α ι}
    (h : Λ ∈ discardReach n Γ) : Λ ∈ discardReach m Γ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact h
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact discardReach_mono k (ih (by omega))
    · obtain rfl : n = k + 1 := by omega
      exact h

variable [Subsingleton ι]

/-- **A `Discard` step is one the enumerator makes.** -/
theorem stepDiscard_of_discardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    Δ ∈ stepDiscard Γ := by
  cases h with
  | mk hded hN hprec => exact stepDiscard_complete hded hN hprec

/-- **A run of `Discard` steps is enumerated**, at its own length. -/
theorem discardReach_complete : ∀ {Γ Λ : XSystem S α ι}, XDiscardStar Γ Λ →
    ∃ n, Λ ∈ discardReach n Γ := by
  intro Γ Λ h
  induction h with
  | refl => exact ⟨0, self_mem_discardReach 0 _⟩
  | tail hrun hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, mem_discardReach_succ n hn (stepDiscard_of_discardStep hstep)⟩

end Discarding

/-- **A renaming of a system is one**, which is the step the composition of two renamings takes. -/
theorem xRenEq_xRen {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    XRenEq ∅ Γ (xRen ρ Γ) := ⟨ρ, σ, hinv, by simp, rfl⟩

/-- **And one fixing a set is one fixing it.** -/
theorem xRenEq_xRen_of_fix {ρ σ : Ren S α} (hinv : RenInv ρ σ) {V : Set (Sigma α)}
    (hfix : ∀ p ∈ V, ρ p.1 p.2 = p.2) (Γ : XSystem S α ι) : XRenEq V Γ (xRen ρ Γ) :=
  ⟨ρ, σ, hinv, hfix, rfl⟩

/-- **A set of the system's variables a renaming fixes is a set of the renamed system's.** -/
theorem subset_xVars_xRen_of_fix [DecidableEq (Sigma α)] {ρ : Ren S α} {V : Set (Sigma α)}
    {Γ : XSystem S α ι} (hV : V ⊆ xVars Γ) (hfix : ∀ p ∈ V, ρ p.1 p.2 = p.2) :
    V ⊆ xVars (xRen ρ Γ) := by
  intro p hp
  rw [xVars_xRen]
  refine ⟨p, hV hp, ?_⟩
  obtain ⟨τ, x⟩ := p
  simp only [hfix _ hp]

/-! ## The pre-resolution run

Its steps are `Coalesce`, `Imitate` and `Project`, and one of the three invents names — so the run's
completeness carries a **renaming**, and what makes the induction compose is that the rules *replay*
under one (`xStep_ren`): given the run's start up to a renaming, each step is a step at the renamed
system, the enumerator covers that one, and the two renamings compose.

What the covering of a single step says is named here rather than assumed of each rule, so that the
assembly and the rules' own proofs read apart — and it is named **at the step**, not of every step
the rules allow, because the latter is *false*. A rule that unifies records the variables its
unifier moves as a **list** of `solFo` items, and the rule fixes that list's *elements* — §4.1's
convention that the unifier's images avoid its support forces them to be exactly the support — but
not its **order**, while the enumerator makes one order. Two orders of two records with distinct
closed images are not renamings of one another, a renaming moving variables and not symbols. So the
obligation is that the derivation *take* the order the enumerator makes, which is a property of a
derivation and is what `XPreEnum` and `XStdEnum` carry.
-/

section PreRun

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **What a pre-resolution step's covering says**, read at the step: the step is one the enumerator
makes at *any* renaming of the system it starts from, up to a renaming. The quantifier over
renamings is what the induction spends; `unify`'s own equivariance under a renaming — the companion
of `step?_ren` — would reduce it to the single reading at the system itself. -/
def PreCovered (Γ Δ : XSystem S α ι) : Prop :=
  ∀ V : Set (Sigma α), V ⊆ xVars Γ → ∀ Γ' : XSystem S α ι, XRenEq V Γ Γ' →
    ∃ Δ' ∈ preSteps Γ', XRenEq V Δ Δ'

/-- **A pre-resolution run each of whose steps the enumerator makes.** -/
inductive XPreEnum : XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XPreEnum Γ Γ
  | /-- One more step, which the enumerator makes. -/
    tail {Γ Δ Θ : XSystem S α ι} (hrun : XPreEnum Γ Δ) (hstep : XStep Δ (some Θ))
      (hcov : PreCovered Δ Θ) : XPreEnum Γ Θ

/-- **And it is a run.** -/
theorem XPreEnum.toPreStar {Γ Λ : XSystem S α ι} (h : XPreEnum Γ Λ) :
    XPreStar Γ Λ := by
  induction h with
  | refl => exact XPreStar.refl _
  | tail _ hstep _ ih => exact ih.tail hstep

/-- **One step at the front**, which is how §4.4's recursion builds its run. -/
theorem XPreEnum.head {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ))
    (hcov : PreCovered Γ Δ) : ∀ {Λ : XSystem S α ι}, XPreEnum Δ Λ → XPreEnum Γ Λ
  | _, .refl _ => (XPreEnum.refl Γ).tail hstep hcov
  | _, .tail hrun hstep' hcov' => (XPreEnum.head hstep hcov hrun).tail hstep' hcov'

/-- A run of length zero is in every run. -/
theorem self_mem_preReach : ∀ (n : Nat) (Γ : XSystem S α ι), Γ ∈ preReach n Γ
  | 0, Γ => by rw [preReach]; exact List.mem_singleton_self Γ
  | _ + 1, Γ => by rw [preReach]; exact List.mem_cons_self ..

/-- And one step more is one level more. -/
theorem mem_preReach_succ : ∀ (n : Nat) {Γ Δ Θ : XSystem S α ι},
    Δ ∈ preReach n Γ → Θ ∈ preSteps Δ → Θ ∈ preReach (n + 1) Γ
  | 0, Γ, Δ, Θ, hΔ, hΘ => by
    rw [preReach, List.mem_singleton] at hΔ
    subst hΔ
    rw [preReach]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, self_mem_preReach 0 Θ⟩)
  | n + 1, Γ, Δ, Θ, hΔ, hΘ => by
    rw [preReach, List.mem_cons] at hΔ
    rcases hΔ with rfl | hΔ
    · rw [preReach]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨Θ, hΘ, self_mem_preReach (n + 1) Θ⟩)
    · obtain ⟨Θ', hΘ', hmem⟩ := List.mem_flatMap.mp hΔ
      rw [preReach]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨Θ', hΘ', mem_preReach_succ n hmem hΘ⟩)

/-- A run of `n` pre-resolution steps is one of `m ≥ n`. -/
theorem preReach_mono : ∀ (n : Nat) {Γ Λ : XSystem S α ι},
    Λ ∈ preReach n Γ → Λ ∈ preReach (n + 1) Γ
  | 0, Γ, Λ, h => by
    rw [preReach, List.mem_singleton] at h
    subst h
    exact self_mem_preReach 1 Λ
  | n + 1, Γ, Λ, h => by
    rw [preReach, List.mem_cons] at h
    rcases h with rfl | h
    · exact self_mem_preReach (n + 2) Λ
    · obtain ⟨Θ, hΘ, hmem⟩ := List.mem_flatMap.mp h
      rw [preReach]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, preReach_mono n hmem⟩)

theorem preReach_mono_le {n m : Nat} (hnm : n ≤ m) {Γ Λ : XSystem S α ι}
    (h : Λ ∈ preReach n Γ) : Λ ∈ preReach m Γ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact h
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact preReach_mono k (ih (by omega))
    · obtain rfl : n = k + 1 := by omega
      exact h

/-- **A pre-resolution run the enumerator makes is enumerated**, from any renaming of the system it
starts at, at its own length and up to a renaming. -/
theorem preReach_complete :
    ∀ {Γ Λ : XSystem S α ι}, XPreEnum Γ Λ → ∀ {Γ' : XSystem S α ι}, XRenEq ∅ Γ Γ' →
    ∃ n, ∃ Λ' ∈ preReach n Γ', XRenEq ∅ Λ Λ' := by
  intro Γ Λ h
  induction h with
  | refl => exact fun hren => ⟨0, _, self_mem_preReach 0 _, hren⟩
  | tail hrun hstep hcov ih =>
    intro Γ' hren
    obtain ⟨n, Δ', hmem, hΔ⟩ := ih hren
    obtain ⟨Θ', hΘ', hΘ⟩ := hcov ∅ (Set.empty_subset _) Δ' hΔ
    exact ⟨n + 1, Θ', mem_preReach_succ n hmem hΘ', hΘ⟩

/-- **Every pending-set sweep run is an enumerated pre-resolution run** (`pendStepsAt ⊆ preSteps`).
-/
theorem XPendEnum.toPreEnum [Subsingleton ι] {Γ Λ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : XPendEnum Γ P Λ) : XPreEnum Γ Λ := by
  induction h with
  | done => exact XPreEnum.refl _
  | drop _ _ _ ih => exact ih
  | head hstep hcov _ ih =>
    refine XPreEnum.head hstep ?_ ih
    intro V hV Γ' hren
    obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
    obtain ⟨Δ', ρ', σ', hΔ', hinv', hagree, rfl⟩ := hcov ρ σ hinv
    exact ⟨xRen ρ' _, pendStepsAt_subset_preSteps hΔ',
      ⟨ρ', σ', hinv', fun p hp => by rw [hagree p (hV hp), hfix p hp], rfl⟩⟩

end PreRun

/-! ## The phase, and the derivation

A standard derivation is an opening run of `Discard` and then phases, and `stdReach` is that shape
read as a list. So its completeness is the two runs' above, a main step's covering, and the
bookkeeping that carries a renaming along: the rules replay under one (`xMainStep_ren`, `xStep_ren`,
`xDiscardStar_ren`), being pre-resolved survives one (`xPreResolved_ren`), and the tests the search
makes are complete at a system that satisfies them (`test_of_preResolved`).

What is **assumed** here is one statement per step of the derivation: that the enumerator makes it.
The derivation carrying those assumptions is `XStdEnum`, and the obligation the chain ends at is
that a standard derivation to a resolved system can be replaced by one of those — which contains the
ten rules' coverings and, for the rules that unify, the order they record the unifier's support in.
-/

section Enumerable

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **What a main step's covering says**, read at the step: the step is one the enumerator makes at
*any* renaming of the system it starts from, up to a renaming. -/
def MainCovered (R₀ : RuleList S α) (Δ Θ : XSystem S α ι) : Prop :=
  ∀ V : Set (Sigma α), V ⊆ xVars Δ → ∀ Δ' : XSystem S α ι, XRenEq V Δ Δ' →
    ∃ Θ' ∈ mainSteps R₀ Δ', XRenEq V Θ Θ'

/-- **The same by one of the four rules that add no environment rule** (`mainSteps₄`), which is the
form the S-equivalence search's phases of those rules consume. -/
def MainCovered₄ (R₀ : RuleList S α) (Δ Θ : XSystem S α ι) : Prop :=
  ∀ V : Set (Sigma α), V ⊆ xVars Δ → ∀ Δ' : XSystem S α ι, XRenEq V Δ Δ' →
    ∃ Θ' ∈ mainSteps₄ R₀ Δ', XRenEq V Θ Θ'

/-- **The same by the two non-rule-adding rules needed for satisfiability** (`mainStepsSat`:
`Constrain` and `Narrowing`, omitting `Relate` and `Context-2`). -/
def MainCoveredSat (R₀ : RuleList S α) (Δ Θ : XSystem S α ι) : Prop :=
  ∀ V : Set (Sigma α), V ⊆ xVars Δ → ∀ Δ' : XSystem S α ι, XRenEq V Δ Δ' →
    ∃ Θ' ∈ mainStepsSat R₀ Δ', XRenEq V Θ Θ'

theorem MainCoveredSat.toMainCovered₄ {R₀ : RuleList S α} {Δ Θ : XSystem S α ι}
    (h : MainCoveredSat R₀ Δ Θ) : MainCovered₄ R₀ Δ Θ := fun V hV Δ' hren =>
  let ⟨Θ', hΘ', h'⟩ := h V hV Δ' hren
  ⟨Θ', mem_mainSteps₄_of_mainStepsSat hΘ', h'⟩

theorem MainCoveredSat.toCovered {R₀ : RuleList S α} {Δ Θ : XSystem S α ι}
    (h : MainCoveredSat R₀ Δ Θ) : MainCovered R₀ Δ Θ := fun V hV Δ' hren =>
  let ⟨Θ', hΘ', h'⟩ := h V hV Δ' hren
  ⟨Θ', mem_mainSteps_of_mainStepsSat hΘ', h'⟩

/-- **And by `Context-1`, with its cut**: at any renaming of the system, the data enumerator lists
the step at a cut with `k` frame items before it — the position §4.5's case tests the stopping
condition at, and the one clause (3) orders the `Discard` run by (`XPolicyRun`). -/
def MainCovered₁ (R₀ : RuleList S α) (k : ℕ) (Δ Θ : XSystem S α ι) : Prop :=
  ∀ V : Set (Sigma α), V ⊆ xVars Δ → ∀ Δ' : XSystem S α ι, XRenEq V Δ Δ' →
    ∃ (c₁ : XSystem S α ι) (it : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁, it, Θ') ∈ stepContext₁Data R₀ Δ' ∧ (xFrameList c₁).length = k ∧ XRenEq V Θ Θ'

/-- Each of the two is a covering by one of the five. -/
theorem MainCovered₄.toCovered {R₀ : RuleList S α} {Δ Θ : XSystem S α ι}
    (h : MainCovered₄ R₀ Δ Θ) : MainCovered R₀ Δ Θ := fun V hV Δ' hren =>
  let ⟨Θ', hΘ', h'⟩ := h V hV Δ' hren
  ⟨Θ', mem_mainSteps_of_mainSteps₄ hΘ', h'⟩

theorem MainCovered₁.toCovered [Subsingleton ι] {R₀ : RuleList S α} {k : ℕ} {Δ Θ : XSystem S α ι}
    (h : MainCovered₁ R₀ k Δ Θ) : MainCovered R₀ Δ Θ := fun V hV Δ' hren =>
  let ⟨_, _, Θ', hΘ', _, h'⟩ := h V hV Δ' hren
  ⟨Θ', mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ'), h'⟩

/-- **A standard derivation each of whose steps the enumerators make.** The two runs of priority
rules carry no covering — `Discard` invents nothing and is enumerated on the nose — so what the
relation adds to `XStdStar` is one covering per main step and one per pre-resolution step, and one
thing more: a `Context-1` phase's `Discard` run respects **clause (3)** of the thesis' standard
derivations at the step's cut (`XPolicyRun`), the rule the step inserted there being discarded first
when it can be. That is what makes the decision's pruning at the cut complete
(`Compute/Prune.lean`), and `exists_phase_of_context₁` builds the run in that form. -/
inductive XStdEnum (E : Rules S α) (R₀ : RuleList S α) :
    XSystem S α ι → XSystem S α ι → Prop
  | /-- The opening run of `Discard` steps. -/
    start {Γ Λ : XSystem S α ι} (hdisc : XDiscardStar Γ Λ) : XStdEnum E R₀ Γ Λ
  | /-- One phase of one of the four rules that add no environment rule, at a system a phase is due
    at (`XOpen`: pre-resolved, not resolved), whose main step and whose pending-set pre-resolution
    sweep the enumerators make. -/
    phase {Γ Δ Θ Λ₁ Λ : XSystem S α ι} (h : XStdEnum E R₀ Γ Δ)
      (hopen : XOpen E (renClosureInj R₀.toRules) Δ)
      (hstep : XMainStep (renClosureInj R₀.toRules) Δ Θ) (hcov : MainCovered₄ R₀ Δ Θ)
      (hrun : XPendEnum Θ (xDedVars Θ) Λ₁) (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) :
      XStdEnum E R₀ Γ Λ
  | /-- One `Context-1` phase: the step covered with its cut, and the `Discard` run respecting
    clause (3) at that cut. -/
    phaseCtx₁ {Γ Δ Θ Λ₁ Λ : XSystem S α ι} {k : ℕ} (h : XStdEnum E R₀ Γ Δ)
      (hopen : XOpen E (renClosureInj R₀.toRules) Δ)
      (hstep : XMainStep (renClosureInj R₀.toRules) Δ Θ) (hcov : MainCovered₁ R₀ k Δ Θ)
      (howed : XCtxOwed₁ R₀.toRules k Δ Θ)
      (hrun : XPendEnum Θ (xDedVars Θ) Λ₁) (hres : XPreResolved Λ₁) (hdisc : XPolicyRun k Λ₁ Λ) :
      XStdEnum E R₀ Γ Λ

/-- **And it is a standard derivation.** -/
theorem XStdEnum.toStdStar {E : Rules S α} {R₀ : RuleList S α}
    {Γ Λ : XSystem S α ι} (h : XStdEnum E R₀ Γ Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ := by
  induction h with
  | start hdisc => exact .start hdisc
  | phase _ hopen hstep _ hrun hres hdisc ih =>
    exact .phase ih hopen.pre hstep hrun.toPreStar hres hdisc
  | phaseCtx₁ _ hopen hstep _ _ hrun hres hdisc ih =>
    exact .phase ih hopen.pre hstep hrun.toPreStar hres hdisc.toStar

/-- **More `Discard` at the end**, which is how a derivation is extended by its next phase's
opening run. -/
theorem XStdEnum.discard {E : Rules S α} {R₀ : RuleList S α} :
    ∀ {Γ Δ Λ : XSystem S α ι}, XStdEnum E R₀ Γ Δ → XDiscardStar Δ Λ → XStdEnum E R₀ Γ Λ
  | _, _, _, .start hdisc, hdisc' => .start (hdisc.trans hdisc')
  | _, _, _, .phase h hpre hstep hcov hrun hres hdisc, hdisc' =>
    .phase h hpre hstep hcov hrun hres (hdisc.trans hdisc')
  | _, _, _, .phaseCtx₁ h hpre hstep hcov howed hrun hres hdisc, hdisc' =>
    .phaseCtx₁ h hpre hstep hcov howed hrun hres (hdisc.trans hdisc')

/-- **And two such derivations compose.** -/
theorem XStdEnum.trans {E : Rules S α} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : XStdEnum E R₀ Γ Δ) : ∀ {Λ : XSystem S α ι},
    XStdEnum E R₀ Δ Λ → XStdEnum E R₀ Γ Λ
  | _, .start hdisc => h.discard hdisc
  | _, .phase h' hpre hstep hcov hrun hres hdisc => .phase (h.trans h') hpre hstep hcov hrun hres
      hdisc
  | _, .phaseCtx₁ h' hpre hstep hcov howed hrun hres hdisc =>
    .phaseCtx₁ (h.trans h') hpre hstep hcov howed hrun hres hdisc

/-- **A 3-rule enumerated standard derivation for satisfiability**: phases use only
`mainStepsSat` (`Constrain` and `Narrowing`) and `Context-1`, with no `Relate` or `Context-2`. -/
inductive XStdSatEnum (E : Rules S α) (R₀ : RuleList S α) :
    XSystem S α ι → XSystem S α ι → Prop
  | /-- The opening run of `Discard` steps. -/
    start {Γ Λ : XSystem S α ι} (hdisc : XDiscardStar Γ Λ) : XStdSatEnum E R₀ Γ Λ
  | /-- One phase of `Constrain` or `Narrowing`. -/
    phase {Γ Δ Θ Λ₁ Λ : XSystem S α ι} (h : XStdSatEnum E R₀ Γ Δ)
      (hopen : XOpen E (renClosureInj R₀.toRules) Δ)
      (hstep : XMainStep (renClosureInj R₀.toRules) Δ Θ) (hcov : MainCoveredSat R₀ Δ Θ)
      (hrun : XPendEnum Θ (xDedVars Θ) Λ₁) (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) :
      XStdSatEnum E R₀ Γ Λ
  | /-- One `Context-1` phase, its `Discard` run respecting clause (3) at the cut. -/
    phaseCtx₁ {Γ Δ Θ Λ₁ Λ : XSystem S α ι} {k : ℕ} (h : XStdSatEnum E R₀ Γ Δ)
      (hopen : XOpen E (renClosureInj R₀.toRules) Δ)
      (hstep : XMainStep (renClosureInj R₀.toRules) Δ Θ) (hcov : MainCovered₁ R₀ k Δ Θ)
      (howed : XCtxOwed₁ R₀.toRules k Δ Θ)
      (hrun : XPendEnum Θ (xDedVars Θ) Λ₁) (hres : XPreResolved Λ₁) (hdisc : XPolicyRun k Λ₁ Λ) :
      XStdSatEnum E R₀ Γ Λ

theorem XStdSatEnum.toStdStar {E : Rules S α} {R₀ : RuleList S α}
    {Γ Λ : XSystem S α ι} (h : XStdSatEnum E R₀ Γ Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ := by
  induction h with
  | start hdisc => exact .start hdisc
  | phase _ hopen hstep _ hrun hres hdisc ih =>
    exact .phase ih hopen.pre hstep hrun.toPreStar hres hdisc
  | phaseCtx₁ _ hopen hstep _ _ hrun hres hdisc ih =>
    exact .phase ih hopen.pre hstep hrun.toPreStar hres hdisc.toStar

theorem XStdSatEnum.discard {E : Rules S α} {R₀ : RuleList S α} :
    ∀ {Γ Δ Λ : XSystem S α ι}, XStdSatEnum E R₀ Γ Δ → XDiscardStar Δ Λ → XStdSatEnum E R₀ Γ Λ
  | _, _, _, .start hdisc, hdisc' => .start (hdisc.trans hdisc')
  | _, _, _, .phase h hpre hstep hcov hrun hres hdisc, hdisc' =>
    .phase h hpre hstep hcov hrun hres (hdisc.trans hdisc')
  | _, _, _, .phaseCtx₁ h hpre hstep hcov howed hrun hres hdisc, hdisc' =>
    .phaseCtx₁ h hpre hstep hcov howed hrun hres (hdisc.trans hdisc')

theorem XStdSatEnum.trans {E : Rules S α} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : XStdSatEnum E R₀ Γ Δ) : ∀ {Λ : XSystem S α ι},
    XStdSatEnum E R₀ Δ Λ → XStdSatEnum E R₀ Γ Λ
  | _, .start hdisc => h.discard hdisc
  | _, .phase h' hpre hstep hcov hrun hres hdisc => .phase (h.trans h') hpre hstep hcov hrun hres
      hdisc
  | _, .phaseCtx₁ h' hpre hstep hcov howed hrun hres hdisc =>
    .phaseCtx₁ (h.trans h') hpre hstep hcov howed hrun hres hdisc

end Enumerable

/-! ## The coverings that are theorems

**All ten of §4.4's rules are accounted for here.**

Three invent no record list, and for those the covering is a theorem in exactly the form the
derivation asks for: `Coalesce`, which guesses only a position; `Imitate`, which invents a family of
names; and `Relate`, which invents one. Each is the rule's own completeness composed with its replay
under a renaming — the replay is what lets the covering be read at *any* renaming of the system the
step starts from, which is what the induction spends.

Two unify, and for those the covering holds **at the record list the enumerator's own unifier
makes** — the order being slack the rule leaves and the enumerator fixes — the renamed reading being
the same reading because the unifier is equivariant (`unify_ren`): `Constrain`, and `Project`, which
carries an environment rule and a position besides.

Two read a fresh copy of a *rewrite rule*: the derivation picks a copy and the enumerator mints
another, so the two steps are the same step only up to the renaming **between the copies**, which
`exists_renInv_copies` supplies and which fixes the system — so composing it with the renaming the
induction carries leaves one renaming to replay under. At `Narrowing` the replacement being a
function (`eq_of_replaces`) leaves nothing else of the conclusion to guess. At `Context-2` there is
one thing more, the family of names the block binds: the derivation picks a family and the
enumerator mints another, so a **third** renaming enters, and it carries only the block
(`block₂_ren_of_fix`) — the premises not mentioning the family, a block resolving nothing
(`xSolved_middle`). The three compose because each fixes what the ones before it moved.

The two `Context` rules are the last, and they read a fresh copy of a rule as `Narrowing` does and
cut it by a decomposition besides. Their enumerators' three lists are complete — every public cut of
a term is in `ctxList` (`mem_ctxList_of_pub`), every decomposition that lists its holes as the
enumeration does is in `decompList` (`mem_decompList`), and every choice of an environment rule at
each hole is in `choiceList` (`exists_mem_choiceList`) — their steps are covered at the datum the
enumerator makes (`context₂At_complete`, `context₁At_complete`), and the transport of the rules' two
dozen premises is one lemma per premise (`xCtxRules_ren` and its dozen siblings) along the composite
of the three renamings. The decomposition travels by `Decomp.ren` and lands back in `decompList`
because the three groups rename in place (`lsOf_ren`, `ysOf_ren`, `zsOf_ren`), and `Context-1`'s
block carries the constants at the `z`-holes besides, which a renaming fixes.

`Discard` is enumerated on the nose and is not a covering at all, being a priority rule
(`discardReach_complete`); and `Fail` never fires where the search branches
(`stepFail_eq_false_of_preResolved`).

**What the coverings are read at** — slack of the enumerator's kind rather than the rules' — is two
choices the rules leave free and an enumerator fixes: the **record list** every rule that unifies
keeps, and the **order** in which a decomposition lists each group of holes — the `Decomp`
structure's fields pinning the partition but not the order. Both are the thesis' sets read as lists,
and they are exactly what the obligation `XStdEnum` carries beyond the per-rule content: that a
standard derivation to a resolved system can be replaced by one making those choices the
enumerators' way.

A third used to stand here, the **cut** a `Context` block goes at, and it is gone because the
enumerators now range over the cuts (`cuts`) instead of taking the thesis' `k = k₀`. That one was
not slack at all: a constraint's arity is its content, the construction puts the block immediately
before the constraint the step is taken at, and the arity bound the phase after the step is read on
would fail at the end of the system. Enumerating the cuts costs a factor of the system's length in
the two `Context` enumerators and buys the only reading that is complete.
-/

section ZoneRen

variable [DecidableEq (Sigma α)]

/-- **The end of an arity zone is one under a renaming**: the levels rename with the system. -/
theorem zone_xRen {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ₁ Γ₂ : XSystem S α ι}
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    ∀ p ∈ xDed (xRen ρ Γ₂), nPars (xRen ρ Γ₁) < dedLevel (xRen ρ Γ₁ ++ xRen ρ Γ₂) p := by
  intro p hp
  rw [xDed_xRen] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rw [nPars_xRen, ← xRen_append, dedLevel_xRen hinv.injective]
  exact hzone q hq

end ZoneRen

section Covered

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **`Coalesce`'s covering.** The rule guesses two constraints asking for one value and nothing
else, so the enumerator makes its step on the nose — at the renamed system too, the renaming
keeping the two names distinct. -/
theorem preCovered_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    PreCovered (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  intro V₀ _ Γ' hren
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  refine ⟨_, ?_, xRenEq_xRen_of_fix hinv hfix _⟩
  rw [preSteps, List.mem_append, List.mem_append]
  refine Or.inl (Or.inl ?_)
  rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
  simp only [xRen_append, xRen_cons, XItem.ren, Term.subst_var, Ren.toSubst_apply]
  exact stepCoalesce_complete (Ren.sigma_ne hinv.injective hne)

/-- **`Relate`'s covering.** The rule invents one name for the constraint it adds, the enumerator
mints its own, and the two steps agree up to the transposition. -/
theorem mainCovered_relate {R₀ : RuleList S α} {Γ : XSystem S α ι} {τ : S.Srt}
    {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hitΓ : XItem.know M₀ t₀ ∈ Γ)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    MainCovered₄ R₀ Γ
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  intro V₀ hV₀ Γ' hren
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  obtain ⟨Δ₀, hmem, hΔ⟩ := stepRelate_complete (Γ := xRen ρ Γ) (X₀ := ρ _ X₀)
    (M₀ := M₀.subst ρ.toSubst) (t₀ := Val.isubst (diag ρ.toSubst) t₀)
    (List.mem_map.mpr ⟨_, hitΓ, rfl⟩) (not_mem_xVars_ren hinv hX₀)
  refine ⟨Δ₀, mem_mainSteps₄_of_relate hmem,
    XRenEq.trans ?_ (hΔ.mono (subset_xVars_xRen_of_fix hV₀ hfix))⟩
  · refine (xRenEq_xRen_of_fix hinv hfix _).trans ?_
    simp only [xRen_append, xRen_cons, xRen_nil, XItem.ren, Term.subst_var, Ren.toSubst_apply]
    exact XRenEq.refl V₀ _

section CoveredImitate

variable [Subsingleton ι]

/-- **`Imitate`'s covering.** The rule invents a family of names and the enumerator mints its own,
so the two steps agree up to the renaming between the families — which, composed with the one the
induction carries, is again a renaming. -/
theorem preCovered_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f)
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hinj : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    PreCovered (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  intro V₀ hV₀ Γ' hren
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  have hfresh' : ∀ i, (⟨S.argSort f i, ρ _ (Xs i)⟩ : Sigma α) ∉
      xVars (xRen ρ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :=
    fun i => not_mem_xVars_ren hinv (hfresh i)
  have hinj' : ∀ i j, (⟨S.argSort f i, ρ _ (Xs i)⟩ : Sigma α) = ⟨S.argSort f j, ρ _ (Xs j)⟩ →
      i = j :=
    fun i j hc => hinj i j (Ren.sigma_injective hinv.injective (by simpa using hc))
  obtain ⟨Δ₀, hmem, hΔ⟩ := stepImitate_complete (Γ₁ := xRen ρ Γ₁) (Γ₂ := xRen ρ Γ₂)
    (X := ρ _ X) (hf := hf) hpub (Xs := fun i => ρ _ (Xs i))
    (ts := fun i => Val.isubst (diag ρ.toSubst) (ts i))
    (by simp only [xRen_append, xRen_cons, XItem.ren, isubst_diag_app]) hfresh' hinj'
  have heq : xRen ρ (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      = xSubstSo (oneSubst (ρ _ X) (Term.app f hf fun i => Term.var (ρ _ (Xs i))))
        (xRen ρ Γ₁ ++ (List.ofFn fun i =>
            XItem.ded (ρ _ (Xs i)) (Val.isubst (diag ρ.toSubst) (ts i))) ++
          XItem.solSo (ρ _ X) (Term.app f hf fun i => Term.var (ρ _ (Xs i))) :: xRen ρ Γ₂) := by
    rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
    simp only [xRen_append, xRen_cons, xRen_ofFn, XItem.ren, Term.subst_app, Term.subst_var,
      Ren.toSubst_apply]
  refine ⟨Δ₀, ?_, XRenEq.trans (xRenEq_xRen_of_fix hinv hfix _) ?_⟩
  · rw [preSteps, List.mem_append, List.mem_append]
    exact Or.inl (Or.inr hmem)
  · rw [heq]
    exact hΔ.mono (subset_xVars_xRen_of_fix hV₀ hfix)

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
/-- **`Constrain`'s covering**, at the record list the enumerator's own unifier makes. The rule
branches on the nose there (`constrainAt_complete`), and the renamed reading is the same reading
because the unifier is equivariant (`unify_ren`) and every condition the rule tests travels
(`Mgu.ren`, `foOk_ren`, `xIntro_xRen`, `xSolved_xRen`).

What the hypothesis `xs = Assoc.dom σa` is doing is this: the rule allows the records in any order,
the enumerator makes one, and no renaming relates two orders — so the covering is the rule read at
the order the enumerator makes. -/
theorem mainCoveredSat_constrain {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α} {σa : Assoc S α}
    (hnoEq : ∀ jt ∈ Γ₁, ¬ XItem.IsEq jt)
    (hu : unify (eqnOf u v) [] = .success σa) (hmgu : Mgu μ (eqnOf u v))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hintro : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hfo : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u])) :
    MainCoveredSat R₀ (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo (Assoc.dom σa) μ) := by
  intro V₀ _ Γ' hren
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  set u' : Val S α ι τ := Val.isubst (diag ρ.toSubst) u with hu'def
  set v' : Val S α ι τ := Val.isubst (diag ρ.toSubst) v with hv'def
  -- the renamed problem is the renaming of the problem, so the unifier answers with the
  -- renamed records, in the same order
  have heqn : eqnOf u' v' = eqnsRen ρ (eqnOf u v) := by
    rw [eqnOf, eqnOf, eqnsRen, hu'def, hv'def, isubst_diag_eq ρ.toSubst u default default,
      isubst_diag_eq ρ.toSubst v default default]
    rfl
  have hu₂ : unify (eqnOf u' v') [] = .success (Assoc.ren ρ σa) := by
    rw [heqn, show ([] : Assoc S α) = Assoc.ren ρ [] from rfl]
    rw [unify_ren hinv.left, hu]
    rfl
  -- the domain renames with the records
  have hdom : Assoc.dom (Assoc.ren ρ σa)
      = (Assoc.dom σa).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := Assoc.dom_ren ρ σa
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren ρ σa) ↔
      (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∈ Assoc.dom σa := by
    intro p
    rw [hdom, List.mem_map]
    refine ⟨fun ⟨q, hq, hqe⟩ => ?_, fun h => ⟨⟨p.1, σ p.1 p.2⟩, h, ?_⟩⟩
    · obtain ⟨τ', y⟩ := q
      obtain ⟨rfl, hy⟩ := Sigma.mk.injEq .. ▸ hqe.symm
      simpa [eq_of_heq hy, hinv.left] using hq
    · obtain ⟨τ', y⟩ := p
      simp [hinv.right]
  refine ⟨_, ?_, xRenEq_xRen_of_fix hinv hfix _⟩
  -- the enumerator makes the renamed step at the renamed leftmost split
  refine mem_mainStepsSat_of_constrain ?_
  have hrenΓ : xRen ρ (Γ₁ ++ XItem.eq u v :: Γ₂) = xRen ρ Γ₁ ++ XItem.eq u' v' :: xRen ρ Γ₂ := by
    simp [xRen_append, xRen_cons, XItem.ren, hu'def, hv'def]
  rw [hrenΓ]
  refine mem_stepConstrain_of_constrainAt (fun jt hjt => ?_) ?_
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
    exact fun h => hnoEq it hit ((XItem.isEq_ren ρ it).mp h)
  · have hshape : xRen ρ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo (Assoc.dom σa) μ)
        = xSubstFo (rcRen ρ σ μ) (xRen ρ Γ₁ ++ xRen ρ Γ₂ ++ [XItem.norm u'])
          ++ xRecordsFo (Assoc.dom (Assoc.ren ρ σa)) (rcRen ρ σ μ) := by
      rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hdom]
      simp [xRen_append, xRen_cons, XItem.ren, hu'def]
    rw [hshape]
    refine constrainAt_complete hu₂ (Mgu.ren hinv hmgu) (fun p hp => ?_) (fun p hp q hq => ?_)
      (fun p hp => ?_) (fun p hp q hq => ?_) ?_
    · have hσ : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ Assoc.dom σa := fun hc =>
        hp ((hmemdom p).mpr hc)
      rw [rcRen, hsupp _ hσ, Term.subst_var, Ren.toSubst_apply, hinv.right]
    · obtain ⟨τ', y⟩ := p
      have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
      rw [rcRen, Term.varFinset_subst] at hq
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨τ'', z⟩ := r
      simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
      subst hqr
      intro hc
      have hc' := (hmemdom _).mp hc
      simp only [hinv.left] at hc'
      exact himgdom _ hy _ hr hc'
    · obtain ⟨τ', y⟩ := p
      have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
      have := not_mem_xIntro_ren (ρ := ρ) (σ := σ) hinv (hintro _ hy)
      simp only [hinv.right] at this
      intro hc
      refine this ?_
      simp only [xRen_append, xRen_cons, XItem.ren] at hc ⊢
      exact hc
    · obtain ⟨τ', y⟩ := p
      have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
      rw [rcRen, Term.varFinset_subst] at hq
      obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
      simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
      subst hqr
      have := not_mem_xSolved_ren hinv (himgsol _ hy r hr)
      simp only [xRen_append, xRen_cons, XItem.ren] at this ⊢
      exact this
    · have := foOk_ren hinv.left hfo
      simp only [xRen_append, xRen_cons, XItem.ren, hu'def] at this ⊢
      exact this

theorem mainCovered_constrain {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α} {σa : Assoc S α}
    (hnoEq : ∀ jt ∈ Γ₁, ¬ XItem.IsEq jt)
    (hu : unify (eqnOf u v) [] = .success σa) (hmgu : Mgu μ (eqnOf u v))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hintro : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hfo : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u])) :
    MainCovered₄ R₀ (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo (Assoc.dom σa) μ) :=
  (mainCoveredSat_constrain hnoEq hu hmgu hsupp himgdom hintro himgsol hfo).toMainCovered₄

/-- **`Project`'s covering**, at the record list the enumerator's own unifier makes — the same
reading as `Constrain`'s, with the environment rule and the position the rule names carried along:
the rule's legality travels (`xRecipeOpen_ren`), the coverage of the value's variables travels
(`xCovered_xRen`), and the occurs-check and the two freshness conditions are the renaming's
injectivity. -/
theorem preCovered_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {tX : Val S α ι τ} {M : Term S α τ} {t : Val S α ι τ} {μ : Subst S α α} {σa : Assoc S α}
    (hu : unify [(⟨τ, t default, tX default⟩ : Rule S α)] [] = .success σa)
    (hmgu : Mgu μ [(⟨τ, t default, tX default⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hitR : XItem.know M t ∈ Γ₁ ++ XItem.ded X tX :: Γ₂)
    (happ : isApp (tX default) = true)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hintro : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∉ xSolved (Γ₁ ++ XItem.ded X tX :: Γ₂))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) :
    PreCovered (Γ₁ ++ XItem.ded X tX :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo (Assoc.dom σa) μ) := by
  intro V₀ _ Γ' hren
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  set tX' : Val S α ι τ := Val.isubst (diag ρ.toSubst) tX with htX'
  set t' : Val S α ι τ := Val.isubst (diag ρ.toSubst) t with ht'
  set M' : Term S α τ := M.subst ρ.toSubst with hM'
  -- the renamed problem is the renaming of the problem
  have heqn : [(⟨τ, t' default, tX' default⟩ : Rule S α)]
      = eqnsRen ρ [(⟨τ, t default, tX default⟩ : Rule S α)] := by
    rw [eqnsRen, htX', ht', isubst_diag_eq ρ.toSubst tX default default,
      isubst_diag_eq ρ.toSubst t default default]
    rfl
  have hu₂ : unify [(⟨τ, t' default, tX' default⟩ : Rule S α)] []
      = .success (Assoc.ren ρ σa) := by
    rw [heqn, show ([] : Assoc S α) = Assoc.ren ρ [] from rfl]
    rw [unify_ren hinv.left, hu]
    rfl
  have hdom : Assoc.dom (Assoc.ren ρ σa)
      = (Assoc.dom σa).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := Assoc.dom_ren ρ σa
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren ρ σa) ↔
      (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∈ Assoc.dom σa := by
    intro p
    rw [hdom, List.mem_map]
    refine ⟨fun ⟨q, hq, hqe⟩ => ?_, fun h => ⟨⟨p.1, σ p.1 p.2⟩, h, ?_⟩⟩
    · obtain ⟨τ', y⟩ := q
      obtain ⟨rfl, hy⟩ := Sigma.mk.injEq .. ▸ hqe.symm
      simpa [eq_of_heq hy, hinv.left] using hq
    · obtain ⟨τ', y⟩ := p
      simp [hinv.right]
  have hsplit : xRen ρ (Γ₁ ++ XItem.ded X tX :: Γ₂)
      = xRen ρ Γ₁ ++ XItem.ded (ρ τ X) tX' :: xRen ρ Γ₂ := by
    simp [xRen_append, xRen_cons, XItem.ren, htX']
  refine ⟨_, ?_, xRenEq_xRen_of_fix hinv hfix _⟩
  rw [preSteps, List.mem_append, List.mem_append]
  refine Or.inr ?_
  rw [stepProject, List.mem_flatMap]
  refine ⟨(xRen ρ Γ₁, XItem.ded (ρ τ X) tX', xRen ρ Γ₂),
    by rw [hsplit]; exact mem_splits_of_eq .., ?_⟩
  rw [List.mem_flatMap]
  refine ⟨XItem.know M' t', ?_, ?_⟩
  · exact List.mem_map.mpr ⟨XItem.know M t, hitR, rfl⟩
  · rw [projectAt_ded_know]
    split
    case isFalse hc =>
      refine absurd ?_ hc
      rw [htX', isubst_diag_eq ρ.toSubst tX default default]
      cases hd : tX default with
      | var y => rw [hd] at happ; simp at happ
      | app f hf args => simp
    case isTrue =>
      have hshape : xRen ρ (xSubstFo μ (xSubstSo (oneSubst X M)
            (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo (Assoc.dom σa) μ)
          = xSubstFo (rcRen ρ σ μ) (xSubstSo (oneSubst (ρ τ X) M')
              (xRen ρ Γ₁ ++ XItem.solSo (ρ τ X) M' :: xRen ρ Γ₂))
            ++ xRecordsFo (Assoc.dom (Assoc.ren ρ σa)) (rcRen ρ σ μ) := by
        rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hdom,
          ← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
        simp [xRen_append, xRen_cons, XItem.ren, hM']
      rw [hsplit, hshape]
      refine projectOne_complete hu₂ (Mgu.ren hinv hmgu) (fun p hp => ?_) (fun p hp q hq => ?_)
        (xRecipeOpen_ren hleg) ?_ ?_ (fun p hp => ?_) (fun p hp q hq => ?_) ?_
      · have hσ : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ Assoc.dom σa := fun hc =>
          hp ((hmemdom p).mpr hc)
        rw [rcRen, hsupp _ hσ, Term.subst_var, Ren.toSubst_apply, hinv.right]
      · obtain ⟨τ', y⟩ := p
        have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
        rw [rcRen, Term.varFinset_subst] at hq
        obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨τ'', z⟩ := r
        simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
        subst hqr
        intro hc
        have hc' := (hmemdom _).mp hc
        simp only [hinv.left] at hc'
        exact himgdom _ hy _ hr hc'
      · intro hc
        rw [hM', Term.varFinset_ren'] at hc
        obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp hc
        obtain ⟨τ', y⟩ := q
        simp only [Sigma.mk.injEq] at hqe
        obtain ⟨rfl, hy⟩ := hqe
        obtain rfl : y = X := by rw [← hinv.left _ y, eq_of_heq hy, hinv.left]
        exact hX hq
      · rw [ht', Val.vars_ren, xCovered_xRen]
        exact Set.image_mono hcovt
      · obtain ⟨τ', y⟩ := p
        have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
        have hni := not_mem_xIntro_ren (ρ := ρ) (σ := σ) hinv (hintro _ hy)
        simp only [hinv.right] at hni
        rw [hsplit] at hni
        exact hni
      · obtain ⟨τ', y⟩ := p
        have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
        rw [rcRen, Term.varFinset_subst] at hq
        obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨τ'', z⟩ := r
        simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
        subst hqr
        have hns := not_mem_xSolved_ren hinv (himgsol _ hy _ hr)
        rw [hsplit] at hns
        exact hns
      · have hf := foOk_ren hinv.left hμ
        rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv] at hf
        simp only [xRen_append, xRen_cons, XItem.ren, hM'] at hf ⊢
        exact hf

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
/-- **`Narrowing`'s covering**, at the record list the enumerator's own unifier makes. This is the
first of the three rules that read a fresh copy of a *rewrite rule*, and what it adds to `Project`'s
reading is exactly that: the derivation picks one copy of the rule and the enumerator mints another,
so the two steps are the same step only up to the renaming **between the copies** — which
`exists_renInv_copies` supplies, and which fixes the system, so that composing it with the renaming
the induction carries leaves one renaming to replay under.

Everything else is the transport `Procedure/Rename.lean` already does for the rule: the replacement
renames with the rule (`xRen_narrows`, `xNorms_ren`), the redex's variables are the frame's and are
left alone, and the unifier is equivariant. -/
theorem mainCoveredSat_narrow {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {e : ElemRepl S α} {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {σa : Assoc S α}
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hl : ∀ y : α (S.resSort e.head), l ≠ Term.var y)
    (hu : unify [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)] [] = .success σa)
    (hmgu : Mgu μ [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort e.head, redex e⟩ : STerm S α) ∉ (t i).subterms)
    (hvfo : ∀ p ∈ (redex e).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
    (ht₀vars : ∀ p ∈ (redex e).varFinset, p ∈ xPhiVars Γ)
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro Γ)
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved Γ)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hμ : FoOk μ (narrowSys e Γ ++ xNorms e))
    (ht₀st : (⟨S.resSort e.head, redex e⟩ : STerm S α) ∈ xSt Γ (default : ι)) :
    MainCoveredSat R₀ Γ
      (xSubstFo μ (narrowSys e Γ ++ xNorms e) ++ xRecordsFo (Assoc.dom σa) μ) := by
  intro V₀ hV₀ Δ' hren
  obtain ⟨ρ₀, σ₀, hinv₀, hfix₀, rfl⟩ := hren
  -- the rule the step reads is an injective copy of one of `R₀`'s
  obtain ⟨l₀, r₀, κ, hq, hκ, hκinj, hleq, hreq⟩ := mem_renClosureInj_iff.mp hR
  have hrv : r₀.varFinset ⊆ l₀.varFinset := hvars _ hq
  -- that copy, read at the system the search is at
  have hκ'ren : IsRen fun τ x => (κ τ x).subst ρ₀.toSubst := by
    intro τ x
    obtain ⟨y, hy⟩ := hκ τ x
    exact ⟨ρ₀ τ y, by simp only [hy, Term.subst_var, Ren.toSubst_apply]⟩
  have hκ'inj : InjOnVars (fun τ x => (κ τ x).subst ρ₀.toSubst) l₀ := by
    intro υ x y hx hy h
    exact hκinj υ x y hx hy (Preliminaires.Term.subst_ren_injective hinv₀.left h)
  have hsubcomp : ∀ {τ : S.Srt} (t : Term S α τ),
      t.subst (fun υ x => (κ υ x).subst ρ₀.toSubst) = (t.subst κ).subst ρ₀.toSubst := by
    intro τ t
    rw [Term.subst_subst]
  have hκ'fresh : ∀ p ∈ (l₀.subst fun τ x => (κ τ x).subst ρ₀.toSubst).varFinset,
      p ∉ xVars (xRen ρ₀ Γ) := by
    intro p hp
    rw [hsubcomp, ← hleq, Term.varFinset_ren', Finset.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact not_mem_xVars_ren hinv₀ (hlfresh r hr)
  -- and the renaming between it and the one the enumerator mints there
  obtain ⟨ω, ω', hinvω, hfixω, hmatch⟩ :=
    exists_renInv_copies (Γ := xRen ρ₀ Γ) hκ'ren hκ'inj hκ'fresh
      (isRen_ruleRen (xRen ρ₀ Γ) l₀) (injOnVars_ruleRen (xRen ρ₀ Γ) l₀)
      (fun p hp => ruleRen_fresh (xRen ρ₀ Γ) l₀ hp)
  -- the two renamings compose, and the composite leaves the system where the search looks
  set χ : Ren S α := fun τ x => ω τ (ρ₀ τ x) with hχ
  set χ' : Ren S α := fun τ x => σ₀ τ (ω' τ x) with hχ'
  have hinvχ : RenInv χ χ' :=
    ⟨fun τ x => by change σ₀ τ (ω' τ (ω τ (ρ₀ τ x))) = x; rw [hinvω.left, hinv₀.left],
      fun τ x => by change ω τ (ρ₀ τ (σ₀ τ (ω' τ x))) = x; rw [hinv₀.right, hinvω.right]⟩
  have hΓχ : xRen χ Γ = xRen ρ₀ Γ := by
    rw [hχ, ← xRen_comp, xRen_eq_self_of_fix hfixω]
  have hfixχ : ∀ p ∈ V₀, χ p.1 p.2 = p.2 := fun p hp => by
    rw [hχ]
    change ω p.1 (ρ₀ p.1 p.2) = p.2
    rw [hfix₀ p hp]
    exact hfixω p (subset_xVars_xRen_of_fix hV₀ hfix₀ hp)
  -- the copy the composite produces is the enumerator's
  have hcopy : ∀ {τ : S.Srt} (t : Term S α τ), t.varFinset ⊆ l₀.varFinset →
      (t.subst κ).subst χ.toSubst = t.subst (ruleRen (xRen ρ₀ Γ) l₀) := by
    intro τ t ht
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    have h1 : ((κ p.1 p.2).subst ρ₀.toSubst).subst ω.toSubst
        = ruleRen (xRen ρ₀ Γ) l₀ p.1 p.2 := hmatch p.1 p.2 (ht hp)
    rw [← h1, hχ, Term.subst_subst]
    rfl
  have hlχ : l.subst χ.toSubst = l₀.subst (ruleRen (xRen ρ₀ Γ) l₀) := by
    rw [hleq]; exact hcopy l₀ (Finset.Subset.refl _)
  have hrχ : e.target.subst χ.toSubst = r₀.subst (ruleRen (xRen ρ₀ Γ) l₀) := by
    rw [hreq]; exact hcopy r₀ hrv
  rw [← hΓχ] at hmatch hlχ hrχ
  refine ⟨_, ?_, xRenEq_xRen_of_fix hinvχ hfixχ _⟩
  rw [← hΓχ]
  -- the shape the enumerator produces
  have hshape : xRen χ (xSubstFo μ (narrowSys e Γ ++ xNorms e) ++ xRecordsFo (Assoc.dom σa) μ)
      = xSubstFo (rcRen χ χ' μ) (narrowSys (e.ren χ) (xRen χ Γ) ++ xNorms (e.ren χ))
          ++ xRecordsFo (Assoc.dom (Assoc.ren χ σa)) (rcRen χ χ' μ) := by
    rw [xRen_append, ← xSubstFo_ren (ρ := χ) (σ := χ') hinvχ.left,
      xRecordsFo_ren (ρ := χ) (σ := χ') hinvχ, Assoc.dom_ren, xRen_append, xNorms_ren,
      eq_narrowSys_of_forall₂ (xRen_narrows (ρ := χ) (σ := χ') hinvχ.left
        (forall₂_narrowSys e Γ))]
  rw [hshape]
  refine mem_mainStepsSat_of_narrow ?_
  -- the rule and the node the enumerator looks at
  have happ : isApp l₀ = true := by
    cases l₀ with
    | var x =>
      obtain ⟨y, hy⟩ := hκ _ x
      exact absurd (by rw [hleq, Term.subst_var, hy] : l = Term.var y) (hl y)
    | app f hf args => rfl
  have hnode : (⟨S.resSort e.head, redex (e.ren χ)⟩ : STerm S α) ∈ xStList (xRen χ Γ) (default : ι)
      := by
    refine mem_xStList_of_mem_xSt ?_
    rw [xSt_xRen]
    exact ⟨_, ht₀st, by simp [redex, ElemRepl.ren, Term.subst_app]⟩
  refine mem_stepNarrow_of_mem_narrowAt hq hnode ?_
  -- and the step it makes there is the step, the copies now agreeing
  refine mem_narrowAt_of_mem_narrowOne (hf := rfl) happ hrv ?_
  rw [← hrχ, ← hlχ]
  change _ ∈ narrowOne (xRen χ Γ) (e.ren χ) (l.subst χ.toSubst)
  -- the ten readings the step makes, each one the renaming carries
  have hinj : Function.Injective fun p : Sigma α => (⟨p.1, χ p.1 p.2⟩ : Sigma α) :=
    Ren.sigma_injective hinvχ.injective
  have hredex : redex (e.ren χ) = (redex e).subst χ.toSubst := (Term.subst_app ..).symm
  have hvarsplit : ∀ {τ : S.Srt} (M : Term S α τ) (p : Sigma α),
      p ∈ (M.subst χ.toSubst).varFinset →
      ∃ r ∈ M.varFinset, p = (⟨r.1, χ r.1 r.2⟩ : Sigma α) := by
    intro τ M p hp
    rw [Term.varFinset_subst] at hp
    obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
    simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hpr
    exact ⟨r, hr, hpr⟩
  have himgvars : ∀ p q : Sigma α,
      q ∈ (rcRen χ χ' μ p.1 (χ p.1 p.2)).varFinset →
      ∃ r : Sigma α, r ∈ (μ p.1 p.2).varFinset ∧ q = ⟨r.1, χ r.1 r.2⟩ := by
    intro p q hq
    rw [rcRen_ren (ρ := χ) (σ := χ') hinvχ.left, ← Finset.mem_coe, Term.varFinset_ren] at hq
    obtain ⟨r, hr, hre⟩ := hq
    exact ⟨r, Finset.mem_coe.mp hr, hre.symm⟩
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren χ σa) ↔
      ∃ r ∈ Assoc.dom σa, p = (⟨r.1, χ r.1 r.2⟩ : Sigma α) := by
    intro p
    rw [Assoc.dom_ren, List.mem_map]
    exact ⟨fun ⟨r, hr, hre⟩ => ⟨r, hr, hre.symm⟩, fun ⟨r, hr, hre⟩ => ⟨r, hr, hre.symm⟩⟩
  refine narrowOne_complete ?_ ?_ (fun p hp => ?_) (fun p hp q hq => ?_) (fun υ t ht i => ?_)
    (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp q hq => ?_) ?_
  · rw [hredex]
    change unify (eqnsRen χ [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)])
        (Assoc.ren χ []) = Answer.success (Assoc.ren χ σa)
    rw [unify_ren (ρ := χ) (σ := χ') hinvχ.left, hu]
    rfl
  · have h := Mgu.ren (ρ := χ) (σ := χ') hinvχ hmgu
    simp only [List.map_cons, List.map_nil, substEqn, Rule.sort, Rule.lhs, Rule.rhs] at h
    rw [hredex]
    exact h
  · by_cases hc : ∃ r ∈ Assoc.dom σa, p = (⟨r.1, χ r.1 r.2⟩ : Sigma α)
    · exact absurd ((hmemdom p).mpr hc) hp
    · obtain ⟨τ', y⟩ := p
      rw [rcRen, hsupp _ (fun hcc => hc ⟨⟨τ', χ' τ' y⟩, hcc, by
        simp only [hinvχ.right]⟩), Term.subst_var, Ren.toSubst_apply, hinvχ.right]
  · obtain ⟨r, hr, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z, hz, rfl⟩ := himgvars r q hq
    intro hcc
    obtain ⟨z', hz', hze⟩ := (hmemdom _).mp hcc
    obtain rfl : z = z' := hinj hze
    exact himgdom r hr z hz hz'
  · obtain ⟨t₁, htmem, rfl⟩ := exists_norm_of_mem_xRen ht
    rw [hredex, isubst_diag_apply]
    intro hcc
    exact hnorm _ t₁ htmem i (mem_subterms_ren hinvχ.left hcc)
  · rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨r, hr, rfl⟩ := hvarsplit (redex e) p (hredex ▸ hp)
      exact not_mem_xSolved_ren hinvχ (hvfo r (Finset.mem_union_left _ hr))
    · obtain ⟨r, hr, rfl⟩ := hvarsplit l p hp
      exact not_mem_xSolved_ren hinvχ (hvfo r (Finset.mem_union_right _ hr))
  · obtain ⟨r, hr, rfl⟩ := hvarsplit (redex e) p (hredex ▸ hp)
    rw [xPhiVars_xRen]
    exact Set.mem_image_of_mem _ (ht₀vars r hr)
  · obtain ⟨r, hr, rfl⟩ := (hmemdom p).mp hp
    exact not_mem_xIntro_ren hinvχ (hxsfresh r hr)
  · obtain ⟨r, hr, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z, hz, rfl⟩ := himgvars r q hq
    exact not_mem_xSolved_ren hinvχ (himgsol r hr z hz)
  · have h := foOk_ren (ρ := χ) (σ := χ') hinvχ.left hμ
    rw [xRen_append, xNorms_ren,
      eq_narrowSys_of_forall₂ (xRen_narrows (ρ := χ) (σ := χ') hinvχ.left
        (forall₂_narrowSys e Γ))] at h
    exact h

theorem mainCovered_narrow {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {e : ElemRepl S α} {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {σa : Assoc S α}
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hl : ∀ y : α (S.resSort e.head), l ≠ Term.var y)
    (hu : unify [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)] [] = .success σa)
    (hmgu : Mgu μ [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort e.head, redex e⟩ : STerm S α) ∉ (t i).subterms)
    (hvfo : ∀ p ∈ (redex e).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
    (ht₀vars : ∀ p ∈ (redex e).varFinset, p ∈ xPhiVars Γ)
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro Γ)
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved Γ)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hμ : FoOk μ (narrowSys e Γ ++ xNorms e))
    (ht₀st : (⟨S.resSort e.head, redex e⟩ : STerm S α) ∈ xSt Γ (default : ι)) :
    MainCovered₄ R₀ Γ
      (xSubstFo μ (narrowSys e Γ ++ xNorms e) ++ xRecordsFo (Assoc.dom σa) μ) :=
  (mainCoveredSat_narrow hvars hR hl hu hmgu hsupp himgdom hnorm hvfo ht₀vars hxsfresh himgsol
    hlfresh hμ ht₀st).toMainCovered₄

/-- **`Context-2`'s covering**, at any cut of the system that ends an arity zone, and at the record
list and the hole order the enumerator makes. The cut is read where the step puts it because the
enumerator ranges over the zone-end cuts (`zoneCuts`): the position a block goes at is the thesis'
free arity `k ∈ {0,…,k₀}`, a constraint's arity is its content, and within an arity zone the step
is read at the zone's end, which is where the construction's step is moved to.

What this adds to `Narrowing`'s reading is the second renaming: the block binds a family of
fresh names, the derivation picks one family and the enumerator mints another, so the two steps
agree only up to the renaming between the families as well as the one between the rule copies. The
first carries the premises (`xCtxRules_ren` and its siblings); the second carries only the block
(`block₂_ren_of_fix`), the premises not mentioning the family — a block resolving nothing
(`xSolved_middle`). -/
theorem mainCovered_context₂ {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {σa : Assoc S α}
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hproper : d.Proper) (hpub' : PubTerm ctx') (hinst' : ctx'.subst (fun _ m => m) = r)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hu : unify (d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α)) []
      = .success σa)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (hμ : FoOk μ (Γ₁ ++ Γ₂))
    (hxs : ∀ p ∈ Assoc.dom σa, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ Assoc.dom σa} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa ∧
      q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ Assoc.dom σa, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hdls : d.ls = lsOf d.ctx) (hdys : d.ys = ysOf d.ctx) (hdzs : d.zs = zsOf d.ctx) :
    MainCovered₄ R₀ (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo (Assoc.dom σa) μ) := by
  intro V₀ hV₀ Δ' hren
  obtain ⟨ρ₀, σ₀, hinv₀, hfix₀, rfl⟩ := hren
  obtain ⟨l₀, r₀, κ, hq, hκ, hκinj, hleq, hreq⟩ := mem_renClosureInj_iff.mp hR
  have hrv : r₀.varFinset ⊆ l₀.varFinset := hvars _ hq
  -- the rule's own variables are fresh for the system, read at its left-hand side
  have hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp
    obtain ⟨q, hqmem, hpq⟩ := d.exists_mem_pars_of_mem_varFinset hp
    exact hqfresh q hqmem p hpq
  -- the derivation's copy, read at the system the search is at
  have hκ'ren : IsRen fun τ x => (κ τ x).subst ρ₀.toSubst := by
    intro τ x
    obtain ⟨y, hy⟩ := hκ τ x
    exact ⟨ρ₀ τ y, by simp only [hy, Term.subst_var, Ren.toSubst_apply]⟩
  have hκ'inj : InjOnVars (fun τ x => (κ τ x).subst ρ₀.toSubst) l₀ := by
    intro υ x y hx hy h
    exact hκinj υ x y hx hy (Preliminaires.Term.subst_ren_injective hinv₀.left h)
  have hκ'fresh : ∀ p ∈ (l₀.subst fun τ x => (κ τ x).subst ρ₀.toSubst).varFinset,
      p ∉ xVars (xRen ρ₀ (Γ₁ ++ Γ₂)) := by
    intro p hp
    rw [← Term.subst_subst, ← hleq, Term.varFinset_ren', Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact not_mem_xVars_ren hinv₀ (hlfresh w hw)
  obtain ⟨ω, ω', hinvω, hfixω, hmatchω⟩ :=
    exists_renInv_copies (Γ := xRen ρ₀ (Γ₁ ++ Γ₂)) hκ'ren hκ'inj hκ'fresh
      (isRen_ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) (injOnVars_ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀)
      (fun p hp => ruleRen_fresh (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀ hp)
  set χ : Ren S α := fun τ x => ω τ (ρ₀ τ x) with hχ
  set χ' : Ren S α := fun τ x => σ₀ τ (ω' τ x) with hχ'
  have hinvχ : RenInv χ χ' :=
    ⟨fun τ x => by change σ₀ τ (ω' τ (ω τ (ρ₀ τ x))) = x; rw [hinvω.left, hinv₀.left],
      fun τ x => by change ω τ (ρ₀ τ (σ₀ τ (ω' τ x))) = x; rw [hinv₀.right, hinvω.right]⟩
  have hΓχ : xRen χ (Γ₁ ++ Γ₂) = xRen ρ₀ (Γ₁ ++ Γ₂) := by
    rw [hχ, ← xRen_comp, xRen_eq_self_of_fix hfixω]
  have hfixχ : ∀ p ∈ V₀, χ p.1 p.2 = p.2 := fun p hp => by
    rw [hχ]
    change ω p.1 (ρ₀ p.1 p.2) = p.2
    rw [hfix₀ p hp]
    exact hfixω p (subset_xVars_xRen_of_fix hV₀ hfix₀ hp)
  -- the hole renaming the composite induces, and the two readings it preserves
  have hhinj : ∀ (τ : S.Srt) (m m' : Hole S α τ), holeRen χ τ m = holeRen χ τ m' → m = m' :=
    fun _ m m' h => Preliminaires.Term.subst_ren_injective hinvχ.left h
  have hhapp : ∀ (τ : S.Srt) (m : Hole S α τ), isApp (holeRen χ τ m) = isApp m := by
    intro τ m
    cases m with
    | var y => rfl
    | app f hf args => rfl
  have hhvar : ∀ q p : Sigma (Hole S α),
      holeVarIn (⟨q.1, holeRen χ q.1 q.2⟩ : Sigma (Hole S α)) (holeRen χ p.1 p.2)
        = holeVarIn q p.2 := by
    intro q p
    obtain ⟨υ, m⟩ := q
    cases m with
    | var y =>
      simp only [holeVarIn, holeRen, Term.subst_var, Ren.toSubst_apply, Term.varFinset_ren',
        Finset.mem_image, decide_eq_decide]
      refine ⟨fun ⟨w, hw, hwe⟩ => ?_, fun h => ⟨⟨υ, y⟩, h, rfl⟩⟩
      obtain ⟨υ', z⟩ := w
      simp only [Sigma.mk.injEq] at hwe
      obtain ⟨rfl, hwe⟩ := hwe
      obtain rfl : z = y := by
        rw [← hinvχ.left _ z, eq_of_heq hwe, hinvχ.left]
      exact hw
    | app f hf args => rfl
  -- the copy the composite produces is the enumerator's
  have hcopy : ∀ {τ : S.Srt} (t : Term S α τ), t.varFinset ⊆ l₀.varFinset →
      (t.subst κ).subst χ.toSubst = t.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    intro τ t ht
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    have h1 : ((κ p.1 p.2).subst ρ₀.toSubst).subst ω.toSubst
        = ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀ p.1 p.2 := hmatchω p.1 p.2 (ht hp)
    rw [← h1, hχ, Term.subst_subst]
    rfl
  have hlχ : l.subst χ.toSubst = l₀.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    rw [hleq]; exact hcopy l₀ (Finset.Subset.refl _)
  have hrχ : r.subst χ.toSubst = r₀.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    rw [hreq]; exact hcopy r₀ hrv
  have htosub : ((holeRen χ).toSubst : Subst S (Hole S α) (Hole S α))
      = fun υ m => Term.var (holeRen χ υ m) := rfl
  -- the decomposition the composite produces is one the enumeration makes
  have hdmem : d.ren hinvχ ∈ decompList (l.subst χ.toSubst) := by
    refine mem_decompList _ ?_ ?_ ?_
    · rw [Decomp.ren_ls, Decomp.ren_ctx, htosub, lsOf_ren hhinj hhapp, hdls]
    · rw [Decomp.ren_ys, Decomp.ren_ctx, htosub, ysOf_ren hhinj hhapp hhvar, hdys]
    · rw [Decomp.ren_zs, Decomp.ren_ctx, htosub, zsOf_ren hhinj hhapp hhvar, hdzs]
  have hsys : xRen χ Γ₁ = xRen ρ₀ Γ₁ := by
    rw [hχ, ← xRen_comp]
    exact xRen_eq_self_of_fix fun p hp => hfixω p
      (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..) hp)
  have hsys₂ : xRen χ Γ₂ = xRen ρ₀ Γ₂ := by
    rw [hχ, ← xRen_comp]
    exact xRen_eq_self_of_fix fun p hp => hfixω p
      (xVars_mono (by rw [xRen_append]; exact List.subset_append_right ..) hp)
  -- the cut of the right-hand side the composite produces is one the enumeration makes
  have hctxmem : ctx'.subst (holeRen χ).toSubst
      ∈ ctxList (r₀.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀)) := by
    have h := mem_ctxList_of_pub (ctx'.subst (holeRen χ).toSubst) (pubTerm_ren _ hpub')
    rwa [subst_holes_ren, hinst', hrχ] at h
  have hrules'' : ∀ q ∈ (d.ren hinvχ).ls,
      XRule (xRen ρ₀ (Γ₁ ++ Γ₂)) (rcpRen χ χ' rcp q.1 q.2) (tvRen χ χ' tv q.1 q.2) := by
    intro q hq
    have h := xCtxRules_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hrules q hq
    rw [hsys, hsys₂, ← xRen_append] at h
    exact h
  have hfreshχ : ∀ q ∈ (d.ren hinvχ).ys ++ (d.ren hinvχ).zs,
      rcpRen χ χ' rcp q.1 q.2 = Term.var (ysRen χ χ' Ys q) :=
    xCtxFresh_ren hinvχ hfresh
  -- the rules at the holes are ones the enumeration chooses
  obtain ⟨cs, hcs, hlook⟩ :=
    exists_mem_choiceList (Γ := xRen ρ₀ (Γ₁ ++ Γ₂)) (rcp := rcpRen χ χ' rcp)
      (tv := tvRen χ χ' tv) (d.ren hinvχ).ls hrules''
  set Ye : (q : Sigma (Hole S α)) → α q.1 :=
    ctxYs (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ) with hYedef
  have hrcpls : ∀ q ∈ (d.ren hinvχ).ls,
      rcpOf cs Ye q.1 q.2 = rcpRen χ χ' rcp q.1 q.2 :=
    fun q hq => rcpOf_of_lookup (hlook q hq)
  have htvls : ∀ q ∈ (d.ren hinvχ).ls, tvOf cs q.1 q.2 = tvRen χ χ' tv q.1 q.2 :=
    fun q hq => tvOf_of_lookup (hlook q hq)
  -- the unifier, and the problem it answers at the renamed data
  have hmapeq : ∀ i : ι,
      ((d.ren hinvχ).ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α))
        = (d.ren hinvχ).ls.map fun q => (⟨q.1, tvRen χ χ' tv q.1 q.2 i, q.2⟩ : Rule S α) :=
    fun i => List.map_congr_left fun q hq => by rw [htvls q hq]
  have hmgu' : ∀ i : ι, Mgu (rcRen χ χ' μ) ((d.ren hinvχ).ls.map
      fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α)) := by
    intro i
    rw [hmapeq i, eqs_ren_of_decomp hinvχ d tv i]
    exact Mgu.ren hinvχ (hmgu i)
  have hmapeq' : ∀ i : ι,
      ((d.ren hinvχ).ls.map fun q => (⟨q.1, q.2, tvOf cs q.1 q.2 i⟩ : Rule S α))
        = (d.ren hinvχ).ls.map fun q => (⟨q.1, q.2, tvRen χ χ' tv q.1 q.2 i⟩ : Rule S α) :=
    fun i => List.map_congr_left fun q hq => by rw [htvls q hq]
  have hu' : unify (ctxMatch cs (d.ren hinvχ).ls) [] = .success (Assoc.ren χ σa) := by
    rw [ctxMatch, hmapeq' (default : ι), eqs_ren_of_decomp' hinvχ d tv (default : ι),
      show ([] : Assoc S α) = Assoc.ren χ [] from rfl]
    change unify (eqnsRen χ (d.ls.map fun q =>
      (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α))) (Assoc.ren χ [])
        = Answer.success (Assoc.ren χ σa)
    rw [unify_ren hinvχ.left, hu]
    rfl
  -- the records the renamed unifier keeps
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren χ σa) ↔
      ∃ w ∈ Assoc.dom σa, p = (⟨w.1, χ w.1 w.2⟩ : Sigma α) := by
    intro p
    rw [Assoc.dom_ren, List.mem_map]
    exact ⟨fun ⟨w, hw, hwe⟩ => ⟨w, hw, hwe.symm⟩, fun ⟨w, hw, hwe⟩ => ⟨w, hw, hwe.symm⟩⟩
  have himgvars : ∀ p w : Sigma α,
      w ∈ (rcRen χ χ' μ p.1 (χ p.1 p.2)).varFinset →
      ∃ z : Sigma α, z ∈ (μ p.1 p.2).varFinset ∧ w = ⟨z.1, χ z.1 z.2⟩ := by
    intro p w hw
    rw [rcRen_ren (ρ := χ) (σ := χ') hinvχ.left, ← Finset.mem_coe, Term.varFinset_ren] at hw
    obtain ⟨z, hz, hze⟩ := hw
    exact ⟨z, Finset.mem_coe.mp hz, hze.symm⟩
  have hsupp' : ∀ p : Sigma α, p ∉ Assoc.dom (Assoc.ren χ σa) →
      rcRen χ χ' μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    obtain ⟨τ', y⟩ := p
    rw [rcRen, hsupp _ (fun hcc => hp ((hmemdom _).mpr ⟨⟨τ', χ' τ' y⟩, hcc, by
      simp only [hinvχ.right]⟩)), Term.subst_var, Ren.toSubst_apply, hinvχ.right]
  have himgdom' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, w ∉ Assoc.dom (Assoc.ren χ σa) := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z', hz', rfl⟩ := himgvars z w hw
    intro hcc
    obtain ⟨z'', hz'', hze⟩ := (hmemdom _).mp hcc
    have heq : z'' = z' := Ren.sigma_injective hinvχ.injective hze.symm
    rw [heq] at hz''
    exact (hμimg z hz z' hz').1 hz''
  -- and the rest of the premises, each by its own transport
  have hvars'' : ∀ q : Sigma (Hole S α), HoleIn q (ctx'.subst (holeRen χ).toSubst) →
      q ∈ (d.ren hinvχ).pars := by
    intro q hq
    rw [holeIn_subst_ren_iff] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    rw [Decomp.ren_pars]
    exact List.mem_map_of_mem (hvars' q₀ hq₀)
  have hleg'' : ∀ q ∈ (d.ren hinvχ).ls,
      XRecipeOpen (xRen ρ₀ Γ₁) (rcpOf cs Ye q.1 q.2) := by
    intro q hq
    rw [hrcpls q hq]
    have h := xCtxLeg_ren (Γ₁ := Γ₁) hinvχ hleg q hq
    rwa [hsys] at h
  have hcovls'' : ∀ q ∈ (d.ren hinvχ).ls,
      Val.vars (tvOf cs q.1 q.2) ⊆ xCovered (xRen ρ₀ Γ₁) := by
    intro q hq
    rw [htvls q hq]
    have h := xCtxCovls_ren (Γ₁ := Γ₁) hinvχ hcovls q hq
    rwa [hsys] at h
  have hxsfresh'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      p ∉ xIntro (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := (hmemdom p).mp hp
    have h := xCtxXsfresh_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) (xs := Assoc.dom σa) hinvχ hxsfresh
      (⟨w.1, χ w.1 w.2⟩ : Sigma α) (List.mem_map_of_mem hw)
    rwa [hsys, hsys₂] at h
  have himgsol'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, w ∉ xSolved (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z', hz', rfl⟩ := himgvars z w hw
    have h := not_mem_xSolved_ren hinvχ (hμimg z hz z' hz').2
    rw [hΓχ] at h
    rw [← xRen_append]
    exact h
  have hqfo'' : ∀ q ∈ (d.ren hinvχ).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xSolved (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro q hq p hp
    have h := xCtxQfo_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hqfo q hq p hp
    rwa [hsys, hsys₂] at h
  have hqfresh'' : ∀ q ∈ (d.ren hinvχ).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xVars (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro q hq p hp
    have h := xCtxQfresh_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hqfresh q hq p hp
    rwa [hsys, hsys₂] at h
  have hμ'' : FoOk (rcRen χ χ' μ) (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    rw [← xRen_append]
    have h := foOk_ren (ρ := χ) (σ := χ') hinvχ.left hμ
    rwa [hΓχ] at h
  have hμfix'' : ctxMatches (ctxMatch cs (d.ren hinvχ).ls) = true →
      ∀ p ∈ xVars (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂), rcRen χ χ' μ p.1 p.2 = Term.var p.2 := by
    intro hm p hp
    have hν : ∃ ν : Subst S α α, ∀ q ∈ (d.ren hinvχ).ls,
        (q.2).subst ν = tvRen χ χ' tv q.1 q.2 (default : ι) := by
      rw [ctxMatches, Option.isSome_iff_exists] at hm
      obtain ⟨σm, hσm⟩ := hm
      refine ⟨Assoc.toSubst σm, fun q hq => ?_⟩
      have h := matchEqns_sound _ _ _ _ hσm
        (⟨q.1, q.2, tvOf cs q.1 q.2 (default : ι)⟩ : Rule S α)
        (by rw [ctxMatch]; exact List.mem_map_of_mem hq)
      rwa [htvls q hq] at h
    refine xCtxMufix_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hμfix (default : ι) hν p ?_
    rw [hsys, hsys₂]
    exact hp
  -- what the second renaming has to fix: the system's variables and the holes' own
  have hxs'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), ∃ q ∈ (d.ren hinvχ).ls,
      p ∈ Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := (hmemdom p).mp hp
    exact xCtxXs_ren (xs := Assoc.dom σa) hinvχ hxs _ (List.mem_map_of_mem hw)
  have hμvars'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, ∃ q ∈ (d.ren hinvχ).ls,
      w ∈ Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    exact xCtxMuvars_ren (xs := Assoc.dom σa) hinvχ hμvars _ (List.mem_map_of_mem hz) w hw
  set V : Set (Sigma α) := xVars (xRen ρ₀ (Γ₁ ++ Γ₂)) ∪
    ⋃ q ∈ (d.ren hinvχ).pars, (↑(q.2).varFinset : Set (Sigma α)) with hVdef
  have hinV : ∀ q ∈ (d.ren hinvχ).ls,
      Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset ⊆ V := by
    intro q hq p hp
    rcases hp with hp | hp
    · have h := hcovls'' q hq
      rw [htvls q hq] at h
      exact Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..)
        (mem_xVars_of_mem_xCovered (h hp)))
    · exact Or.inr (Set.mem_biUnion
        (List.mem_append_left _ (List.mem_append_left _ hq)) hp)
  have hdomV : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), p ∈ V := fun p hp => by
    obtain ⟨q, hq, hmem⟩ := hxs'' p hp
    exact hinV q hq hmem
  -- the renaming between the two families of names the block binds
  obtain ⟨ω₂, ω₂', hinvω₂, hfixω₂, hmatchω₂⟩ :=
    exists_renInv_match ((d.ren hinvχ).ys ++ (d.ren hinvχ).zs).toFinset (fun q => q.1)
      (fun q => ysRen χ χ' Ys q)
      (fun q => Ye q) V
      (by
        intro b hb c hc hbc
        exact xCtxYinj_ren hinvχ hYinj b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) hbc)
      (by
        intro b hb c hc hbc
        rw [hYedef] at hbc
        exact ctxYs_inj (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ)
          (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) hbc)
      (by
        intro b hb hbV
        refine xCtxYnew_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) (xs := Assoc.dom σa) hinvχ hYnew b
          (List.mem_toFinset.mp hb) ?_
        rcases hbV with hbV | hbV
        · refine Or.inl (Or.inl ?_)
          rw [hsys, hsys₂, ← xRen_append]
          exact hbV
        · exact Or.inr hbV)
      (by
        intro b hb hbV
        refine ctxYs_notMem (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ) b ?_
        rcases hbV with hbV | hbV
        · refine mem_ctxForbid_of_mem_xVars ?_
          rw [← hYedef, ← xRen_append]
          exact hbV
        · obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hbV
          refine mem_ctxForbid_of_mem_vars hq ?_
          rw [← hYedef]
          exact Finset.mem_coe.mp hp)
  rw [hYedef] at hleg'' hrcpls hmatchω₂
  -- the enumerator makes the step at the renamed datum
  have hmem := mem_stepContext₂_of_mem_context₂At' (p := (⟨τ₀, l₀, r₀⟩ : Rule S α))
    (xRen_append ρ₀ Γ₁ Γ₂) (zone_xRen hinv₀ hzone) hq hlχ hdmem
    hctxmem (mem_choiceListU_of_unify
      (List.nodup_append.mp (List.nodup_append.mp (d.ren hinvχ).nodup).1).1 hcs
      (by rw [hu']; simp)) (context₂At_complete (d.ren hinvχ) hu' hmgu' hsupp' himgdom'
      (Decomp.proper_ren hinvχ hproper) hvars'' hleg'' hcovls'' hxsfresh'' himgsol''
      hqfo'' hqfresh'' hμ'' hμfix'')
  refine ⟨_, mem_mainSteps₄_of_context₂ hmem, ?_⟩
  -- the unifier and its records are untouched by the second renaming
  have hμ₂ : rcRen ω₂ ω₂' (rcRen χ χ' μ) = rcRen χ χ' μ := by
    refine rcRen_eq_self_of_fix hinvω₂ (V := V) (fun p hpm => ?_) (fun p hp w hw => ?_) hfixω₂
    · by_contra hcV
      exact hpm (hsupp' p fun hdom => hcV (hdomV p hdom))
    · by_cases hdom : p ∈ Assoc.dom (Assoc.ren χ σa)
      · obtain ⟨q, hqls, hmem'⟩ := hμvars'' p hdom w hw
        exact hinV q hqls hmem'
      · rw [hsupp' p hdom, Term.varFinset_var, Finset.mem_singleton] at hw
        exact hw ▸ hp
  have hdom₂ : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), (⟨p.1, ω₂ p.1 p.2⟩ : Sigma α) = p :=
    fun p hp => by rw [hfixω₂ p (hdomV p hp)]
  have hxs₂ : (Assoc.dom (Assoc.ren χ σa)).map
      (fun p : Sigma α => (⟨p.1, ω₂ p.1 p.2⟩ : Sigma α)) = Assoc.dom (Assoc.ren χ σa) := by
    rw [List.map_congr_left hdom₂]
    simp
  -- and so is the system, the decomposition and the recipes the block carries
  have hΔ₂ : xRen ω₂ (xRen ρ₀ (Γ₁ ++ Γ₂)) = xRen ρ₀ (Γ₁ ++ Γ₂) :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p (Or.inl hp)
  have hblock₂ : xRen ω₂ ((d.ren hinvχ).block₂ (ι := ι) (ysRen χ χ' Ys) (rcpRen χ χ' rcp)
        (ctx'.subst (holeRen χ).toSubst))
      = (d.ren hinvχ).block₂ (ι := ι)
        (ctxYs (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ))
        (rcpOf cs (ctxYs (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ)))
        (ctx'.subst (holeRen χ).toSubst) := by
    refine block₂_ren_of_fix (d.ren hinvχ) _ hvars''
      (fun q hq => hmatchω₂ q (List.mem_toFinset.mpr hq))
      (fun q hq p hp => hfixω₂ p (Or.inr (Set.mem_biUnion hq hp))) (fun q hq => ?_)
    rcases List.mem_append.mp hq with hq' | hq'
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · rw [hrcpls q hq'']
        refine Term.subst_eq_self_of_eq_var fun p hp => ?_
        rw [Ren.toSubst_apply,
          hfixω₂ p (Or.inl (mem_xVars_of_mem_recipeVars (hrules'' q hq'')
            (Finset.mem_coe.mpr hp)))]
      · rw [hfreshχ q (List.mem_append_left _ hq''), Term.subst_var, Ren.toSubst_apply,
          hmatchω₂ q (List.mem_toFinset.mpr (List.mem_append_left _ hq''))]
        exact (rcpOf_var hcs _ (fun hc =>
          not_mem_ls (d.ren hinvχ) (List.mem_append_left _ hq'') hc)).symm
    · rw [hfreshχ q (List.mem_append_right _ hq'), Term.subst_var, Ren.toSubst_apply,
        hmatchω₂ q (List.mem_toFinset.mpr (List.mem_append_right _ hq'))]
      exact (rcpOf_var hcs _ (fun hc =>
        not_mem_ls (d.ren hinvχ) (List.mem_append_right _ hq') hc)).symm
  -- so the two renamings take the step's conclusion to the enumerator's
  refine XRenEq.trans (xRenEq_xRen_of_fix hinvχ hfixχ _) ⟨ω₂, ω₂', hinvω₂, fun p hp =>
    hfixω₂ p (Or.inl (subset_xVars_xRen_of_fix hV₀ hfix₀ hp)), ?_⟩
  conv_rhs =>
    rw [xRen_append, ← xSubstFo_ren (ρ := χ) (σ := χ') hinvχ.left,
      xRecordsFo_ren (ρ := χ) (σ := χ') hinvχ]
    simp only [xRen_append, xRen_nil]
    rw [d.block₂_ren hinvχ, hsys, hsys₂, ← xSubstFo_ren (ρ := ω₂) (σ := ω₂') hinvω₂.left,
      xRecordsFo_ren (ρ := ω₂) (σ := ω₂') hinvω₂]
    simp only [xRen_append]
    rw [hblock₂, hμ₂, ← Assoc.dom_ren, hxs₂]
  have hΔ₂' : xRen ω₂ (xRen ρ₀ Γ₁) = xRen ρ₀ Γ₁ :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p
      (Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..) hp))
  have hΔ₂'' : xRen ω₂ (xRen ρ₀ Γ₂) = xRen ρ₀ Γ₂ :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p
      (Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_right ..) hp))
  rw [hΔ₂', hΔ₂'']

/-- **`Context-1`'s covering**, the last of the ten: the same reading as `Context-2`'s — any cut of
the system, the enumerator's record list and its hole order — with the cut of the right-hand side
replaced by the reduct's position and the constants standing at the
`z`-holes carried along — the block following the three renamings by `block₁_ren_of_fix`, which asks
the reduct's own variables to be fixed as well, and they are, being the rule's. -/
theorem mainCovered_context₁ {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {σa : Assoc S α}
    (hvars : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R₀.toRules)
    (hproper : d.Proper)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hu : unify (d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α)) []
      = .success σa)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (hμ : FoOk μ (Γ₁ ++ Γ₂))
    (hxs : ∀ p ∈ Assoc.dom σa, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ Assoc.dom σa} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsfresh : ∀ p ∈ Assoc.dom σa, p ∉ xIntro (Γ₁ ++ Γ₂))
    (hμimg : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa ∧
      q ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμvars : ∀ p ∈ Assoc.dom σa, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hdls : d.ls = lsOf d.ctx) (hdys : d.ys = ysOf d.ctx) (hdzs : d.zs = zsOf d.ctx) :
    MainCovered₁ R₀ (xFrameList Γ₁).length (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo (Assoc.dom σa) μ) := by
  intro V₀ hV₀ Δ' hren
  obtain ⟨ρ₀, σ₀, hinv₀, hfix₀, rfl⟩ := hren
  obtain ⟨l₀, r₀, κ, hq, hκ, hκinj, hleq, hreq⟩ := mem_renClosureInj_iff.mp hR
  have hrv : r₀.varFinset ⊆ l₀.varFinset := hvars _ hq
  -- the rule's own variables are fresh for the system, read at its left-hand side
  have hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp
    obtain ⟨q, hqmem, hpq⟩ := d.exists_mem_pars_of_mem_varFinset hp
    exact hqfresh q hqmem p hpq
  -- the derivation's copy, read at the system the search is at
  have hκ'ren : IsRen fun τ x => (κ τ x).subst ρ₀.toSubst := by
    intro τ x
    obtain ⟨y, hy⟩ := hκ τ x
    exact ⟨ρ₀ τ y, by simp only [hy, Term.subst_var, Ren.toSubst_apply]⟩
  have hκ'inj : InjOnVars (fun τ x => (κ τ x).subst ρ₀.toSubst) l₀ := by
    intro υ x y hx hy h
    exact hκinj υ x y hx hy (Preliminaires.Term.subst_ren_injective hinv₀.left h)
  have hκ'fresh : ∀ p ∈ (l₀.subst fun τ x => (κ τ x).subst ρ₀.toSubst).varFinset,
      p ∉ xVars (xRen ρ₀ (Γ₁ ++ Γ₂)) := by
    intro p hp
    rw [← Term.subst_subst, ← hleq, Term.varFinset_ren', Finset.mem_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact not_mem_xVars_ren hinv₀ (hlfresh w hw)
  obtain ⟨ω, ω', hinvω, hfixω, hmatchω⟩ :=
    exists_renInv_copies (Γ := xRen ρ₀ (Γ₁ ++ Γ₂)) hκ'ren hκ'inj hκ'fresh
      (isRen_ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) (injOnVars_ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀)
      (fun p hp => ruleRen_fresh (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀ hp)
  set χ : Ren S α := fun τ x => ω τ (ρ₀ τ x) with hχ
  set χ' : Ren S α := fun τ x => σ₀ τ (ω' τ x) with hχ'
  have hinvχ : RenInv χ χ' :=
    ⟨fun τ x => by change σ₀ τ (ω' τ (ω τ (ρ₀ τ x))) = x; rw [hinvω.left, hinv₀.left],
      fun τ x => by change ω τ (ρ₀ τ (σ₀ τ (ω' τ x))) = x; rw [hinv₀.right, hinvω.right]⟩
  have hΓχ : xRen χ (Γ₁ ++ Γ₂) = xRen ρ₀ (Γ₁ ++ Γ₂) := by
    rw [hχ, ← xRen_comp, xRen_eq_self_of_fix hfixω]
  have hfixχ : ∀ p ∈ V₀, χ p.1 p.2 = p.2 := fun p hp => by
    rw [hχ]
    change ω p.1 (ρ₀ p.1 p.2) = p.2
    rw [hfix₀ p hp]
    exact hfixω p (subset_xVars_xRen_of_fix hV₀ hfix₀ hp)
  -- the hole renaming the composite induces, and the two readings it preserves
  have hhinj : ∀ (τ : S.Srt) (m m' : Hole S α τ), holeRen χ τ m = holeRen χ τ m' → m = m' :=
    fun _ m m' h => Preliminaires.Term.subst_ren_injective hinvχ.left h
  have hhapp : ∀ (τ : S.Srt) (m : Hole S α τ), isApp (holeRen χ τ m) = isApp m := by
    intro τ m
    cases m with
    | var y => rfl
    | app f hf args => rfl
  have hhvar : ∀ q p : Sigma (Hole S α),
      holeVarIn (⟨q.1, holeRen χ q.1 q.2⟩ : Sigma (Hole S α)) (holeRen χ p.1 p.2)
        = holeVarIn q p.2 := by
    intro q p
    obtain ⟨υ, m⟩ := q
    cases m with
    | var y =>
      simp only [holeVarIn, holeRen, Term.subst_var, Ren.toSubst_apply, Term.varFinset_ren',
        Finset.mem_image, decide_eq_decide]
      refine ⟨fun ⟨w, hw, hwe⟩ => ?_, fun h => ⟨⟨υ, y⟩, h, rfl⟩⟩
      obtain ⟨υ', z⟩ := w
      simp only [Sigma.mk.injEq] at hwe
      obtain ⟨rfl, hwe⟩ := hwe
      obtain rfl : z = y := by
        rw [← hinvχ.left _ z, eq_of_heq hwe, hinvχ.left]
      exact hw
    | app f hf args => rfl
  -- the copy the composite produces is the enumerator's
  have hcopy : ∀ {τ : S.Srt} (t : Term S α τ), t.varFinset ⊆ l₀.varFinset →
      (t.subst κ).subst χ.toSubst = t.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    intro τ t ht
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    have h1 : ((κ p.1 p.2).subst ρ₀.toSubst).subst ω.toSubst
        = ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀ p.1 p.2 := hmatchω p.1 p.2 (ht hp)
    rw [← h1, hχ, Term.subst_subst]
    rfl
  have hlχ : l.subst χ.toSubst = l₀.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    rw [hleq]; exact hcopy l₀ (Finset.Subset.refl _)
  have hrχ : r.subst χ.toSubst = r₀.subst (ruleRen (xRen ρ₀ (Γ₁ ++ Γ₂)) l₀) := by
    rw [hreq]; exact hcopy r₀ hrv
  have htosub : ((holeRen χ).toSubst : Subst S (Hole S α) (Hole S α))
      = fun υ m => Term.var (holeRen χ υ m) := rfl
  -- the decomposition the composite produces is one the enumeration makes
  have hdmem : d.ren hinvχ ∈ decompList (l.subst χ.toSubst) := by
    refine mem_decompList _ ?_ ?_ ?_
    · rw [Decomp.ren_ls, Decomp.ren_ctx, htosub, lsOf_ren hhinj hhapp, hdls]
    · rw [Decomp.ren_ys, Decomp.ren_ctx, htosub, ysOf_ren hhinj hhapp hhvar, hdys]
    · rw [Decomp.ren_zs, Decomp.ren_ctx, htosub, zsOf_ren hhinj hhapp hhvar, hdzs]
  have hsys : xRen χ Γ₁ = xRen ρ₀ Γ₁ := by
    rw [hχ, ← xRen_comp]
    exact xRen_eq_self_of_fix fun p hp => hfixω p
      (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..) hp)
  have hsys₂ : xRen χ Γ₂ = xRen ρ₀ Γ₂ := by
    rw [hχ, ← xRen_comp]
    exact xRen_eq_self_of_fix fun p hp => hfixω p
      (xVars_mono (by rw [xRen_append]; exact List.subset_append_right ..) hp)
  have hrules'' : ∀ q ∈ (d.ren hinvχ).ls,
      XRule (xRen ρ₀ (Γ₁ ++ Γ₂)) (rcpRen χ χ' rcp q.1 q.2) (tvRen χ χ' tv q.1 q.2) := by
    intro q hq
    have h := xCtxRules_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hrules q hq
    rw [hsys, hsys₂, ← xRen_append] at h
    exact h
  have hfreshχ : ∀ q ∈ (d.ren hinvχ).ys ++ (d.ren hinvχ).zs,
      rcpRen χ χ' rcp q.1 q.2 = Term.var (ysRen χ χ' Ys q) :=
    xCtxFresh_ren hinvχ hfresh
  -- the rules at the holes are ones the enumeration chooses
  obtain ⟨cs, hcs, hlook⟩ :=
    exists_mem_choiceList (Γ := xRen ρ₀ (Γ₁ ++ Γ₂)) (rcp := rcpRen χ χ' rcp)
      (tv := tvRen χ χ' tv) (d.ren hinvχ).ls hrules''
  set Ye : (q : Sigma (Hole S α)) → α q.1 :=
    ctxYs (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ) with hYedef
  have hrcpls : ∀ q ∈ (d.ren hinvχ).ls,
      rcpOf cs Ye q.1 q.2 = rcpRen χ χ' rcp q.1 q.2 :=
    fun q hq => rcpOf_of_lookup (hlook q hq)
  have htvls : ∀ q ∈ (d.ren hinvχ).ls, tvOf cs q.1 q.2 = tvRen χ χ' tv q.1 q.2 :=
    fun q hq => tvOf_of_lookup (hlook q hq)
  -- the unifier, and the problem it answers at the renamed data
  have hmapeq : ∀ i : ι,
      ((d.ren hinvχ).ls.map fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α))
        = (d.ren hinvχ).ls.map fun q => (⟨q.1, tvRen χ χ' tv q.1 q.2 i, q.2⟩ : Rule S α) :=
    fun i => List.map_congr_left fun q hq => by rw [htvls q hq]
  have hmgu' : ∀ i : ι, Mgu (rcRen χ χ' μ) ((d.ren hinvχ).ls.map
      fun q => (⟨q.1, tvOf cs q.1 q.2 i, q.2⟩ : Rule S α)) := by
    intro i
    rw [hmapeq i, eqs_ren_of_decomp hinvχ d tv i]
    exact Mgu.ren hinvχ (hmgu i)
  have hmapeq' : ∀ i : ι,
      ((d.ren hinvχ).ls.map fun q => (⟨q.1, q.2, tvOf cs q.1 q.2 i⟩ : Rule S α))
        = (d.ren hinvχ).ls.map fun q => (⟨q.1, q.2, tvRen χ χ' tv q.1 q.2 i⟩ : Rule S α) :=
    fun i => List.map_congr_left fun q hq => by rw [htvls q hq]
  have hu' : unify (ctxMatch cs (d.ren hinvχ).ls) [] = .success (Assoc.ren χ σa) := by
    rw [ctxMatch, hmapeq' (default : ι), eqs_ren_of_decomp' hinvχ d tv (default : ι),
      show ([] : Assoc S α) = Assoc.ren χ [] from rfl]
    change unify (eqnsRen χ (d.ls.map fun q =>
      (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α))) (Assoc.ren χ [])
        = Answer.success (Assoc.ren χ σa)
    rw [unify_ren hinvχ.left, hu]
    rfl
  -- the records the renamed unifier keeps
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren χ σa) ↔
      ∃ w ∈ Assoc.dom σa, p = (⟨w.1, χ w.1 w.2⟩ : Sigma α) := by
    intro p
    rw [Assoc.dom_ren, List.mem_map]
    exact ⟨fun ⟨w, hw, hwe⟩ => ⟨w, hw, hwe.symm⟩, fun ⟨w, hw, hwe⟩ => ⟨w, hw, hwe.symm⟩⟩
  have himgvars : ∀ p w : Sigma α,
      w ∈ (rcRen χ χ' μ p.1 (χ p.1 p.2)).varFinset →
      ∃ z : Sigma α, z ∈ (μ p.1 p.2).varFinset ∧ w = ⟨z.1, χ z.1 z.2⟩ := by
    intro p w hw
    rw [rcRen_ren (ρ := χ) (σ := χ') hinvχ.left, ← Finset.mem_coe, Term.varFinset_ren] at hw
    obtain ⟨z, hz, hze⟩ := hw
    exact ⟨z, Finset.mem_coe.mp hz, hze.symm⟩
  have hsupp' : ∀ p : Sigma α, p ∉ Assoc.dom (Assoc.ren χ σa) →
      rcRen χ χ' μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    obtain ⟨τ', y⟩ := p
    rw [rcRen, hsupp _ (fun hcc => hp ((hmemdom _).mpr ⟨⟨τ', χ' τ' y⟩, hcc, by
      simp only [hinvχ.right]⟩)), Term.subst_var, Ren.toSubst_apply, hinvχ.right]
  have himgdom' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, w ∉ Assoc.dom (Assoc.ren χ σa) := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z', hz', rfl⟩ := himgvars z w hw
    intro hcc
    obtain ⟨z'', hz'', hze⟩ := (hmemdom _).mp hcc
    have heq : z'' = z' := Ren.sigma_injective hinvχ.injective hze.symm
    rw [heq] at hz''
    exact (hμimg z hz z' hz').1 hz''
  -- and the rest of the premises, each by its own transport
  have hleg'' : ∀ q ∈ (d.ren hinvχ).ls,
      XRecipeOpen (xRen ρ₀ Γ₁) (rcpOf cs Ye q.1 q.2) := by
    intro q hq
    rw [hrcpls q hq]
    have h := xCtxLeg_ren (Γ₁ := Γ₁) hinvχ hleg q hq
    rwa [hsys] at h
  have hcovls'' : ∀ q ∈ (d.ren hinvχ).ls,
      Val.vars (tvOf cs q.1 q.2) ⊆ xCovered (xRen ρ₀ Γ₁) := by
    intro q hq
    rw [htvls q hq]
    have h := xCtxCovls_ren (Γ₁ := Γ₁) hinvχ hcovls q hq
    rwa [hsys] at h
  have hxsfresh'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      p ∉ xIntro (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := (hmemdom p).mp hp
    have h := xCtxXsfresh_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) (xs := Assoc.dom σa) hinvχ hxsfresh
      (⟨w.1, χ w.1 w.2⟩ : Sigma α) (List.mem_map_of_mem hw)
    rwa [hsys, hsys₂] at h
  have himgsol'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, w ∉ xSolved (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    obtain ⟨z', hz', rfl⟩ := himgvars z w hw
    have h := not_mem_xSolved_ren hinvχ (hμimg z hz z' hz').2
    rw [hΓχ] at h
    rw [← xRen_append]
    exact h
  have hqfo'' : ∀ q ∈ (d.ren hinvχ).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xSolved (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro q hq p hp
    have h := xCtxQfo_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hqfo q hq p hp
    rwa [hsys, hsys₂] at h
  have hqfresh'' : ∀ q ∈ (d.ren hinvχ).pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xVars (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    intro q hq p hp
    have h := xCtxQfresh_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hqfresh q hq p hp
    rwa [hsys, hsys₂] at h
  have hμ'' : FoOk (rcRen χ χ' μ) (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) := by
    rw [← xRen_append]
    have h := foOk_ren (ρ := χ) (σ := χ') hinvχ.left hμ
    rwa [hΓχ] at h
  have hμfix'' : ctxMatches (ctxMatch cs (d.ren hinvχ).ls) = true →
      ∀ p ∈ xVars (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂), rcRen χ χ' μ p.1 p.2 = Term.var p.2 := by
    intro hm p hp
    have hν : ∃ ν : Subst S α α, ∀ q ∈ (d.ren hinvχ).ls,
        (q.2).subst ν = tvRen χ χ' tv q.1 q.2 (default : ι) := by
      rw [ctxMatches, Option.isSome_iff_exists] at hm
      obtain ⟨σm, hσm⟩ := hm
      refine ⟨Assoc.toSubst σm, fun q hq => ?_⟩
      have h := matchEqns_sound _ _ _ _ hσm
        (⟨q.1, q.2, tvOf cs q.1 q.2 (default : ι)⟩ : Rule S α)
        (by rw [ctxMatch]; exact List.mem_map_of_mem hq)
      rwa [htvls q hq] at h
    refine xCtxMufix_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) hinvχ hμfix (default : ι) hν p ?_
    rw [hsys, hsys₂]
    exact hp
  -- what the second renaming has to fix: the system's variables and the holes' own
  have hxs'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), ∃ q ∈ (d.ren hinvχ).ls,
      p ∈ Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := (hmemdom p).mp hp
    exact xCtxXs_ren (xs := Assoc.dom σa) hinvχ hxs _ (List.mem_map_of_mem hw)
  have hμvars'' : ∀ p ∈ Assoc.dom (Assoc.ren χ σa),
      ∀ w ∈ (rcRen χ χ' μ p.1 p.2).varFinset, ∃ q ∈ (d.ren hinvχ).ls,
      w ∈ Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp w hw
    obtain ⟨z, hz, rfl⟩ := (hmemdom p).mp hp
    exact xCtxMuvars_ren (xs := Assoc.dom σa) hinvχ hμvars _ (List.mem_map_of_mem hz) w hw
  set V : Set (Sigma α) := xVars (xRen ρ₀ (Γ₁ ++ Γ₂)) ∪
    ⋃ q ∈ (d.ren hinvχ).pars, (↑(q.2).varFinset : Set (Sigma α)) with hVdef
  have hinV : ∀ q ∈ (d.ren hinvχ).ls,
      Val.vars (tvRen χ χ' tv q.1 q.2) ∪ ↑(q.2).varFinset ⊆ V := by
    intro q hq p hp
    rcases hp with hp | hp
    · have h := hcovls'' q hq
      rw [htvls q hq] at h
      exact Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..)
        (mem_xVars_of_mem_xCovered (h hp)))
    · exact Or.inr (Set.mem_biUnion
        (List.mem_append_left _ (List.mem_append_left _ hq)) hp)
  have hdomV : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), p ∈ V := fun p hp => by
    obtain ⟨q, hq, hmem⟩ := hxs'' p hp
    exact hinV q hq hmem
  -- the renaming between the two families of names the block binds
  obtain ⟨ω₂, ω₂', hinvω₂, hfixω₂, hmatchω₂⟩ :=
    exists_renInv_match ((d.ren hinvχ).ys ++ (d.ren hinvχ).zs).toFinset (fun q => q.1)
      (fun q => ysRen χ χ' Ys q)
      (fun q => Ye q) V
      (by
        intro b hb c hc hbc
        exact xCtxYinj_ren hinvχ hYinj b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) hbc)
      (by
        intro b hb c hc hbc
        rw [hYedef] at hbc
        exact ctxYs_inj (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ)
          (List.mem_toFinset.mp hb) (List.mem_toFinset.mp hc) hbc)
      (by
        intro b hb hbV
        refine xCtxYnew_ren (Γ₁ := Γ₁) (Γ₂ := Γ₂) (xs := Assoc.dom σa) hinvχ hYnew b
          (List.mem_toFinset.mp hb) ?_
        rcases hbV with hbV | hbV
        · refine Or.inl (Or.inl ?_)
          rw [hsys, hsys₂, ← xRen_append]
          exact hbV
        · exact Or.inr hbV)
      (by
        intro b hb hbV
        refine ctxYs_notMem (xRen ρ₀ Γ₁ ++ xRen ρ₀ Γ₂) (Assoc.ren χ σa) (d.ren hinvχ) b ?_
        rcases hbV with hbV | hbV
        · refine mem_ctxForbid_of_mem_xVars ?_
          rw [← hYedef, ← xRen_append]
          exact hbV
        · obtain ⟨q, hq, hp⟩ := Set.mem_iUnion₂.mp hbV
          refine mem_ctxForbid_of_mem_vars hq ?_
          rw [← hYedef]
          exact Finset.mem_coe.mp hp)
  rw [hYedef] at hleg'' hrcpls hmatchω₂
  -- the reduct's position, the two recipes and the constants at the `z`-holes travel too
  have hr' : (∃ q ∈ (d.ren hinvχ).ls, (⟨τ₀, r.subst χ.toSubst⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r.subst χ.toSubst⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := by
    obtain ⟨q₀, hq₀, hsub, hne⟩ := hr
    refine ⟨⟨q₀.1, holeRen χ q₀.1 q₀.2⟩, ?_, ?_, ?_⟩
    · rw [Decomp.ren_ls]
      exact List.mem_map_of_mem hq₀
    · exact mem_subterms_subst_of_mem χ.toSubst hsub
    · intro hc
      simp only [Sigma.mk.injEq] at hc
      obtain ⟨rfl, hh⟩ := hc
      refine hne ?_
      rw [Sigma.mk.injEq]
      exact ⟨rfl, heq_of_eq
        (Preliminaires.Term.subst_ren_injective hinvχ.left (eq_of_heq hh))⟩
  have hsame' : ∀ q ∈ (d.ren hinvχ).ls ++ (d.ren hinvχ).ys,
      rcpRen χ χ' rcp' q.1 q.2 = rcpRen χ χ' rcp q.1 q.2 := by
    intro q hq
    rw [Decomp.ren_ls, Decomp.ren_ys, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [rcpRen_ren hinvχ, rcpRen_ren hinvχ, hsame q₀ hq₀]
  have hzpub' : ∀ q ∈ (d.ren hinvχ).zs, PubTerm (rcpRen χ χ' rcp' q.1 q.2) ∧
      rcpRen χ χ' rcp' q.1 q.2 = cstTerm S α q.1 := by
    intro q hq
    rw [Decomp.ren_zs] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    obtain ⟨hpub, hcst⟩ := hzpub q₀ hq₀
    rw [hcst] at hpub
    rw [rcpRen_ren hinvχ, hcst, cstTerm_subst]
    exact ⟨hpub, rfl⟩
  -- the enumerator makes the step at the renamed datum, at the renamed cut
  obtain ⟨it, hmem⟩ := exists_mem_stepContext₁Data_of_mem_context₁At'
    (p := (⟨τ₀, l₀, r₀⟩ : Rule S α)) (xRen_append ρ₀ Γ₁ Γ₂) (zone_xRen hinv₀ hzone) hq hlχ hdmem
    (mem_choiceListU_of_unify
      (List.nodup_append.mp (List.nodup_append.mp (d.ren hinvχ).nodup).1).1 hcs
      (by rw [hu']; simp)) (by
      rw [← hrχ]
      exact context₁At_complete (d.ren hinvχ) hu' hmgu' hsupp' himgdom'
        (Decomp.proper_ren hinvχ hproper) hr' hzpub' hleg'' hcovls'' hxsfresh'' himgsol''
        hqfo'' hqfresh'' hμ'' hμfix'')
  refine ⟨xRen ρ₀ Γ₁, it, _, hmem, by rw [xFrameList_xRen, xRen, List.length_map], ?_⟩
  -- the unifier and its records are untouched by the second renaming
  have hμ₂ : rcRen ω₂ ω₂' (rcRen χ χ' μ) = rcRen χ χ' μ := by
    refine rcRen_eq_self_of_fix hinvω₂ (V := V) (fun p hpm => ?_) (fun p hp w hw => ?_) hfixω₂
    · by_contra hcV
      exact hpm (hsupp' p fun hdom => hcV (hdomV p hdom))
    · by_cases hdom : p ∈ Assoc.dom (Assoc.ren χ σa)
      · obtain ⟨q, hqls, hmem'⟩ := hμvars'' p hdom w hw
        exact hinV q hqls hmem'
      · rw [hsupp' p hdom, Term.varFinset_var, Finset.mem_singleton] at hw
        exact hw ▸ hp
  have hdom₂ : ∀ p ∈ Assoc.dom (Assoc.ren χ σa), (⟨p.1, ω₂ p.1 p.2⟩ : Sigma α) = p :=
    fun p hp => by rw [hfixω₂ p (hdomV p hp)]
  have hxs₂ : (Assoc.dom (Assoc.ren χ σa)).map
      (fun p : Sigma α => (⟨p.1, ω₂ p.1 p.2⟩ : Sigma α)) = Assoc.dom (Assoc.ren χ σa) := by
    rw [List.map_congr_left hdom₂]
    simp
  have hΔ₂ : xRen ω₂ (xRen ρ₀ (Γ₁ ++ Γ₂)) = xRen ρ₀ (Γ₁ ++ Γ₂) :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p (Or.inl hp)
  -- the holes' variables are fixed, and the reduct's are among them
  have hholes₂ : ∀ q ∈ (d.ren hinvχ).pars, ∀ p ∈ (q.2).varFinset, ω₂ p.1 p.2 = p.2 :=
    fun q hq p hp => hfixω₂ p (Or.inr (Set.mem_biUnion hq hp))
  have hrvars₂ : ∀ p ∈ (r.subst χ.toSubst).varFinset, ω₂ p.1 p.2 = p.2 := by
    intro p hp
    rw [hrχ, Term.varFinset_subst] at hp
    obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.mp hp
    have hwl : w ∈ l₀.varFinset := hrv hw
    have hmem' : p ∈ (l.subst χ.toSubst).varFinset := by
      rw [hlχ, Term.varFinset_subst]
      exact Finset.mem_biUnion.mpr ⟨w, hwl, hpw⟩
    obtain ⟨q, hq, hpq⟩ := (d.ren hinvχ).exists_mem_pars_of_mem_varFinset hmem'
    exact hholes₂ q hq p hpq
  -- the recipe the block offers at each hole, and the one that closes it off
  have hrcp₁ : ∀ q ∈ (d.ren hinvχ).pars,
      (rcpRen χ χ' rcp q.1 q.2).subst ω₂.toSubst = rcpOf cs Ye q.1 q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq' | hq'
    · rcases List.mem_append.mp hq' with hq'' | hq''
      · rw [hrcpls q hq'']
        refine Term.subst_eq_self_of_eq_var fun p hp => ?_
        rw [Ren.toSubst_apply,
          hfixω₂ p (Or.inl (mem_xVars_of_mem_recipeVars (hrules'' q hq'')
            (Finset.mem_coe.mpr hp)))]
      · rw [hfreshχ q (List.mem_append_left _ hq''), Term.subst_var, Ren.toSubst_apply,
          hmatchω₂ q (List.mem_toFinset.mpr (List.mem_append_left _ hq''))]
        exact (rcpOf_var hcs _ (fun hc =>
          not_mem_ls (d.ren hinvχ) (List.mem_append_left _ hq'') hc)).symm
    · rw [hfreshχ q (List.mem_append_right _ hq'), Term.subst_var, Ren.toSubst_apply,
        hmatchω₂ q (List.mem_toFinset.mpr (List.mem_append_right _ hq'))]
      exact (rcpOf_var hcs _ (fun hc =>
        not_mem_ls (d.ren hinvχ) (List.mem_append_right _ hq') hc)).symm
  have hrcp₂ : ∀ q ∈ (d.ren hinvχ).pars,
      (rcpRen χ χ' rcp' q.1 q.2).subst ω₂.toSubst
        = rcpOf' cs Ye (d.ren hinvχ).zs q.1 q.2 := by
    intro q hq
    rcases List.mem_append.mp hq with hq' | hq'
    · rw [hsame' q hq', rcpOf'_of_not_mem (not_mem_zs (d.ren hinvχ) hq')]
      exact hrcp₁ q (List.mem_append_left _ hq')
    · rw [(hzpub' q hq').2, cstTerm_subst, rcpOf'_of_mem hq']
  have hblock₁ : xRen ω₂ ((d.ren hinvχ).block₁ (ι := ι) (ysRen χ χ' Ys) (rcpRen χ χ' rcp)
        (rcpRen χ χ' rcp') (r.subst χ.toSubst))
      = (d.ren hinvχ).block₁ (ι := ι) Ye (rcpOf cs Ye) (rcpOf' cs Ye (d.ren hinvχ).zs)
        (r.subst χ.toSubst) :=
    block₁_ren_of_fix (d.ren hinvχ) (fun q hq => hmatchω₂ q (List.mem_toFinset.mpr hq))
      hholes₂ hrvars₂ hrcp₁ hrcp₂
  -- so the two renamings take the step's conclusion to the enumerator's
  rw [hYedef] at hblock₁
  refine XRenEq.trans (xRenEq_xRen_of_fix hinvχ hfixχ _) ⟨ω₂, ω₂', hinvω₂, fun p hp =>
    hfixω₂ p (Or.inl (subset_xVars_xRen_of_fix hV₀ hfix₀ hp)), ?_⟩
  conv_rhs =>
    rw [xRen_append, ← xSubstFo_ren (ρ := χ) (σ := χ') hinvχ.left,
      xRecordsFo_ren (ρ := χ) (σ := χ') hinvχ]
    simp only [xRen_append, xRen_nil]
    rw [d.block₁_ren hinvχ, hsys, hsys₂, ← xSubstFo_ren (ρ := ω₂) (σ := ω₂') hinvω₂.left,
      xRecordsFo_ren (ρ := ω₂) (σ := ω₂') hinvω₂]
    simp only [xRen_append]
    rw [hblock₁, hμ₂, ← Assoc.dom_ren, hxs₂]
  have hΔ₂' : xRen ω₂ (xRen ρ₀ Γ₁) = xRen ρ₀ Γ₁ :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p
      (Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_left ..) hp))
  have hΔ₂'' : xRen ω₂ (xRen ρ₀ Γ₂) = xRen ρ₀ Γ₂ :=
    xRen_eq_self_of_fix fun p hp => hfixω₂ p
      (Or.inl (xVars_mono (by rw [xRen_append]; exact List.subset_append_right ..) hp))
  rw [hΔ₂', hΔ₂'']

end CoveredImitate

end Covered

section Phase

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **One phase is enumerated**, from any renaming of the system it starts at. -/
theorem phaseReach_complete {R₀ : RuleList S α}
    {Δ Θ Λ₁ Λ : XSystem S α ι} (hpres : XPreResolved Δ)
    (hcov : MainCovered R₀ Δ Θ) (hrun : XPreEnum Θ Λ₁)
    (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) {Δ' : XSystem S α ι}
    (hΔ : XRenEq ∅ Δ Δ') :
    ∃ depth, ∃ Λ' ∈ phaseReach depth R₀ Δ', XRenEq ∅ Λ Λ' := by
  -- the enumerator covers the main step at the renamed system
  obtain ⟨Θ', hΘ', hΘren⟩ := hcov ∅ (Set.empty_subset _) Δ' hΔ
  -- then the pre-resolution run, and the system it ends at is pre-resolved there too
  obtain ⟨n, Λ₁', hmem₁, hΛ₁⟩ := preReach_complete hrun hΘren
  obtain ⟨ρ₁, σ₁, hinv₁, -, rfl⟩ := hΛ₁
  have hres' : XPreResolved (xRen ρ₁ Λ₁) := xPreResolved_ren hinv₁.injective hres
  -- and the closing run of `Discard`, which is enumerated on the nose
  obtain ⟨m, hmem₂⟩ := discardReach_complete (xDiscardStar_ren hinv₁ hdisc)
  refine ⟨max n m, xRen ρ₁ Λ, ?_, xRenEq_xRen hinv₁ Λ⟩
  rw [phaseReach]
  split
  case isFalse hc =>
    obtain ⟨ρ, σ, hinv, -, rfl⟩ := hΔ
    exact absurd (test_of_preResolved (xPreResolved_ren hinv.injective hpres)) hc
  case isTrue =>
    refine List.mem_flatMap.mpr ⟨Θ', hΘ', List.mem_flatMap.mpr
      ⟨xRen ρ₁ Λ₁, preReach_mono_le (Nat.le_max_left n m) hmem₁, ?_⟩⟩
    split
    case isFalse hc => exact absurd (test_of_preResolved hres') hc
    case isTrue => exact discardReach_mono_le (Nat.le_max_right n m) hmem₂


end Phase

section PhaseMono

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- A phase at one depth is a phase at any greater one. -/
theorem phaseReach_mono_depth {n m : Nat} {R₀ : RuleList S α} (hnm : n ≤ m)
    {Δ Λ : XSystem S α ι} (h : Λ ∈ phaseReach n R₀ Δ) :
    Λ ∈ phaseReach m R₀ Δ := by
  rw [phaseReach] at h ⊢
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hok =>
    split
    case isFalse hc => exact absurd hok hc
    case isTrue =>
      obtain ⟨Θ, hΘ, h⟩ := List.mem_flatMap.mp h
      obtain ⟨Λ₁, hΛ₁, h⟩ := List.mem_flatMap.mp h
      refine List.mem_flatMap.mpr ⟨Θ, hΘ, List.mem_flatMap.mpr
        ⟨Λ₁, preReach_mono_le hnm hΛ₁, ?_⟩⟩
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpre =>
        split
        case isFalse hc => exact absurd hpre hc
        case isTrue => exact discardReach_mono_le hnm h

/-- And a derivation of so many phases at one depth is one at any greater depth. -/
theorem stdReach_mono_depth {n m : Nat} {R₀ : RuleList S α} (hnm : n ≤ m) :
    ∀ (phases : Nat) {Γ Λ : XSystem S α ι}, Λ ∈ stdReach n R₀ phases Γ →
    Λ ∈ stdReach m R₀ phases Γ
  | 0, Γ, Λ, h => by
    rw [stdReach] at h ⊢
    exact discardReach_mono_le hnm h
  | k + 1, Γ, Λ, h => by
    rw [stdReach, List.mem_flatMap] at h ⊢
    obtain ⟨Δ, hΔ, h⟩ := h
    refine ⟨Δ, stdReach_mono_depth hnm k hΔ, ?_⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (phaseReach_mono_depth hnm h)

end PhaseMono

section Derivation

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **A standard derivation the enumerators make is enumerated**, up to a renaming of the system it
ends at: at its own number of phases, and at a depth its runs fit in. There is no hypothesis beyond
the derivation itself — in particular nothing about the one rule that answers `none`, the search's
guard where a phase starts being pre-resolvedness alone
(`stepFail_eq_false_of_preResolved`). -/
theorem stdReach_complete {E : Rules S α} {R₀ : RuleList S α} :
    ∀ {Γ Λ : XSystem S α ι}, XStdEnum E R₀ Γ Λ →
    ∀ {Γ' : XSystem S α ι}, XRenEq ∅ Γ Γ' →
    ∃ depth phases, ∃ Λ' ∈ stdReach depth R₀ phases Γ', XRenEq ∅ Λ Λ' := by
  intro Γ Λ h
  induction h with
  | start hdisc =>
    intro Γ' hren
    obtain ⟨ρ, σ, hinv, -, rfl⟩ := hren
    obtain ⟨n, hmem⟩ := discardReach_complete (xDiscardStar_ren hinv hdisc)
    exact ⟨n, 0, xRen ρ _, by rw [stdReach]; exact hmem, xRenEq_xRen hinv _⟩
  | phase hstd hpres hstep hcovm hrun hres hdisc ih =>
    intro Γ' hren
    obtain ⟨depth₀, phases₀, Δ', hmemΔ, hΔ⟩ := ih hren
    obtain ⟨depth₁, Λ', hmemΛ, hΛ⟩ :=
      phaseReach_complete hpres.pre hcovm.toCovered hrun.toPreEnum hres hdisc hΔ
    refine ⟨max depth₀ depth₁, phases₀ + 1, Λ', ?_, hΛ⟩
    rw [stdReach]
    refine List.mem_flatMap.mpr
      ⟨Δ', stdReach_mono_depth (Nat.le_max_left depth₀ depth₁) phases₀ hmemΔ, ?_⟩
    exact List.mem_cons_of_mem _ (phaseReach_mono_depth (Nat.le_max_right depth₀ depth₁) hmemΛ)
  | phaseCtx₁ hstd hpres hstep hcovm _ hrun hres hdisc ih =>
    intro Γ' hren
    obtain ⟨depth₀, phases₀, Δ', hmemΔ, hΔ⟩ := ih hren
    obtain ⟨depth₁, Λ', hmemΛ, hΛ⟩ :=
      phaseReach_complete hpres.pre hcovm.toCovered hrun.toPreEnum hres hdisc.toStar hΔ
    refine ⟨max depth₀ depth₁, phases₀ + 1, Λ', ?_, hΛ⟩
    rw [stdReach]
    refine List.mem_flatMap.mpr
      ⟨Δ', stdReach_mono_depth (Nat.le_max_left depth₀ depth₁) phases₀ hmemΔ, ?_⟩
    exact List.mem_cons_of_mem _ (phaseReach_mono_depth (Nat.le_max_right depth₀ depth₁) hmemΛ)

end Derivation

/-! ### And the verdict's test survives a renaming

The search enumerates a derivation only **up to a renaming** — a rule's fresh copy is minted from
the deterministic supply rather than from the one the derivation chose — so what the search tests is
a renamed copy of the resolved system, and completeness needs the test to pass there. It does: the
oracle commutes with an invertible renaming step for step (`normalise_ren`), so it answers the same,
and the other three clauses are syntactic readings a renaming carries. The condition is the one
`Compute/Rewrite.lean` names, a rule's right side mentioning no variable its left side does not.
-/

section VerdictRen

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Subsingleton ι]
  [Inhabited ι] {ρ σ : Ren S α}

/-- The normality clause survives a renaming. -/
theorem normTest_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : RuleList S α}
    (hvars : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ : XSystem S α ι}
    (h : normTest R Γ = true) : normTest R (xRen ρ Γ) = true := by
  rw [normTest, List.all_eq_true] at h
  refine List.all_eq_true.mpr fun jt hjt => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  have hf := h it hit
  cases it with
  | norm t =>
    have ht : (step? R (t default)).isNone = true := hf
    rw [Option.isNone_iff_eq_none] at ht
    change (step? R ((Val.isubst (diag ρ.toSubst) t) default)).isNone = true
    rw [isubst_diag_eq ρ.toSubst t default default,
      show (ρ.toSubst : Subst S α α) = fun υ y => Term.var (ρ υ y) from rfl,
      step?_ren hinv hvars, ht, Option.map_none]
    rfl
  | _ => rfl

/-- And so does the disequalities' clause. -/
theorem neqTest_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {E : RuleList S α}
    (hvars : ∀ p ∈ E, p.rhs.varFinset ⊆ p.lhs.varFinset) {hsub : SubtermProperty E.toRules} :
    ∀ Γ : XSystem S α ι, neqTest E hsub (xRen ρ Γ) = neqTest E hsub Γ
  | [] => rfl
  | it :: rest => by
    cases it with
    | neq u v =>
      have hc : convDec E hsub ((Val.isubst (diag ρ.toSubst) u) default)
          ((Val.isubst (diag ρ.toSubst) v) default) = convDec E hsub (u default) (v default) := by
        rw [isubst_diag_eq ρ.toSubst u default default, isubst_diag_eq ρ.toSubst v default default,
          show (ρ.toSubst : Subst S α α) = fun υ y => Term.var (ρ υ y) from rfl,
          convDec_ren hinv hvars]
      change (!convDec E hsub ((Val.isubst (diag ρ.toSubst) u) default)
          ((Val.isubst (diag ρ.toSubst) v) default) && neqTest E hsub (xRen ρ rest))
        = (!convDec E hsub (u default) (v default) && neqTest E hsub rest)
      rw [hc, neqTest_ren hinv hvars rest]
    | _ => exact neqTest_ren hinv hvars rest

end VerdictRen

section VerdictRenTest

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Subsingleton ι]
  [Inhabited ι] [Fintype ι] {ρ σ : Ren S α}

/-- **So a renamed copy of a system the verdict holds of passes the test too** — which is what the
search needs of the system its enumeration reaches. -/
theorem resolvedTest_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x)
    {E R : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hvarsE : ∀ p ∈ E, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hvarsR : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ : XSystem S α ι}
    (h : resolvedTest E R hsub Γ = true) : resolvedTest E R hsub (xRen ρ Γ) = true := by
  rw [resolvedTest, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hpre, hnoeq⟩, hnorm⟩, hneq⟩ := h
  refine ⟨⟨⟨test_of_preResolved (xPreResolved_ren
    (fun τ x y hxy => by rw [← hinv τ x, ← hinv τ y, hxy]) (preResolved_of_test hpre)), ?_⟩,
    normTest_ren hinv hvarsR hnorm⟩, by rw [neqTest_ren hinv hvarsE Γ]; exact hneq⟩
  rw [List.all_eq_true] at hnoeq
  refine List.all_eq_true.mpr fun jt hjt => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  have hf := hnoeq it hit
  cases it with
  | eq u v => exact absurd hf (by simp [isEqTest])
  | _ => rfl

end VerdictRenTest

/-! ## The search

With the derivation enumerated and the verdict's test complete, the search answers: the two are
composed here, and what is left in the hypotheses is a derivation the enumerators make and the
chapter's own conditions on `ℛ`.
-/

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **Completeness of the search**: if a standard derivation *the enumerators make* reaches a
resolved system, the search finds one — at the derivation's own number of phases and a depth its
runs fit in.

The coverings are layer 3's obligations, carried one per step by `XStdEnum`, and
`stdReach_complete` is where they are spent. What is asked of the endpoint is that the verdict's
test pass **there**: the search tests a renamed copy of it, and `resolvedTest_ren` carries the test
over. The condition on the rules is that one's — a rule's right side mentioning no variable its left
side does not, which `Compute/Rewrite.lean` explains is what `Terminating ℛ` already gives. There
is no fuel anywhere: `depth` and `phases` are the only bounds, and a resolved endpoint passes the
test outright (`test_of_resolved`). -/
theorem search_complete {E R₀ : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hvarsE : ∀ p ∈ E, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {Γ Λ : XSystem S α ι} (hstd : XStdEnum E.toRules R₀ Γ Λ)
    (htest : resolvedTest E R₀ hsub Λ = true) :
    ∃ depth phases, search depth phases E R₀ hsub Γ = true := by
  obtain ⟨depth, phases, Λ', hmem, hΛ⟩ :=
    stdReach_complete hstd (XRenEq.refl ∅ Γ)
  obtain ⟨ρ, σ, hinv, -, rfl⟩ := hΛ
  refine ⟨depth, phases, ?_⟩
  rw [search, List.any_eq_true]
  exact ⟨xRen ρ Λ, hmem, resolvedTest_ren hinv.left hvarsE hvarsR htest⟩

end Search


/-! ## And what is left

`stdReach_complete` says it exactly: the search's completeness **is** that the derivation be one
the enumerators make (`XStdEnum`). All ten rules' coverings are theorems — the ledger above says at
what datum each is read — so what is left is the *construction*: that §4.4's derivation can be run
making the two choices the enumerators fix, the record list every rule that unifies keeps and the
order a decomposition lists each group of holes in.

`Compute/Enum.lean` is that re-run, rule by rule, and **all five of the main steps are done**:
`Constrain` and `Narrowing` record the unifier §2.2's algorithm computes
(`exists_unify_of_isubst_eq`), `Relate` needs nothing,
inventing no list, and the two `Context` rules record both the unifier (`exists_unify_context_fix`,
which carries `hμfix` besides because the problem is read at the orientation that makes §2.2's
answer the oriented one) and the decomposition (`exists_context_data_canon`).

The pre-resolution **run** between two main steps is covered as well: what a step reports
travels through the dispatch as one bundle (`PreCovSpec`), and `preCovSpec_enum` is that bundle at
the enumerators' data. So every one of the six rules that unify records §2.2's own answer, and what
is left is the assembly — §4.4's phase recursion wants a `Std` predicate as the pre-resolution
lemmas now want a `Cov`.

**And the obligation is at the derivation, not at every step the rules allow, because the latter is
false.** A rule that unifies records the variables its unifier moves as a *list*, and the rule pins
that list's elements — §4.1's convention that the unifier's images avoid its support forces them to
be exactly the support — but not its **order**: the same step is allowed with the records in any
order, the enumerator makes one, and two orders are not renamings of one another as soon as two
records carry distinct closed images, a renaming moving variables and not symbols. So what the chain
ends at is that a standard derivation to a resolved system can be *replaced* by one the enumerators
make — which carries the per-rule coverings and, besides them, the choice of that order.

One more thing stands between this and a *decision procedure*: the bound at which a negative answer
means *unsatisfiable*. That is §4.5's termination, whose measure is `Set.ncard`-valued and so needs
its `Finset.card` twin before the search can recurse on it instead of on `depth` and `phases`.

Two things that stood here are gone, one proved and one deleted.

* The **fuel** had to be reconciled: the test needs enough of it and the search tests a renamed
  copy of the derivation's endpoint. It is reconciled, because the oracle *commutes* with an
  invertible renaming of the variables step for step (`normalise_ren`, over `step?_ren`), so the
  test passes at the renamed copy the search reaches exactly when it passes at the system the
  derivation ends at, at the same
  fuel (`resolvedTest?_ren`) — and `resolvedTest?_mono` then makes the fuel a bound like `depth` and
  `phases` rather than an agreement to be arranged. The price is one condition on the rules, that a
  right side mention no variable its left side does not; the thesis never states it because
  `Terminating ℛ` already gives it, and a tool can check it.
* The search's **pruning** had to discard nothing a derivation passes through. It discarded a system
  `Fail` fires at, and at a *pre-resolved* system `Fail` cannot fire — its premise asks a right-hand
  side to be an application and pre-resolvedness asks every right-hand side to be a variable
  (`stepFail_eq_false_of_preResolved`). So the test was dead code where it stood, and removing it
  discharged the obligation outright.
-/

end Compute
