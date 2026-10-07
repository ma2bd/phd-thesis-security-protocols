import Compute.Steps
import Compute.Search
import Procedure.TermPrinc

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

/-! ## The pre-resolution run

Its steps are `Coalesce`, `Imitate` and `Project`, and one of the three invents names — so the run's
completeness carries a **renaming**, and what makes the induction compose is that the rules *replay*
under one (`xStep_ren`): given the run's start up to a renaming, each step is a step at the renamed
system, the enumerator covers that one, and the two renamings compose. What the covering of a single
step has to say is named here rather than assumed of each rule, so that the assembly and the rules'
own proofs read apart.
-/

section PreRun

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **What a pre-resolution step's covering says**: every step the rules allow is one the
enumerator makes, up to an invertible renaming of the whole system. -/
def PreCovering (fuel : Nat) : Prop :=
  ∀ Δ Θ : XSystem S α ι, XStep Δ (some Θ) → ∃ Θ' ∈ preSteps fuel Δ, XRenEq ∅ Θ Θ'

/-- A run of length zero is in every run. -/
theorem self_mem_preReach : ∀ (fuel n : Nat) (Γ : XSystem S α ι), Γ ∈ preReach fuel n Γ
  | _, 0, Γ => by rw [preReach]; exact List.mem_singleton_self Γ
  | _, _ + 1, Γ => by rw [preReach]; exact List.mem_cons_self ..

/-- And one step more is one level more. -/
theorem mem_preReach_succ (fuel : Nat) : ∀ (n : Nat) {Γ Δ Θ : XSystem S α ι},
    Δ ∈ preReach fuel n Γ → Θ ∈ preSteps fuel Δ → Θ ∈ preReach fuel (n + 1) Γ
  | 0, Γ, Δ, Θ, hΔ, hΘ => by
    rw [preReach, List.mem_singleton] at hΔ
    subst hΔ
    rw [preReach]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, self_mem_preReach fuel 0 Θ⟩)
  | n + 1, Γ, Δ, Θ, hΔ, hΘ => by
    rw [preReach, List.mem_cons] at hΔ
    rcases hΔ with rfl | hΔ
    · rw [preReach]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨Θ, hΘ, self_mem_preReach fuel (n + 1) Θ⟩)
    · obtain ⟨Θ', hΘ', hmem⟩ := List.mem_flatMap.mp hΔ
      rw [preReach]
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨Θ', hΘ', mem_preReach_succ fuel n hmem hΘ⟩)

/-- A run of `n` pre-resolution steps is one of `m ≥ n`. -/
theorem preReach_mono (fuel : Nat) : ∀ (n : Nat) {Γ Λ : XSystem S α ι},
    Λ ∈ preReach fuel n Γ → Λ ∈ preReach fuel (n + 1) Γ
  | 0, Γ, Λ, h => by
    rw [preReach, List.mem_singleton] at h
    subst h
    exact self_mem_preReach fuel 1 Λ
  | n + 1, Γ, Λ, h => by
    rw [preReach, List.mem_cons] at h
    rcases h with rfl | h
    · exact self_mem_preReach fuel (n + 2) Λ
    · obtain ⟨Θ, hΘ, hmem⟩ := List.mem_flatMap.mp h
      rw [preReach]
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, preReach_mono fuel n hmem⟩)

theorem preReach_mono_le {fuel n m : Nat} (hnm : n ≤ m) {Γ Λ : XSystem S α ι}
    (h : Λ ∈ preReach fuel n Γ) : Λ ∈ preReach fuel m Γ := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := by omega
    exact h
  | succ k ih =>
    rcases Nat.lt_or_ge n (k + 1) with hlt | hge
    · exact preReach_mono fuel k (ih (by omega))
    · obtain rfl : n = k + 1 := by omega
      exact h

/-- **A pre-resolution run is enumerated**, from any renaming of the system it starts at, at its
own length and up to a renaming. -/
theorem preReach_complete {fuel : Nat} (hcov : PreCovering (S := S) (α := α) (ι := ι) fuel) :
    ∀ {Γ Λ : XSystem S α ι}, XPreStar Γ Λ → ∀ {Γ' : XSystem S α ι}, XRenEq ∅ Γ Γ' →
    ∃ n, ∃ Λ' ∈ preReach fuel n Γ', XRenEq ∅ Λ Λ' := by
  intro Γ Λ h
  induction h with
  | refl => exact fun hren => ⟨0, _, self_mem_preReach fuel 0 _, hren⟩
  | tail hrun hstep ih =>
    intro Γ' hren
    obtain ⟨n, Δ', hmem, hΔ⟩ := ih hren
    obtain ⟨ρ, σ, hinv, -, rfl⟩ := hΔ
    obtain ⟨Θ', hΘ', hΘ⟩ := hcov _ _ (xStep_ren hinv hstep)
    exact ⟨n + 1, Θ', mem_preReach_succ fuel n hmem hΘ', (xRenEq_xRen hinv _).trans hΘ⟩

end PreRun

/-! ## The phase, and the derivation

A standard derivation is an opening run of `Discard` and then phases, and `stdReach` is that shape
read as a list. So its completeness is the two runs' above, a main step's covering, and the
bookkeeping that carries a renaming along: the rules replay under one (`xMainStep_ren`, `xStep_ren`,
`xDiscardStar_ren`), being pre-resolved survives one (`xPreResolved_ren`), and the tests the search
makes are complete at a system that satisfies them (`test_of_preResolved`).

What is **assumed** here is one statement per layer-3 obligation: the covering of a main step and of
a pre-resolution step. Four of the ten rules' coverings are theorems already
(`Coalesce`, `Constrain`, `Project`, `Discard`), two more hold up to a renaming (`Relate`,
`Imitate`), and three are open (`Narrowing` and the two `Context` rules) — so what this assembly
shows is that completeness of the *search* is exactly those coverings and nothing else.
-/

section Phase

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **What a main step's covering says**: every main step the rules allow at a system is one the
enumerator makes, up to an invertible renaming of the whole system. -/
def MainCovering (fuel : Nat) (R₀ : RuleList S α) : Prop :=
  ∀ Δ Θ : XSystem S α ι, XMainStep (renClosureInj R₀.toRules) Δ Θ →
    ∃ Θ' ∈ mainSteps fuel R₀ Δ, XRenEq ∅ Θ Θ'

/-- **One phase is enumerated**, from any renaming of the system it starts at. -/
theorem phaseReach_complete {fuel : Nat} {R₀ : RuleList S α}
    (hmain : MainCovering (ι := ι) fuel R₀) (hpre : PreCovering (S := S) (α := α) (ι := ι) fuel)
    {Δ Θ Λ₁ Λ : XSystem S α ι} (hpres : XPreResolved Δ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Δ Θ) (hrun : XPreStar Θ Λ₁)
    (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) {Δ' : XSystem S α ι}
    (hΔ : XRenEq ∅ Δ Δ') (hfail : stepFail fuel Δ' = false) :
    ∃ depth, ∃ Λ' ∈ phaseReach fuel depth R₀ Δ', XRenEq ∅ Λ Λ' := by
  obtain ⟨ρ, σ, hinv, -, rfl⟩ := hΔ
  -- the main step replays at the renamed system, and the enumerator covers it there
  obtain ⟨Θ', hΘ', hΘ⟩ := hmain _ _ (xMainStep_ren hinv
    (fun _ _ _ hq => mem_renClosureInj_ren hinv.injective hq) hstep)
  have hΘren : XRenEq ∅ Θ Θ' := (xRenEq_xRen hinv Θ).trans hΘ
  -- then the pre-resolution run, and the system it ends at is pre-resolved there too
  obtain ⟨n, Λ₁', hmem₁, hΛ₁⟩ := preReach_complete hpre hrun hΘren
  obtain ⟨ρ₁, σ₁, hinv₁, -, rfl⟩ := hΛ₁
  have hres' : XPreResolved (xRen ρ₁ Λ₁) := xPreResolved_ren hinv₁.injective hres
  -- and the closing run of `Discard`, which is enumerated on the nose
  obtain ⟨m, hmem₂⟩ := discardReach_complete (xDiscardStar_ren hinv₁ hdisc)
  refine ⟨max n m, xRen ρ₁ Λ, ?_, xRenEq_xRen hinv₁ Λ⟩
  rw [phaseReach]
  split
  case isFalse hc =>
    exact absurd ⟨test_of_preResolved (xPreResolved_ren hinv.injective hpres), hfail⟩ hc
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
theorem phaseReach_mono_depth {fuel n m : Nat} {R₀ : RuleList S α} (hnm : n ≤ m)
    {Δ Λ : XSystem S α ι} (h : Λ ∈ phaseReach fuel n R₀ Δ) :
    Λ ∈ phaseReach fuel m R₀ Δ := by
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
theorem stdReach_mono_depth {fuel n m : Nat} {R₀ : RuleList S α} (hnm : n ≤ m) :
    ∀ (phases : Nat) {Γ Λ : XSystem S α ι}, Λ ∈ stdReach fuel n R₀ phases Γ →
    Λ ∈ stdReach fuel m R₀ phases Γ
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

/-- **A standard derivation is enumerated**, up to a renaming of the system it ends at: at its own
number of phases, and at a depth its runs fit in. The hypotheses are the two coverings and one more
thing the search *needs* and the derivation supplies: `Fail` must not fire at the systems the
phases start from, since the search prunes those — and it cannot, a system from which a resolved
one is reachable having a solution (`stepFail_sound` the other way round). That argument is about
the derivation, not about the induction, so it is named here rather than made. -/
theorem stdReach_complete {fuel : Nat} {R₀ : RuleList S α}
    (hmain : MainCovering (ι := ι) fuel R₀) (hpre : PreCovering (S := S) (α := α) (ι := ι) fuel) :
    ∀ {Γ Λ : XSystem S α ι}, XStdStar (renClosureInj R₀.toRules) Γ Λ →
    (∀ Δ Θ : XSystem S α ι, XMainStep (renClosureInj R₀.toRules) Δ Θ →
      ∀ Δ' : XSystem S α ι, XRenEq ∅ Δ Δ' → stepFail fuel Δ' = false) →
    ∀ {Γ' : XSystem S α ι}, XRenEq ∅ Γ Γ' →
    ∃ depth phases, ∃ Λ' ∈ stdReach fuel depth R₀ phases Γ', XRenEq ∅ Λ Λ' := by
  intro Γ Λ h
  induction h with
  | start hdisc =>
    intro _ Γ' hren
    obtain ⟨ρ, σ, hinv, -, rfl⟩ := hren
    obtain ⟨n, hmem⟩ := discardReach_complete (xDiscardStar_ren hinv hdisc)
    exact ⟨n, 0, xRen ρ _, by rw [stdReach]; exact hmem, xRenEq_xRen hinv _⟩
  | phase hstd hpres hstep hrun hres hdisc ih =>
    intro hnofail Γ' hren
    obtain ⟨depth₀, phases₀, Δ', hmemΔ, hΔ⟩ := ih hnofail hren
    obtain ⟨depth₁, Λ', hmemΛ, hΛ⟩ :=
      phaseReach_complete hmain hpre hpres hstep hrun hres hdisc hΔ (hnofail _ _ hstep _ hΔ)
    refine ⟨max depth₀ depth₁, phases₀ + 1, Λ', ?_, hΛ⟩
    rw [stdReach]
    refine List.mem_flatMap.mpr
      ⟨Δ', stdReach_mono_depth (Nat.le_max_left depth₀ depth₁) phases₀ hmemΔ, ?_⟩
    exact List.mem_cons_of_mem _ (phaseReach_mono_depth (Nat.le_max_right depth₀ depth₁) hmemΛ)

end Derivation

/-! ## The search

With the derivation enumerated and the verdict's test complete, the search answers: the two are
composed here, and what is left in the hypotheses is exactly the two coverings and the chapter's own
conditions on `ℛ`.
-/

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **Completeness of the search**: if a standard derivation reaches a resolved system, the search
finds one — at the derivation's own number of phases and a depth its runs fit in.

Three hypotheses, and each is a named obligation rather than an assumption about the world. The two
**coverings** are layer 3's, and `stdReach_complete` is where they are spent. The `Fail` condition
is the pruning's, and holds because a system from which a resolved one is reachable has a solution.
And the **test** has to settle at the fuel the enumerators run on: `exists_resolvedTest` gives a
fuel that settles it at the resolved system itself, so what is left to turn that into this
hypothesis is the test's invariance under a renaming — or, equivalently, the enumerators'
monotonicity in the fuel, which would let the two fuels be chosen apart. -/
theorem search_complete {fuel : Nat} {E R₀ : RuleList S α}
    (hmainc : MainCovering (ι := ι) fuel R₀) (hprec : PreCovering (S := S) (α := α) (ι := ι) fuel)
    {Γ Λ : XSystem S α ι} (hstd : XStdStar (renClosureInj R₀.toRules) Γ Λ)
    (hnofail : ∀ Δ Θ : XSystem S α ι, XMainStep (renClosureInj R₀.toRules) Δ Θ →
      ∀ Δ' : XSystem S α ι, XRenEq ∅ Δ Δ' → stepFail fuel Δ' = false)
    (htest : ∀ Λ' : XSystem S α ι, XRenEq ∅ Λ Λ' → resolvedTest fuel E R₀ Λ' = some true) :
    ∃ depth phases, search fuel depth phases E R₀ Γ = true := by
  obtain ⟨depth, phases, Λ', hmem, hΛ⟩ :=
    stdReach_complete hmainc hprec hstd hnofail (XRenEq.refl ∅ Γ)
  refine ⟨depth, phases, ?_⟩
  rw [search, List.any_eq_true]
  refine ⟨Λ', hmem, ?_⟩
  rw [htest Λ' hΛ]
  rfl

end Search


/-! ## And what is left

`stdReach_complete` says it exactly: the search's completeness **is** the two coverings. Of the ten
rules,

* four have theirs on the nose — `Coalesce`, `Constrain`, `Project` (whose unifiers are determined
  by the record list the enumerator makes) and `Discard` (whose oracle is complete);
* two have theirs up to a renaming — `Relate` and `Imitate`, which invent names;
* three are open — `Narrowing` and the two `Context` rules, which read a fresh copy of a *rule*.
  What they need is the renaming transport: a step at one injective copy is a step at another under
  the renaming between the copies (`xMainStep_narrowing_ren` and the `Context` replays are the
  machinery, and `renClosureInj` is now the set that makes the two copies comparable), and then the
  two unifiers agree at the record list, which is `Mgu.eq_of_suppIn` read as `Constrain`'s
  completeness reads it.

Three more things stand between this and a *decision procedure*, and `search_complete` names each:

* the `Fail` condition, which has to be derived from the derivation's endpoint being resolved —
  `stepFail_sound` read backwards through the rules' soundness;
* the **fuel**, where the test and the enumerators have to agree: `exists_resolvedTest` settles the
  test at the resolved system itself, and what turns that into the hypothesis is either the test's
  invariance under a renaming or the enumerators' monotonicity in the fuel (`unify_mono`, which the
  development does not have — `convDec_mono` and `normalise_mono` it does);
* and the bound at which a negative answer means *unsatisfiable*: that is §4.5's termination, whose
  measure is `Set.ncard`-valued and so needs its `Finset.card` twin before the search can recurse
  on it instead of on `depth` and `phases`.
-/

end Compute
