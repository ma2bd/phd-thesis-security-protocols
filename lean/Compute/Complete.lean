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

end Compute
