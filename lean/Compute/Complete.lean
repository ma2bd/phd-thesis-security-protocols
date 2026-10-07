import Compute.Steps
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

end Compute
