import Specification.Constraints
import Procedure.Rewriting

/-!
# Value lemmas chapter 4 needs and chapter 3 did not

`=ᴱ` and `≠ᴱ` on values (§3.1.4) are used by chapter 3 only through their symmetry; chapter 4
rewrites with them, and so needs them to be an equivalence and `≠ᴱ` to be a congruence for `=ᴱ`.
-/

namespace Specification.Val

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {E : Rules S α}

/-- The identity assignment of §3.3 is the identity. -/
@[simp] theorem isubst_dsubstVars {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (dsubstVars S α ι) t = t := by
  funext i
  exact Term.subst_id (t i)

/-- `=ᴱ` is reflexive. -/
theorem Eqv.refl {τ : S.Srt} (u : Val S α ι τ) : Eqv E u u := fun _ => Relation.EqvGen.refl _

/-- `=ᴱ` is transitive, since `=_E` is. -/
theorem Eqv.trans {τ : S.Srt} {u v w : Val S α ι τ} (h : Eqv E u v) (h' : Eqv E v w) :
    Eqv E u w := fun i => Relation.EqvGen.trans _ _ _ (h i) (h' i)

/-- `≠ᴱ` only depends on its arguments up to `=ᴱ`. -/
theorem Neqv.congr {τ : S.Srt} {u u' v v' : Val S α ι τ} (hu : Eqv E u u') (hv : Eqv E v v')
    (h : Neqv E u' v') : Neqv E u v := fun i hi =>
  h i (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hu i))
    (Relation.EqvGen.trans _ _ _ hi (hv i)))

/-- Substituting `=ᴱ`-equal values in a simple term gives `=ᴱ`-equal values. -/
theorem eqv_dsubst [DecidableEq (Sigma α)] {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {M : Term S α τ} (h : ∀ p ∈ M.varFinset, Eqv E (σ p.1 p.2) (σ' p.1 p.2)) :
    Eqv E (dsubst σ M) (dsubst σ' M) :=
  fun i => Procedure.conv_subst_congr fun p hp => h p hp i

/-- And in a value. -/
theorem eqv_isubst [DecidableEq (Sigma α)] {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {t : Val S α ι τ} (h : ∀ p ∈ Val.vars t, Eqv E (σ p.1 p.2) (σ' p.1 p.2)) :
    Eqv E (isubst σ t) (isubst σ' t) :=
  fun i => Procedure.conv_subst_congr fun p hp =>
    h p (Set.mem_iUnion.mpr ⟨i, by simpa using hp⟩) i

end Specification.Val
