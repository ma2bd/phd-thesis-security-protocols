import Procedure.TermStep

/-!
# `lem:preres_nounif`: a pre-resolution run that applies no unifier is a renaming

The endgame of `lem:term_princ` (procedure.tex:7275–7301, and 7020 for its first use) runs on a
phase of pre-resolution rules in which **no unification happens** — every `Project`'s mgu is the
identity, which is what `lem:nres_idempot`'s second half hands it once the fifth component has not
moved (`substFo_eq_id_of_xNres_eq`). `lem:preres_nounif` (procedure.tex:6741–6763) says what such a
run does: it applies a single second-order substitution `ρ`, and `ρ` is a **renaming** away from the
constraints that were not pre-resolved to begin with.

Of the three rules, `Coalesce` and `Imitate` carry no unifier at all, and `Project`'s output at
`μ = id` is its second-order record alone (`xSubstFo_id`), up to the trivial records `x ↦ x` the
step still appends. So the run's `ρ` is the composite of the steps' own records, and this file
carries it as an **index** of the relation rather than as an existential: the lemma's five
conclusions are all statements about `ρ`, and a run composes with `compSo`.

`PLAN-CH4.md`'s §4d records how the thesis' statement reads here. The short version: the thesis'
`𝒳²`, `var²(𝒞₁)` and `var¹(𝒞')` are *roles*, not types, in an encoding with one supply of
variables per sort (finding 53), and the roles are already separated by an invariant
(`XPhaseOkBut.sep`) — so `supp(ρ) ⊆ 𝒳²` is read as "`ρ` moves only a constraint's variable or one
the system does not have", and the partition `𝒞 = 𝒞₀ ⊎ 𝒞₁` as a set of constraint variables.
-/

open Preliminaires Specification

namespace Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]

/-- **A pre-resolution step that applies no unifier**, with the record it leaves as an index.
`Coalesce` and `Imitate` carry no unifier at all; `Project` carries one, and this is the case where
it is the identity, so that the step is purely second-order (`xSubstFo_id`). The record is an index
rather than an existential because `lem:preres_nounif`'s five conclusions are all statements about
it, and a run composes the records with `compSo`. -/
inductive XNoUnifStep : XSystem S α ι → Subst S α α → XSystem S α ι → Prop
  | coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
      (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
      XNoUnifStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        (oneSubst X₂ (Term.var X₁))
        (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
  | imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} (hf : S.resSort f = τ)
      (hpub : Kinds.Pub f) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
        xVars (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
      (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
      XNoUnifStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (oneSubst X (.app f hf fun i => .var (Xs i)))
        (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))
  | project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {M : Term S α τ}
      {f : S.Op} (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      {xs : List (Sigma α)}
      (hstep : XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++
          xRecordsFo xs Term.idSubst))) :
      XNoUnifStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (oneSubst X M)
        (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++ xRecordsFo xs Term.idSubst)

/-- **Such a step is a pre-resolution step.** -/
theorem XNoUnifStep.toStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStep Γ ρ Δ) :
    XStep Γ (some Δ) := by
  cases h with
  | coalesce hne => exact .coalesce hne
  | imitate hf hpub Xs ts hXs hXsnd => exact .imitate hf hpub Xs ts hXs hXsnd
  | project hf ts hstep => exact hstep

/-- **A run of them**, carrying the composite record. -/
inductive XNoUnifStar : XSystem S α ι → Subst S α α → XSystem S α ι → Prop
  | refl (Γ : XSystem S α ι) : XNoUnifStar Γ Term.idSubst Γ
  | tail {Γ Δ Θ : XSystem S α ι} {ρ ρ' : Subst S α α} (h : XNoUnifStar Γ ρ Δ)
      (hstep : XNoUnifStep Δ ρ' Θ) : XNoUnifStar Γ (compSo ρ ρ') Θ

/-- **And it is a run of pre-resolution rules.** -/
theorem XNoUnifStar.toPreStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : XPreStar Γ Δ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail hstep.toStep

end Procedure
