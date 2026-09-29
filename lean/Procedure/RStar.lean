import Procedure.Measure

/-!
# §4.4's technical lemmas about the missing equations

Three lemmas of §4.4 carry the measure's third component through a step. The first is already
available: `lem:phi_strat` — a totally stratified recipe stays totally stratified under a
well-formed substitution, since such a substitution can only add parameters and never raises the
arity of what a recipe mentions — is `Procedure/TotStrat.lean`'s `xTotStrat_subst`, proved there for
the record's own data (`XLevelsOk`, `XRecordOk`) because Proposition 4.28 needs it in that form.

This file has the other two:

* `lem:ded_phi_sigma` — a deduction over the rules with their recipes substituted *factors*: it is
  the image of a deduction over the rules themselves. The public context of the thesis' proof is the
  `app` steps of `XDed`, so this is an induction on the deduction;
* `lem:rfun` — the inclusion that carries the third component of the measure through a step.

Both are about `xSubstSo`, the second-order substitution a rule records in `σ`: it changes no value,
no parameter and no constraint, hence no level either, which is the first thing to say.
-/

namespace Procedure

open Preliminaires Specification

section Levels

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-! ## Substituting the recipes changes no level -/

theorem maxpar_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar (xSubstSo ρ Γ) M = maxpar Γ M :=
  maxpar_forall₂ (List.Forall₂.imp (fun _ _ h => h.1) (forall₂_substSo ρ Γ)) M

theorem dedLevel_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xSubstSo ρ Γ) p = dedLevel Γ p :=
  dedLevel_forall₂ (forall₂_substSo ρ Γ) p

theorem maxar_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxar (xSubstSo ρ Γ) M = maxar Γ M :=
  Finset.sup_congr rfl fun p _ => dedLevel_substSo ρ Γ p

end Levels

section Ded

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {ρ : Subst S α α}

/-! ## `lem:ded_phi_sigma`: a deduction over the substituted rules factors -/

/-- **`Φσ`**: the image of a set of environment rules under a second-order substitution. The values
are untouched, `σ` being a substitution of the recipes. -/
def xFactsSubst (ρ : Subst S α α) (F : Set (XFact S α ι)) : Set (XFact S α ι) :=
  {q | ∃ p ∈ F, q = ⟨p.1, (p.2.1).subst ρ, p.2.2⟩}

theorem mem_xFactsSubst {F : Set (XFact S α ι)} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ F) :
    (⟨τ, M.subst ρ, t⟩ : XFact S α ι) ∈ xFactsSubst ρ F := ⟨⟨τ, M, t⟩, h, rfl⟩

variable [Kinds S]

/-- **`lem:ded_phi_sigma`**: what the substituted rules deduce is what the rules deduce, read
through the substitution — the recipe factors and the value is the same. -/
theorem exists_xDed_of_xFactsSubst {F : Set (XFact S α ι)} :
    ∀ {τ : S.Srt} {M' : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSubst ρ F) M' t →
      ∃ M : Term S α τ, M' = M.subst ρ ∧ XDed F M t := by
  intro τ M' t h
  induction h with
  | @fact υ N u hq =>
    obtain ⟨p, hp, hpq⟩ := hq
    rw [Sigma.mk.injEq] at hpq
    obtain ⟨hτ, hrest⟩ := hpq
    subst hτ
    have h2 : (N, u) = ((p.2.1).subst ρ, p.2.2) := eq_of_heq hrest
    rw [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨p.2.1, rfl, .fact hp⟩
  | @app υ f hf hpub Ms ts hall ih =>
    choose Ns hNs hded using ih
    refine ⟨.app f hf Ns, ?_, .app hf hpub Ns ts hded⟩
    rw [Term.subst_app]
    exact congrArg _ (funext fun i => hNs i)

end Ded

end Procedure
