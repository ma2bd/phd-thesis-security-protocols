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

/-- **`Φσ'`** for a record `σ' = (ρ, μ)`: the recipes substituted by `ρ`, the values by `μ`. -/
def xFactsSubst₂ (ρ μ : Subst S α α) (F : Set (XFact S α ι)) : Set (XFact S α ι) :=
  {q | ∃ p ∈ F, q = ⟨p.1, (p.2.1).subst ρ, Val.isubst (diag μ) p.2.2⟩}

theorem mem_xFactsSubst₂ {μ : Subst S α α} {F : Set (XFact S α ι)} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ F) :
    (⟨τ, M.subst ρ, Val.isubst (diag μ) t⟩ : XFact S α ι) ∈ xFactsSubst₂ ρ μ F :=
  ⟨⟨τ, M, t⟩, h, rfl⟩

/-- **And what the record does to a quadruple.** -/
def quadSubst (ρ μ : Subst S α α) {τ : S.Srt}
    (q : Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ) :
    Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ :=
  ((q.1).subst ρ, Val.isubst (diag μ) q.2.1, (q.2.2.1).subst ρ, Val.isubst (diag μ) q.2.2.2)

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

/-- **`lem:ded_phi_sigma` with the values substituted too.** -/
theorem exists_xDed_of_xFactsSubst₂ {μ : Subst S α α} {F : Set (XFact S α ι)} :
    ∀ {τ : S.Srt} {M' : Term S α τ} {t' : Val S α ι τ}, XDed (xFactsSubst₂ ρ μ F) M' t' →
      ∃ (M : Term S α τ) (t : Val S α ι τ),
        M' = M.subst ρ ∧ t' = Val.isubst (diag μ) t ∧ XDed F M t := by
  intro τ M' t' h
  induction h with
  | @fact υ N u hq =>
    obtain ⟨p, hp, hpq⟩ := hq
    rw [Sigma.mk.injEq] at hpq
    obtain ⟨hτ, hrest⟩ := hpq
    subst hτ
    have h2 : (N, u) = ((p.2.1).subst ρ, Val.isubst (diag μ) p.2.2) := eq_of_heq hrest
    rw [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨p.2.1, p.2.2, rfl, rfl, .fact hp⟩
  | @app υ f hf hpub Ms ts hall ih =>
    choose Ns us hNs hus hded using ih
    refine ⟨.app f hf Ns, fun j => .app f hf fun i => us i j, ?_, ?_, .app hf hpub Ns us hded⟩
    · rw [Term.subst_app]
      exact congrArg _ (funext fun i => hNs i)
    · funext j
      rw [Val.isubst, Term.subst_app]
      refine congrArg _ (funext fun i => ?_)
      rw [hus i]
      rfl

end Ded

/-! ## `lem:rfun`, for a step that adds no equation

The thesis' lemma is stated for a family `Ψ₀` of equations the step adds, along which the assignment
may move. With `Ψ₀` empty it says that the quadruples the new system owes are the images of those
the old one owed, and that is the form the rules which record no equation use — `Project`,
`Imitate`, `Coalesce`, `Constrain`, `Narrowing` and `Discard`. The hypotheses are the thesis' (ii)
and (iii):
the assignment absorbs the record (`compSo`, `compFo`) and does not move.
-/

section Compose

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {ρ μ rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Composing the record with an assignment that absorbs it changes no recipe. -/
theorem subst_subst_of_compSo (hrc : compSo ρ rc = rc) {τ : S.Srt} (M : Term S α τ) :
    (M.subst ρ).subst rc = M.subst rc := by
  rw [Term.subst_subst]
  exact congrArg (fun σ => M.subst σ) hrc

/-- Nor any value. -/
theorem isubst_isubst_of_compFo (hlv : compFo μ lv = lv) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst lv (Val.isubst (diag μ) t) = Val.isubst lv t := by
  rw [isubst_diag, hlv]

/-- Nor any recipe of an item. -/
theorem XItem.substSo_substSo_of_compSo (hrc : compSo ρ rc = rc) (it : XItem S α ι) :
    XItem.substSo rc (XItem.substSo ρ it) = XItem.substSo rc it := by
  cases it with
  | know M t => simp only [XItem.substSo, subst_subst_of_compSo hrc]
  | eqn Zs M N => simp only [XItem.substSo, subst_subst_of_compSo hrc]
  | solSo X M => simp only [XItem.substSo, subst_subst_of_compSo hrc]
  | _ => rfl

/-- Nor any equation of a system. -/
theorem xSubstSo_xSubstSo_of_compSo (hrc : compSo ρ rc = rc) (Δ : XSystem S α ι) :
    xSubstSo rc (xSubstSo ρ Δ) = xSubstSo rc Δ := by
  rw [xSubstSo, xSubstSo, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substSo_substSo_of_compSo hrc it

end Compose

section RFun

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {Γ : XSystem S α ι} {ρ μ rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`lem:rfun` with `Ψ₀` empty**: the quadruples the system owes after a step that records no
equation are the images of those it owed before. -/
theorem rStar_subst_subset {F : Set (XFact S α ι)} {Ψ : XSystem S α ι}
    (hrc : compSo ρ rc = rc) (hlv : compFo μ lv = lv) {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ rc lv (xFactsSubst₂ ρ μ F) (xSubstSo ρ Ψ) t ⊆
      quadSubst ρ μ '' rStar Γ rc lv F Ψ t := by
  rintro ⟨M₁', t₁', M₂', t₂'⟩ ⟨hfact, hded, ht₁, ht₂, hmiss⟩
  -- the rule and the deduction factor through the record
  obtain ⟨p, hp, hpq⟩ := hfact
  rw [Sigma.mk.injEq] at hpq
  obtain ⟨hτ, hrest⟩ := hpq
  subst hτ
  have h1 : (M₁', t₁') = ((p.2.1).subst ρ, Val.isubst (diag μ) p.2.2) := eq_of_heq hrest
  rw [Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨M₂, t₂, rfl, rfl, hded₂⟩ := exists_xDed_of_xFactsSubst₂ hded
  refine ⟨(p.2.1, p.2.2, M₂, t₂), ⟨hp, hded₂, ?_, ?_, ?_⟩, rfl⟩
  · rw [← isubst_isubst_of_compFo (μ := μ) hlv]
    exact ht₁
  · rw [← isubst_isubst_of_compFo (μ := μ) hlv]
    exact ht₂
  · -- and an equation that would identify the two recipes would identify their images
    rintro ⟨Ψ₂, hΨ₂, heqv, hmax⟩
    refine hmiss ⟨xSubstSo ρ Ψ₂, ?_, ?_, ?_⟩
    · exact List.map_subset _ hΨ₂
    · rw [xSubstSo_xSubstSo_of_compSo hrc, subst_subst_of_compSo hrc,
        subst_subst_of_compSo hrc]
      exact heqv
    · rw [xSubstSo_xSubstSo_of_compSo hrc, subst_subst_of_compSo hrc,
        subst_subst_of_compSo hrc]
      exact hmax

end RFun

end Procedure
