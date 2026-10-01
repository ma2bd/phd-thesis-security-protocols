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

/-! ## `lem:phi_strat` on the count

The rules that record a recipe substitute it into the system. By `lem:phi_strat` a totally
stratified rule stays one, so the second component of the measure — the number of rules that are
*not* totally stratified — does not grow.
-/

/-- A totally stratified recipe stays totally stratified under a substitution that leaves the
parameters alone and raises no arity: the form `lem:phi_strat` takes when the system's own levels
are read on both sides. -/
theorem xTotStrat_subst_of_arities {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hars : ∀ p : Sigma α, maxar Γ (ρ p.1 p.2) ≤ dedLevel Γ p) {τ : S.Srt} {M : Term S α τ}
    (h : XTotStrat Γ M) : XTotStrat Γ (M.subst ρ) := by
  rcases h with hcl | hlt
  · refine Or.inl ?_
    rw [Term.varFinset_subst, hcl]
    simp
  · refine Or.inr ?_
    have h1 : maxar Γ (M.subst ρ) ≤ maxar Γ M := by
      rw [maxar_subst, maxar]
      exact Finset.sup_le fun p hp => le_trans (hars p) (Finset.le_sup (f := dedLevel Γ) hp)
    have h2 : maxpar Γ M ≤ maxpar Γ (M.subst ρ) := maxpar_le_maxpar_subst hpars M
    omega

/-- The condition read on an item, in the system with its recipes substituted. -/
theorem xItem_totStratOk_substSo {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hars : ∀ p : Sigma α, maxar Γ (ρ p.1 p.2) ≤ dedLevel Γ p) {it : XItem S α ι}
    (h : XItem.TotStratOk Γ it) : XItem.TotStratOk (xSubstSo ρ Γ) (XItem.substSo ρ it) := by
  cases it with
  | pub w t =>
    change XTotStrat Γ (Term.var w) at h
    change XTotStrat (xSubstSo ρ Γ) (Term.var w)
    refine Or.inr ?_
    rcases h with hcl | hlt
    · exact absurd hcl (by simp)
    · rw [maxar_substSo, maxpar_substSo]
      exact hlt
  | know M t =>
    change XTotStrat Γ M at h
    change XTotStrat (xSubstSo ρ Γ) (M.subst ρ)
    rcases xTotStrat_subst_of_arities hpars hars (M := M) h with hcl | hlt
    · exact Or.inl hcl
    · refine Or.inr ?_
      rw [maxar_substSo, maxpar_substSo]
      exact hlt
  | _ => exact trivial

open Classical in
/-- **So the second component does not grow.** -/
theorem sCount_xSubstSo_le {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hars : ∀ p : Sigma α, maxar Γ (ρ p.1 p.2) ≤ dedLevel Γ p) :
    sCount (xSubstSo ρ Γ) ≤ sCount Γ := by
  rw [sCount, xSubstSo, List.countP_map]
  refine List.countP_mono_left fun it hit hne => ?_
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    Function.comp_apply] at hne ⊢
  exact fun hc => hne (xItem_totStratOk_substSo hpars hars hc)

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

/-- **A value the frame computes is built from the frame's own values**, so two assignments that
agree on the variables those values mention agree on it. This is what `Narrowing` needs of
`lem:rfun`: its step *moves* the assignment, and the restricted frame is exactly the part of the
system where it does not (Corollary 4.27). -/
theorem isubst_congr_of_xDed {F : Set (XFact S α ι)} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hagree : ∀ q ∈ F, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      Val.isubst lv' t = Val.isubst lv t := by
  intro τ M t h
  induction h with
  | @fact υ N u hq =>
    refine funext fun i => Term.subst_congr fun q hq' => ?_
    exact congrFun (hagree ⟨υ, N, u⟩ hq q (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq'⟩)) i
  | @app υ f hf hpub Ms ts _ ih =>
    funext i
    simp only [Val.isubst, Term.subst_app]
    exact congrArg _ (funext fun k => congrFun (ih k) i)

/-- **`lem:rfun` when the assignment itself moves**: the quadruples the system owes after the step
are the images of those it owed before, as soon as the two assignments agree on the variables the
frame's values mention. With `lv' = lv` this is `rStar_subst_subset`. -/
theorem rStar_subst_subset_of_agree {F : Set (XFact S α ι)} {Ψ : XSystem S α ι}
    {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hrc : compSo ρ rc = rc) (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ F, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ rc lv' (xFactsSubst₂ ρ μ F) (xSubstSo ρ Ψ) t ⊆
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
  · rw [← isubst_congr_of_xDed hagree (XDed.fact hp),
      ← isubst_isubst_of_compFo (μ := μ) hlv']
    exact ht₁
  · rw [← isubst_congr_of_xDed hagree hded₂, ← isubst_isubst_of_compFo (μ := μ) hlv']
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

/-! ## Towards `lem:rfun` in general

When a step *does* record equations — `Relate` and the two `Context` rules — the assignment may move
along them, and the thesis' proof of `lem:rfun` then rests on three facts it does not state. Two of
them are here. The third, that `≐_{Ψ₂λ}` is contained in `≐_{Ψ₂λ' ∪ Ψ₀λ'}`, is about the bound
variables of the equations and belongs with the freshness bookkeeping of `SoAvoids`.
-/

section Towards

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {rc rc' : Subst S α α}

/-- **The congruence lifts from the variables to a recipe**: two assignments that the equations
relate variable by variable relate every recipe. -/
theorem xEqv_subst_of_vars {Δ : XSystem S α ι}
    (h : ∀ p : Sigma α, XEqv Δ (rc' p.1 p.2) (rc p.1 p.2)) :
    ∀ {τ : S.Srt} (M : Term S α τ), XEqv Δ (M.subst rc') (M.subst rc)
  | _, .var x => h ⟨_, x⟩
  | _, .app f hf Ms => by
    rw [Term.subst_app, Term.subst_app]
    exact XEqv.app hf _ _ fun i => xEqv_subst_of_vars h (Ms i)

/-- **The congruence reads only the equations**, so a family with the same equations relates the
same recipes. -/
theorem XEqv.congr_eqns {Δ Δ' : XSystem S α ι}
    (h : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → (XItem.eqn Zs A B : XItem S α ι) ∈ Δ') :
    ∀ {τ : S.Srt} {A B : Term S α τ}, XEqv Δ A B → XEqv Δ' A B := by
  intro τ A B hx
  induction hx with
  | step hit σ hσ => exact .step (h _ _ _ _ hit) σ hσ
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

/-- An equation of a system whose recipes are substituted is the image of an equation of it. -/
theorem exists_eqn_of_mem_xSubstSo {Δ : XSystem S α ι} {Zs : List (Sigma α)} {τ : S.Srt}
    {A B : Term S α τ} (h : (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo rc Δ) :
    ∃ A₁ B₁ : Term S α τ, XItem.eqn Zs A₁ B₁ ∈ Δ ∧ A = A₁.subst rc ∧ B = B₁.subst rc := by
  obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp h
  cases jt with
  | eqn Zs₁ A₁ B₁ =>
    rw [XItem.substSo, XItem.eqn.injEq] at hje
    obtain ⟨hτ, hZs, hA, hB⟩ := hje
    subst hτ
    subst hZs
    exact ⟨A₁, B₁, hjt, (eq_of_heq hA).symm, (eq_of_heq hB).symm⟩
  | _ => exact absurd hje (by simp [XItem.substSo])

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- What an assignment puts at a variable of a recipe needs no more parameters than what it puts at
the recipe. -/
theorem maxpar_le_maxpar_subst_of_mem {τ : S.Srt} {M : Term S α τ} {p : Sigma α}
    (hp : p ∈ M.varFinset) : maxpar Γ (rc p.1 p.2) ≤ maxpar Γ (M.subst rc) := by
  rw [maxpar_subst]
  exact Finset.le_sup (f := fun q => maxpar Γ (rc q.1 q.2)) hp

/-- **A totally stratified recipe needs exactly the parameters it mentions**, whatever well-formed
assignment is applied to it. The assignment keeps the parameters, and what it puts at a second-order
variable needs no more parameters than that variable's own constraint — which total stratification
bounds by the parameters the recipe already mentions. This is what the thesis uses when it writes
`maxpar(M₁λ,M₂λ) = maxpar(M₁λ',M₂λ')` "car `M₁` et `M₂` sont totalement stratifiés". -/
theorem maxpar_subst_of_totStrat (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2) {τ : S.Srt}
    {M : Term S α τ}
    (hwf : ∀ p ∈ M.varFinset, p ∉ xPars Γ → maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hM : XTotStrat Γ M) : maxpar Γ (M.subst rc) = maxpar Γ M := by
  refine le_antisymm ?_ (maxpar_le_maxpar_subst hpars M)
  rw [maxpar_subst]
  refine Finset.sup_le fun p hp => ?_
  by_cases hmem : p ∈ xPars Γ
  · rw [hpars p hmem, maxpar_var]
    exact Finset.le_sup (f := parLevel Γ) hp
  · exact le_of_lt (lt_of_le_of_lt (hwf p hp hmem) (dedLevel_lt_of_totStrat hM hp))

/-- And so do both recipes of a pair, which is the form the thesis' display takes. -/
theorem max_maxpar_subst_of_totStrat (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    {τ : S.Srt} {M N : Term S α τ}
    (hwf : ∀ p : Sigma α, p ∈ M.varFinset ∨ p ∈ N.varFinset → p ∉ xPars Γ →
      maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hM : XTotStrat Γ M) (hN : XTotStrat Γ N) :
    max (maxpar Γ (M.subst rc)) (maxpar Γ (N.subst rc)) = max (maxpar Γ M) (maxpar Γ N) := by
  rw [maxpar_subst_of_totStrat hpars (fun p hp => hwf p (Or.inl hp)) hM,
    maxpar_subst_of_totStrat hpars (fun p hp => hwf p (Or.inr hp)) hN]

/-- An assignment that avoids an equation's bound variables composes with an instantiation of them
into what acts as the instantiation on those variables … -/
theorem compSo_of_mem_binders {Zs : List (Sigma α)} {σ : Subst S α α} (havoid : SoAvoids rc Zs)
    {p : Sigma α} (hp : p ∈ Zs) : compSo rc σ p.1 p.2 = σ p.1 p.2 := by
  rw [compSo, havoid.1 p hp, Term.subst_var]

/-- … and as the assignment off them. -/
theorem compSo_of_not_mem_binders {Zs : List (Sigma α)} {σ : Subst S α α}
    (havoid : SoAvoids rc Zs)
    (hσ : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ Zs → σ υ y = Term.var y)
    {p : Sigma α} (hp : p ∉ Zs) : compSo rc σ p.1 p.2 = rc p.1 p.2 := by
  have heq : (rc p.1 p.2).subst σ = (rc p.1 p.2).subst Term.idSubst :=
    Term.subst_congr fun q hq => hσ q.1 q.2 fun hc => havoid.2 p.1 p.2 hp q hq hc
  rw [compSo, heq, Term.subst_id]

/-- **`≐_{Ψ₂λ}` is contained in `≐_{Ψ₂λ' ∪ Ψ₀λ'}`** when the two assignments are related by the
equations of `Ψ₀` variable by variable, and both avoid the bound variables of `Ψ₂`'s equations. This
is the step of `lem:rfun`'s second case that the thesis reads off "du fait que pour tout `X`,
`Xλ' ≐_{Ψ₀λ'} Xλ`". -/
theorem xEqv_of_xEqv_of_vars {Ψ₀ Ψ₂ : XSystem S α ι}
    (hvars : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (A B : Term S α τ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₂ → SoAvoids rc Zs ∧ SoAvoids rc' Zs) :
    ∀ {τ : S.Srt} {A B : Term S α τ}, XEqv (xSubstSo rc Ψ₂) A B →
      XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) A B := by
  intro τ A B h
  induction h with
  | @step Zs υ A₀ B₀ hit σ hσ =>
    -- the equation is the image of one of `Ψ₂`, and both assignments avoid its bound variables
    obtain ⟨A₁, B₁, hmem, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hit
    obtain ⟨havrc, havrc'⟩ := havoid Zs υ A₁ B₁ hmem
    -- the instance of the primed equation
    have hstep' : XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) ((A₁.subst rc').subst σ)
        ((B₁.subst rc').subst σ) :=
      .step (List.mem_map.mpr ⟨XItem.eqn Zs A₁ B₁, List.mem_append_right _ hmem, rfl⟩) σ hσ
    -- and the two instances of the unprimed one are related along `Ψ₀`
    have hcomb : ∀ (C : Term S α υ), (C.subst rc).subst σ = C.subst (compSo rc σ) :=
      fun C => Term.subst_subst C rc σ
    have hcomb' : ∀ (C : Term S α υ), (C.subst rc').subst σ = C.subst (compSo rc' σ) :=
      fun C => Term.subst_subst C rc' σ
    have hsub : xSubstSo rc' Ψ₀ ⊆ xSubstSo rc' (Ψ₀ ++ Ψ₂) := by
      rw [xSubstSo, xSubstSo, List.map_append]
      exact List.subset_append_left _ _
    have hrel : ∀ p : Sigma α,
        XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) (compSo rc' σ p.1 p.2) (compSo rc σ p.1 p.2) := by
      intro p
      by_cases hp : p ∈ Zs
      · rw [compSo_of_mem_binders havrc' hp, compSo_of_mem_binders havrc hp]
        exact .refl _
      · rw [compSo_of_not_mem_binders havrc' hσ hp, compSo_of_not_mem_binders havrc hσ hp]
        exact (hvars p).mono hsub
    have hA : XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) (A₁.subst (compSo rc σ)) (A₁.subst (compSo rc' σ)) :=
      (xEqv_subst_of_vars hrel A₁).symm
    have hB : XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) (B₁.subst (compSo rc' σ)) (B₁.subst (compSo rc σ)) :=
      xEqv_subst_of_vars hrel B₁
    rw [hcomb A₁, hcomb B₁]
    exact hA.trans (((hcomb' A₁) ▸ (hcomb' B₁) ▸ hstep').trans hB)
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

/-! ### The parameters a family of equations needs, read through an assignment -/

/-- An equation of the family is below it, its recipes substituted. -/
theorem le_maxparEqns_of_eqn_mem {Δ : XSystem S α ι} {Zs : List (Sigma α)} {τ : S.Srt}
    {A B : Term S α τ} (h : (XItem.eqn Zs A B : XItem S α ι) ∈ Δ) :
    max (maxpar Γ (A.subst rc)) (maxpar Γ (B.subst rc)) ≤ maxparEqns Γ (xSubstSo rc Δ) := by
  have h1 : XItem.substSo rc (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo rc Δ :=
    List.mem_map.mpr ⟨_, h, rfl⟩
  have h2 := le_maxparEqns_of_mem (Γ := Γ) h1
  rw [XItem.substSo, XItem.maxparEqn] at h2
  exact h2

/-- **A system reads the same under two assignments that agree on the recipes it mentions.** -/
theorem xSubstSo_congr_recipeVars {Δ : XSystem S α ι}
    (h : ∀ it ∈ Δ, ∀ p ∈ XItem.recipeVars it, rc' p.1 p.2 = rc p.1 p.2) :
    xSubstSo rc' Δ = xSubstSo rc Δ := by
  refine List.map_congr_left fun it hit => ?_
  have hrecv := h it hit
  cases it with
  | know M u =>
    rw [XItem.substSo, XItem.substSo, Term.subst_congr fun q hq =>
      hrecv q (by rw [XItem.recipeVars]; exact Finset.mem_coe.mpr hq)]
  | eqn Zs A B =>
    rw [XItem.substSo, XItem.substSo,
      Term.subst_congr (fun q hq => hrecv q (Or.inl (Finset.mem_coe.mpr hq))),
      Term.subst_congr (fun q hq => hrecv q (Or.inr (Finset.mem_coe.mpr hq)))]
  | solSo Y M =>
    rw [XItem.substSo, XItem.substSo, Term.subst_congr fun q hq =>
      hrecv q (by rw [XItem.recipeVars]; exact Finset.mem_coe.mpr hq)]
  | _ => rfl

/-- **A totally stratified equation is read the same by an assignment that moved only where it needs
more parameters than the equation does.** This is the thesis' `Ψ₀λ = Ψ₀λ'`: a variable the equation
mentions has its recipe below the equation's own parameters — total stratification and the
assignment's legality — so it cannot be one of the variables whose recipe holds what moved. -/
theorem eq_rc_of_mem_eqn {Ψ₀ : XSystem S α ι}
    (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    (hpars' : ∀ p ∈ xPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2))
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀) (htot : XTotStratEqn Γ Zs A B)
    (havoid : SoAvoids rc Zs) (havoid' : SoAvoids rc' Zs)
    (hvars : ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs → p ∈ xPars Γ ∨ p ∈ xDed Γ)
    {p : Sigma α} (hp : p ∈ A.varFinset ∪ B.varFinset) : rc' p.1 p.2 = rc p.1 p.2 := by
  by_cases hZ : p ∈ Zs
  · rw [havoid.1 p hZ, havoid'.1 p hZ]
  rcases hvars p hp hZ with hpar | hded
  · rw [hpars p hpar, hpars' p hpar]
  by_contra hne
  -- the equation needs no more parameters than the variable's own recipe, and the other way round
  have h1 : maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2) := hmove p hne
  have h2 : maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p := hwf p hded
  have h3 : dedLevel Γ p < max (maxpar Γ A) (maxpar Γ B) := htot p hp hZ
  have h4 : max (maxpar Γ A) (maxpar Γ B)
      ≤ max (maxpar Γ (A.subst rc)) (maxpar Γ (B.subst rc)) :=
    max_le_max (maxpar_le_maxpar_subst hpars A) (maxpar_le_maxpar_subst hpars B)
  have h5 : max (maxpar Γ (A.subst rc)) (maxpar Γ (B.subst rc))
      ≤ maxparEqns Γ (xSubstSo rc Ψ₀) := le_maxparEqns_of_eqn_mem hmem
  omega

/-- An assignment that needs fewer parameters variable by variable needs fewer for the family. -/
theorem maxparEqns_xSubstSo_mono
    (hle : ∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) (Δ : XSystem S α ι) :
    maxparEqns Γ (xSubstSo rc' Δ) ≤ maxparEqns Γ (xSubstSo rc Δ) := by
  refine maxparEqns_le fun jt hjt => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  refine le_trans ?_ (le_maxparEqns_of_mem (Γ := Γ) (List.mem_map.mpr ⟨it, hit, rfl⟩))
  cases it with
  | eqn Zs A B =>
    rw [XItem.substSo, XItem.substSo, XItem.maxparEqn, XItem.maxparEqn, max_le_iff]
    exact ⟨le_trans (maxpar_subst_le_subst fun p _ => hle p) (le_max_left _ _),
      le_trans (maxpar_subst_le_subst fun p _ => hle p) (le_max_right _ _)⟩
  | _ => exact Nat.zero_le _

/-- **The same reading the assignments only where the equations look.** This is the form the
`Context` branch needs: there the two assignments differ at a step's own fresh variables as well,
and those the equations the phase carries do not mention. -/
theorem maxparEqns_xSubstSo_mono_of_vars {V : Set (Sigma α)}
    (hle : ∀ p ∈ V, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) {Δ : XSystem S α ι}
    (hV : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ →
      (↑A.varFinset : Set (Sigma α)) ⊆ V ∧ (↑B.varFinset : Set (Sigma α)) ⊆ V) :
    maxparEqns Γ (xSubstSo rc' Δ) ≤ maxparEqns Γ (xSubstSo rc Δ) := by
  refine maxparEqns_le fun jt hjt => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  refine le_trans ?_ (le_maxparEqns_of_mem (Γ := Γ) (List.mem_map.mpr ⟨it, hit, rfl⟩))
  cases it with
  | eqn Zs A B =>
    rw [XItem.substSo, XItem.substSo, XItem.maxparEqn, XItem.maxparEqn, max_le_iff]
    refine ⟨le_trans (maxpar_subst_le_subst fun p hp =>
        hle p ((hV Zs _ A B hit).1 (Finset.mem_coe.mpr hp))) (le_max_left _ _),
      le_trans (maxpar_subst_le_subst fun p hp =>
        hle p ((hV Zs _ A B hit).2 (Finset.mem_coe.mpr hp))) (le_max_right _ _)⟩
  | _ => exact Nat.zero_le _

theorem maxparEqns_xSubstSo_append (Δ₁ Δ₂ : XSystem S α ι) :
    maxparEqns Γ (xSubstSo rc (Δ₁ ++ Δ₂))
      = max (maxparEqns Γ (xSubstSo rc Δ₁)) (maxparEqns Γ (xSubstSo rc Δ₂)) := by
  change maxparEqns Γ ((Δ₁ ++ Δ₂).map (XItem.substSo rc)) = _
  rw [List.map_append, maxparEqns_append Γ]
  rfl

variable [Kinds S]

/-- **A deduction's recipe mentions only what the rules it uses mention.** -/
theorem varFinset_subset_of_xDed {F : Set (XFact S α ι)} {V : Set (Sigma α)}
    (hF : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ V) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t → ↑M.varFinset ⊆ V := by
  intro τ M t h
  induction h with
  | @fact υ N u hq => exact hF ⟨υ, N, u⟩ hq
  | @app υ f hf hpub Ms ts _ ih =>
    intro p hp
    rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    exact ih i (Finset.mem_coe.mpr hp)

/-- **A deduction over totally stratified rules is totally stratified**: every variable of the
recipe it builds has its arity below the parameters one of the rules already needs. -/
theorem xTotStrat_of_xDed {F : Set (XFact S α ι)} (hF : ∀ q ∈ F, XTotStrat Γ q.2.1) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t → XTotStrat Γ M := by
  intro τ M t h
  induction h with
  | @fact υ N u hq => exact hF ⟨υ, N, u⟩ hq
  | @app υ f hf hpub Ms ts hall ih =>
    refine xTotStrat_of_forall fun p hp => ?_
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    refine lt_of_lt_of_le (dedLevel_lt_of_totStrat (ih i) hp) ?_
    rw [maxpar_app]
    exact Finset.le_sup (f := fun j => maxpar Γ (Ms j)) (Finset.mem_univ i)

end Towards

/-! ## `lem:rfun` in general

The thesis' lemma, for a step that records the equations `Ψ₀` and moves the assignment along them.
Its hypotheses are the thesis' (ii)–(iv), read here as: the assignment absorbs the record on the
recipes and evaluates the values as the old one did; it relates to the old one by the equations of
`Ψ₀`, never needs more parameters, and moves only where the old one already needed as many
parameters as `Ψ₀`. The two cases of the proof are the thesis' (1) and (2): either the equations the
step records need more parameters than the two recipes — and then the assignment has not moved on
them at all — or they do not, and `Ψ₀` may be added to the family that identifies the recipes.
-/

section Levels2

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

theorem maxpar_congr_levels {Γ Γ' : XSystem S α ι} (hlev : XLevelsOk Γ Γ') {τ : S.Srt}
    (M : Term S α τ) : maxpar Γ' M = maxpar Γ M :=
  Finset.sup_congr rfl fun p _ => hlev.1 p

theorem maxparEqns_congr_levels {Γ Γ' : XSystem S α ι} (hlev : XLevelsOk Γ Γ') :
    ∀ Δ : XSystem S α ι, maxparEqns Γ' Δ = maxparEqns Γ Δ
  | [] => rfl
  | it :: Δ => by
    rw [maxparEqns_cons, maxparEqns_cons, maxparEqns_congr_levels hlev Δ]
    refine congrArg (fun n => max n (maxparEqns Γ Δ)) ?_
    cases it with
    | eqn Zs A B =>
      rw [XItem.maxparEqn, XItem.maxparEqn, maxpar_congr_levels hlev, maxpar_congr_levels hlev]
    | _ => rfl

/-- Whether an item is an equation, as a decision the lists can filter on. -/
def XItem.isEqn : XItem S α ι → Bool
  | .eqn _ _ _ => true
  | _ => false

end Levels2

section FactsStrat

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-- **A rule of `Φ^S` has a totally stratified recipe**, which is what `lem:rfun` reads off the
family it is given. -/
theorem xTotStrat_of_mem_xFactsStrat {Γ : XSystem S α ι} {q : XFact S α ι}
    (hq : q ∈ xFactsStrat Γ) : XTotStrat Γ q.2.1 := by
  obtain ⟨it, hit, hstrat, hfact⟩ := hq
  cases it with
  | @pub τ' w u =>
    have hf : some (⟨τ', (Term.var w, Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι) = some q :=
      hfact
    simp only [Option.some.injEq] at hf
    subst hf
    exact hstrat
  | @know τ' M u =>
    have hf : some (⟨τ', (M.subst Term.idSubst,
        Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι) = some q := hfact
    simp only [Option.some.injEq] at hf
    subst hf
    rw [Term.subst_id]
    exact hstrat
  | _ => exact absurd hfact (by simp [XItem.fact])

/-- An argument's recipe needs no more parameters than the application's. -/
theorem maxpar_arg_le {Γ : XSystem S α ι} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {Ms : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} (i : Fin (S.arity f))
    (σ : Subst S α α) :
    maxpar Γ ((Ms i).subst σ) ≤ maxpar Γ ((Term.app f hf Ms).subst σ) := by
  refine maxpar_le_of_mem_subterms (q := ⟨S.argSort f i, (Ms i).subst σ⟩) ?_
  rw [Term.subst_app, Term.subterms_app]
  exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)

/-- **A derivation uses only facts whose recipes its own recipe contains**, so the frame may be
restricted to the rules of small enough `maxpar` without losing the derivation. This is the step the
thesis' `Φ₁` refinement rests on — "`X λ' ⊩_{(Φ₁σ')λ'} sλ'`", the rules of arity at most `k₁` being
the only ones a constraint of that arity can use (`cor:appl_narrowing`'s third conclusion). -/
theorem xDed_restrict_maxpar [Kinds S] {Γ : XSystem S α ι} {F : Set (XFact S α ι)} (k : ℕ) :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed F P v → maxpar Γ P ≤ k →
      XDed {q : XFact S α ι | q ∈ F ∧ maxpar Γ q.2.1 ≤ k} P v := by
  intro τ P v h
  induction h with
  | @fact τ' M t hmem => exact fun hP => XDed.fact ⟨hmem, hP⟩
  | @app τ' f hf hpub Ms ts hall ih =>
    intro hP
    refine XDed.app hf hpub Ms ts fun i => ih i (le_trans ?_ hP)
    refine maxpar_le_of_mem_subterms (q := ⟨S.argSort f i, Ms i⟩) ?_
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)

end FactsStrat

section Nodes

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **And the frame may be restricted to the rules whose recipes are nodes of the one being
derived**, which is the other half of the `Φ₁` refinement: it is what rules out the recipe a
`Context-1` step has just published, no node of a constraint's recipe being it (Lemma 4.17(5)). -/
theorem xDed_restrict_sub [Kinds S] {F : Set (XFact S α ι)} {τ₀ : S.Srt} {Q : Term S α τ₀} :
    ∀ {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ}, XDed F P v →
      (⟨τ, P⟩ : (υ : S.Srt) × Term S α υ) ∈ Q.subterms →
      XDed {q : XFact S α ι | q ∈ F ∧
        (⟨q.1, q.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ Q.subterms} P v := by
  intro τ P v h
  induction h with
  | @fact τ' M t hmem => exact fun hP => XDed.fact ⟨hmem, hP⟩
  | @app τ' f hf hpub Ms ts hall ih =>
    intro hP
    refine XDed.app hf hpub Ms ts fun i => ih i (Term.subterms_subset hP ?_)
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)

end Nodes

section RFunGen

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {Γ : XSystem S α ι} {ρ μ rc rc' : Subst S α α}
  {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`lem:rfun`**: the quadruples a step's system owes are the images of those the old one owed. -/
theorem rStar_subst_subset_of_eqns {F : Set (XFact S α ι)} {Ψ₀ Ψ₁ : XSystem S α ι}
    (hrc' : compSo ρ rc' = rc')
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ F, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2))
    (hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₁ → SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hF : ∀ q ∈ F, XTotStrat Γ q.2.1)
    (hFvars : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hpars' : ∀ p ∈ xPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hwf' : ∀ p ∈ xDed Γ, maxpar Γ (rc' p.1 p.2) ≤ dedLevel Γ p)
    {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ rc' lv' (xFactsSubst₂ ρ μ F) (xSubstSo ρ (Ψ₀ ++ Ψ₁)) t ⊆
      quadSubst ρ μ '' rStar Γ rc lv F Ψ₁ t := by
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
  · rw [← isubst_congr_of_xDed hagree (XDed.fact hp),
      ← isubst_isubst_of_compFo (μ := μ) hlv']
    exact ht₁
  · rw [← isubst_congr_of_xDed hagree hded₂, ← isubst_isubst_of_compFo (μ := μ) hlv']
    exact ht₂
  -- and the two recipes are totally stratified, so they need the same parameters either way
  set M₁ := p.2.1 with hM₁def
  have hM₁ : XTotStrat Γ M₁ := hF p hp
  have hM₂ : XTotStrat Γ M₂ := xTotStrat_of_xDed hF hded₂
  have hvars : ∀ q : Sigma α, q ∈ M₁.varFinset ∨ q ∈ M₂.varFinset → q ∉ xPars Γ →
      q ∈ xDed Γ := by
    intro q hq hqpar
    rcases hq with hq | hq
    · rcases hFvars p hp (Finset.mem_coe.mpr hq) with h | h
      · exact absurd h hqpar
      · exact h
    · rcases varFinset_subset_of_xDed hFvars hded₂ (Finset.mem_coe.mpr hq) with h | h
      · exact absurd h hqpar
      · exact h
  have hsame : max (maxpar Γ (M₁.subst rc)) (maxpar Γ (M₂.subst rc))
      = max (maxpar Γ (M₁.subst rc')) (maxpar Γ (M₂.subst rc')) := by
    rw [max_maxpar_subst_of_totStrat hpars (fun q hq hqpar => hwf q (hvars q hq hqpar)) hM₁ hM₂,
      max_maxpar_subst_of_totStrat hpars' (fun q hq hqpar => hwf' q (hvars q hq hqpar)) hM₁ hM₂]
  have hfold : ∀ (C : Term S α p.1), (C.subst ρ).subst rc' = C.subst rc' :=
    fun C => subst_subst_of_compSo hrc' C
  rintro ⟨Ψ₂, hΨ₂, heqv₂, hmax₂⟩
  by_cases hcase : maxparEqns Γ (xSubstSo rc Ψ₀)
      ≤ max (maxpar Γ (M₁.subst rc)) (maxpar Γ (M₂.subst rc))
  · -- the thesis' case (2): the equations the step records may be added to the family
    have hsubapp : (Ψ₀ ++ Ψ₂ : XSystem S α ι) ⊆ Ψ₀ ++ Ψ₁ := by
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (hΨ₂ h)
    refine hmiss ⟨xSubstSo ρ (Ψ₀ ++ Ψ₂), List.map_subset _ hsubapp, ?_, ?_⟩
    · -- the two recipes are identified, going through the old assignment
      rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc']
      have hsub₀ : xSubstSo rc' Ψ₀ ⊆ xSubstSo rc' (Ψ₀ ++ Ψ₂) := by
        change xSubstSo rc' Ψ₀ ⊆ (Ψ₀ ++ Ψ₂).map (XItem.substSo rc')
        rw [List.map_append]
        exact List.subset_append_left _ _
      have hA : XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) (M₁.subst rc') (M₁.subst rc) :=
        (xEqv_subst_of_vars (fun q => (heqv q).mono hsub₀) M₁)
      have hB : XEqv (xSubstSo rc' (Ψ₀ ++ Ψ₂)) (M₂.subst rc) (M₂.subst rc') :=
        (xEqv_subst_of_vars (fun q => (heqv q).mono hsub₀) M₂).symm
      refine hA.trans ((?_ : XEqv _ (M₁.subst rc) (M₂.subst rc)).trans hB)
      exact xEqv_of_xEqv_of_vars heqv
        (fun Zs υ A B hmem => havoid Zs υ A B (hΨ₂ hmem)) heqv₂
    · -- and they need at least the parameters of the enlarged family
      rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc', maxparEqns_xSubstSo_append, ← hsame,
        max_le_iff]
      exact ⟨le_trans (maxparEqns_xSubstSo_mono hmaxpar Ψ₀) hcase,
        le_trans (maxparEqns_xSubstSo_mono hmaxpar Ψ₂) hmax₂⟩
  · -- the thesis' case (1): the assignment has not moved on anything the family mentions
    rw [not_le] at hcase
    have hfix : ∀ q : Sigma α,
        maxpar Γ (rc q.1 q.2) ≤ max (maxpar Γ (M₁.subst rc)) (maxpar Γ (M₂.subst rc)) →
        rc' q.1 q.2 = rc q.1 q.2 := by
      intro q hq
      by_contra hne
      exact absurd (le_trans (hmove q hne) hq) (by omega)
    have hfixM : ∀ {υ : S.Srt} (C : Term S α υ),
        maxpar Γ (C.subst rc) ≤ max (maxpar Γ (M₁.subst rc)) (maxpar Γ (M₂.subst rc)) →
        C.subst rc' = C.subst rc := by
      intro υ C hC
      refine Term.subst_congr fun q hq => ?_
      exact hfix q (le_trans (maxpar_le_maxpar_subst_of_mem hq) hC)
    refine hmiss ⟨xSubstSo ρ Ψ₂, List.map_subset _ (fun _ hx => List.mem_append_right _ (hΨ₂ hx)),
      ?_, ?_⟩
    · -- the same family identifies the images
      rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc',
        hfixM M₁ (le_max_left _ _), hfixM M₂ (le_max_right _ _)]
      refine XEqv.congr_eqns (fun Zs υ A B hmem => ?_) heqv₂
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hbound := le_trans (le_maxparEqns_of_eqn_mem (Γ := Γ) (rc := rc) hmem₁) hmax₂
      rw [← hfixM A₁ (le_trans (le_max_left _ _) hbound),
        ← hfixM B₁ (le_trans (le_max_right _ _) hbound)]
      exact List.mem_map.mpr ⟨XItem.eqn Zs A₁ B₁, hmem₁, rfl⟩
    · rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc',
        hfixM M₁ (le_max_left _ _), hfixM M₂ (le_max_right _ _)]
      refine le_trans (maxparEqns_xSubstSo_mono hmaxpar Ψ₂) hmax₂

/-- **`lem:rfun` where the step does not move the recipes the restricted frame reads.** This is the
form the `Context` branch of the progression lemma needs, and it differs from
`rStar_subst_subset_of_eqns` in its **conclusion**: the family of equations a new quadruple is
missing is drawn from the images of the *old* equations alone, the one the step records not being
needed. That matters, because the equation a `Context` step records is not totally stratified until
the constraints the step created are resolved (finding 69), so it cannot be part of the list a
phase carries.

The thesis' second chaining step in `lem:comp_context` is exactly this (findings 78 and 79). The
frame is cut at `maxpar(M) ≤ k` and is totally stratified, so every variable it can reach has the
arity of its own constraint *strictly* below `k`: in a rule's own recipe directly, in the recipe a
derivation over the frame builds because every variable of that recipe is a variable of one of the
rules used (`exists_fact_of_xDed`), and in an equation `Rfun*`'s side condition admits because that
condition bounds the equation's `maxpar` by the two recipes'. An equation's *bound* variables no
constraint introduces at all (`not_mem_xDed_of_binder`), so there the condition is vacuous. A step
whose recipes move only at arity `k` and above therefore leaves every one of them alone. -/
theorem rStar_subst_subset_of_below {F : Set (XFact S α ι)} {Ψ : XSystem S α ι} {k : ℕ}
    {V : Set (Sigma α)}
    (hwfΓ : XSysWF Γ) (hΨΓ : ∀ it ∈ Ψ, it ∈ Γ)
    (hrc' : compSo ρ rc' = rc')
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ F, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    (hfix : ∀ p ∈ V, (p ∈ xDed Γ → dedLevel Γ p < k) → rc' p.1 p.2 = rc p.1 p.2)
    (hFV : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ V)
    (hΨV : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
      (↑A.varFinset : Set (Sigma α)) ⊆ V ∧ (↑B.varFinset : Set (Sigma α)) ⊆ V)
    (hmaxpar : ∀ p ∈ V, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2))
    (htoteq : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B)
    (hFk : ∀ q ∈ F, maxpar Γ q.2.1 ≤ k)
    (hF : ∀ q ∈ F, XTotStrat Γ q.2.1)
    (hFvars : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ rc' lv' (xFactsSubst₂ ρ μ F) (xSubstSo ρ Ψ) t ⊆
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
  · rw [← isubst_congr_of_xDed hagree (XDed.fact hp), ← isubst_isubst_of_compFo (μ := μ) hlv']
    exact ht₁
  · rw [← isubst_congr_of_xDed hagree hded₂, ← isubst_isubst_of_compFo (μ := μ) hlv']
    exact ht₂
  set M₁ := p.2.1 with hM₁def
  have hM₁ : XTotStrat Γ M₁ := hF p hp
  have hM₂ : XTotStrat Γ M₂ := xTotStrat_of_xDed hF hded₂
  -- every variable the frame can reach has its own constraint strictly below the cut
  have hbelow : ∀ q : Sigma α, q ∈ M₁.varFinset ∨ q ∈ M₂.varFinset →
      q ∈ xDed Γ → dedLevel Γ q < k := by
    intro q hq _
    rcases hq with hq | hq
    · exact lt_of_lt_of_le (dedLevel_lt_of_totStrat hM₁ hq) (hFk p hp)
    · obtain ⟨G, hG, hqG, -, -⟩ := exists_fact_of_xDed hded₂ q hq
      exact lt_of_lt_of_le (dedLevel_lt_of_totStrat (hF G hG) hqG) (hFk G hG)
  have hM₂V : (↑M₂.varFinset : Set (Sigma α)) ⊆ V := by
    intro q hq
    obtain ⟨G, hG, hqG, -, -⟩ := exists_fact_of_xDed hded₂ q (Finset.mem_coe.mp hq)
    exact hFV G hG (Finset.mem_coe.mpr hqG)
  have hfixM : ∀ {υ : S.Srt} (C : Term S α υ), (↑C.varFinset : Set (Sigma α)) ⊆ V →
      (∀ q ∈ C.varFinset, q ∈ xDed Γ → dedLevel Γ q < k) → C.subst rc' = C.subst rc :=
    fun C hV h => Term.subst_congr fun q hq => hfix q (hV (Finset.mem_coe.mpr hq)) (h q hq)
  have hfold : ∀ C : Term S α p.1, (C.subst ρ).subst rc' = C.subst rc' :=
    fun C => subst_subst_of_compSo hrc' C
  have hM₁fix : M₁.subst rc' = M₁.subst rc :=
    hfixM M₁ (hFV p hp) fun q hq => hbelow q (Or.inl hq)
  have hM₂fix : M₂.subst rc' = M₂.subst rc := hfixM M₂ hM₂V fun q hq => hbelow q (Or.inr hq)
  -- and the two recipes need no parameter beyond the cut, so neither does the family
  have hvars : ∀ q : Sigma α, q ∈ M₁.varFinset ∨ q ∈ M₂.varFinset → q ∉ xPars Γ →
      q ∈ xDed Γ := by
    intro q hq hqpar
    rcases hq with hq | hq
    · exact (hFvars p hp (Finset.mem_coe.mpr hq)).resolve_left hqpar
    · exact (varFinset_subset_of_xDed hFvars hded₂ (Finset.mem_coe.mpr hq)).resolve_left hqpar
  have hM₂k : maxpar Γ M₂ ≤ k := by
    rw [maxpar]
    refine Finset.sup_le fun q hq => ?_
    obtain ⟨G, hG, hqG, -, -⟩ := exists_fact_of_xDed hded₂ q hq
    exact le_trans (parLevel_le_maxpar hqG) (hFk G hG)
  have hsame : max (maxpar Γ (M₁.subst rc)) (maxpar Γ (M₂.subst rc)) ≤ k := by
    rw [max_maxpar_subst_of_totStrat hpars (fun q hq hqpar => hwf q (hvars q hq hqpar)) hM₁ hM₂]
    exact max_le (hFk p hp) hM₂k
  rintro ⟨Ψ₂, hΨ₂, heqv₂, hmax₂⟩
  refine hmiss ⟨xSubstSo ρ Ψ₂, List.map_subset _ hΨ₂, ?_, ?_⟩
  · rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc', hM₁fix, hM₂fix]
    refine XEqv.congr_eqns (fun Zs υ A B hmem => ?_) heqv₂
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    have hbound := le_trans (le_maxparEqns_of_eqn_mem (Γ := Γ) (rc := rc) hmem₁) hmax₂
    have hAB : ∀ C : Term S α υ, (C = A₁ ∨ C = B₁) →
        ∀ q ∈ C.varFinset, q ∈ xDed Γ → dedLevel Γ q < k := by
      intro C hC q hq hqd
      have hZ : q ∉ Zs := fun hc =>
        not_mem_xDed_of_binder hwfΓ ⟨υ, A₁, B₁, hΨΓ _ (hΨ₂ hmem₁)⟩ hc hqd
      have hmem' : q ∈ A₁.varFinset ∪ B₁.varFinset := by
        rcases hC with rfl | rfl
        · exact Finset.mem_union_left _ hq
        · exact Finset.mem_union_right _ hq
      refine lt_of_lt_of_le (htoteq Zs υ A₁ B₁ (hΨ₂ hmem₁) q hmem' hZ) ?_
      refine le_trans (max_le_max (maxpar_le_maxpar_subst hpars A₁)
        (maxpar_le_maxpar_subst hpars B₁)) ?_
      exact le_trans hbound hsame
    rw [← hfixM A₁ (hΨV Zs υ A₁ B₁ (hΨ₂ hmem₁)).1 (hAB A₁ (Or.inl rfl)),
      ← hfixM B₁ (hΨV Zs υ A₁ B₁ (hΨ₂ hmem₁)).2 (hAB B₁ (Or.inr rfl))]
    exact List.mem_map.mpr ⟨XItem.eqn Zs A₁ B₁, hmem₁, rfl⟩
  · rw [hfold, hfold, xSubstSo_xSubstSo_of_compSo hrc', hM₁fix, hM₂fix]
    refine le_trans (maxparEqns_xSubstSo_mono_of_vars hmaxpar
      (fun Zs ν A B hmem => hΨV Zs ν A B (hΨ₂ hmem))) hmax₂

/-! ## The third component at a step

What a rule does to the quadruples is what `lem:rfun` describes, once three things are said: the
levels are read in either system (no rule moves a parameter), the totally stratified rules of the
new system are images of the old ones — the thesis' `(Φ')^S = Φ^S σ'` — and its equations include
the images of the old ones. Then the third component does not grow.
-/

/-- **The quadruples do not depend on where the levels are read.** -/
theorem rStar_congr_levels {Γ Γ' : XSystem S α ι} (hlev : XLevelsOk Γ Γ')
    {F : Set (XFact S α ι)} {Ψ : XSystem S α ι} {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ' rc lv F Ψ t = rStar Γ rc lv F Ψ t := by
  ext q
  rw [rStar, rStar, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => not_congr (exists_congr fun Ψ₀ => and_congr_right fun _ =>
      and_congr_right fun _ => ?_)
  rw [maxparEqns_congr_levels hlev, maxpar_congr_levels hlev, maxpar_congr_levels hlev]

/-- More rules, more quadruples. -/
theorem rStar_mono_facts {Γ : XSystem S α ι} {F F' : Set (XFact S α ι)} (h : F ⊆ F')
    {Ψ : XSystem S α ι} {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ rc lv F Ψ t ⊆ rStar Γ rc lv F' Ψ t := by
  rintro q ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩
  exact ⟨h hq₁, hq₂.mono h, hq₃, hq₄, hq₅⟩

/-- More equations, fewer: an equation the system has is one that may identify two recipes. -/
theorem rStar_anti_eqns {Γ : XSystem S α ι} {F : Set (XFact S α ι)} {Ψ Ψ' : XSystem S α ι}
    (h : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ')
    {τ : S.Srt} {t : Val S α ι τ} : rStar Γ rc lv F Ψ' t ⊆ rStar Γ rc lv F Ψ t := by
  rintro q ⟨hq₁, hq₂, hq₃, hq₄, hq₅⟩
  refine ⟨hq₁, hq₂, hq₃, hq₄, ?_⟩
  rintro ⟨Ψ₀, hΨ₀, heq, hmax⟩
  refine hq₅ ⟨Ψ₀.filter XItem.isEqn, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxΨ, hxeq⟩ := List.mem_filter.mp hx
    cases x with
    | eqn Zs A B => exact h Zs _ A B (hΨ₀ hxΨ)
    | _ => exact absurd hxeq (by simp [XItem.isEqn])
  · refine XEqv.congr_eqns (fun Zs υ A B hmem => ?_) heq
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    refine List.mem_map.mpr ⟨XItem.eqn Zs A₁ B₁, List.mem_filter.mpr ⟨hmem₁, ?_⟩, rfl⟩
    simp [XItem.isEqn]
  · refine le_trans (maxparEqns_le fun jt hjt => ?_) hmax
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
    exact le_maxparEqns_of_mem (Γ := Γ)
      (List.mem_map.mpr ⟨it, (List.mem_filter.mp hit).1, rfl⟩)

/-- **And the quadruples do not see the items that are not equations**, so reading `Rfun*` over the
system's own equations is reading it over the system. -/
theorem rStar_filter_isEqn {Γ : XSystem S α ι} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {F : Set (XFact S α ι)} {τ : S.Srt}
    {t : Val S α ι τ} :
    rStar Γ rc lv F (Γ.filter XItem.isEqn) t = rStar Γ rc lv F Γ t :=
  Set.eq_of_subset_of_subset
    (rStar_anti_eqns fun _ _ _ _ h => List.mem_filter.mpr ⟨h, rfl⟩)
    (rStar_anti_eqns fun _ _ _ _ h => (List.mem_filter.mp h).1)

/-- **`lem:rfun` with `Ψ₀` empty, at a named set of equations**: this is the form the three
pre-resolution rules and the main rules that record no equation have, and the form the progression
lemma carries between phases (finding 69). -/
theorem rStar_le_of_step_simple {Γ Γ' Ψ Ψ' : XSystem S α ι} {F F' : Set (XFact S α ι)}
    (hlev : XLevelsOk Γ Γ')
    (hrcc : compSo ρ rc = rc) (hlvv : compFo μ lv = lv)
    (hfacts : F' ⊆ xFactsSubst₂ ρ μ F)
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo ρ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ')
    {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ' rc lv F' Ψ' t ⊆ quadSubst ρ μ '' rStar Γ rc lv F Ψ t := by
  rw [rStar_congr_levels hlev]
  refine subset_trans (rStar_mono_facts hfacts) ?_
  refine subset_trans (rStar_anti_eqns heqns) ?_
  exact rStar_subst_subset hrcc hlvv

/-- **The third component does not grow at a step.** -/
theorem rFun_le_of_step {Γ Γ' : XSystem S α ι} (hlev : XLevelsOk Γ Γ')
    (hfin : RFinite Γ rc lv) (hfin' : RFinite Γ' rc lv) (hrcc : compSo ρ rc = rc)
    (hlvv : compFo μ lv = lv)
    (hfacts : xFactsStrat Γ' ⊆ xFactsSubst₂ ρ μ (xFactsStrat Γ))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo ρ Γ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ') :
    rFun Γ' rc lv ≤ rFun Γ rc lv :=
  rFun_le_of_subset hfin hfin' (quadSubst ρ μ) fun _ =>
    rStar_le_of_step_simple hlev hrcc hlvv hfacts heqns

/-- **The third component reads the assignment only at the variables the system mentions.** This is
what the rules that *extend* the assignment at a fresh variable need: the old system's quadruples
are the same read at either assignment, so their comparison is the one `Procedure/Reduce.lean`
proves. -/
theorem rStar_congr_rc {Γ Ψ : XSystem S α ι} {F : Set (XFact S α ι)}
    (hΨ : ∀ it ∈ Ψ, it ∈ Γ)
    (hFvars : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) {τ : S.Srt} (t : Val S α ι τ) :
    rStar Γ rc' lv F Ψ t = rStar Γ rc lv F Ψ t := by
  -- the recipes of the system, and those the quadruples name, read the same either way
  have hss : ∀ (σ₁ σ₂ : Subst S α α), (∀ p ∈ xVars Γ, σ₁ p.1 p.2 = σ₂ p.1 p.2) →
      ∀ Δ : XSystem S α ι, (∀ it ∈ Δ, it ∈ Γ) → xSubstSo σ₁ Δ = xSubstSo σ₂ Δ := by
    intro σ₁ σ₂ hag Δ hsub
    refine List.map_congr_left fun it hit => ?_
    have hrecv : ∀ p ∈ XItem.recipeVars it, σ₁ p.1 p.2 = σ₂ p.1 p.2 := fun p hp =>
      hag p (mem_xVars_of_mem_recipeVars (hsub it hit) hp)
    cases it with
    | know M u =>
      rw [XItem.substSo, XItem.substSo, Term.subst_congr fun q hq =>
        hrecv q (by rw [XItem.recipeVars]; exact Finset.mem_coe.mpr hq)]
    | eqn Zs A B =>
      rw [XItem.substSo, XItem.substSo,
        Term.subst_congr (fun q hq => hrecv q (Or.inl (Finset.mem_coe.mpr hq))),
        Term.subst_congr (fun q hq => hrecv q (Or.inr (Finset.mem_coe.mpr hq)))]
    | solSo Y M =>
      rw [XItem.substSo, XItem.substSo, Term.subst_congr fun q hq =>
        hrecv q (by rw [XItem.recipeVars]; exact Finset.mem_coe.mpr hq)]
    | _ => rfl
  have key : ∀ (σ₁ σ₂ : Subst S α α), (∀ p ∈ xVars Γ, σ₁ p.1 p.2 = σ₂ p.1 p.2) →
      ∀ q : Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ,
        q ∈ rStar Γ σ₁ lv F Ψ t → q ∈ rStar Γ σ₂ lv F Ψ t := by
    intro σ₁ σ₂ hag q hmem
    obtain ⟨hfact, hded, ht₁, ht₂, hmiss⟩ := hmem
    -- the two recipes of the quadruple are the system's own
    have hbound : ∀ p : Sigma α, p ∈ xPars Γ ∪ xDed Γ → p ∈ xVars Γ := by
      intro p hp
      rcases hp with hp | hp
      · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hp))
      · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
    have h1 : (q.1).subst σ₁ = (q.1).subst σ₂ :=
      Term.subst_congr fun p hp =>
        hag p (hbound p (hFvars _ hfact (Finset.mem_coe.mpr hp)))
    have h2 : (q.2.2.1).subst σ₁ = (q.2.2.1).subst σ₂ :=
      Term.subst_congr fun p hp =>
        hag p (hbound p (varFinset_subset_of_xDed
          (fun r hr => hFvars r hr) hded (Finset.mem_coe.mpr hp)))
    refine ⟨hfact, hded, ht₁, ht₂, ?_⟩
    rintro ⟨Ψ₀, hΨ₀, heqv, hmax⟩
    refine hmiss ⟨Ψ₀, hΨ₀, ?_, ?_⟩
    · rw [hss σ₁ σ₂ hag Ψ₀ fun it hit => hΨ it (hΨ₀ hit), h1, h2]
      exact heqv
    · rw [hss σ₁ σ₂ hag Ψ₀ fun it hit => hΨ it (hΨ₀ hit), h1, h2]
      exact hmax
  exact Set.eq_of_subset_of_subset (key rc' rc hagree)
    (key rc rc' fun p hp => (hagree p hp).symm)

/-- **And so does `R(λ,Σ,t)`**, which is it at the system's own equations. -/
theorem rSet_congr_rc {Γ : XSystem S α ι}
    (hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) {τ : S.Srt} (t : Val S α ι τ) :
    rSet Γ rc' lv t = rSet Γ rc lv t :=
  rStar_congr_rc (fun _ hit => hit) hFvars hagree t

/-- **And so does the component itself.** -/
theorem rFun_congr_rc {Γ : XSystem S α ι}
    (hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) : rFun Γ rc' lv = rFun Γ rc lv := by
  have h : ∀ (υ : S.Srt) (u : Val S α ι υ), rSet Γ rc' lv u = rSet Γ rc lv u :=
    fun _ u => rSet_congr_rc hFvars hagree u
  have hsets : {q : SVal S α ι | (rSet Γ rc' lv q.2).Nonempty}
      = {q : SVal S α ι | (rSet Γ rc lv q.2).Nonempty} := by
    ext q
    simp only [Set.mem_ofPred_eq, h]
  refine Finsupp.ext fun q => ?_
  rw [rFun, rFun]
  split <;> split
  · simp only [Finsupp.onFinset_apply, h]
  · rename_i hpos hneg
    exact absurd (hsets ▸ hpos) hneg
  · rename_i hneg hpos
    exact absurd (hsets.symm ▸ hpos) hneg
  · rfl

/-- **So does the whole measure**, the other three components not reading the recipes at all. -/
theorem measOf_congr_rc {R : Rules S α} [Fintype ι]
    (hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) :
    measOf R rc' lv Γ = measOf R rc lv Γ := by
  rw [measOf, measOf, rFun_congr_rc hFvars hagree]

/-- **`lem:rfun` in the form the progression lemma carries it**: the quadruples a step's system owes
at a named set of equations are the images of those the old one owed at the equations it carried.
The thesis states exactly this — `Rfun*(λ', Φ₁σ', (Ψ₀ ∪ Ψ₁)σ', t) ⊆ Rfun*(λ, Φ₁, Ψ₁, t)σ'` in
`lem:comp_coalesce`, and `Φ₁μ` and `Ψ` in the two cases of `lem:comp_prio` that open with a
`Context` or a `Narrowing` step — and the reason it has to be stated at a *named* `Ψ` rather than at
the system's own equations is finding 69: the equation a `Relate` or a `Context` step records is not
totally stratified until the constraint it created is resolved, and the completeness lemma of
`Coalesce` reads total stratification off `Ψ`. -/
theorem rStar_le_of_step {Γ Γ' Ψ₀ Ψ₁ Ψ' : XSystem S α ι} {F F' : Set (XFact S α ι)}
    (hlev : XLevelsOk Γ Γ')
    (hrc' : compSo ρ rc' = rc')
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ F, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2))
    (hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₁ → SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hF : ∀ q ∈ F, XTotStrat Γ q.2.1)
    (hFvars : ∀ q ∈ F, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hpars' : ∀ p ∈ xPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hwf' : ∀ p ∈ xDed Γ, maxpar Γ (rc' p.1 p.2) ≤ dedLevel Γ p)
    (hfacts : F' ⊆ xFactsSubst₂ ρ μ F)
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo ρ (Ψ₀ ++ Ψ₁) →
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ')
    {τ : S.Srt} {t : Val S α ι τ} :
    rStar Γ' rc' lv' F' Ψ' t ⊆ quadSubst ρ μ '' rStar Γ rc lv F Ψ₁ t := by
  rw [rStar_congr_levels hlev]
  refine subset_trans (rStar_mono_facts hfacts) ?_
  refine subset_trans (rStar_anti_eqns heqns) ?_
  exact rStar_subst_subset_of_eqns hrc' hlv' hagree heqv hmaxpar hmove havoid hF hFvars hpars
    hwf hpars' hwf'

/-- **And the same when the assignment moves**, which is `Discard`'s case: the new assignment is
related to the old one by the equations `Ψ₀` the step records, needs no more parameters, and has
moved only where those equations reach — Lemma 4.18's conclusions, which are `lem:rfun`'s
hypotheses. -/
theorem rFun_le_of_step' {Γ Γ' Ψ₀ : XSystem S α ι} (hlev : XLevelsOk Γ Γ')
    (hfin : RFinite Γ rc lv) (hfin' : RFinite Γ' rc' lv') (hrc' : compSo ρ rc' = rc')
    (hlv' : compFo μ lv' = lv')
    (hagree : ∀ q ∈ xFactsStrat Γ, ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2)
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2))
    (hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hpars : ∀ p ∈ xPars Γ, rc p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hpars' : ∀ p ∈ xPars Γ, rc' p.1 p.2 = Term.var p.2)
    (hwf' : ∀ p ∈ xDed Γ, maxpar Γ (rc' p.1 p.2) ≤ dedLevel Γ p)
    (hfacts : xFactsStrat Γ' ⊆ xFactsSubst₂ ρ μ (xFactsStrat Γ))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo ρ (Ψ₀ ++ Γ) →
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ') :
    rFun Γ' rc' lv' ≤ rFun Γ rc lv :=
  rFun_le_of_subset hfin hfin' (quadSubst ρ μ) fun _ =>
    rStar_le_of_step hlev hrc' hlv' hagree heqv hmaxpar hmove havoid
      (fun _ hq => xTotStrat_of_mem_xFactsStrat hq) hFvars hpars hwf hpars' hwf' hfacts heqns

end RFunGen

end RFun

/-! ## The equations the system already has

`Coalesce` replaces one constraint's recipe by the other's, so the recipe assignment *moves*, and
the third component's comparison then asks that the two recipes be `≐`-equal over equations the
system **already** has. The thesis asks for that by a hypothesis: no quadruple is missing an
equation at the value the two constraints ask for. This is what that hypothesis gives — two
derivations of one value have `≐`-equal recipes, by an induction that meets the hypothesis wherever
one of the two is a rule of the frame.
-/

section Cut

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **Cutting a derived equation**: what one equation proves, the equations that prove *it* prove.
An equation with no bound variables has only itself for an instance, so a proof that uses it uses it
as it stands. -/
theorem XEqv.cut {Δ : XSystem S α ι} {τ₀ : S.Srt} {A B : Term S α τ₀} (hAB : XEqv Δ A B) :
    ∀ {τ : S.Srt} {M N : Term S α τ},
      XEqv ([XItem.eqn [] A B] : XSystem S α ι) M N → XEqv Δ M N := by
  classical
  intro τ M N h
  induction h with
  | @step Zs υ M₀ N₀ hit σ hσ =>
    have hsing := List.mem_singleton.mp hit
    simp only [XItem.eqn.injEq] at hsing
    obtain ⟨rfl, rfl, hM, hN⟩ := hsing
    rw [Term.subst_eq_self_of_eq_var (fun p _ => hσ p.1 p.2 (by simp)),
      Term.subst_eq_self_of_eq_var (fun p _ => hσ p.1 p.2 (by simp))]
    obtain rfl : M₀ = A := eq_of_heq hM
    obtain rfl : N₀ = B := eq_of_heq hN
    exact hAB
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

end Cut

section Missing

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  [Nonempty ι] {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Two derivations of one value have `≐`-equal recipes**, and the hypothesis is needed only at
the value they derive and the values *below* it: the induction descends into the arguments, and it
is there, not everywhere, that the quadruples must not be missing an equation. `P` is any property
of closed values closed under taking an argument — the thesis takes "being a subterm of `t₀`", `t₀`
being the value `Relate` fired at, which is what makes `lem:comp_prio`'s first case work
(finding 64). -/
theorem exists_eqns_of_rSet_empty_on {Γ Ψ : XSystem S α ι} {P : SVal S α ι → Prop}
    {F : Set (XFact S α ι)}
    (hclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅) :
    ∀ {τ : S.Srt} {N₁ : Term S α τ} {v₁ : Val S α ι τ}, XDed F N₁ v₁ →
      ∀ {N₂ : Term S α τ} {v₂ : Val S α ι τ}, XDed F N₂ v₂ →
        Val.isubst lv v₁ = Val.isubst lv v₂ → P ⟨τ, Val.isubst lv v₁⟩ →
        ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Ψ ∧ XEqv (xSubstSo rc Ψ₀) (N₁.subst rc) (N₂.subst rc) ∧
          maxparEqns Γ (xSubstSo rc Ψ₀)
            ≤ max (maxpar Γ (N₁.subst rc)) (maxpar Γ (N₂.subst rc)) := by
  -- one of the two being a rule of the frame, the hypothesis applies to the quadruple
  have hpair : ∀ {τ : S.Srt} {M N : Term S α τ} {t₁ t₂ : Val S α ι τ},
      (⟨τ, M, t₁⟩ : XFact S α ι) ∈ F → XDed F N t₂ →
      Val.isubst lv t₁ = Val.isubst lv t₂ → P ⟨τ, Val.isubst lv t₁⟩ →
      ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Ψ ∧ XEqv (xSubstSo rc Ψ₀) (M.subst rc) (N.subst rc) ∧
        maxparEqns Γ (xSubstSo rc Ψ₀)
          ≤ max (maxpar Γ (M.subst rc)) (maxpar Γ (N.subst rc)) := by
    intro τ M N t₁ t₂ hmem hded hval hP
    by_contra hc
    have hin : (M, t₁, N, t₂) ∈ rStar Γ rc lv F Ψ (Val.isubst lv t₁) :=
      ⟨hmem, hded, rfl, hval.symm, hc⟩
    rw [hempty ⟨τ, Val.isubst lv t₁⟩ hP] at hin
    exact absurd hin (Set.notMem_empty _)
  intro τ N₁ v₁ h₁
  induction h₁ with
  | fact hmem => exact fun h₂ hval hP => hpair hmem h₂ hval hP
  | @app τ' f hf hpub Ms ts hall ih =>
    intro N₂ v₂ h₂ hval hP
    rcases h₂.cases_app with hmem | ⟨g, hg, Ns, ss, -, rfl, rfl, hall'⟩
    · obtain ⟨Ψ₀, hsub, heqv, hmax⟩ :=
        hpair hmem (.app hf hpub Ms ts hall) hval.symm (hval ▸ hP)
      exact ⟨Ψ₀, hsub, heqv.symm, le_trans hmax (le_of_eq (max_comm _ _))⟩
    -- the property descends to the arguments
    have hPargs : ∀ i, P ⟨S.argSort f i, Val.isubst lv (ts i)⟩ := by
      refine hclosed τ' f hf (fun i => Val.isubst lv (ts i)) ?_
      refine Eq.mp (congrArg (fun u => P ⟨τ', u⟩) ?_) hP
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    -- the two values have the same head, so the arguments' instances agree
    have hgf : g = f := by
      have hj := congrFun hval (Classical.arbitrary ι)
      rw [Val.isubst, Val.isubst, Term.subst_app, Term.subst_app, Term.app.injEq] at hj
      exact hj.1.symm
    subst hgf
    have hargs : ∀ i, Val.isubst lv (ts i) = Val.isubst lv (ss i) := by
      intro i
      funext j
      have hj := congrFun hval j
      rw [Val.isubst, Val.isubst, Term.subst_app, Term.subst_app, Term.app.injEq] at hj
      exact congrFun (eq_of_heq hj.2) i
    · -- the arguments, and the union of what they need
      choose Ψs hsubs heqvs hmaxs using fun i => ih i (hall' i) (hargs i) (hPargs i)
      refine ⟨(List.ofFn Ψs).flatten, ?_, ?_, ?_⟩
      · intro it hit
        obtain ⟨Δ, hΔ, hit'⟩ := List.mem_flatten.mp hit
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΔ
        exact hsubs i hit'
      · rw [Term.subst_app, Term.subst_app]
        refine XEqv.app hf _ _ fun i => (heqvs i).mono ?_
        intro it hit
        obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
        exact List.mem_map.mpr ⟨it₀,
          List.mem_flatten.mpr ⟨Ψs i, List.mem_ofFn.mpr ⟨i, rfl⟩, hit₀⟩, rfl⟩
      · refine maxparEqns_le fun jt hjt => ?_
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
        obtain ⟨Δ, hΔ, hit'⟩ := List.mem_flatten.mp hit
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hΔ
        refine le_trans (le_maxparEqns_of_mem (Γ := Γ) (List.mem_map.mpr ⟨it, hit', rfl⟩)) ?_
        exact le_trans (hmaxs i) (max_le_max (maxpar_arg_le i rc) (maxpar_arg_le i rc))

/-- **The same with the hypothesis read everywhere, and over the system's own equations**, which is
the form the dispatch has where the progression lemma has already run `Relate` to exhaustion. -/
theorem exists_eqns_of_rSet_empty {Γ : XSystem S α ι}
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) {τ : S.Srt} {N₁ : Term S α τ}
    {v₁ : Val S α ι τ} (h₁ : XDed (xFactsStrat Γ) N₁ v₁) {N₂ : Term S α τ} {v₂ : Val S α ι τ}
    (h₂ : XDed (xFactsStrat Γ) N₂ v₂) (hval : Val.isubst lv v₁ = Val.isubst lv v₂) :
    ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Γ ∧ XEqv (xSubstSo rc Ψ₀) (N₁.subst rc) (N₂.subst rc) ∧
      maxparEqns Γ (xSubstSo rc Ψ₀)
        ≤ max (maxpar Γ (N₁.subst rc)) (maxpar Γ (N₂.subst rc)) :=
  exists_eqns_of_rSet_empty_on (P := fun _ => True) (F := xFactsStrat Γ)
    (fun _ _ _ _ _ _ => trivial) (fun q _ => hempty q) h₁ h₂ hval trivial

end Missing

/-! ## A minimal value whose equations are missing

`lem:comp_prio`'s first case takes a closed `R`-reduced `t₀` with `R(λ,Σ,t₀) ≠ ∅` **minimal for the
subterm order** and applies `Relate` there: minimality is exactly what makes the sets empty at every
*strict* subterm of `t₀`, which is what the lemmas of the rules that follow it ask for. The subterm
order on values is the order on their components (finding 48), and the minimal element exists
because the size of a component drops along it. -/

section Minimal

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Some value of a class misses an equation, so a minimal one does.** The index is an argument
rather than an instance: at `ι = Unit` it is the only one, and the statement is the thesis'. The
class is there because the thesis' `Rfun` is read at closed **`R`-reduced** values only, and so the
minimality it needs is minimality among those (finding 71). -/
theorem exists_rSet_nonempty_min_on {Γ : XSystem S α ι} (i₀ : ι) {Q : SVal S α ι → Prop}
    (h : ∃ q : SVal S α ι, Q q ∧ (rSet Γ rc lv q.2).Nonempty) :
    ∃ q : SVal S α ι, Q q ∧ (rSet Γ rc lv q.2).Nonempty ∧
      ∀ (υ : S.Srt) (u : Val S α ι υ), Q ⟨υ, u⟩ → IsProperSubterm (u i₀) (q.2 i₀) →
        rSet Γ rc lv u = ∅ := by
  classical
  have hex : ∃ n : ℕ, ∃ q : SVal S α ι, (Q q ∧ (rSet Γ rc lv q.2).Nonempty)
      ∧ (q.2 i₀).size = n := by
    obtain ⟨q, hQ, hq⟩ := h
    exact ⟨(q.2 i₀).size, q, ⟨hQ, hq⟩, rfl⟩
  obtain ⟨q, ⟨hQ, hq⟩, hsize⟩ := Nat.find_spec hex
  refine ⟨q, hQ, hq, fun υ u hQu hu => ?_⟩
  by_contra hc
  refine Nat.find_min hex (m := (u i₀).size) ?_
    ⟨⟨υ, u⟩, ⟨hQu, Set.nonempty_iff_ne_empty.mpr hc⟩, rfl⟩
  have h1 := Term.size_lt_of_isProperSubterm hu
  omega

/-- **And with no class at all**, which is the form that reads every value. -/
theorem exists_rSet_nonempty_min {Γ : XSystem S α ι} (i₀ : ι)
    (h : ∃ q : SVal S α ι, (rSet Γ rc lv q.2).Nonempty) :
    ∃ q : SVal S α ι, (rSet Γ rc lv q.2).Nonempty ∧
      ∀ (υ : S.Srt) (u : Val S α ι υ), IsProperSubterm (u i₀) (q.2 i₀) → rSet Γ rc lv u = ∅ := by
  obtain ⟨q, -, hq, hmin⟩ :=
    exists_rSet_nonempty_min_on (Q := fun _ => True) i₀ (h.imp fun _ hq => ⟨trivial, hq⟩)
  exact ⟨q, hq, fun υ u hu => hmin υ u trivial hu⟩

end Minimal

end Procedure
