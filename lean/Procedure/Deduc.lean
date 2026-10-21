import Procedure.Strat

/-!
# §4.3.4: how the rules carry deducibility

`lem:inv_deduc_local` and `lem:inv_deduc_global` follow the two relations `⋈_Ψ` and `▷_{Φ,𝒞}` along
a derivation: what the attacker could compute before a rule, it can still compute after — with the
recipes substituted, up to an equation the step records, and with the values substituted and
possibly reduced.

Two statements are proved together, because the induction needs both: **the equations of the old
system are equations of the new one** (`XCarries.eqns`, which is `lem:subst_equations` plus the
observation that no rule drops an equation) and **its deducibilities are deducibilities of the new
one** (`XCarries.ded`). Composing the second along a derivation uses the first at every step, which
is why `lem:inv_deduc_global` is a single induction.

The thesis' conclusion carries a third component, `Mσ' ⪰ M'`, the stratification pre-order on
recipes. On a list the arities are positions, and that pre-order is what §4.5's measure needs rather
than §4.3.4; it is left with the rest of the arity layer (`PLAN-CH4.md`). What is kept of it is the
information §4.4 uses: the replacing recipe of `Discard` is legal where the discarded rule was
(`XRecipeOpen Γ₁ N`, the rule's own side condition).

This is `lem:inv_deduc_global`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Values reduce componentwise -/

section Reduces

/-- `u ←*_R t` of §4.3.4, read componentwise on the components of a value. -/
def XReduces (R : Rules S α) {τ : S.Srt} (t u : Val S α ι τ) : Prop :=
  ∀ i, Relation.ReflTransGen (Step R) (t i) (u i)

theorem XReduces.refl (R : Rules S α) {τ : S.Srt} (t : Val S α ι τ) : XReduces R t t :=
  fun _ => .refl

theorem XReduces.trans {R : Rules S α} {τ : S.Srt} {t u v : Val S α ι τ} (h : XReduces R t u)
    (h' : XReduces R u v) : XReduces R t v := fun i => (h i).trans (h' i)

/-- A reduction survives substituting the values. -/
theorem XReduces.isubst {R : Rules S α} {τ : S.Srt} {t u : Val S α ι τ} (h : XReduces R t u)
    (μ : Subst S α α) :
    XReduces R (Val.isubst (diag μ) t) (Val.isubst (diag μ) u) := fun i => by
  have h1 := Step.reflTransGen_subst (h i) μ
  exact h1

/-- And a public symbol applied to reducing values reduces. -/
theorem XReduces.app {R : Rules S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {ts us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (h : ∀ i, XReduces R (ts i) (us i)) :
    XReduces R (fun j => .app f hf fun i => ts i j) (fun j => .app f hf fun i => us i j) :=
  fun j => Step.reflTransGen_congr_all fun i => h i j

/-- Substituting the values of a system by the identity changes nothing. -/
@[simp] theorem isubst_diag_id {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag (Term.idSubst : Subst S α α)) t = t := by
  funext i
  exact Term.subst_id (t i)

/-- Substituting the recipes by the identity leaves an item alone. -/
@[simp] theorem XItem.substSo_id (it : XItem S α ι) :
    XItem.substSo (Term.idSubst : Subst S α α) it = it := by
  cases it <;> simp [XItem.substSo]

/-- Substituting the values by the identity leaves an item alone. -/
@[simp] theorem XItem.substFo_id (it : XItem S α ι) :
    XItem.substFo (Term.idSubst : Subst S α α) it = it := by
  cases it <;> simp [XItem.substFo]

section Fix

variable [DecidableEq (Sigma α)]

/-- **A record that fixes an item's recipe variables fixes the item**: those are exactly the
variables substituting the recipes touches. -/
theorem XItem.substSo_eq_self_of_fix {ρ : Subst S α α} {it : XItem S α ι}
    (h : ∀ p ∈ XItem.recipeVars it, ρ p.1 p.2 = Term.var p.2) : XItem.substSo ρ it = it := by
  cases it with
  | know M t =>
    rw [XItem.substSo, Term.subst_eq_self_of_eq_var fun p hp => h p (Finset.mem_coe.mpr hp)]
  | eqn Zs M N =>
    rw [XItem.substSo,
      Term.subst_eq_self_of_eq_var fun p hp => h p (Or.inl (Finset.mem_coe.mpr hp)),
      Term.subst_eq_self_of_eq_var fun p hp => h p (Or.inr (Finset.mem_coe.mpr hp))]
  | solSo X M =>
    rw [XItem.substSo, Term.subst_eq_self_of_eq_var fun p hp => h p (Finset.mem_coe.mpr hp)]
  | _ => rfl

/-- **And so it fixes every item of a system whose variables it fixes** — which is what the
endgame's list equality compares, the record of a unification-free run being the identity on the
system the step it follows started from. -/
theorem xSubstSo_eq_self_of_fix {Γ : XSystem S α ι} {ρ : Subst S α α}
    (h : ∀ p ∈ xVars Γ, ρ p.1 p.2 = Term.var p.2) : xSubstSo ρ Γ = Γ := by
  rw [xSubstSo]
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  exact XItem.substSo_eq_self_of_fix fun p hp => h p (mem_xVars_of_mem_recipeVars hit hp)

end Fix

/-- A `pub` item is narrowed to itself: it carries no value. -/
theorem XItem.Narrows.pub_fwd {ρ₀ : ElemRepl S α} {τ : S.Srt} {w : α τ}
    {jt : XItem S α ι} (h : XItem.Narrows ρ₀ (XItem.pub w) jt) :
    jt = XItem.pub w := by
  cases h with
  | pub w₀ => rfl

/-- A rule of `Φ` keeps its recipe. -/
theorem XItem.Narrows.know_fwd {ρ₀ : ElemRepl S α} {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}
    {jt : XItem S α ι} (h : XItem.Narrows ρ₀ (XItem.know N t) jt) :
    ∃ t' : Val S α ι τ, jt = XItem.know N t' ∧ ∀ i, SynReplaces ρ₀ (t i) (t' i) := by
  cases h with
  | know N₀ h₀ => exact ⟨_, rfl, h₀⟩

/-- A constraint keeps its variable. -/
theorem XItem.Narrows.ded_fwd {ρ₀ : ElemRepl S α} {τ : S.Srt} {Y : α τ} {t : Val S α ι τ}
    {jt : XItem S α ι} (h : XItem.Narrows ρ₀ (XItem.ded Y t) jt) :
    ∃ t' : Val S α ι τ, jt = XItem.ded Y t' ∧ ∀ i, SynReplaces ρ₀ (t i) (t' i) := by
  cases h with
  | ded Y₀ h₀ => exact ⟨_, rfl, h₀⟩

/-- An equation is left alone. -/
theorem XItem.Narrows.eqn_fwd {ρ₀ : ElemRepl S α} {Zs : List (Sigma α)} {τ : S.Srt}
    {N₁ N₂ : Term S α τ} {jt : XItem S α ι} (h : XItem.Narrows ρ₀ (XItem.eqn Zs N₁ N₂) jt) :
    jt = XItem.eqn Zs N₁ N₂ := by
  cases h with
  | eqn Zs₀ M₀ N₀ => rfl

/-- **`Narrowing` replaces a value by a reduct of it**: under the unifier, what it replaces reduces
to what it puts there, by the rule of `R` the step uses. -/
theorem xReduces_of_synReplaces {R : Rules S α} {μ : Subst S α α} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)} (hR : (⟨S.resSort ρ₀.head, l, ρ₀.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ₀.head rfl ρ₀.args).subst μ = l.subst μ) {τ : S.Srt}
    {u u' : Val S α ι τ} (h : ∀ i, SynReplaces ρ₀ (u i) (u' i)) :
    XReduces R (Val.isubst (diag μ) u) (Val.isubst (diag μ) u') := by
  intro i
  have hkey : Relation.ReflTransGen (Step R) ((Term.app ρ₀.head rfl ρ₀.args).subst μ)
      (ρ₀.target.subst μ) := by
    rw [hunif]
    exact .single (Step.rule μ hR)
  exact reflTransGen_synReplaces hkey (h i)

/-- The two readings of a substituted value agree: substituting twice is substituting once. -/
theorem isubst_diag_comp (μ μ' : Subst S α α) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag μ') (Val.isubst (diag μ) t) = Val.isubst (diag (compSo μ μ')) t := by
  funext i
  simp only [Val.isubst, diag, compSo, Term.subst_subst]

end Reduces

/-! ## The facts of a system, read syntactically -/

section Facts

variable {Γ Γ' : XSystem S α ι}

/-- **What a syntactic fact of a system is**: an environment rule, or a constraint. -/
theorem mem_xFactsSyn_iff {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} :
    (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ ↔
      XItem.know M t ∈ Γ ∨ ∃ X : α τ, M = .var X ∧ XItem.ded X t ∈ Γ := by
  constructor
  · intro h
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp h
    cases it with
    | @ded τ' X u =>
      have hf : some (⟨τ', (Term.var X, Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι)
        = some ⟨τ, (M, t)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hM, hu⟩ := h3
      simp only [Val.isubst_dsubstVars] at hM hu
      subst hM
      subst hu
      exact Or.inr ⟨X, rfl, hit⟩
    | @know τ' N u =>
      have hf : some (⟨τ', (N.subst Term.idSubst,
          Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι) = some ⟨τ, (M, t)⟩ := hfact
      simp only [Option.some.injEq, Sigma.mk.injEq] at hf
      obtain ⟨rfl, h2⟩ := hf
      have h3 := eq_of_heq h2
      rw [Prod.ext_iff] at h3
      obtain ⟨hM, hu⟩ := h3
      simp only [Val.isubst_dsubstVars, Term.subst_id] at hM hu
      subst hM
      subst hu
      exact Or.inl hit
    | _ => exact absurd hfact (by simp [XItem.factC, XItem.fact])
  · rintro (hit | ⟨X, rfl, hit⟩)
    · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.factC, XItem.fact]⟩
    · exact List.mem_map.mpr ⟨_, hit, by simp [XItem.factC]⟩

variable [Kinds S]

/-- The value of an environment rule is deducible by its recipe. -/
theorem xDed_of_know {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (h : XItem.know M t ∈ Γ) :
    XDed (xFactsSyn Γ) M t :=
  .fact (mem_xFactsSyn_iff.mpr (Or.inl h))

/-- And the value of a constraint, by its variable. -/
theorem xDed_of_ded {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (h : XItem.ded X t ∈ Γ) :
    XDed (xFactsSyn Γ) (.var X) t :=
  .fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨X, rfl, h⟩))

/-- An environment rule of the system is a fact of it. -/
theorem xDed_of_xRule {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (h : XRule Γ M t) :
    XDed (xFactsSyn Γ) M t := xDed_of_know h

end Facts

/-! ## The equations of a system are the equations of the next -/

section Eqns

variable {Γ Γ' : XSystem S α ι}

/-- What an equation binds, the system introduces. -/
theorem mem_xIntro_of_binder {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ)
    {p : Sigma α} (hp : p ∈ Zs) : p ∈ xIntro Γ := by
  obtain ⟨τ, M, N, hmem⟩ := hZs
  exact mem_xIntro_of_mem hmem (by rw [XItem.intro_eqn]; exact hp)

/-- Substituting the values leaves the equations alone. -/
theorem eqn_mem_substFo {μ : Subst S α α} {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (h : XItem.eqn Zs M N ∈ Γ) : XItem.eqn Zs M N ∈ xSubstFo μ Γ :=
  List.mem_map.mpr ⟨_, h, rfl⟩

/-- Substituting the recipes takes an equation to the substituted equation. -/
theorem eqn_mem_substSo {ρ : Subst S α α} {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (h : XItem.eqn Zs M N ∈ Γ) : XItem.eqn Zs (M.subst ρ) (N.subst ρ) ∈ xSubstSo ρ Γ :=
  List.mem_map.mpr ⟨_, h, rfl⟩

/-- **What a rule does to the equations of its system**: every equation of the old one, substituted,
is an equation of the new one. -/
def XCarriesEqns (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} {M N : Term S α τ}, XEqv Γ M N → XEqv Γ' (M.subst ρ) (N.subst ρ)

/-- Carrying the equations is reflexive. -/
theorem xCarriesEqns_rfl (Γ : XSystem S α ι) : XCarriesEqns Γ Γ Term.idSubst := fun heqv => by
  rwa [Term.subst_id, Term.subst_id]

/-- And transitive, the substitutions composing. -/
theorem XCarriesEqns.trans {ρ ρ' : Subst S α α} {Γ'' : XSystem S α ι} (h : XCarriesEqns Γ Γ' ρ)
    (h' : XCarriesEqns Γ' Γ'' ρ') : XCarriesEqns Γ Γ'' (compSo ρ ρ') := fun heqv => by
  have h1 := h' (h heqv)
  rw [Term.subst_subst, Term.subst_subst] at h1
  exact h1

variable [DecidableEq (Sigma α)]

/-- **Avoiding an equation's binders composes**: the second record leaves them alone, and what the
first put at the other variables does not name them. -/
theorem SoAvoids.comp {ρ ρ' : Subst S α α} {Zs : List (Sigma α)} (h : SoAvoids ρ Zs)
    (h' : SoAvoids ρ' Zs) : SoAvoids (compSo ρ ρ') Zs := by
  refine ⟨fun p hp => ?_, fun υ y hy p hp => ?_⟩
  · rw [compSo, h.1 p hp, Term.subst_var, h'.1 p hp]
  · rw [compSo, Term.varFinset_subst, Finset.mem_biUnion] at hp
    obtain ⟨q, hq, hp⟩ := hp
    exact h'.2 q.1 q.2 (h.2 υ y hy q hq) p hp

/-- The identity substitution avoids every binder. -/
theorem soAvoids_id (Zs : List (Sigma α)) : SoAvoids (Term.idSubst : Subst S α α) Zs :=
  ⟨fun _ _ => rfl, fun υ y hy p hp => by
    rw [Term.idSubst, Term.varFinset_var, Finset.mem_singleton] at hp
    exact hp ▸ hy⟩

/-- **The equations of a system are the equations of the next**, substituted: `lem:subst_equations`
plus the observation that no rule drops an equation. -/
theorem xCarriesEqns_of_eqn (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (heqn : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (N₁ N₂ : Term S α τ),
      XItem.eqn Zs N₁ N₂ ∈ Γ → XItem.eqn Zs (N₁.subst ρ) (N₂.subst ρ) ∈ Γ') :
    XCarriesEqns Γ Γ' ρ := fun heqv =>
  XEqv.mono_eqn (fun it hit hEqn => by
      obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
      cases it₀ with
      | eqn Zs N₁ N₂ => exact heqn Zs _ N₁ N₂ hit₀
      | _ => exact absurd hEqn (by simp [XItem.substSo, XItem.IsEqn]))
    (XEqv.substSo hav heqv)

/-- The equations a rule keeps, read off the items it keeps. -/
theorem xCarriesEqns_of_keep {it₀ : XItem S α ι} (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (hkeep : ∀ it ∈ Γ, it = it₀ ∨ XItem.substFo μ (XItem.substSo ρ it) ∈ Γ')
    (hit₀ : ∀ (Zs : List (Sigma α)) {τ : S.Srt} (N₁ N₂ : Term S α τ),
      XItem.eqn Zs N₁ N₂ ≠ it₀) :
    XCarriesEqns Γ Γ' ρ :=
  xCarriesEqns_of_eqn hav fun Zs τ N₁ N₂ hit => by
    rcases hkeep _ hit with hc | hc
    · exact absurd hc (hit₀ Zs N₁ N₂)
    · simp only [XItem.substSo, XItem.substFo] at hc
      exact hc

variable [Kinds S]

/-- **The one-point substitution a pre-resolution rule applies avoids the equations' binders.** The
variable it resolves is a constraint's, which no equation binds; and the recipe it puts there is
asked, rule by rule, to mention none of them. -/
theorem soAvoids_oneSubst (hwf : XSysWF Γ) {τ : S.Srt} {X : α τ} {M : Term S α τ}
    (hX : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ) {Zs : List (Sigma α)} (hZs : Zs ∈ xBinders Γ)
    (hM : ∀ p ∈ M.varFinset, p ∉ Zs) : SoAvoids (oneSubst X M) Zs := by
  refine ⟨fun p hp => ?_, fun υ y hy p hp => ?_⟩
  · refine oneSubst_of_ne X M p.2 fun hc => ?_
    refine not_mem_xDed_of_binder hwf hZs hp ?_
    rw [← hc] at hX
    exact hX
  · by_cases hyX : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
    · rw [Sigma.mk.injEq] at hyX
      obtain ⟨rfl, hy'⟩ := hyX
      rw [eq_of_heq hy', oneSubst_self] at hp
      exact hM p hp
    · rw [oneSubst_of_ne X M y hyX, Term.varFinset_var, Finset.mem_singleton] at hp
      exact hp ▸ hy

end Eqns

/-! ## `lem:inv_deduc_local` -/

/-! ### The environment rules travel

`lem:inv_deduc_local` says the *facts* of a system are facts of the next; the `Context-1` case of
`prop:total_strat_regles` needs the syntactic half of that for the environment rules: each of them
is still one, with its recipe and its value substituted by what the step records. -/

section Rules

variable {Γ Γ' Γ'' : XSystem S α ι} {ρ μ ρ' μ' : Subst S α α}

/-- **Every environment rule travels**, its recipe substituted by what the step records and its
value by the unifier. -/
def XRuleTo (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t →
    XRule Γ' (M.subst ρ) (Val.isubst (diag μ) t)

theorem xRuleTo_rfl (Γ : XSystem S α ι) : XRuleTo Γ Γ Term.idSubst Term.idSubst := by
  intro τ M t hrule
  rw [Term.subst_id, isubst_diag_id]
  exact hrule

theorem XRuleTo.trans (h : XRuleTo Γ Γ' ρ μ) (h' : XRuleTo Γ' Γ'' ρ' μ') :
    XRuleTo Γ Γ'' (compSo ρ ρ') (compSo μ μ') := by
  intro τ M t hrule
  have h1 := h' _ _ (h M t hrule)
  rw [Term.subst_subst] at h1
  have h2 : Val.isubst (diag μ') (Val.isubst (diag μ) t) = Val.isubst (diag (compSo μ μ')) t := by
    funext i
    rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, Term.subst_subst]
    rfl
  rw [h2] at h1
  exact h1

/-- **And so does every equation**, its two recipes substituted and its binders left alone. -/
def XEqnTo (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  ∀ (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ), XItem.eqn Zs M N ∈ Γ →
    XItem.eqn Zs (M.subst ρ) (N.subst ρ) ∈ Γ'

theorem xEqnTo_rfl (Γ : XSystem S α ι) : XEqnTo Γ Γ Term.idSubst := by
  intro Zs τ M N hmem
  rw [Term.subst_id, Term.subst_id]
  exact hmem

theorem XEqnTo.trans (h : XEqnTo Γ Γ' ρ) (h' : XEqnTo Γ' Γ'' ρ') :
    XEqnTo Γ Γ'' (compSo ρ ρ') := by
  intro Zs τ M N hmem
  have h1 := h' Zs _ _ (h Zs M N hmem)
  rw [Term.subst_subst, Term.subst_subst] at h1
  exact h1

/-- A binder list the old system has, the new one has too. -/
theorem mem_xBinders_of_xEqnTo (h : XEqnTo Γ Γ' ρ) {Zs : List (Sigma α)}
    (hZs : Zs ∈ xBinders Γ) : Zs ∈ xBinders Γ' := by
  obtain ⟨τ, M, N, hmem⟩ := hZs
  exact ⟨τ, M.subst ρ, N.subst ρ, h Zs M N hmem⟩

/-- It is enough to carry the two kinds of item an environment rule can be. -/
theorem xRuleTo_of_items
    (hknow : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∈ Γ →
      XItem.know (N.subst ρ) (Val.isubst (diag μ) u) ∈ Γ') : XRuleTo Γ Γ' ρ μ := by
  intro τ M t hrule
  exact hknow τ M t hrule

end Rules

section Carry

variable [Kinds S] {R : Rules S α} {Γ Γ' Γ'' : XSystem S α ι}
  {ρ μ ρ' μ' : Subst S α α}

/-- **What a rule does to the equations and to the deducibility of its system**
(`lem:inv_deduc_local`): the equations carry over substituted, and so do the deducibilities — the
recipe up to an equation of the new system, the value up to a reduction. -/
structure XCarries (R : Rules S α) (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop where
  /-- Every equation of the old system, substituted, is an equation of the new one. -/
  eqns : XCarriesEqns Γ Γ' ρ
  /-- And what the old system computes, the new one computes. -/
  ded : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) M t →
    ∃ (M' : Term S α τ) (t' : Val S α ι τ), XEqv Γ' (M.subst ρ) M' ∧
      XDed (xFactsSyn Γ') M' t' ∧ XReduces R (Val.isubst (diag μ) t) t'

/-- **Carrying composes**, which is `lem:inv_deduc_global`'s induction step: the substitutions
compose, the equations of the middle system are carried by the second step, and the reductions
chain. -/
theorem XCarries.trans (h : XCarries R Γ Γ' ρ μ) (h' : XCarries R Γ' Γ'' ρ' μ') :
    XCarries R Γ Γ'' (compSo ρ ρ') (compSo μ μ') where
  eqns := fun {_ M N} heqv => by
    have h1 := h'.eqns (h.eqns heqv)
    rw [Term.subst_subst, Term.subst_subst] at h1
    exact h1
  ded := fun {_ M t} hded => by
    obtain ⟨M₁, t₁, heq₁, hded₁, hred₁⟩ := h.ded hded
    obtain ⟨M₂, t₂, heq₂, hded₂, hred₂⟩ := h'.ded hded₁
    refine ⟨M₂, t₂, ?_, hded₂, ?_⟩
    · have h1 := (h'.eqns heq₁).trans heq₂
      rw [Term.subst_subst] at h1
      exact h1
    · rw [← isubst_diag_comp]
      exact (hred₁.isubst μ').trans hred₂

/-- **The sharp form of `lem:inv_deduc_local` for the pre-resolution rules**: they carry a deduction
exactly, the recipe substituted by what the step records and the value by its unifier — no equation
and no reduction, which the `Context-1` case of `prop:total_strat_regles` needs, since it reads the
*variables* of the recipe the phase built. -/
def XCarriesDed (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) M t →
    XDed (xFactsSyn Γ') (M.subst ρ) (Val.isubst (diag μ) t)

/-- To carry a deduction it is enough to carry its facts. -/
theorem XDed.map_of_facts {F F' : Set (XFact S α ι)}
    (hmap : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F →
      XDed F' (M.subst ρ) (Val.isubst (diag μ) t)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      XDed F' (M.subst ρ) (Val.isubst (diag μ) t) := by
  intro τ M t h
  induction h with
  | fact hk => exact hmap _ _ _ hk
  | @app υ f hf hpub Ms ts _ ih =>
    rw [Term.subst_app]
    have h1 : Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst (diag μ) (ts i) j := by
      funext j
      rw [isubst_diag_apply, Term.subst_app]
      rfl
    rw [h1]
    exact .app hf hpub _ _ fun i => ih i

theorem xCarriesDed_rfl (Γ : XSystem S α ι) : XCarriesDed Γ Γ Term.idSubst Term.idSubst := by
  intro τ M t h
  rw [Term.subst_id, isubst_diag_id]
  exact h

theorem XCarriesDed.trans (h : XCarriesDed Γ Γ' ρ μ) (h' : XCarriesDed Γ' Γ'' ρ' μ') :
    XCarriesDed Γ Γ'' (compSo ρ ρ') (compSo μ μ') := by
  intro τ M t hded
  have h1 := h' (h hded)
  rw [Term.subst_subst] at h1
  have h2 : Val.isubst (diag μ') (Val.isubst (diag μ) t) = Val.isubst (diag (compSo μ μ')) t := by
    funext i
    rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, Term.subst_subst]
    rfl
  rw [h2] at h1
  exact h1

variable [DecidableEq (Sigma α)]

/-- **To carry deducibility it is enough to carry each fact**: the public symbols do the rest, the
equation and the reduction going through the congruence. -/
theorem xCarries_of_facts (hav : ∀ Zs ∈ xBinders Γ, SoAvoids ρ Zs)
    (heqn : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (N₁ N₂ : Term S α τ),
      XItem.eqn Zs N₁ N₂ ∈ Γ → XItem.eqn Zs (N₁.subst ρ) (N₂.subst ρ) ∈ Γ')
    (hfact : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ),
      (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ →
        ∃ (M' : Term S α τ) (t' : Val S α ι τ), XEqv Γ' (M.subst ρ) M' ∧
          XDed (xFactsSyn Γ') M' t' ∧ XReduces R (Val.isubst (diag μ) t) t') :
    XCarries R Γ Γ' ρ μ where
  eqns := xCarriesEqns_of_eqn hav heqn
  ded := by
    intro τ M t h
    induction h with
    | @fact υ N u hmem => exact hfact N u hmem
    | @app υ f hf hpubf Ms ts _ ih =>
      choose Ms' ts' heqv hded hred using ih
      refine ⟨.app f hf Ms', fun j => .app f hf fun i => ts' i j, ?_, .app hf hpubf _ _ hded, ?_⟩
      · rw [Term.subst_app]
        exact .app hf _ _ heqv
      · have hval : Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j)
            = fun j => Term.app f hf fun i => Val.isubst (diag μ) (ts i) j := by
          funext j
          simp only [Val.isubst, Term.subst_app]
        rw [hval]
        exact XReduces.app hf hred

/-- A well-formed system binds each variable once, so two items binding the same variable are the
same item. -/
theorem eq_of_bound_eq (hwf : XSysWF Γ) {it jt : XItem S α ι} (hit : it ∈ Γ) (hjt : jt ∈ Γ)
    {p : Sigma α} (hp : XItem.bound it = some p) (hq : XItem.bound jt = some p) : it = jt := by
  by_contra hne
  obtain ⟨Δ₁, Δ₂, Δ₃, hs⟩ := exists_split hit hjt hne
  rcases hs with hs | hs
  · exact hwf.intro_ne hs (XItem.mem_intro_of_bound hp) (XItem.mem_intro_of_bound hq)
  · exact hwf.intro_ne hs (XItem.mem_intro_of_bound hq) (XItem.mem_intro_of_bound hp)

/-- In particular a constraint's variable determines its value. -/
theorem ded_val_eq (hwf : XSysWF Γ) {τ : S.Srt} {X : α τ} {t u : Val S α ι τ}
    (ht : XItem.ded X t ∈ Γ) (hu : XItem.ded X u ∈ Γ) : t = u := by
  have h := eq_of_bound_eq hwf ht hu (p := ⟨τ, X⟩) rfl rfl
  simpa using h

/-- **The shape of a pre-resolution rule's carrying.** The rule replaces the constraint `X ▷? v` by
the record `X ↦ M` and substitutes `M` for `X`, keeping every other item up to the substitutions.
All that is left to check, at the resolved constraint, is that the new system computes `v` by
`M`. -/
theorem xCarries_resolve (hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (hXv : XItem.ded X v ∈ Γ)
    (hMZ : ∀ Zs ∈ xBinders Γ, ∀ p ∈ M.varFinset, p ∉ Zs)
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ')
    (hres : XDed (xFactsSyn Γ') M (Val.isubst (diag μ) v)) :
    XCarries R Γ Γ' (oneSubst X M) μ := by
  refine xCarries_of_facts
    (fun Zs hZs => soAvoids_oneSubst hwf (mem_xDed_of_mem hXv) hZs (hMZ Zs hZs))
    (fun Zs τ N₁ N₂ hit => ?_) (fun N u hmem => ?_)
  · rcases hkeep _ hit with hc | hc
    · exact absurd hc (by simp)
    · simp only [XItem.substSo, XItem.substFo] at hc
      exact hc
  rcases mem_xFactsSyn_iff.mp hmem with hit | ⟨Y, rfl, hit⟩
  · refine ⟨N.subst (oneSubst X M), Val.isubst (diag μ) u, .refl _, ?_, XReduces.refl R _⟩
    refine xDed_of_know ?_
    rcases hkeep _ hit with hc | hc
    · exact absurd hc (by simp)
    · simp only [XItem.substSo, XItem.substFo] at hc
      exact hc
  · by_cases hYX : (⟨_, Y⟩ : Sigma α) = ⟨τ₀, X⟩
    · rw [Sigma.mk.injEq] at hYX
      obtain ⟨rfl, hY⟩ := hYX
      have hYX' : Y = X := eq_of_heq hY
      have hit' : XItem.ded X u ∈ Γ := by
        rw [← hYX']
        exact hit
      refine ⟨(Term.var Y).subst (oneSubst X M), Val.isubst (diag μ) u, .refl _, ?_,
        XReduces.refl R _⟩
      rw [Term.subst_var, hYX', oneSubst_self, ded_val_eq hwf hit' hXv]
      exact hres
    · refine ⟨(Term.var Y).subst (oneSubst X M), Val.isubst (diag μ) u, .refl _, ?_,
        XReduces.refl R _⟩
      rw [Term.subst_var, oneSubst_of_ne X M Y hYX]
      refine xDed_of_ded ?_
      rcases hkeep _ hit with hc | hc
      · rw [XItem.ded.injEq] at hc
        refine absurd ?_ hYX
        obtain ⟨rfl, hc2, -⟩ := hc
        rw [eq_of_heq hc2]
      · simp only [XItem.substSo, XItem.substFo] at hc
        exact hc

/-- **The sharp form of the same**, which `prop:total_strat_regles` needs: at the three
pre-resolution rules the carrying holds on the nose — every fact travels to a fact, with no equation
and no reduction in the way — so the *variables* of the recipe the new system deduces can be read
off. -/
theorem xCarriesDed_resolve (hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (hXv : XItem.ded X v ∈ Γ)
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ')
    (hres : XDed (xFactsSyn Γ') M (Val.isubst (diag μ) v)) :
    XCarriesDed Γ Γ' (oneSubst X M) μ := by
  refine XDed.map_of_facts (fun τ N u hmem => ?_)
  rcases mem_xFactsSyn_iff.mp hmem with hit | ⟨Y, rfl, hit⟩
  · refine xDed_of_know ?_
    rcases hkeep _ hit with hc | hc
    · exact absurd hc (by simp)
    · simp only [XItem.substSo, XItem.substFo] at hc
      exact hc
  · by_cases hYX : (⟨_, Y⟩ : Sigma α) = ⟨τ₀, X⟩
    · rw [Sigma.mk.injEq] at hYX
      obtain ⟨rfl, hY⟩ := hYX
      have hYX' : Y = X := eq_of_heq hY
      have hit' : XItem.ded X u ∈ Γ := by
        rw [← hYX']
        exact hit
      rw [Term.subst_var, hYX', oneSubst_self, ded_val_eq hwf hit' hXv]
      exact hres
    · rw [Term.subst_var, oneSubst_of_ne X M Y hYX]
      refine xDed_of_ded ?_
      rcases hkeep _ hit with hc | hc
      · rw [XItem.ded.injEq] at hc
        refine absurd ?_ hYX
        obtain ⟨rfl, hc2, -⟩ := hc
        rw [eq_of_heq hc2]
      · simp only [XItem.substSo, XItem.substFo] at hc
        exact hc

/-- **A pre-resolution step carries the environment rules**, since it keeps every item but the
constraint it resolves, and an environment rule is never that constraint. -/
theorem xRuleTo_of_resolve (_hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (_hXv : XItem.ded X v ∈ Γ)
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ') :
    XRuleTo Γ Γ' (oneSubst X M) μ := by
  refine xRuleTo_of_items (fun υ N u hmem => ?_)
  rcases hkeep _ hmem with hc | hc
  · exact absurd hc (by simp)
  · simp only [XItem.substSo, XItem.substFo] at hc
    exact hc

/-- **The two halves together**, which is how a step's package states them: one record and one
unifier carry the environment rules and the deductions alike. -/
theorem xRuleTo_carries_of_resolve (hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (hXv : XItem.ded X v ∈ Γ)
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ')
    (hres : XDed (xFactsSyn Γ') M (Val.isubst (diag μ) v)) :
    XRuleTo Γ Γ' (oneSubst X M) μ ∧ XCarriesDed Γ Γ' (oneSubst X M) μ ∧
      XEqnTo Γ Γ' (oneSubst X M) :=
  ⟨xRuleTo_of_resolve hwf hXv hkeep, xCarriesDed_resolve hwf hXv hkeep hres,
    fun Zs τ N₁ N₂ hmem => by
      rcases hkeep _ hmem with hc | hc
      · exact absurd hc (by simp)
      · simpa only [XItem.substSo, XItem.substFo] using hc⟩

/-! ### The pre-resolution rules -/

/-- **The shape of a pre-resolution step.** Each of the three rules resolves one constraint —
`Coalesce` to an earlier constraint on the same value, `Imitate` to a public symbol applied to the
fresh constraints it inserts, `Project` to the recipe of an environment rule its unifier matches —
and keeps every other item substituted, so the whole of `lem:inv_deduc_local` for these rules
follows from the resolved constraint itself. -/
theorem exists_resolve_of_pre (hwf : XSysWF Γ) (h : XStep Γ (some Γ')) :
    ∃ (τ₀ : S.Srt) (X : α τ₀) (M : Term S α τ₀) (v : Val S α ι τ₀) (μ : Subst S α α),
      XItem.ded X v ∈ Γ ∧ (∀ Zs ∈ xBinders Γ, ∀ p ∈ M.varFinset, p ∉ Zs) ∧
        (∀ it ∈ Γ, it = XItem.ded X v ∨
          XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ') ∧
        XDed (xFactsSyn Γ') M (Val.isubst (diag μ) v) := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    refine ⟨τ, X₂, Term.var X₁, t, Term.idSubst, hX₂, fun Zs hZs p hp => ?_,
      fun it hit => ?_, ?_⟩
    · rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact fun hc => not_mem_xDed_of_binder hwf hZs hc (mem_xDed_of_mem hX₁)
    · rw [XItem.substFo_id]
      refine Or.imp_right (fun h1 => List.mem_map.mpr ⟨it, h1, rfl⟩) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_self ..))
      rcases List.mem_append.mp h1 with h2 | h2
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h2)))
      rcases List.mem_cons.mp h2 with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ h2))))
    · rw [isubst_diag_id]
      refine xDed_of_ded (List.mem_map.mpr ⟨XItem.ded X₁ t, ?_, rfl⟩)
      exact List.mem_append_right _ (List.mem_cons_self ..)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hXt : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    refine ⟨τ, X, Term.app f hf fun i => Term.var (Xs i),
      (fun j => Term.app f hf fun i => ts i j), Term.idSubst, hXt, fun Zs hZs p hp => ?_,
      fun it hit => ?_, ?_⟩
    · rw [Term.varFinset_app, Finset.mem_biUnion] at hp
      obtain ⟨i, -, hp⟩ := hp
      rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_binder hZs hc))
    · rw [XItem.substFo_id]
      refine Or.imp_right (fun h1 => List.mem_map.mpr ⟨it, h1, rfl⟩) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    · rw [isubst_diag_id]
      refine .app hf hpub _ _ fun i => xDed_of_ded (List.mem_map.mpr
        ⟨XItem.ded (Xs i) (ts i), ?_, rfl⟩)
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
    have hXt : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hMfix : M.subst (oneSubst X M) = M :=
      Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne X M p.2 fun hc => hX (by
        rw [← hc]
        exact hp)
    refine ⟨τ, X, M, (fun j => Term.app f hf fun i => ts i j), μ, hXt, fun Zs hZs p hp => ?_,
      fun it hit => ?_, ?_⟩
    · rcases hleg.2 hp with hpar | hded
      · refine fun hc => not_mem_xPars_of_binder hwf hZs hc ?_
        refine (by
          rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
            = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
            xPars_append, xPars_append]
          exact Or.inl (Or.inl hpar))
      · refine fun hc => not_mem_xDed_of_binder hwf hZs hc ?_
        refine (by
          rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
            = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
            xDed_append, xDed_append]
          exact Or.inl (Or.inl hded))
    · refine Or.imp_right (fun h1 => List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.substSo (oneSubst X M) it, List.mem_map.mpr ⟨it, h1, rfl⟩, rfl⟩)) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    · rw [← hunif]
      refine xDed_of_know (List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.substSo (oneSubst X M) (XItem.know M t), List.mem_map.mpr
          ⟨XItem.know M t, ?_, rfl⟩, by simp [XItem.substSo, XItem.substFo, hMfix]⟩))
      rcases List.mem_append.mp hrule with h1 | h1
      · exact List.mem_append_left _ h1
      rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

/-- **`lem:inv_deduc_local` for the pre-resolution rules.** -/
theorem xCarries_of_pre (hwf : XSysWF Γ) (h : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XCarries R Γ Γ' ρ μ := by
  obtain ⟨τ₀, X, M, v, μ, hXv, hMZ, hkeep, hres⟩ := exists_resolve_of_pre hwf h
  exact ⟨oneSubst X M, μ, xCarries_resolve hwf hXv hMZ hkeep hres⟩

/-- **And its sharp form**, which the `Context-1` case of `prop:total_strat_regles` needs. -/
theorem xCarriesDed_of_pre (hwf : XSysWF Γ) (h : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XCarriesDed Γ Γ' ρ μ := by
  obtain ⟨τ₀, X, M, v, μ, hXv, -, hkeep, hres⟩ := exists_resolve_of_pre hwf h
  exact ⟨oneSubst X M, μ, xCarriesDed_resolve hwf hXv hkeep hres⟩

/-! ### The main rules -/

end Carry

section MainCarry

variable [Kinds S] {R : Rules S α} {Γ Γ' : XSystem S α ι} {μ : Subst S α α}

/-- **A main rule carries the facts.** It substitutes no recipe, so each fact of the old system is a
fact of the new one with its value substituted — and, for `Narrowing`, reduced. `Discard` is the one
rule that replaces a fact's *recipe*, by one the equation it records relates to it, which is why the
`know` case is stated with an equation rather than with an item. -/
theorem xCarries_of_facts_id
    (heqn : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (N₁ N₂ : Term S α τ),
      XItem.eqn Zs N₁ N₂ ∈ Γ → XItem.eqn Zs N₁ N₂ ∈ Γ')
    (hknow : ∀ {τ : S.Srt} (N : Term S α τ) (u : Val S α ι τ), XItem.know N u ∈ Γ →
      ∃ (N' : Term S α τ) (u' : Val S α ι τ), XEqv Γ' N N' ∧ XDed (xFactsSyn Γ') N' u' ∧
        XReduces R (Val.isubst (diag μ) u) u')
    (hded : ∀ {τ : S.Srt} (Y : α τ) (u : Val S α ι τ), XItem.ded Y u ∈ Γ →
      ∃ u' : Val S α ι τ, XItem.ded Y u' ∈ Γ' ∧ XReduces R (Val.isubst (diag μ) u) u') :
    XCarries R Γ Γ' Term.idSubst μ := by
  classical
  refine xCarries_of_facts (fun Zs _ => soAvoids_id Zs) (fun Zs τ N₁ N₂ hit => ?_)
    (fun M t hmem => ?_)
  · rw [Term.subst_id, Term.subst_id]
    exact heqn Zs τ N₁ N₂ hit
  rcases mem_xFactsSyn_iff.mp hmem with hit | ⟨Y, rfl, hit⟩
  · obtain ⟨N', u', heqv, hded', hred⟩ := hknow M t hit
    refine ⟨N', u', ?_, hded', hred⟩
    rwa [Term.subst_id]
  · obtain ⟨u', hu', hred⟩ := hded Y t hit
    refine ⟨Term.var Y, u', ?_, xDed_of_ded hu', hred⟩
    rw [Term.subst_id]
    exact .refl _

end MainCarry

section MainRules

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}

/-- **`lem:inv_deduc_local` for the main rules.** `Narrowing` reduces the values, `Constrain` solves
an equality constraint, the two `Context` rules and `Relate` only add items, and `Discard` replaces
one rule of `Φ` by the equation between its recipe and the one that already computed its value. -/
theorem xCarries_of_main (h : XMainStep R Γ Γ') :
    ∃ ρ μ : Subst S α α, XCarries R Γ Γ' ρ μ := by
  cases h with
  | @narrowing Γ₀ Γn ρ₀ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hnd hfresh =>
    refine ⟨Term.idSubst, μ, xCarries_of_facts_id (fun Zs τ' N₁ N₂ hit => ?_)
      (fun N u hit => ?_) (fun Y u hit => ?_)⟩
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      rw [hnarrow.eqn_fwd] at hjt
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.eqn Zs N₁ N₂, List.mem_append_left _ hjt, rfl⟩)
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      obtain ⟨u', rfl, hrep⟩ := hnarrow.know_fwd
      exact ⟨N, Val.isubst (diag μ) u', .refl _, xDed_of_know (List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.know N u', List.mem_append_left _ hjt, rfl⟩)),
        xReduces_of_synReplaces hR hunif hrep⟩
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      obtain ⟨u', rfl, hrep⟩ := hnarrow.ded_fwd
      exact ⟨Val.isubst (diag μ) u', List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.ded Y u', List.mem_append_left _ hjt, rfl⟩),
        xReduces_of_synReplaces hR hunif hrep⟩
  | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hnd hfresh =>
    have hkeep : ∀ it ∈ Γ₁ ++ XItem.eq u v :: Γ₂, it = XItem.eq u v ∨
        XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ := by
      intro it hit
      refine Or.imp_right (fun h1 => List.mem_append_left _ (List.mem_map.mpr ⟨it, h1, rfl⟩)) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h1))
    refine ⟨Term.idSubst, μ, xCarries_of_facts_id (fun Zs τ' N₁ N₂ hit => ?_)
      (fun N u' hit => ?_) (fun Y u' hit => ?_)⟩
    · rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · simpa [XItem.substFo] using hc
    · rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · refine ⟨N, Val.isubst (diag μ) u', .refl _, xDed_of_know ?_, XReduces.refl R _⟩
        simpa [XItem.substFo] using hc
    · rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · exact ⟨Val.isubst (diag μ) u', by simpa [XItem.substFo] using hc, XReduces.refl R _⟩
  | relate X₀ hrule hX₀ =>
    refine ⟨Term.idSubst, Term.idSubst, xCarries_of_facts_id
      (fun Zs τ' N₁ N₂ hit => List.mem_append_left _ hit)
      (fun N u' hit => ⟨N, u', .refl _, xDed_of_know (List.mem_append_left _ hit), by
        rw [isubst_diag_id]
        exact XReduces.refl R _⟩)
      (fun Y u' hit => ⟨u', List.mem_append_left _ hit, by
        rw [isubst_diag_id]
        exact XReduces.refl R _⟩)⟩
  | @discard Γ₁ Γ₂ τ M N t hded hN =>
    have hsub : xFactsSyn (Γ₁ ++ Γ₂) ⊆ xFactsSyn (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
      xFactsC_mono _ _ (by
        intro it hit
        rcases List.mem_append.mp hit with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    have hkeep : ∀ it ∈ Γ₁ ++ XItem.know M t :: Γ₂, it = XItem.know M t ∨
        it ∈ Γ₁ ++ XItem.eqn [] N M :: Γ₂ := by
      intro it hit
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    refine ⟨Term.idSubst, Term.idSubst, xCarries_of_facts_id (fun Zs τ' N₁ N₂ hit => ?_)
      (fun N₀ u' hit => ?_) (fun Y u' hit => ?_)⟩
    · rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · exact hc
    · rcases hkeep _ hit with hc | hc
      · rw [XItem.know.injEq] at hc
        obtain ⟨rfl, hc1, hc2⟩ := hc
        have hM : N₀ = M := eq_of_heq hc1
        have hu : u' = t := eq_of_heq hc2
        subst hM
        subst hu
        refine ⟨N, u', ?_, hded.mono hsub, by rw [isubst_diag_id]; exact XReduces.refl R _⟩
        refine XEqv.symm ?_
        have h1 : XEqv (Γ₁ ++ XItem.eqn [] N N₀ :: Γ₂) (N.subst Term.idSubst)
            (N₀.subst Term.idSubst) :=
          .step (List.mem_append_right _ (List.mem_cons_self ..)) Term.idSubst
            (fun _ _ _ => rfl)
        rwa [Term.subst_id, Term.subst_id] at h1
      · exact ⟨N₀, u', .refl _, xDed_of_know hc, by rw [isubst_diag_id]; exact XReduces.refl R _⟩
    · rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · exact ⟨u', hc, by rw [isubst_diag_id]; exact XReduces.refl R _⟩
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo =>
    have hkeep : ∀ it ∈ Γ₁ ++ Γ₂,
        XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++
          xRecordsFo xs μ := by
      intro it hit
      refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
      rcases List.mem_append.mp hit with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    refine ⟨Term.idSubst, μ, xCarries_of_facts_id (fun Zs τ' N₁ N₂ hit => ?_)
      (fun N₀ u' hit => ?_) (fun Y u' hit => ?_)⟩
    · simpa [XItem.substFo] using hkeep _ hit
    · refine ⟨N₀, Val.isubst (diag μ) u', .refl _, xDed_of_know ?_, XReduces.refl R _⟩
      simpa [XItem.substFo] using hkeep _ hit
    · exact ⟨Val.isubst (diag μ) u', by simpa [XItem.substFo] using hkeep _ hit, XReduces.refl R _⟩
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo =>
    have hkeep : ∀ it ∈ Γ₁ ++ Γ₂,
        XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++
          xRecordsFo xs μ := by
      intro it hit
      refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
      rcases List.mem_append.mp hit with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    refine ⟨Term.idSubst, μ, xCarries_of_facts_id (fun Zs τ' N₁ N₂ hit => ?_)
      (fun N₀ u' hit => ?_) (fun Y u' hit => ?_)⟩
    · simpa [XItem.substFo] using hkeep _ hit
    · refine ⟨N₀, Val.isubst (diag μ) u', .refl _, xDed_of_know ?_, XReduces.refl R _⟩
      simpa [XItem.substFo] using hkeep _ hit
    · exact ⟨Val.isubst (diag μ) u', by simpa [XItem.substFo] using hkeep _ hit, XReduces.refl R _⟩

end MainRules

/-! ## `lem:inv_deduc_global` -/

section Global

variable [Kinds S] {R : Rules S α} {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

/-- Carrying is reflexive. -/
theorem xCarries_rfl (R : Rules S α) (Γ : XSystem S α ι) :
    XCarries R Γ Γ Term.idSubst Term.idSubst where
  eqns := fun heqv => by rwa [Term.subst_id, Term.subst_id]
  ded := fun {_ M t} hded => ⟨M, t, by rw [Term.subst_id]; exact .refl _, hded, by
    rw [isubst_diag_id]
    exact XReduces.refl R _⟩

/-- **What the later sections read off it**: a constraint of a system the derivation passed through
is still computed, at the end, by the recipe its variable receives. -/
theorem XCarries.ded_item (hc : XCarries R Γ Γ' ρ μ) {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (hit : XItem.ded X t ∈ Γ) :
    ∃ (M' : Term S α τ) (t' : Val S α ι τ), XEqv Γ' (ρ τ X) M' ∧ XDed (xFactsSyn Γ') M' t' ∧
      XReduces R (Val.isubst (diag μ) t) t' := by
  have h := hc.ded (xDed_of_ded hit)
  rwa [Term.subst_var] at h

/-- And so is the value of an environment rule, by the recipe that rule's own recipe becomes. -/
theorem XCarries.know_item (hc : XCarries R Γ Γ' ρ μ) {τ : S.Srt} {N : Term S α τ}
    {t : Val S α ι τ} (hit : XItem.know N t ∈ Γ) :
    ∃ (M' : Term S α τ) (t' : Val S α ι τ), XEqv Γ' (N.subst ρ) M' ∧
      XDed (xFactsSyn Γ') M' t' ∧ XReduces R (Val.isubst (diag μ) t) t' :=
  hc.ded (xDed_of_know hit)

variable [DecidableEq (Sigma α)]

/-- **`lem:inv_deduc_local`**: every rule carries the equations and the deducibility of its system.
-/
theorem xCarries_of_step (hwf : XSysWF Γ) (h : XTrans R Γ Γ') :
    ∃ ρ μ : Subst S α α, XCarries R Γ Γ' ρ μ := by
  cases h with
  | pre hpre => exact xCarries_of_pre hwf hpre
  | main hmain => exact xCarries_of_main hmain

/-- **`lem:inv_deduc_global`(1)**: and so does a derivation, as soon as the systems it passes
through are well formed. -/
theorem xCarries_of_derivation (hwf : ∀ Δ : XSystem S α ι, XTransStar R Γ Δ → XSysWF Δ)
    (hder : XTransStar R Γ Γ') : ∃ ρ μ : Subst S α α, XCarries R Γ Γ' ρ μ := by
  induction hder with
  | refl => exact ⟨_, _, xCarries_rfl R _⟩
  | @tail Δ Θ hder' hstep ih =>
    obtain ⟨ρ₀, μ₀, hc⟩ := ih
    obtain ⟨ρ₁, μ₁, hc'⟩ := xCarries_of_step (hwf Δ hder') hstep
    exact ⟨_, _, hc.trans hc'⟩

/-- **And a derivation from an initial system is such a derivation** (`prop:inv_strat`), so
`lem:inv_deduc_global`(1) holds of it with nothing assumed. -/
theorem xCarries_of_derivation_initial [Nonempty ι] {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀)
    (hder : XTransStar R (ofCSystem Γ₀) Γ) :
    ∃ ρ μ : Subst S α α, XCarries R (ofCSystem Γ₀) Γ ρ μ :=
  xCarries_of_derivation (fun _ hd => xSysWF_of_derivation hwf₀ hd) hder

end Global

/-! ## `Φ^𝒩`: the part of `Φ` the invariant of §4.3.1 controls

`Φ^𝒩` of §4.3.4 collects the environment rules whose value is a subterm of `𝒩` or a closed term in
`R`-normal form. `lem:inv_deduc_local`'s second line says the rules carry `▷_{Φ^𝒩,𝒞}` as well — and
there the values are not even reduced, because `Narrowing` reaches neither `Φ^𝒩` (its own side
condition: what it replaces is a subterm of no normalisation constraint) nor the constraints
(`prop:inv_calN`: their values are subterms of `𝒩`). That sharper form is what §4.4 uses, and it is
why the second line asks for a *reachable* system.
-/

section NormBased

/-- A subterm of a closed term is closed. -/
theorem varFinset_of_mem_subterms [DecidableEq (Sigma α)] {τ : S.Srt} {t : Term S α τ} :
    ∀ {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms → q.2.varFinset ⊆ t.varFinset := by
  induction t with
  | var x =>
    intro q hq
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact subset_rfl
  | app f hf ts ih =>
    intro q hq
    rcases hq with rfl | hq
    · exact subset_rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      refine (ih i hi).trans ?_
      rw [Term.varFinset_app]
      exact Finset.subset_biUnion_of_mem (fun j => (ts j).varFinset) (Finset.mem_univ i)

/-- A subterm of a normal term is normal: a step inside it is a step inside the term. -/
theorem normal_of_mem_subterms {R : Rules S α} {τ : S.Srt} {t : Term S α τ} (ht : Normal R t) :
    ∀ {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms → Normal R q.2 := by
  induction t with
  | var x =>
    intro q hq
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact ht
  | app f hf ts ih =>
    intro q hq
    rcases hq with rfl | hq
    · exact ht
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      refine ih i (fun u hu => ?_) hi
      have h1 := Step.congr_update hf ts i hu
      rw [Function.update_eq_self] at h1
      exact ht _ h1

variable [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

/-- `t ∈ st(𝒩) ∪ 𝓕[∅]↓_R`: the values `Φ^𝒩` keeps. -/
def XNormBased (R : Rules S α) (Γ : XSystem S α ι) {τ : S.Srt} (t : Val S α ι τ) : Prop :=
  ValsIn {(⟨τ, t⟩ : XVal S α ι)} (xNormVals Γ) ∨ (Val.Closed t ∧ ∀ i, Normal R (t i))

/-- The constraints of `𝒞`, as facts. -/
def xFactsDed (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  {F | ∃ X : α F.1, F.2.1 = Term.var X ∧ XItem.ded X F.2.2 ∈ Γ}

/-- The rules of `Φ^𝒩`, as facts. -/
def xFactsPhiNorm (R : Rules S α) (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  {F | XRule Γ F.2.1 F.2.2 ∧ XNormBased R Γ F.2.2}

/-- `Φ^𝒩, 𝒞` as a set of facts, so that `▷_{Φ^𝒩,𝒞}` is `XDed` over it. -/
def xFactsNorm (R : Rules S α) (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  xFactsDed Γ ∪ xFactsPhiNorm R Γ

/-- A fact of `Φ^𝒩, 𝒞` is a fact of `Φ, 𝒞`. -/
theorem xFactsNorm_subset : xFactsNorm R Γ ⊆ xFactsSyn Γ := by
  rintro F (⟨X, hM, hit⟩ | ⟨hrule, -⟩)
  · exact mem_xFactsSyn_iff.mpr (Or.inr ⟨X, hM, hit⟩)
  · exact mem_xFactsSyn_iff.mpr (Or.inl hrule)

/-- **What keeps a value inside `Φ^𝒩`**: the normalisation constraints only grow, up to the
substitution the rule applies — and a closed value in normal form is untouched by it. -/
theorem XNormBased.map {τ : S.Srt} {t : Val S α ι τ} (h : XNormBased R Γ t)
    (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ') :
    XNormBased R Γ' (Val.isubst (diag μ) t) := by
  rcases h with h | ⟨hcl, hnf⟩
  · refine Or.inl (ValsIn.mono_left ?_ ((h.subst μ).mono_right hnorms))
    rintro p rfl
    exact mem_valImg (Set.mem_singleton _)
  · rw [Val.isubst_closed hcl]
    exact Or.inr ⟨hcl, hnf⟩

/-- And when the rule adds normalisation constraints without substituting. -/
theorem XNormBased.mono {τ : S.Srt} {t : Val S α ι τ} (h : XNormBased R Γ t)
    (hnorms : xNormVals Γ ⊆ xNormVals Γ') : XNormBased R Γ' t := by
  rcases h with h | h
  · exact Or.inl (h.mono_right hnorms)
  · exact Or.inr h

variable [Kinds S]

/-- So `▷_{Φ^𝒩,𝒞}` is stronger than `▷_{Φ,𝒞}`. -/
theorem xDed_of_xDedNorm {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XDed (xFactsNorm R Γ) M t) : XDed (xFactsSyn Γ) M t :=
  h.mono xFactsNorm_subset

/-- A constraint is a fact of `Φ^𝒩, 𝒞`. -/
theorem xDedNorm_of_ded {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (h : XItem.ded X t ∈ Γ) :
    XDed (xFactsNorm R Γ) (.var X) t :=
  .fact (Or.inl ⟨X, rfl, h⟩)

/-- As is a rule of `Φ` whose value `𝒩` covers. -/
theorem xDedNorm_of_xRule {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (h : XRule Γ M t)
    (hnb : XNormBased R Γ t) : XDed (xFactsNorm R Γ) M t :=
  .fact (Or.inr ⟨h, hnb⟩)

/-! ### Carrying `Φ^𝒩` -/

/-- **`lem:inv_deduc_local`'s second line**, as a relation between two systems: what the restricted
system computes, the next one computes, the recipe substituted and up to an equation, the value
merely substituted. -/
def XCarriesNorm (R : Rules S α) (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) M t →
    ∃ M' : Term S α τ, XEqv Γ' (M.subst ρ) M' ∧
      XDed (xFactsNorm R Γ') M' (Val.isubst (diag μ) t)

/-- To carry it, it is enough to carry each of its facts. -/
theorem xCarriesNorm_of_facts (hfact : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ),
    (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsNorm R Γ → ∃ M' : Term S α τ, XEqv Γ' (M.subst ρ) M' ∧
      XDed (xFactsNorm R Γ') M' (Val.isubst (diag μ) t)) : XCarriesNorm R Γ Γ' ρ μ := by
  intro τ M t h
  induction h with
  | @fact υ N u hmem => exact hfact N u hmem
  | @app υ f hf hpubf Ms ts _ ih =>
    choose Ms' heqv hded using ih
    refine ⟨.app f hf Ms', ?_, ?_⟩
    · rw [Term.subst_app]
      exact .app hf _ _ heqv
    · have hval : Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j)
          = fun j => Term.app f hf fun i => Val.isubst (diag μ) (ts i) j := by
        funext j
        simp only [Val.isubst, Term.subst_app]
      rw [hval]
      exact .app hf hpubf _ _ hded

/-- **`lem:inv_deduc_local`(1) for `Φ^𝒩`, as a condition on the two systems.** The rules other than
`Discard` replay a derivation **on the nose** — the thesis' `M ▷_{Φ^𝒩,𝒞} t ⇒ Mσ' ▷_{Φ'^𝒩',𝒞'} tσ'`
(procedure.tex:3306–3311) — and that is hypothesis (3a) of `lem:secrets`. `XCarriesNorm` above is
the weaker form, up to an equation of `Ψ'`, which is what `Discard` gives and no more (the thesis'
clause (3) of the same lemma).

Only three things have to be checked of a rule: that it keeps the normalisation constraints, that it
carries the environment rules with their recipes substituted, and that what a constraint asked for
is still derivable — by the *substituted* recipe, which is where `Coalesce` sends one constraint's
variable to the other's and `Imitate` sends one to a public symbol over its fresh ones. -/
theorem xDedNorm_subst_of_items (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ')
    (hknow : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
      XItem.know (M.subst ρ) (Val.isubst (diag μ) t) ∈ Γ')
    (hded : ∀ {τ : S.Srt} (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      XDed (xFactsNorm R Γ') ((Term.var X : Term S α τ).subst ρ) (Val.isubst (diag μ) t)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t) := by
  intro τ M t h
  induction h with
  | @fact υ N u hmem =>
    rcases hmem with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
    · dsimp only at hXe hXmem
      rw [hXe]
      exact hded X u hXmem
    · dsimp only at hrule hnb
      exact xDedNorm_of_xRule (hknow N u hrule) (hnb.map hnorms)
  | @app υ f hf hpubf Ms ts _ ih =>
    have hval : Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j)
        = fun j => Term.app f hf fun i => Val.isubst (diag μ) (ts i) j := by
      funext j
      simp only [Val.isubst, Term.subst_app]
    rw [Term.subst_app, hval]
    exact .app hf hpubf _ _ ih

/-- **`lem:inv_deduc_local`(3) for `Φ^𝒩`, as a condition on the two systems**: the replay lowers the
recipe instead of substituting it — `M ⪰ N ▷_{Φ'^𝒩',𝒞'} t` — which is what `Discard` gives and
hypothesis (3b) of `lem:secrets` asks for. Since `⪯` passes through a public application
(`lem:ordering`(2)), it is enough to lower it at each fact. -/
theorem xDedNorm_lower_of_items
    (hded : ∀ {τ : S.Srt} (X : α τ) (w : Val S α ι τ), XItem.ded X w ∈ Γ →
      ∃ N : Term S α τ, XPrec Γ' N (Term.var X) ∧ XDed (xFactsNorm R Γ') N w)
    (hknow : ∀ {τ : S.Srt} (M : Term S α τ) (w : Val S α ι τ), XItem.know M w ∈ Γ →
      XNormBased R Γ w → ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N w) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) M t →
      ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N t := by
  intro τ M t h
  induction h with
  | @fact υ M₀ u hmem =>
    rcases hmem with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
    · dsimp only at hXe hXmem
      rw [hXe]
      exact hded X u hXmem
    · dsimp only at hrule hnb
      exact hknow M₀ u hrule hnb
  | @app υ f hf hpubf Ms ts _ ih =>
    choose Ns hprec hd using ih
    exact ⟨Term.app f hf Ns, XPrec.app hf hprec, .app hf hpubf _ _ hd⟩

/-- **The shape a pre-resolution rule's replay takes.** The rule replaces one constraint `X ▷? v`
by the record `X ↦ M` and substitutes `M` for `X`, keeping every other item up to the
substitutions — `xCarries_resolve`'s shape, read for `Φ^𝒩`. All that is left to check at the
resolved constraint is that the new system computes `vμ` by `M`. -/
theorem xDedNorm_resolve (hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (hXv : XItem.ded X v ∈ Γ)
    (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ')
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ')
    (hres : XDed (xFactsNorm R Γ') M (Val.isubst (diag μ) v)) :
    ∀ {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) N t →
      XDed (xFactsNorm R Γ') (N.subst (oneSubst X M)) (Val.isubst (diag μ) t) := by
  refine xDedNorm_subst_of_items hnorms (fun N u hN => ?_) (fun Y u hY => ?_)
  · rcases hkeep _ hN with hc | hc
    · exact absurd hc (by simp)
    · simpa [XItem.substSo, XItem.substFo] using hc
  · by_cases hYX : (⟨_, Y⟩ : Sigma α) = ⟨τ₀, X⟩
    · obtain ⟨rfl, hh⟩ := Sigma.ext_iff.mp hYX
      obtain rfl := eq_of_heq hh
      obtain rfl : u = v := ded_val_eq hwf hY hXv
      rw [Term.subst_var, oneSubst_self]
      exact hres
    · rcases hkeep _ hY with hc | hc
      · rw [XItem.ded.injEq] at hc
        exact absurd (Sigma.ext_iff.mpr ⟨hc.1, hc.2.1⟩) hYX
      · rw [Term.subst_var, oneSubst_of_ne X M Y hYX]
        refine xDedNorm_of_ded ?_
        simpa [XItem.substSo, XItem.substFo] using hc

/-- It is reflexive. -/
theorem xCarriesNorm_rfl (R : Rules S α) (Γ : XSystem S α ι) :
    XCarriesNorm R Γ Γ Term.idSubst Term.idSubst := fun {_ M _} hded =>
  ⟨M, by rw [Term.subst_id]; exact .refl _, by rwa [isubst_diag_id]⟩

/-- And it composes, the equations of the middle system carried by the second step. -/
theorem XCarriesNorm.trans {ρ' μ' : Subst S α α} {Γ'' : XSystem S α ι}
    (he : XCarriesEqns Γ' Γ'' ρ') (h : XCarriesNorm R Γ Γ' ρ μ)
    (h' : XCarriesNorm R Γ' Γ'' ρ' μ') : XCarriesNorm R Γ Γ'' (compSo ρ ρ') (compSo μ μ') := by
  intro τ M t hded
  obtain ⟨M₁, heq₁, hded₁⟩ := h hded
  obtain ⟨M₂, heq₂, hded₂⟩ := h' hded₁
  refine ⟨M₂, ?_, ?_⟩
  · have h1 := (he heq₁).trans heq₂
    rw [Term.subst_subst] at h1
    exact h1
  · rwa [← isubst_diag_comp]

end NormBased

/-! ### Reading `Φ^𝒩` off the system a rule builds -/

section NormVals

variable {R : Rules S α} {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

/-- Substituting the values of a system substitutes its normalisation constraints. -/
theorem valImg_xNormVals_substFo (μ : Subst S α α) (Δ : XSystem S α ι) :
    valImg μ (xNormVals Δ) ⊆ xNormVals (xSubstFo μ Δ) := by
  rintro q ⟨p, hp, rfl⟩
  exact List.mem_map.mpr ⟨XItem.norm p.2, hp, rfl⟩

/-- Substituting the recipes changes none of them. -/
theorem xNormVals_substSo (ρ : Subst S α α) (Δ : XSystem S α ι) :
    xNormVals Δ ⊆ xNormVals (xSubstSo ρ Δ) := fun p hp =>
  List.mem_map.mpr ⟨XItem.norm p.2, hp, rfl⟩

/-- The identity substitution leaves the values alone. -/
theorem valImg_id (T : Set (XVal S α ι)) : valImg (Term.idSubst : Subst S α α) T = T := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [isubst_diag_id]
    exact hp
  · intro hq
    refine ⟨q, hq, ?_⟩
    rw [isubst_diag_id]

/-- A rule that keeps the items keeps the normalisation constraints. -/
theorem valImg_xNormVals_of_keep {it₀ : XItem S α ι}
    (hkeep : ∀ it ∈ Γ, it = it₀ ∨ XItem.substFo μ (XItem.substSo ρ it) ∈ Γ')
    (hit₀ : ∀ {τ : S.Srt} (t : Val S α ι τ), XItem.norm t ≠ it₀) :
    valImg μ (xNormVals Γ) ⊆ xNormVals Γ' := by
  rintro q ⟨p, hp, rfl⟩
  rcases hkeep _ hp with hc | hc
  · exact absurd hc (hit₀ p.2)
  · simp only [XItem.substSo, XItem.substFo] at hc
    exact hc

variable [DecidableEq (Sigma α)]

/-- **`Narrowing` does not touch a value `Φ^𝒩` keeps**: one covered by `𝒩` because what the rule
replaces is a subterm of no normalisation constraint, and a closed normal one because what the rule
replaces reduces under the unifier, so it is a subterm of no normal term. -/
theorem not_mem_subterms_of_normBased {ρ₀ : ElemRepl S α} {l : Term S α (S.resSort ρ₀.head)}
    (hR : (⟨S.resSort ρ₀.head, l, ρ₀.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ₀.head rfl ρ₀.args).subst μ = l.subst μ)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ : (ω : S.Srt) × Term S α ω)
        ∉ (t i).subterms)
    {τ : S.Srt} {t : Val S α ι τ} (hnb : XNormBased R Γ t) (i : ι) :
    (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ : (ω : S.Srt) × Term S α ω)
      ∉ (t i).subterms := by
  rcases hnb with h | ⟨hcl, hnf⟩
  · intro hc
    obtain ⟨q, hq, j, hj⟩ := h ⟨τ, t⟩ (Set.mem_singleton _) i
    exact hnorm q.1 q.2 hq j (Term.subterms_subset hj hc)
  · intro hc
    have hnf₀ : Normal R (Term.app ρ₀.head rfl ρ₀.args) := normal_of_mem_subterms (hnf i) hc
    have hcl₀ : (Term.app ρ₀.head rfl ρ₀.args).varFinset = ∅ := by
      refine Finset.subset_empty.mp ?_
      rw [← hcl i]
      exact varFinset_of_mem_subterms hc
    have hfix : (Term.app ρ₀.head rfl ρ₀.args).subst μ = Term.app ρ₀.head rfl ρ₀.args :=
      subst_eq_self_of_varFinset_empty hcl₀ μ
    refine hnf₀ (ρ₀.target.subst μ) ?_
    rw [← hfix, hunif]
    exact Step.rule μ hR

/-- **A value `𝒩` covers, or that is closed and in normal form, has only such subterms.** -/
theorem XNormBased.sub {τ υ : S.Srt} {t : Val S α ι τ} {u : Val S α ι υ} (h : XNormBased R Γ t)
    (hsub : ∀ i, (⟨υ, u i⟩ : (ω : S.Srt) × Term S α ω) ∈ (t i).subterms) :
    XNormBased R Γ u := by
  rcases h with h | ⟨hcl, hnf⟩
  · refine Or.inl fun p hp i => ?_
    obtain rfl := hp
    exact mem_termSubs_of_mem_subterms (h ⟨τ, t⟩ (Set.mem_singleton _) i) (hsub i)
  · refine Or.inr ⟨fun i => ?_, fun i => normal_of_mem_subterms (hnf i) (hsub i)⟩
    refine Finset.subset_empty.mp ?_
    rw [← hcl i]
    exact varFinset_of_mem_subterms (hsub i)

variable [Kinds S]

/-- **The thesis' remark**: a value `Φ^𝒩` keeps, computed from `Φ` and `𝒞`, is computed from `Φ^𝒩`
and `𝒞` — because the rules a public context uses have values that are subterms of what it
computes. -/
theorem xDedNorm_of_xDed : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
    XDed (xFactsSyn Γ) M t → XNormBased R Γ t → XDed (xFactsNorm R Γ) M t := by
  intro τ M t h
  induction h with
  | @fact υ N u hmem =>
    intro hnb
    rcases mem_xFactsSyn_iff.mp hmem with hit | ⟨X, rfl, hit⟩
    · exact xDedNorm_of_xRule hit hnb
    · exact xDedNorm_of_ded hit
  | @app υ f hf hpubf Ms ts _ ih =>
    intro hnb
    refine .app hf hpubf _ _ fun i => ih i (hnb.sub fun j => ?_)
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)

end NormVals

/-! ### `lem:inv_deduc_local`'s second line, rule by rule -/

section NormKeep

variable [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}

/-- **The items `Coalesce` keeps.** -/
theorem keep_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ} :
    ∀ it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃),
      it = XItem.ded X₂ t ∨
        XItem.substFo Term.idSubst (XItem.substSo (oneSubst X₂ (Term.var X₁)) it) ∈
          xSubstSo (oneSubst X₂ (Term.var X₁))
            (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) := by
  intro it hit
  by_cases hc : it = XItem.ded X₂ t
  · exact Or.inl hc
  refine Or.inr ?_
  rw [XItem.substFo_id]
  refine List.mem_map.mpr ⟨it, ?_, rfl⟩
  simp only [List.mem_append, List.mem_cons] at hit ⊢
  tauto

/-- **The items `Imitate` keeps.** -/
theorem keep_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    ∀ it ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂,
      it = XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∨
        XItem.substFo Term.idSubst
            (XItem.substSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) it) ∈
          xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) := by
  intro it hit
  by_cases hc : it = XItem.ded X (fun j => Term.app f hf fun i => ts i j)
  · exact Or.inl hc
  refine Or.inr ?_
  rw [XItem.substFo_id]
  refine List.mem_map.mpr ⟨it, ?_, rfl⟩
  simp only [List.mem_append, List.mem_cons] at hit ⊢
  tauto

/-- **The items `Project` keeps.** -/
theorem keep_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} :
    ∀ it ∈ Γ₁ ++ XItem.ded X v :: Γ₂, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈
        xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ := by
  intro it hit
  by_cases hc : it = XItem.ded X v
  · exact Or.inl hc
  refine Or.inr (List.mem_append_left _ (List.mem_map.mpr
    ⟨XItem.substSo (oneSubst X M) it, List.mem_map.mpr ⟨it, ?_, rfl⟩, rfl⟩))
  simp only [List.mem_append, List.mem_cons] at hit ⊢
  tauto

/-- **`prop:inv_calN` at a constraint whose value is not a variable**: `𝒩` covers it, so `Φ^𝒩` keeps
it. This is what `lem:inv_deduc_local` needs of `Project` — the one place it asks `Σ` to be
accessible — and nothing else in the three rules needs it. -/
theorem xNormBased_of_xNpsOk (hok : XNpsOk Γ) {τ : S.Srt} {X : α τ} {v : Val S α ι τ}
    (hit : XItem.ded X v ∈ Γ) (hnv : ∀ (i : ι) (x : α τ), v i ≠ Term.var x) :
    XNormBased R Γ v := by
  by_cases hι : Nonempty ι
  · refine Or.inl (ValsIn.mono_left ?_ hok.nps)
    rintro p rfl
    refine Or.inl ⟨X, hit, fun x hx => ?_⟩
    obtain ⟨i⟩ := hι
    exact hnv i x (congrFun hx i)
  · exact Or.inl fun p hp i => absurd (⟨i⟩ : Nonempty ι) hι

end NormKeep

section NormRules

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}
  {ρ μ : Subst S α α}

/-- **The shape of a pre-resolution rule's carrying of `Φ^𝒩`.** As for `Φ`, all that is left to
check is the resolved constraint; what is new is that the values the rule keeps stay inside `Φ^𝒩`,
which they do because the normalisation constraints are kept, substituted. -/
theorem xCarriesNorm_resolve (hwf : XSysWF Γ) {τ₀ : S.Srt} {X : α τ₀} {M : Term S α τ₀}
    {v : Val S α ι τ₀} (hXv : XItem.ded X v ∈ Γ)
    (hkeep : ∀ it ∈ Γ, it = XItem.ded X v ∨
      XItem.substFo μ (XItem.substSo (oneSubst X M) it) ∈ Γ')
    (hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ')
    (hres : XDed (xFactsNorm R Γ') M (Val.isubst (diag μ) v)) :
    XCarriesNorm R Γ Γ' (oneSubst X M) μ :=
  fun {_ _ _} hded => ⟨_, .refl _, xDedNorm_resolve hwf hXv hnorms hkeep hres hded⟩

/-- **The shape of a main rule's carrying of `Φ^𝒩`**: no recipe is resolved, and the values of the
facts are only substituted — `Narrowing` included, since it reaches neither the constraints nor the
rules `Φ^𝒩` keeps. -/
theorem xCarriesNorm_keep
    (hknow : ∀ {τ : S.Srt} (N : Term S α τ) (u : Val S α ι τ), XItem.know N u ∈ Γ →
      XNormBased R Γ u → ∃ N' : Term S α τ, XEqv Γ' N N' ∧
        XDed (xFactsNorm R Γ') N' (Val.isubst (diag μ) u))
    (hded : ∀ {τ : S.Srt} (Y : α τ) (u : Val S α ι τ), XItem.ded Y u ∈ Γ →
      XItem.ded Y (Val.isubst (diag μ) u) ∈ Γ')
    (_hnorms : valImg μ (xNormVals Γ) ⊆ xNormVals Γ') :
    XCarriesNorm R Γ Γ' Term.idSubst μ := by
  refine xCarriesNorm_of_facts (fun N u hmem => ?_)
  rcases hmem with ⟨Y, hM, hit⟩ | ⟨hrule, hnb⟩
  · refine ⟨N, by rw [Term.subst_id]; exact .refl _, ?_⟩
    rw [show N = Term.var Y from hM]
    exact xDedNorm_of_ded (hded Y u hit)
  · obtain ⟨N', heqv, hded'⟩ := hknow N u hrule hnb
    exact ⟨N', by rwa [Term.subst_id], hded'⟩

/-! ### `lem:inv_deduc_local`(1) for the pre-resolution rules

The three pre-resolution rules each **resolve one constraint** by a recipe the new system computes
its value with, so `xDedNorm_resolve` carries all three, and what has to be said per rule is the
items it keeps and the one derivation at the resolved constraint. The replay is then **on the nose**
— no equation of `Ψ'` is needed, which is what hypothesis (3a) of `lem:secrets` asks for and more
than `lem:inv_deduc_local` needs.
-/





/-- **`Coalesce` replays a derivation of `Φ^𝒩`**: its record sends the resolved constraint's
variable to the one of smaller arity, which asks for the **same value**. -/
theorem xDedNorm_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    ∀ {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ},
      XDed (xFactsNorm R (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) N u →
        XDed (xFactsNorm R (xSubstSo (oneSubst X₂ (Term.var X₁))
            (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
          (N.subst (oneSubst X₂ (Term.var X₁))) u := by
  have hkeep := keep_coalesce (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) (X₁ := X₁) (X₂ := X₂) (t := t)
  have hres : XDed (xFactsNorm R (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
      (Term.var X₁) (Val.isubst (diag (Term.idSubst : Subst S α α)) t) := by
    rw [isubst_diag_id]
    exact xDedNorm_of_ded (List.mem_map.mpr ⟨XItem.ded X₁ t,
      List.mem_append_right _ (List.mem_cons_self ..), rfl⟩)
  intro υ N u h
  have hk := xDedNorm_resolve hwf (X := X₂) (M := Term.var X₁) (v := t) (by simp)
    (valImg_xNormVals_of_keep hkeep (by simp)) hkeep hres h
  rwa [isubst_diag_id] at hk

/-- **`Imitate` replays a derivation of `Φ^𝒩`**: the public symbol applied to its fresh
constraints computes what the resolved constraint asked for. -/
theorem xDedNorm_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    ∀ {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ},
      XDed (xFactsNorm R
          (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) N u →
        XDed (xFactsNorm R (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
          (N.subst (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))) u := by
  have hkeep := keep_imitate (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (hf := hf) (Xs := Xs) (ts := ts)
  have hres : XDed (xFactsNorm R
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
      (Term.app f hf fun i => Term.var (Xs i))
      (Val.isubst (diag (Term.idSubst : Subst S α α))
        fun j => Term.app f hf fun i => ts i j) := by
    rw [isubst_diag_id]
    refine .app hf hpub _ ts fun i => xDedNorm_of_ded (List.mem_map.mpr
      ⟨XItem.ded (Xs i) (ts i), ?_, rfl⟩)
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  intro υ N u h
  have hk := xDedNorm_resolve hwf (X := X) (M := Term.app f hf fun i => Term.var (Xs i))
    (v := fun j => Term.app f hf fun i => ts i j) (by simp)
    (valImg_xNormVals_of_keep hkeep (by simp)) hkeep hres h
  rwa [isubst_diag_id] at hk

/-- **`Project` replays a derivation of `Φ^𝒩`**: the environment rule it uses computes, after the
unifier, exactly what the resolved constraint asked for — and lands in `Φ'^𝒩'` because
`prop:inv_calN` puts that value inside `st(𝒩)`. -/
theorem xDedNorm_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hok : XNpsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) fun j => Term.app f hf fun i => ts i j) :
    ∀ {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ},
      XDed (xFactsNorm R
          (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) N u →
        XDed (xFactsNorm R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ)) (N.subst (oneSubst X M)) (Val.isubst (diag μ) u) := by
  have hXt : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈
      Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by simp
  have hMfix : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne X M p.2 fun hc => hX (by
      rw [← hc]
      exact hp)
  have hnb := xNormBased_of_xNpsOk (R := R) hok hXt (fun i x => by simp)
  have hkeep := keep_project (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (M := M)
    (v := fun j => Term.app f hf fun i => ts i j) (μ := μ) (xs := xs)
  intro υ N u h
  refine xDedNorm_resolve hwf hXt
    (valImg_xNormVals_of_keep hkeep (by simp)) hkeep ?_ h
  rw [← hunif]
  refine xDedNorm_of_xRule ?_ (by
    rw [hunif]
    exact hnb.map (valImg_xNormVals_of_keep hkeep (by simp)))
  refine List.mem_append_left _ (List.mem_map.mpr
    ⟨XItem.substSo (oneSubst X M) (XItem.know M t), List.mem_map.mpr ⟨XItem.know M t, ?_, rfl⟩,
      by simp [XItem.substSo, XItem.substFo, hMfix]⟩)
  rcases List.mem_append.mp hrule with h1 | h1
  · exact List.mem_append_left _ h1
  rcases List.mem_cons.mp h1 with h2 | h2
  · exact absurd h2 (by simp)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)

/-- **The three together**, with the substitutions each rule applies. -/
theorem xDedNorm_of_pre (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XCarriesEqns Γ Γ' ρ ∧
      ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) M t →
        XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t) := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) := by simp
    have hX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) := by simp
    refine ⟨oneSubst X₂ (Term.var X₁), Term.idSubst,
      xCarriesEqns_of_keep (fun Zs hZs => soAvoids_oneSubst hwf (mem_xDed_of_mem hX₂) hZs ?_)
        keep_coalesce (by simp),
      fun hded => by
        have hk := xDedNorm_coalesce hwf hded
        rwa [isubst_diag_id]⟩
    intro p hp
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact fun hc => not_mem_xDed_of_binder hwf hZs hc (mem_xDed_of_mem hX₁)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hXt : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by simp
    refine ⟨oneSubst X (Term.app f hf fun i => Term.var (Xs i)), Term.idSubst,
      xCarriesEqns_of_keep (fun Zs hZs => soAvoids_oneSubst hwf (mem_xDed_of_mem hXt) hZs ?_)
        keep_imitate (by simp),
      fun hded => by
        have hk := xDedNorm_imitate hf hpub (Xs := Xs) hwf hded
        rwa [isubst_diag_id]⟩
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_binder hZs hc))
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
    have hXt : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by simp
    refine ⟨oneSubst X M, μ,
      xCarriesEqns_of_keep (fun Zs hZs => soAvoids_oneSubst hwf (mem_xDed_of_mem hXt) hZs ?_)
        keep_project (by simp),
      fun hded => xDedNorm_project hf hwf hok hrule hX hunif hded⟩
    intro p hp
    rcases hleg.2 hp with hpar | hded
    · refine fun hc => not_mem_xPars_of_binder hwf hZs hc ?_
      rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
        = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
        xPars_append, xPars_append]
      exact Or.inl (Or.inl hpar)
    · refine fun hc => not_mem_xDed_of_binder hwf hZs hc ?_
      rw [show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
        = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
        xDed_append, xDed_append]
      exact Or.inl (Or.inl hded)

/-- **`lem:inv_deduc_local`'s second line for the pre-resolution rules.** -/
theorem xCarriesNorm_of_pre (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XCarriesEqns Γ Γ' ρ ∧ XCarriesNorm R Γ Γ' ρ μ := by
  obtain ⟨ρ, μ, heqns, hrep⟩ := xDedNorm_of_pre hwf hok h
  exact ⟨ρ, μ, heqns, fun {_ _ _} hded => ⟨_, .refl _, hrep hded⟩⟩

/-- **`lem:inv_deduc_local`'s second line for the main rules.** `Narrowing` is the case the sharper
statement is for: what it replaces is a subterm of no normalisation constraint, hence of no value of
`Φ^𝒩` and — by `prop:inv_calN` — of no constraint either, so the facts of `Φ^𝒩, 𝒞` are left alone
and their values are only substituted. `Discard` replaces the recipe of the rule it removes by the
one that already computed its value, which lands in `Φ^𝒩` because the value does. -/
theorem xCarriesNorm_of_main (hok : XNpsOk Γ) (h : XMainStep R Γ Γ') :
    ∃ ρ μ : Subst S α α, XCarriesEqns Γ Γ' ρ ∧ XCarriesNorm R Γ Γ' ρ μ := by
  cases h with
  | @narrowing Γ₀ Γn ρ₀ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hnd hfresh =>
    have hnorms : valImg μ (xNormVals Γ) ⊆
        xNormVals (xSubstFo μ (Γn ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
      rintro q ⟨p, hp, rfl⟩
      obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hp
      cases hnarrow with
      | norm t₀ =>
        exact List.mem_append_left _ (List.mem_map.mpr
          ⟨XItem.norm p.2, List.mem_append_left _ hjt, rfl⟩)
    refine ⟨Term.idSubst, μ, xCarriesEqns_of_eqn (fun Zs _ => soAvoids_id Zs)
      (fun Zs τ' N₁ N₂ hit => ?_), xCarriesNorm_keep
      (fun N u hit hnb => ?_) (fun Y u hit => ?_) hnorms⟩
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      rw [hnarrow.eqn_fwd] at hjt
      rw [Term.subst_id, Term.subst_id]
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.eqn Zs N₁ N₂, List.mem_append_left _ hjt, rfl⟩)
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      obtain ⟨u', rfl, hrep⟩ := hnarrow.know_fwd
      have hfix : u' = u := funext fun i =>
        eq_of_synReplaces (hrep i) (not_mem_subterms_of_normBased hR hunif hnorm hnb i)
      subst hfix
      refine ⟨N, .refl _, xDedNorm_of_xRule (List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.know N u', List.mem_append_left _ hjt, rfl⟩)) (hnb.map hnorms)⟩
    · obtain ⟨jt, hjt, hnarrow⟩ := forall₂_narrows_mem' hnar _ hit
      obtain ⟨u', rfl, hrep⟩ := hnarrow.ded_fwd
      have hfix : u' = u := funext fun i =>
        eq_of_synReplaces (hrep i) (not_mem_subterms_of_ded hok hnorm hit i)
      subst hfix
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.ded Y u', List.mem_append_left _ hjt, rfl⟩)
  | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hnd hfresh =>
    have hkeep : ∀ it ∈ Γ₁ ++ XItem.eq u v :: Γ₂, it = XItem.eq u v ∨
        XItem.substFo μ (XItem.substSo Term.idSubst it) ∈
          xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ := by
      intro it hit
      rw [XItem.substSo_id]
      refine Or.imp_right (fun h1 => List.mem_append_left _ (List.mem_map.mpr ⟨it, h1, rfl⟩)) ?_
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ (List.mem_append_left _ h1))
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_left _ (List.mem_append_right _ h1))
    have hmem : ∀ (it : XItem S α ι), it ∈ Γ₁ ++ XItem.eq u v :: Γ₂ →
        (∀ {τ' : S.Srt} (u₀ v₀ : Val S α ι τ'), it ≠ XItem.eq u₀ v₀) →
        XItem.substFo μ it ∈
          xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ := by
      intro it hit hne
      rcases hkeep it hit with hc | hc
      · exact absurd hc (hne u v)
      · rwa [XItem.substSo_id] at hc
    refine ⟨Term.idSubst, μ, xCarriesEqns_of_keep (fun Zs _ => soAvoids_id Zs) hkeep (by simp),
      xCarriesNorm_keep (fun N u₀ hit hnb => ?_) (fun Y u₀ hit => ?_)
      (valImg_xNormVals_of_keep hkeep (by simp))⟩
    · refine ⟨N, .refl _, xDedNorm_of_xRule ?_
        (hnb.map (valImg_xNormVals_of_keep hkeep (by simp)))⟩
      exact List.mem_append.mpr (by simpa [XItem.substFo] using hmem _ hit (by simp))
    · simpa [XItem.substFo] using hmem _ hit (by simp)
  | relate X₀ hrule hX₀ =>
    refine ⟨Term.idSubst, Term.idSubst, xCarriesEqns_of_eqn (fun Zs _ => soAvoids_id Zs)
      (fun Zs τ' N₁ N₂ hit => ?_), xCarriesNorm_keep (fun N u hit hnb => ?_)
      (fun Y u hit => ?_) ?_⟩
    · rw [Term.subst_id, Term.subst_id]
      exact List.mem_append_left _ hit
    · refine ⟨N, .refl _, ?_⟩
      rw [isubst_diag_id]
      exact xDedNorm_of_xRule (List.mem_append_left _ hit)
        (hnb.mono (xNormVals_mono fun _ h => List.mem_append_left _ h))
    · rw [isubst_diag_id]
      exact List.mem_append_left _ hit
    · rw [valImg_id]
      exact xNormVals_mono fun _ h => List.mem_append_left _ h
  | @discard Γ₁ Γ₂ τ M N t hded hN =>
    have hsub : xFactsSyn (Γ₁ ++ Γ₂) ⊆ xFactsSyn (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
      xFactsC_mono _ _ (by
        intro it hit
        rcases List.mem_append.mp hit with h1 | h1
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    have hkeep : ∀ it ∈ Γ₁ ++ XItem.know M t :: Γ₂, it = XItem.know M t ∨
        XItem.substFo Term.idSubst (XItem.substSo Term.idSubst it) ∈
          Γ₁ ++ XItem.eqn [] N M :: Γ₂ := by
      intro it hit
      rw [XItem.substSo_id, XItem.substFo_id]
      rcases List.mem_append.mp hit with h1 | h1
      · exact Or.inr (List.mem_append_left _ h1)
      rcases List.mem_cons.mp h1 with rfl | h1
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ h1))
    have hnormsub : xNormVals (Γ₁ ++ XItem.know M t :: Γ₂) ⊆
        xNormVals (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
      intro p hp
      rcases hkeep _ hp with hc | hc
      · exact absurd hc (by simp)
      · rwa [XItem.substSo_id, XItem.substFo_id] at hc
    have hnorms : valImg (Term.idSubst : Subst S α α) (xNormVals (Γ₁ ++ XItem.know M t :: Γ₂)) ⊆
        xNormVals (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
      rw [valImg_id]
      exact hnormsub
    refine ⟨Term.idSubst, Term.idSubst,
      xCarriesEqns_of_keep (fun Zs _ => soAvoids_id Zs) hkeep (by simp),
      xCarriesNorm_keep (fun N₀ u hit hnb => ?_) (fun Y u hit => ?_)
      hnorms⟩
    · rcases hkeep _ hit with hc | hc
      · rw [XItem.know.injEq] at hc
        obtain ⟨rfl, hc1, hc2⟩ := hc
        have hM : N₀ = M := eq_of_heq hc1
        have hu : u = t := eq_of_heq hc2
        subst hM
        subst hu
        refine ⟨N, ?_, ?_⟩
        · refine XEqv.symm ?_
          have h1 : XEqv (Γ₁ ++ XItem.eqn [] N N₀ :: Γ₂) (N.subst Term.idSubst)
              (N₀.subst Term.idSubst) :=
            .step (List.mem_append_right _ (List.mem_cons_self ..)) Term.idSubst
              (fun _ _ _ => rfl)
          rwa [Term.subst_id, Term.subst_id] at h1
        · rw [isubst_diag_id]
          exact xDedNorm_of_xDed (hded.mono hsub) (hnb.mono hnormsub)
      · refine ⟨N₀, .refl _, xDedNorm_of_xRule ?_ (hnb.map hnorms)⟩
        rw [isubst_diag_id]
        rwa [XItem.substSo_id, XItem.substFo_id] at hc
    · rw [isubst_diag_id]
      rcases hkeep _ hit with hc | hc
      · exact absurd hc (by simp)
      · rwa [XItem.substSo_id, XItem.substFo_id] at hc
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo =>
    have hkeep : ∀ it ∈ Γ₁ ++ Γ₂, XItem.substFo μ it ∈
        xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ := by
      intro it hit
      refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
      rcases List.mem_append.mp hit with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    have hnorms : valImg μ (xNormVals (Γ₁ ++ Γ₂)) ⊆
        xNormVals (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
      rintro q ⟨p, hp, rfl⟩
      exact hkeep _ hp
    refine ⟨Term.idSubst, μ, xCarriesEqns_of_eqn (fun Zs _ => soAvoids_id Zs)
      (fun Zs τ' N₁ N₂ hit => ?_), xCarriesNorm_keep (fun N u hit hnb => ?_)
      (fun Y u hit => ?_) hnorms⟩
    · rw [Term.subst_id, Term.subst_id]
      simpa [XItem.substFo] using hkeep _ hit
    · exact ⟨N, .refl _, xDedNorm_of_xRule
        (List.mem_append.mpr (by simpa [XItem.substFo] using hkeep _ hit)) (hnb.map hnorms)⟩
    · simpa [XItem.substFo] using hkeep _ hit
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo =>
    have hkeep : ∀ it ∈ Γ₁ ++ Γ₂, XItem.substFo μ it ∈
        xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ := by
      intro it hit
      refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
      rcases List.mem_append.mp hit with h1 | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h1
    have hnorms : valImg μ (xNormVals (Γ₁ ++ Γ₂)) ⊆
        xNormVals (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
      rintro q ⟨p, hp, rfl⟩
      exact hkeep _ hp
    refine ⟨Term.idSubst, μ, xCarriesEqns_of_eqn (fun Zs _ => soAvoids_id Zs)
      (fun Zs τ' N₁ N₂ hit => ?_), xCarriesNorm_keep (fun N u hit hnb => ?_)
      (fun Y u hit => ?_) hnorms⟩
    · rw [Term.subst_id, Term.subst_id]
      simpa [XItem.substFo] using hkeep _ hit
    · exact ⟨N, .refl _, xDedNorm_of_xRule
        (List.mem_append.mpr (by simpa [XItem.substFo] using hkeep _ hit)) (hnb.map hnorms)⟩
    · simpa [XItem.substFo] using hkeep _ hit

end NormRules

/-! ### `lem:inv_deduc_global`(2) -/

section NormGlobal

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}

/-- **`lem:inv_deduc_local`'s second line**: every rule carries `▷_{Φ^𝒩,𝒞}` as well. -/
theorem xCarriesNorm_of_step (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XTrans R Γ Γ') :
    ∃ ρ μ : Subst S α α, XCarriesEqns Γ Γ' ρ ∧ XCarriesNorm R Γ Γ' ρ μ := by
  cases h with
  | pre hpre => exact xCarriesNorm_of_pre hwf hok hpre
  | main hmain => exact xCarriesNorm_of_main hok hmain

/-- **`lem:inv_deduc_global`(2)**: and so does a derivation, as soon as the systems it passes
through are well formed and satisfy the invariant of §4.3.1. -/
theorem xCarriesNorm_of_derivation (hwf : ∀ Δ : XSystem S α ι, XTransStar R Γ Δ → XSysWF Δ)
    (hok : ∀ Δ : XSystem S α ι, XTransStar R Γ Δ → XNpsOk Δ) (hder : XTransStar R Γ Γ') :
    ∃ ρ μ : Subst S α α, XCarriesEqns Γ Γ' ρ ∧ XCarriesNorm R Γ Γ' ρ μ := by
  induction hder with
  | refl => exact ⟨_, _, xCarriesEqns_rfl _, xCarriesNorm_rfl R _⟩
  | @tail Δ Θ hder' hstep ih =>
    obtain ⟨ρ₀, μ₀, heq, hc⟩ := ih
    obtain ⟨ρ₁, μ₁, heq', hc'⟩ := xCarriesNorm_of_step (hwf Δ hder') (hok Δ hder') hstep
    exact ⟨_, _, heq.trans heq', hc.trans heq' hc'⟩

/-- **And a derivation from an initial system is such a derivation** (`prop:inv_strat` and
`prop:inv_calN`), so both lines of `lem:inv_deduc_local` hold of it with nothing assumed: what an
intruder constraint system computes, every system the procedure reaches from it still computes — and
what the normalisation constraints cover, it computes from the rules they cover. -/
theorem xCarriesNorm_of_derivation_initial [Nonempty ι] {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀)
    (hder : XTransStar R (ofCSystem Γ₀) Γ) :
    ∃ ρ μ : Subst S α α, XCarriesEqns (ofCSystem Γ₀) Γ ρ ∧ XCarriesNorm R (ofCSystem Γ₀) Γ ρ μ :=
  xCarriesNorm_of_derivation (fun _ hd => xSysWF_of_derivation hwf₀ hd)
    (fun _ hd => xNpsOk_of_derivation hd) hder

end NormGlobal

end Procedure
