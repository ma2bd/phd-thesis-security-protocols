import Procedure.Arity
import Procedure.Strat

/-!
# §4.3.3's Proposition 4.19, in the sharp form

`Procedure/Strat.lean` proves Proposition 4.19 in the *positional* reading `XSysWF`: every item
mentions only first-order variables a constraint **earlier in the list** covers. That is what §4.1's
applications need, and it is what chapter 3's regularity condition becomes. The thesis states the
invariant in the pre-order instead: every variable of an environment rule `M ▷ t` is covered by a
constraint `X ▷? t'` with **`X ⪯ M`**. For an initial system the two agree — there every recipe *is*
a parameter, so `maxpar(M)` is the position of the item itself — but for a rule `Context-1` derives
they are genuinely different statements, and the sharp one is what §4.3.5 and §4.4 use (see finding
33 of `PLAN-CH4.md`).

This file builds the sharp invariant `XStrat` and proves it preserved along every rule. The tools
are the arity layer of `Procedure/Arity.lean` and the machinery `Procedure/Strat.lean` already has
for rebuilding a system around one item.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **A system splits before its first parameter**: the prefix publishes nothing and what is left
either is empty or opens with a `pub` item. -/
theorem exists_par_split (Γ : XSystem S α ι) :
    ∃ C D : XSystem S α ι, Γ = C ++ D ∧ (∀ it ∈ C, XItem.par it = none) ∧
      ∀ it : XItem S α ι, ∀ rest : XSystem S α ι, D = it :: rest → XItem.par it ≠ none := by
  induction Γ with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons it rest ih =>
    by_cases hp : XItem.par it = none
    · obtain ⟨C, D, hCD, hC, hD⟩ := ih
      refine ⟨it :: C, D, by rw [List.cons_append, hCD], fun jt hjt => ?_, hD⟩
      rcases List.mem_cons.mp hjt with rfl | h
      · exact hp
      · exact hC jt h
    · refine ⟨[], it :: rest, rfl, by simp, fun jt rest' hjt => ?_⟩
      rw [List.cons.injEq] at hjt
      rw [← hjt.1]
      exact hp

/-! ## The invariant -/

section Def

variable [DecidableEq (Sigma α)]

/-- `Γ` covers `x` at `p`: some deduction constraint of `Γ`, with variable `p`, asks for a value
mentioning `x`. -/
def XCovers (Γ : XSystem S α ι) (p x : Sigma α) : Prop :=
  ∃ it ∈ Γ, XItem.dedVar it = some p ∧ x ∈ XItem.covered it

/-- **Proposition 4.19's condition on one environment rule `M ▷ t`, in its sharp form**: `M` is
not a second-order variable, and every first-order variable of `t` is covered by a constraint whose
variable `X` satisfies `X ⪯ M` — spelled out, as the thesis spells it out, as `X ∈ var(M)` or
`ar(X) < maxpar(M)`. For a second-order variable the third clause of `⪯` is free, and
`xPrec_of_xRuleOk` reads the condition back as `X ⪯ M`. -/
def XRuleOk (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  (∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
    ∀ x ∈ Val.vars t, ∃ p, XCovers Γ p x ∧
      (p ∈ M.varFinset ∨ dedLevel Γ p < maxpar Γ M)

/-- **The same condition, read only at the variables the system already covers.** This is all
Lemma 4.20's ranking ever looks at — the clause it feeds quantifies over the variables a constraint
of the system asks for — and it is what the rule a `Context` step *adds* satisfies **before** the
unifier has run: that rule's value is the rewrite rule's own right-hand side, whose variables are
fresh for the system, so the condition on them is vacuous (finding 60). -/
def XRuleOkOn (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  (∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
    ∀ x ∈ Val.vars t, x ∈ xCovered Γ → ∃ p, XCovers Γ p x ∧
      (p ∈ M.varFinset ∨ dedLevel Γ p < maxpar Γ M)

theorem XRuleOk.on {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) : XRuleOkOn Γ M t := ⟨h.1, fun x hx _ => h.2 x hx⟩

/-- The condition read on an item: the environment rules are the `pub` and `know` items, the recipe
of a `pub` item being the parameter it publishes. -/
def XItem.StratOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .know M t => XRuleOk Γ M t
  | _ => True

/-- **Proposition 4.19's invariant, sharp**: every environment rule of the system satisfies
Proposition 4.19's condition. -/
def XStrat (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.StratOk Γ it

theorem xCovers_of_mem {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p x : Sigma α}
    (hd : XItem.dedVar it = some p) (hx : x ∈ XItem.covered it) : XCovers Γ p x :=
  ⟨it, hit, hd, hx⟩

/-- A constraint of the system covers the variables it asks for. -/
theorem xCovers_of_mem_ded {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (hit : XItem.ded X t ∈ Γ) {x : Sigma α} (hx : x ∈ Val.vars t) :
    XCovers Γ (⟨τ, X⟩ : Sigma α) x :=
  xCovers_of_mem hit rfl hx

theorem XCovers.mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) {p x : Sigma α} (hc : XCovers Γ p x) :
    XCovers Δ p x := by
  obtain ⟨it, hit, hd, hx⟩ := hc
  exact ⟨it, h hit, hd, hx⟩

/-- A covering variable is one the system introduces. -/
theorem mem_xDed_of_xCovers {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) :
    p ∈ xDed Γ := by
  obtain ⟨it, hit, hd, -⟩ := h
  exact List.mem_map.mpr ⟨it, hit, hd⟩

/-- **At a pre-resolved stratified system, a constraint asks for an environment rule's value
exactly when that value is a variable.** Pre-resolvedness makes every constraint's value a
variable, which gives one direction; Proposition 4.19 gives the other, a rule's variable value
being covered by a constraint whose own value is then that same variable.

The point is that the premise one would put on a *one-shot* `Relate` — fire only on a rule whose
value no constraint already asks for — is therefore nothing but the thesis' struck-out `t ∉ ᵯ`
(procedure.tex:1282), so it costs no completeness; and it also bounds nothing, because the
pre-resolution phase that follows a `Relate` substitutes that constraint's value away before the
next main rule fires (finding 97). -/
theorem exists_ded_iff_varRhs [Nonempty ι] {Γ : XSystem S α ι}
    (hpre : XPreResolved Γ) (hstrat : XStrat Γ) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hit : XItem.know M t ∈ Γ) :
    (∃ X : α τ, XItem.ded X t ∈ Γ) ↔ ∃ x : α τ, t = fun _ => Term.var x := by
  constructor
  · rintro ⟨X, hX⟩
    exact hpre.varRhs _ hX
  · rintro ⟨x, rfl⟩
    have hx : (⟨τ, x⟩ : Sigma α) ∈ Val.vars (fun _ : ι => (Term.var x : Term S α τ)) := by
      refine Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩
      simp
    obtain ⟨p, ⟨it, hit', hd, hcx⟩, -⟩ := (hstrat _ hit).2 _ hx
    cases it with
    | ded Y s =>
      obtain ⟨y, rfl⟩ := hpre.varRhs _ hit'
      simp only [XItem.covered] at hcx
      have heq : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩ := by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hcx
        simpa using hi
      injection heq with h₁ h₂
      subst h₁
      cases eq_of_heq h₂
      exact ⟨Y, hit'⟩
    | _ => exact absurd hd (by simp [XItem.dedVar])

/-- **The condition read as the pre-order.** A covering variable is not a parameter of a well-formed
system, so the clause `maxpar(X) ≤ maxpar(M)` of Definition 4.6 is free. -/
theorem xPrec_of_xRuleOk [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XRuleOk Γ M t) {x : Sigma α}
    (hx : x ∈ Val.vars t) :
    ∃ p, XCovers Γ p x ∧ XPrec Γ (Term.var p.2) M := by
  obtain ⟨p, hcov, hp⟩ := h.2 x hx
  refine ⟨p, hcov, ?_⟩
  have hnp : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc (mem_xDed_of_xCovers hcov)
  have h0 : parLevel Γ p = 0 := by
    by_contra hc
    exact hnp ((parLevel_pos_iff Γ p).mp (by omega))
  refine ⟨?_, fun q hq => ?_⟩
  · rw [maxpar_var, h0]
    exact Nat.zero_le _
  · rw [Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    exact hp

/-- The condition on an environment rule of the system, whichever kind of item carries it. -/
theorem xRuleOk_of_xRule {Γ : XSystem S α ι} (h : XStrat Γ) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hr : XRule Γ M t) : XRuleOk Γ M t := by
  exact h _ hr

/-- **What inverting a derivation asks of the rules it may use**: each one's recipe is legal in the
system and is not a second-order variable unless it is a parameter. Both are consequences of
well-formedness and stratification (`xRulesLegal_of_wf`), but they are *all* the inversion uses —
which is what matters for a system a `Context` step has built and the unifier has not yet closed.
There the rule the step adds has the rewrite rule's own right-hand side as its value, whose
variables the system covers only through the unifier, so that system is not yet well formed and not
yet stratified; its rules' *recipes*, on the other hand, are legal where they stand (finding 60). -/
def XRulesLegal [Kinds S] (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t →
    (∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧ XRecipeOpen Γ M

theorem xRulesLegal_of_wf [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ) :
    XRulesLegal Γ :=
  fun _ _ _ hrule => ⟨(xRuleOk_of_xRule hstrat hrule).1, hwf.xRecipeOpen_of_xRule hrule⟩

/-- **The condition travels to a system that covers as much and whose levels have not moved.** -/
theorem xRuleOk_mono {Γ Γ' : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) (hpars : xPars Γ ⊆ xPars Γ')
    (hcov : ∀ p x : Sigma α, XCovers Γ p x → XCovers Γ' p x)
    (hded : ∀ p ∈ xDed Γ, dedLevel Γ' p ≤ dedLevel Γ p)
    (hmax : maxpar Γ M ≤ maxpar Γ' M) : XRuleOk Γ' M t := by
  refine ⟨fun y hy => hpars (h.1 y hy), fun x hx => ?_⟩
  obtain ⟨p, hcp, hp⟩ := h.2 x hx
  refine ⟨p, hcov p x hcp, ?_⟩
  rcases hp with hp | hp
  · exact Or.inl hp
  · have h1 := hded p (mem_xDed_of_xCovers hcp)
    exact Or.inr (by omega)

/-- **A rule's value mentions only variables the constraints cover.** This is the stratification
invariant read where `lem:term_princ`'s endgame uses it: "sachant que `(M ▷ t) ∈ Φ`, par
stratification de `Σ`, on a `var(t) ⊆ var¹(𝒞)`" (procedure.tex:7036–7038), the step that puts the
variables a `Context` step's own constraints ask for back inside the old system's. -/
theorem valVars_subset_xCovered_of_xStrat {Γ : XSystem S α ι} (hstrat : XStrat Γ)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (hit : XItem.know M t ∈ Γ) :
    Val.vars t ⊆ xCovered Γ := by
  intro x hx
  obtain ⟨p, ⟨it, hit', -, hxc⟩, -⟩ := (hstrat _ hit).2 x hx
  exact Set.mem_biUnion hit' hxc

end Def

/-! ## The levels are read off two selectors

`parLevel?` looks only at what each item publishes and `dedLevel?` only at that and at the variable
each item introduces. So a rule that rebuilds the list item by item, keeping those two selectors —
substituting the values, the recipes, or narrowing them — leaves every level, and with it `maxpar`,
`maxar` and the pre-order, exactly as it was. -/

section Transfer

/-- A map that keeps what each item publishes and introduces. -/
theorem forall₂_map_of_selectors {f : XItem S α ι → XItem S α ι}
    (hpar : ∀ it : XItem S α ι, XItem.par (f it) = XItem.par it)
    (hded : ∀ it : XItem S α ι, XItem.dedVar (f it) = XItem.dedVar it) (Γ : XSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) (Γ.map f) Γ :=
  List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun it _ => ⟨hpar it, hded it⟩)

variable [DecidableEq (Sigma α)]

theorem parLevel?_forall₂ : ∀ {Γ Δ : XSystem S α ι},
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ →
    ∀ p : Sigma α, parLevel? Γ p = parLevel? Δ p
  | [], [], _, _ => rfl
  | it :: Γ, jt :: Δ, h, p => by
    obtain ⟨hpar, hrest⟩ := List.forall₂_cons.mp h
    rw [parLevel?, parLevel?, hpar]
    cases XItem.par jt with
    | none => exact parLevel?_forall₂ hrest p
    | some q => by_cases hq : q = p <;> simp [hq, parLevel?_forall₂ hrest p]

theorem dedLevel?_forall₂ : ∀ {Γ Δ : XSystem S α ι},
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ →
    ∀ p : Sigma α, dedLevel? Γ p = dedLevel? Δ p
  | [], [], _, _ => rfl
  | it :: Γ, jt :: Δ, h, p => by
    obtain ⟨⟨hpar, hded⟩, hrest⟩ := List.forall₂_cons.mp h
    rw [dedLevel?, dedLevel?, hpar, hded]
    by_cases hq : XItem.dedVar jt = some p
    · simp [hq]
    · cases XItem.par jt with
      | none => simp [hq, dedLevel?_forall₂ hrest p]
      | some q => simp [hq, dedLevel?_forall₂ hrest p]

theorem parLevel_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ) (p : Sigma α) :
    parLevel Γ p = parLevel Δ p := by
  rw [parLevel, parLevel, parLevel?_forall₂ h p]

theorem dedLevel_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ) (p : Sigma α) :
    dedLevel Γ p = dedLevel Δ p := by
  rw [dedLevel, dedLevel, dedLevel?_forall₂ h p]

theorem maxpar_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt) Γ Δ) {τ : S.Srt}
    (M : Term S α τ) : maxpar Γ M = maxpar Δ M :=
  Finset.sup_congr rfl fun p _ => parLevel_forall₂ h p

theorem maxar_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ) {τ : S.Srt}
    (M : Term S α τ) : maxar Γ M = maxar Δ M :=
  Finset.sup_congr rfl fun p _ => dedLevel_forall₂ h p

/-- So the pre-order is the same relation on both systems. -/
theorem xPrec_forall₂ {Γ Δ : XSystem S α ι}
    (h : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Δ) {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} : XPrec Γ M N ↔ XPrec Δ M N := by
  have hpar := List.Forall₂.imp (fun _ _ hit => hit.1) h
  rw [XPrec, XPrec, maxpar_forall₂ hpar M, maxpar_forall₂ hpar N]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => ?_
  rw [dedLevel_forall₂ h p]

end Transfer

/-! ## Substituting the values

The rules that unify substitute the values. That changes no recipe and no level, and it sends the
variables a constraint covered to the variables of their images — which is exactly how the thesis
reads the condition through `μ`. -/

section SubstFo

/-- The levels of a system whose values have been substituted are the old ones. -/
theorem forall₂_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) (xSubstFo μ Γ) Γ :=
  forall₂_map_of_selectors (XItem.par_substFo μ) (XItem.dedVar_substFo μ) Γ

section SubstFoLevels

variable [DecidableEq (Sigma α)]

theorem parLevel_substFo (μ : Subst S α α) (Γ : XSystem S α ι) (p : Sigma α) :
    parLevel (xSubstFo μ Γ) p = parLevel Γ p :=
  parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substFo μ Γ)) p

theorem dedLevel_substFo (μ : Subst S α α) (Γ : XSystem S α ι) (p : Sigma α) :
    dedLevel (xSubstFo μ Γ) p = dedLevel Γ p :=
  dedLevel_forall₂ (forall₂_substFo μ Γ) p

theorem maxpar_substFo (μ : Subst S α α) (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar (xSubstFo μ Γ) M = maxpar Γ M :=
  maxpar_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substFo μ Γ)) M

theorem maxar_substFo (μ : Subst S α α) (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxar (xSubstFo μ Γ) M = maxar Γ M :=
  maxar_forall₂ (forall₂_substFo μ Γ) M

/-- **So the pre-order does not move when the values are substituted.** -/
theorem xPrec_substFo (μ : Subst S α α) (Γ : XSystem S α ι) {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} : XPrec (xSubstFo μ Γ) M N ↔ XPrec Γ M N :=
  xPrec_forall₂ (forall₂_substFo μ Γ)

end SubstFoLevels

variable [DecidableEq (Sigma α)] {μ : Subst S α α}

theorem XItem.covered_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.covered (XItem.substFo μ it) = imgVars μ (XItem.covered it) := by
  cases it with
  | ded X t => exact Val.vars_isubst_diag μ t
  | _ => simp only [XItem.substFo, XItem.covered, imgVars, Set.biUnion_empty]

/-- Covering survives: a variable of an image comes from a variable the constraint covered. -/
theorem xCovers_substFo {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) {z : Sigma α}
    (hz : z ∈ (μ x.1 x.2).varFinset) : XCovers (xSubstFo μ Γ) p z := by
  obtain ⟨it, hit, hd, hx⟩ := h
  refine ⟨XItem.substFo μ it, List.mem_map.mpr ⟨it, hit, rfl⟩, ?_, ?_⟩
  · rw [XItem.dedVar_substFo]
    exact hd
  · rw [XItem.covered_substFo]
    exact Set.mem_iUnion₂.mpr ⟨x, hx, hz⟩

/-- **Proposition 4.19's condition survives a substitution of the values.** -/
theorem xRuleOk_substFo {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) (μ : Subst S α α) :
    XRuleOk (xSubstFo μ Γ) M (Val.isubst (diag μ) t) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_⟩
  · rw [xPars_substFo]
    exact h.1 y hy
  · rw [Val.vars_isubst_diag] at hx
    obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨p, hcov, hprec⟩ := h.2 y hy
    refine ⟨p, xCovers_substFo hcov hx, ?_⟩
    rw [dedLevel_forall₂ (forall₂_substFo μ Γ) p,
      maxpar_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substFo μ Γ)) M]
    exact hprec

/-- **Substituting the values keeps a system stratified.** -/
theorem XStrat.substFo {Γ : XSystem S α ι} (h : XStrat Γ) (μ : Subst S α α) :
    XStrat (xSubstFo μ Γ) := by
  intro jt hjt
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  cases it with
  | know M t => exact xRuleOk_substFo (h _ hit) μ
  | _ => trivial

end SubstFo

/-! ## Inserting items that publish nothing

Every rule but the ones that publish a parameter rebuilds the list out of items that publish none:
a `solSo` record in place of a resolved constraint, the fresh constraints `Imitate` chooses, the
blocks the `Context` rules insert, the records of `σ`. A level counts the `pub` items up to a
position, so such a rebuild leaves every level alone — which is what lets the sharp condition travel
from one system to the next. -/

/-! ### The records a rule appends -/

section Records

variable {μ : Subst S α α} {xs : List (Sigma α)}

theorem par_eq_none_of_mem_records : ∀ jt ∈ xRecordsFo (ι := ι) xs μ, XItem.par jt = none := by
  intro jt hjt
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
  rfl

theorem dedVar_ne_of_mem_records : ∀ (p : Sigma α), ∀ jt ∈ xRecordsFo (ι := ι) xs μ,
    XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
  intro p jt hjt
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
  exact ⟨rfl, by simp [XItem.dedVar]⟩

variable [DecidableEq (Sigma α)]

end Records

section Insert

variable [DecidableEq (Sigma α)]

theorem parLevel?_insert {it : XItem S α ι} (hpar : XItem.par it = none) :
    ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α),
      parLevel? (Γ₁ ++ it :: Γ₂) p = parLevel? (Γ₁ ++ Γ₂) p
  | [], Γ₂, p => by rw [List.nil_append, List.nil_append, parLevel?_cons_of_par_none hpar]
  | jt :: rest, Γ₂, p => by
    rw [List.cons_append, List.cons_append, parLevel?, parLevel?]
    cases XItem.par jt with
    | none => exact parLevel?_insert hpar rest Γ₂ p
    | some q => by_cases hq : q = p <;> simp [hq, parLevel?_insert hpar rest Γ₂ p]

theorem dedLevel?_insert {it : XItem S α ι} (hpar : XItem.par it = none) {p : Sigma α}
    (hded : XItem.dedVar it ≠ some p) :
    ∀ Γ₁ Γ₂ : XSystem S α ι, dedLevel? (Γ₁ ++ it :: Γ₂) p = dedLevel? (Γ₁ ++ Γ₂) p
  | [], Γ₂ => by rw [List.nil_append, List.nil_append, dedLevel?_cons_of_none hded hpar]
  | jt :: rest, Γ₂ => by
    rw [List.cons_append, List.cons_append, dedLevel?, dedLevel?]
    by_cases hq : XItem.dedVar jt = some p
    · simp [hq]
    · cases XItem.par jt with
      | none => simp [hq, dedLevel?_insert hpar hded rest Γ₂]
      | some q => simp [hq, dedLevel?_insert hpar hded rest Γ₂]

theorem parLevel?_insert_block : ∀ {Δ : XSystem S α ι}, (∀ jt ∈ Δ, XItem.par jt = none) →
    ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α),
      parLevel? (Γ₁ ++ Δ ++ Γ₂) p = parLevel? (Γ₁ ++ Γ₂) p
  | [], _, Γ₁, Γ₂, p => by rw [List.append_nil]
  | jt :: rest, h, Γ₁, Γ₂, p => by
    rw [show Γ₁ ++ (jt :: rest) ++ Γ₂ = Γ₁ ++ jt :: (rest ++ Γ₂) by simp,
      parLevel?_insert (h jt (List.mem_cons_self ..)) Γ₁ (rest ++ Γ₂) p,
      show Γ₁ ++ (rest ++ Γ₂) = Γ₁ ++ rest ++ Γ₂ by simp]
    exact parLevel?_insert_block (fun kt hkt => h kt (List.mem_cons_of_mem _ hkt)) Γ₁ Γ₂ p

theorem dedLevel?_insert_block {p : Sigma α} : ∀ {Δ : XSystem S α ι},
    (∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p) →
    ∀ Γ₁ Γ₂ : XSystem S α ι, dedLevel? (Γ₁ ++ Δ ++ Γ₂) p = dedLevel? (Γ₁ ++ Γ₂) p
  | [], _, Γ₁, Γ₂ => by rw [List.append_nil]
  | jt :: rest, h, Γ₁, Γ₂ => by
    obtain ⟨hpar, hded⟩ := h jt (List.mem_cons_self ..)
    rw [show Γ₁ ++ (jt :: rest) ++ Γ₂ = Γ₁ ++ jt :: (rest ++ Γ₂) by simp,
      dedLevel?_insert hpar hded Γ₁ (rest ++ Γ₂),
      show Γ₁ ++ (rest ++ Γ₂) = Γ₁ ++ rest ++ Γ₂ by simp]
    exact dedLevel?_insert_block (fun kt hkt => h kt (List.mem_cons_of_mem _ hkt)) Γ₁ Γ₂

theorem parLevel_insert_block {Δ : XSystem S α ι} (h : ∀ jt ∈ Δ, XItem.par jt = none)
    (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) :
    parLevel (Γ₁ ++ Δ ++ Γ₂) p = parLevel (Γ₁ ++ Γ₂) p := by
  rw [parLevel, parLevel, parLevel?_insert_block h Γ₁ Γ₂ p]

theorem dedLevel_insert_block {p : Sigma α} {Δ : XSystem S α ι}
    (h : ∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p) (Γ₁ Γ₂ : XSystem S α ι) :
    dedLevel (Γ₁ ++ Δ ++ Γ₂) p = dedLevel (Γ₁ ++ Γ₂) p := by
  rw [dedLevel, dedLevel, dedLevel?_insert_block h Γ₁ Γ₂]

theorem maxpar_insert_block {Δ : XSystem S α ι} (h : ∀ jt ∈ Δ, XItem.par jt = none)
    (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar (Γ₁ ++ Δ ++ Γ₂) M = maxpar (Γ₁ ++ Γ₂) M :=
  Finset.sup_congr rfl fun p _ => parLevel_insert_block h Γ₁ Γ₂ p

/-- Replacing an item by a block of items that publish nothing moves no parameter's level. -/
theorem parLevel_replace_block {Γ₁ Γ₂ Δ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.par it = none) (hΔ : ∀ jt ∈ Δ, XItem.par jt = none) (p : Sigma α) :
    parLevel (Γ₁ ++ Δ ++ Γ₂) p = parLevel (Γ₁ ++ it :: Γ₂) p := by
  rw [parLevel_insert_block hΔ Γ₁ Γ₂ p, parLevel, parLevel, parLevel?_insert hit Γ₁ Γ₂ p]

theorem maxpar_replace_block {Γ₁ Γ₂ Δ : XSystem S α ι} {it : XItem S α ι}
    (hit : XItem.par it = none) (hΔ : ∀ jt ∈ Δ, XItem.par jt = none) {τ : S.Srt}
    (M : Term S α τ) : maxpar (Γ₁ ++ Δ ++ Γ₂) M = maxpar (Γ₁ ++ it :: Γ₂) M :=
  Finset.sup_congr rfl fun p _ => parLevel_replace_block hit hΔ p

/-- And it leaves the arity of every constraint but the one it removes. -/
theorem dedLevel_replace_block {Γ₁ Γ₂ Δ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (hit : XItem.par it = none) (hd : XItem.dedVar it ≠ some p)
    (hΔ : ∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p) :
    dedLevel (Γ₁ ++ Δ ++ Γ₂) p = dedLevel (Γ₁ ++ it :: Γ₂) p := by
  rw [dedLevel_insert_block hΔ Γ₁ Γ₂, dedLevel, dedLevel, dedLevel?_insert hit hd Γ₁ Γ₂]


end Insert

/-! ## The arity of a constraint, against the level of a parameter

For the frame's own rules `wₖ ▷ tₖ` the sharp condition *is* the positional one: `X ⪯ wₖ` says
`ar(X) < maxpar(wₖ)`, and `maxpar(wₖ)` is the position of the `pub` item itself. These are the two
readings' meeting point. -/

section Frame

variable [DecidableEq (Sigma α)]

/-- No constraint has a greater arity than the number of parameters the frame publishes. -/
theorem dedLevel_le_nPars : ∀ (Γ : XSystem S α ι) (p : Sigma α), dedLevel Γ p ≤ nPars Γ
  | [], p => by simp [dedLevel]
  | it :: rest, p => by
    by_cases hd : XItem.dedVar it = some p
    · rw [dedLevel, dedLevel?_cons_of_dedVar hd]
      exact Nat.zero_le _
    · cases hpar : XItem.par it with
      | none =>
        rw [dedLevel, dedLevel?_cons_of_none hd hpar, nPars_cons_of_par_none hpar]
        exact dedLevel_le_nPars rest p
      | some q =>
        cases it with
        | pub w =>
          rw [dedLevel, dedLevel?_cons_pub w, nPars_cons_pub]
          have h1 := dedLevel_le_nPars rest p
          cases hrest : dedLevel? rest p with
          | none => simp
          | some k =>
            rw [dedLevel, hrest, Option.getD_some] at h1
            simp only [Option.map_some, Option.getD_some]
            omega
        | _ => exact absurd hpar (by simp [XItem.par])

/-- What comes after a prefix does not change the arity of a constraint the prefix introduces. -/
theorem dedLevel?_append_of_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∈ xDed Γ₁ →
    dedLevel? (Γ₁ ++ Γ₂) p = dedLevel? Γ₁ p
  | [], _, p, h => absurd h (by simp)
  | it :: rest, Γ₂, p, h => by
    by_cases hd : XItem.dedVar it = some p
    · rw [List.cons_append, dedLevel?_cons_of_dedVar hd, dedLevel?_cons_of_dedVar hd]
    · have hrest : p ∈ xDed rest := by
        obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hjt with rfl | hjt
        · exact absurd heq hd
        · exact List.mem_map.mpr ⟨jt, hjt, heq⟩
      cases hpar : XItem.par it with
      | none =>
        rw [List.cons_append, dedLevel?_cons_of_none hd hpar, dedLevel?_cons_of_none hd hpar]
        exact dedLevel?_append_of_mem rest Γ₂ p hrest
      | some q =>
        cases it with
        | pub w =>
          rw [List.cons_append, dedLevel?_cons_pub w, dedLevel?_cons_pub w,
            dedLevel?_append_of_mem rest Γ₂ p hrest]
        | _ => exact absurd hpar (by simp [XItem.par])

theorem dedLevel_append_of_mem (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) (h : p ∈ xDed Γ₁) :
    dedLevel (Γ₁ ++ Γ₂) p = dedLevel Γ₁ p := by
  rw [dedLevel, dedLevel, dedLevel?_append_of_mem Γ₁ Γ₂ p h]

/-- The level of a parameter is the position of the item that publishes it. -/
theorem parLevel?_append_pub {τ : S.Srt} {w : α τ} :
    ∀ (Γ₁ Γ₂ : XSystem S α ι), (⟨τ, w⟩ : Sigma α) ∉ xPars Γ₁ →
      parLevel? (Γ₁ ++ XItem.pub w :: Γ₂) (⟨τ, w⟩ : Sigma α) = some (nPars Γ₁ + 1)
  | [], Γ₂, _ => by rw [List.nil_append, parLevel?_cons_pub_self, nPars_nil]
  | it :: rest, Γ₂, hw => by
    have hrest : (⟨τ, w⟩ : Sigma α) ∉ xPars rest :=
      fun hc => hw (by rw [xPars_cons]; exact Or.inr hc)
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, parLevel?_cons_of_par_none hpar, nPars_cons_of_par_none hpar]
      exact parLevel?_append_pub rest Γ₂ hrest
    | some q =>
      cases it with
      | pub w' =>
        have hq : (⟨_, w'⟩ : Sigma α) ≠ ⟨τ, w⟩ := by
          intro hc
          exact hw (by rw [xPars_cons, xPars_pub, hc]; exact Or.inl rfl)
        rw [List.cons_append, parLevel?_cons_pub_of_ne hq, parLevel?_append_pub rest Γ₂ hrest,
          nPars_cons_pub, Option.map_some]
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **A constraint introduced before a `pub` item has smaller arity than what it publishes.** This
is `X ⪯ wₖ` for the frame's own rules, and the one place the positional reading and the sharp one
are the same statement. -/
theorem dedLevel_lt_parLevel_of_mem {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {w : α τ}
    (hw : (⟨τ, w⟩ : Sigma α) ∉ xPars Γ₁) {p : Sigma α} (hp : p ∈ xDed Γ₁) :
    dedLevel (Γ₁ ++ XItem.pub w :: Γ₂) p
      < parLevel (Γ₁ ++ XItem.pub w :: Γ₂) (⟨τ, w⟩ : Sigma α) := by
  rw [parLevel, parLevel?_append_pub Γ₁ Γ₂ hw, Option.getD_some,
    dedLevel_append_of_mem Γ₁ _ p hp]
  have h1 := dedLevel_le_nPars Γ₁ p
  omega

end Frame

/-! ## Appending items -/

section Append

variable [DecidableEq (Sigma α)]

/-- Appending items never lowers the level of a parameter. -/
theorem parLevel_le_append (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) :
    parLevel Γ₁ p ≤ parLevel (Γ₁ ++ Γ₂) p := by
  by_cases hp : p ∈ xPars Γ₁
  · rw [parLevel_append_of_mem Γ₁ Γ₂ p hp]
  · have h1 : parLevel Γ₁ p = 0 := by
      by_contra hc
      exact hp ((parLevel_pos_iff Γ₁ p).mp (by omega))
    omega

theorem maxpar_le_append (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) :
    maxpar Γ₁ M ≤ maxpar (Γ₁ ++ Γ₂) M :=
  Finset.sup_mono_fun fun p _ => parLevel_le_append Γ₁ Γ₂ p

/-- Proposition 4.19's condition survives the appending of items: the covering constraint stays, its
arity with it, and the recipe's parameters keep their levels. -/
theorem xRuleOk_append {Γ Δ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRuleOk Γ M t) : XRuleOk (Γ ++ Δ) M t :=
  xRuleOk_mono h (by rw [xPars_append]; exact Set.subset_union_left)
    (fun _ _ hc => hc.mono (List.subset_append_left ..))
    (fun p hp => le_of_eq (dedLevel_append_of_mem Γ Δ p hp)) (maxpar_le_append Γ Δ M)

/-- **A stratified system stays stratified when items are appended**, as soon as the new items'
own environment rules satisfy the condition. -/
theorem XStrat.append {Γ Δ : XSystem S α ι} (h : XStrat Γ)
    (hnew : ∀ it ∈ Δ, XItem.StratOk (Γ ++ Δ) it) : XStrat (Γ ++ Δ) := by
  intro it hit
  rcases List.mem_append.mp hit with hit | hit
  · cases it with
    | pub w => trivial
    | know M t => exact xRuleOk_append (h _ hit)
    | _ => trivial
  · exact hnew it hit

end Append

/-! ## The initial system

For an initial system the two readings are the same statement: chapter 3's regularity asks each
`pub` item's value to mention only variables the *prefix* deduces, and the prefix is exactly what
comes before the parameter the item publishes. -/

section Initial

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- A chapter 3 constraint covers the variable that names it. -/
theorem xCovers_ofCSystem {Δ : CSystem S α ι} {p : Sigma α} (hp : p ∈ csDed Δ) :
    XCovers (ofCSystem Δ) p p := by
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  cases it with
  | ded x =>
    rw [Item.dedVar, Option.some.injEq] at hdv
    subst hdv
    exact ⟨XItem.ded x (fun _ => Term.var x),
      List.mem_flatMap.mpr ⟨Item.ded x, hit, by simp [ofItem]⟩, rfl, by
        simp [XItem.covered, Val.vars]⟩
  | _ => exact absurd hdv (by simp [Item.dedVar])

/-- **Chapter 3's regularity is chapter 4's stratification, sharp.** -/
theorem xStrat_ofCSystem {Γ : CSystem S α ι} (h : SysWF Γ) : XStrat (ofCSystem Γ) := by
  induction Γ using List.reverseRecOn with
  | nil =>
    intro it hit
    simp [ofCSystem] at hit
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    rw [ofCSystem_append, ofCSystem_singleton]
    refine (ih hwf).append fun jt hjt => ?_
    cases it with
    | pub w t =>
      have hnotw : (⟨_, w⟩ : Sigma α) ∉ xPars (ofCSystem Δ) := by
        intro hc
        have h1 : (⟨_, w⟩ : Sigma α) ∈ xBound (ofCSystem Δ) := xPars_subset_xBound _ hc
        rw [xBound_ofCSystem] at h1
        exact hb _ rfl h1
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hjt
      rcases hjt with rfl | rfl
      · trivial
      refine ⟨fun y hy => ?_, fun x hx => ?_⟩
      · obtain rfl : y = w := by
          rw [Term.var.injEq] at hy
          exact hy.symm
        rw [xPars_append]
        exact Or.inr (by simp [xPars, ofItem, XItem.par])
      · have hxd : x ∈ csDed Δ := hv hx
        refine ⟨x, (xCovers_ofCSystem hxd).mono (List.subset_append_left ..), Or.inr ?_⟩
        rw [maxpar_var, show ofItem (Item.pub w t) =
          (XItem.pub w : XItem S α ι) :: [XItem.know (Term.var w) t] from rfl]
        exact dedLevel_lt_parLevel_of_mem (Γ₂ := [XItem.know (Term.var w) t]) hnotw
          (by rw [xDed_ofCSystem]; exact hxd)
    | _ =>
      simp only [ofItem, List.mem_singleton] at hjt
      subst hjt
      trivial

end Initial

/-! ## Rebuilding a system around one item -/

section Replace

theorem forall₂_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hpar : XItem.par it' = XItem.par it) (hded : XItem.dedVar it' = XItem.dedVar it) :
    List.Forall₂ (fun jt kt => XItem.par jt = XItem.par kt ∧ XItem.dedVar jt = XItem.dedVar kt)
      (Γ₁ ++ it' :: Γ₂) (Γ₁ ++ it :: Γ₂) :=
  List.rel_append (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩)
    (List.Forall₂.cons ⟨hpar, hded⟩ (List.forall₂_same.mpr fun _ _ => ⟨rfl, rfl⟩))

variable [DecidableEq (Sigma α)]

theorem xCovers_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hded : XItem.dedVar it' = XItem.dedVar it) (hcov : XItem.covered it ⊆ XItem.covered it')
    {p x : Sigma α} (h : XCovers (Γ₁ ++ it :: Γ₂) p x) : XCovers (Γ₁ ++ it' :: Γ₂) p x := by
  obtain ⟨jt, hjt, hd, hx⟩ := h
  rcases List.mem_append.mp hjt with hjt | hjt
  · exact ⟨jt, List.mem_append_left _ hjt, hd, hx⟩
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · exact ⟨it', List.mem_append_right _ (List.mem_cons_self ..), hded.trans hd, hcov hx⟩
    · exact ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hjt), hd, hx⟩

/-- **Replacing an item by one that publishes and introduces the same thing, and covers as much,
keeps a system stratified** — as soon as the new item's own environment rule, if it is one,
satisfies Proposition 4.19's condition. -/
theorem xStrat_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (h : XStrat (Γ₁ ++ it :: Γ₂)) (hpar : XItem.par it' = XItem.par it)
    (hded : XItem.dedVar it' = XItem.dedVar it) (hcov : XItem.covered it ⊆ XItem.covered it')
    (hnew : XItem.StratOk (Γ₁ ++ it' :: Γ₂) it') : XStrat (Γ₁ ++ it' :: Γ₂) := by
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) hpar hded
  have hfp := List.Forall₂.imp (fun _ _ hit => hit.1) hf
  have hmono : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
      XRuleOk (Γ₁ ++ it :: Γ₂) M t → XRuleOk (Γ₁ ++ it' :: Γ₂) M t := by
    intro τ M t hr
    refine xRuleOk_mono hr (by rw [xPars_replace hpar.symm])
      (fun _ _ hc => xCovers_replace hded hcov hc)
      (fun q _ => le_of_eq (dedLevel_forall₂ hf q)) (le_of_eq (maxpar_forall₂ hfp M).symm)
  intro jt hjt
  rcases List.mem_append.mp hjt with hjt | hjt
  · have hold : jt ∈ Γ₁ ++ it :: Γ₂ := List.mem_append_left _ hjt
    cases jt with
    | pub w => trivial
    | know M t => exact hmono (h _ hold)
    | _ => trivial
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · exact hnew
    · have hold : jt ∈ Γ₁ ++ it :: Γ₂ :=
        List.mem_append_right _ (List.mem_cons_of_mem _ hjt)
      cases jt with
      | pub w => trivial
      | know M t => exact hmono (h _ hold)
      | _ => trivial

end Replace

/-! ## Relate and Discard

The two rules the thesis dismisses in one word. `Relate` appends a constraint, an equation and a
normalisation condition, none of which is an environment rule; `Discard` replaces an environment
rule by the equation between the two recipes, which is not one either. -/

section RelateDiscard

variable [DecidableEq (Sigma α)]

/-- **Relate keeps a system stratified.** -/
theorem XStrat.relate {Γ : XSystem S α ι} (h : XStrat Γ) {τ : S.Srt} (X₀ : α τ)
    (M₀ : Term S α τ) (t₀ : Val S α ι τ) :
    XStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine h.append fun jt hjt => ?_
  rcases List.mem_cons.mp hjt with rfl | hjt
  · trivial
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · trivial
    · rcases List.mem_cons.mp hjt with rfl | hjt
      · trivial
      · exact absurd hjt (by simp)

/-- **Discard keeps a system stratified.** -/
theorem XStrat.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (h : XStrat (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XStrat (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
  xStrat_replace h rfl rfl (by simp [XItem.covered]) trivial

end RelateDiscard

/-! ## The arity of a constraint, as a position

Two readings of `ar(X)` are needed from here on: for a constraint the prefix introduces it is read
inside the prefix, and for the constraint a rule resolves it is the number of parameters that prefix
publishes. -/

section Arities

theorem bound_of_dedVar {it : XItem S α ι} {p : Sigma α} (h : XItem.dedVar it = some p) :
    XItem.bound it = some p := by
  cases it <;> simp_all [XItem.dedVar, XItem.bound]

variable [DecidableEq (Sigma α)]


theorem dedLevel?_append_of_not_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∉ xDed Γ₁ →
    dedLevel? (Γ₁ ++ Γ₂) p = (dedLevel? Γ₂ p).map (· + nPars Γ₁)
  | [], Γ₂, p, _ => by
    rw [List.nil_append, nPars_nil]
    cases dedLevel? Γ₂ p <;> simp
  | it :: rest, Γ₂, p, h => by
    have hd : XItem.dedVar it ≠ some p :=
      fun hc => h (List.mem_map.mpr ⟨it, List.mem_cons_self .., hc⟩)
    have hrest : p ∉ xDed rest := by
      intro hc
      obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
      exact h (List.mem_map.mpr ⟨jt, List.mem_cons_of_mem _ hjt, heq⟩)
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, dedLevel?_cons_of_none hd hpar, nPars_cons_of_par_none hpar,
        dedLevel?_append_of_not_mem rest Γ₂ p hrest]
    | some q =>
      cases it with
      | pub w =>
        rw [List.cons_append, dedLevel?_cons_pub w, dedLevel?_append_of_not_mem rest Γ₂ p hrest,
          nPars_cons_pub]
        cases dedLevel? Γ₂ p <;> simp [Nat.add_assoc]
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **A constraint the prefix does not introduce has its arity beyond what the prefix publishes.**
Read contrapositively — which is how the rules read it — a constraint variable whose arity is below
`nPars Γ₁` is introduced *in* `Γ₁`. This is the converse of the step
`maxar_le_dedLevel_of_recipeOpen` takes on a variable, and what an **open** recipe needs to have its
positional legality read off its arities. -/
theorem nPars_le_dedLevel_of_not_mem (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α) (hnot : p ∉ xDed Γ₁)
    (h : p ∈ xDed (Γ₁ ++ Γ₂)) : nPars Γ₁ ≤ dedLevel (Γ₁ ++ Γ₂) p := by
  obtain ⟨k, hk⟩ := dedLevel?_isSome_of_mem Γ₂ p (by
    rw [xDed_append] at h
    exact h.resolve_left hnot)
  rw [dedLevel, dedLevel?_append_of_not_mem Γ₁ Γ₂ p hnot, hk]
  simp only [Option.map_some, Option.getD_some]
  omega

/-- Inside a block that publishes nothing, every constraint has the block's own arity. -/
theorem dedLevel?_eq_zero_of_par_none : ∀ {Δ : XSystem S α ι}, (∀ jt ∈ Δ, XItem.par jt = none) →
    ∀ {p : Sigma α}, p ∈ xDed Δ → dedLevel? Δ p = some 0
  | [], _, p, h => absurd h (by simp)
  | jt :: rest, hpar, p, h => by
    by_cases hd : XItem.dedVar jt = some p
    · rw [dedLevel?_cons_of_dedVar hd]
    · have hrest : p ∈ xDed rest := by
        obtain ⟨kt, hkt, heq⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hkt with rfl | hkt
        · exact absurd heq hd
        · exact List.mem_map.mpr ⟨kt, hkt, heq⟩
      rw [dedLevel?_cons_of_none hd (hpar jt (List.mem_cons_self ..))]
      exact dedLevel?_eq_zero_of_par_none
        (fun kt hkt => hpar kt (List.mem_cons_of_mem _ hkt)) hrest

/-- **`ar(X)` is the number of parameters published before `X`'s constraint.** -/
theorem dedLevel_append_ded {A Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (h : (⟨τ, X⟩ : Sigma α) ∉ xDed A) :
    dedLevel (A ++ XItem.ded X t :: Γ₂) (⟨τ, X⟩ : Sigma α) = nPars A := by
  rw [dedLevel, dedLevel?_append_of_not_mem A _ _ h, dedLevel?_cons_of_dedVar rfl]
  simp

/-- The same, for a constraint inside a block that publishes nothing. -/
theorem dedLevel_append_block {Γ₁ Δ Γ₂ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    {p : Sigma α} (hp₁ : p ∉ xDed Γ₁) (hp : p ∈ xDed Δ) :
    dedLevel (Γ₁ ++ Δ ++ Γ₂) p = nPars Γ₁ := by
  rw [List.append_assoc, dedLevel, dedLevel?_append_of_not_mem Γ₁ _ _ hp₁,
    dedLevel?_append_of_mem Δ Γ₂ p hp, dedLevel?_eq_zero_of_par_none hpar hp]
  simp

/-- A variable no constraint introduces has arity zero. -/
theorem dedLevel?_eq_none_of_not_mem : ∀ (Γ : XSystem S α ι) (p : Sigma α), p ∉ xDed Γ →
    dedLevel? Γ p = none
  | [], _, _ => rfl
  | it :: rest, p, h => by
    have hd : XItem.dedVar it ≠ some p :=
      fun hc => h (List.mem_map.mpr ⟨it, List.mem_cons_self .., hc⟩)
    have hrest : p ∉ xDed rest := by
      intro hc
      obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp hc
      exact h (List.mem_map.mpr ⟨jt, List.mem_cons_of_mem _ hjt, heq⟩)
    cases hpar : XItem.par it with
    | none =>
      rw [dedLevel?_cons_of_none hd hpar]
      exact dedLevel?_eq_none_of_not_mem rest p hrest
    | some q =>
      cases it with
      | pub w =>
        rw [dedLevel?_cons_pub w, dedLevel?_eq_none_of_not_mem rest p hrest]
        rfl
      | _ => exact absurd hpar (by simp [XItem.par])

theorem dedLevel_eq_zero_of_not_mem {Γ : XSystem S α ι} {p : Sigma α} (h : p ∉ xDed Γ) :
    dedLevel Γ p = 0 := by
  rw [dedLevel, dedLevel?_eq_none_of_not_mem Γ p h]
  rfl

/-- **Moving a block inside its own arity zone moves no parameter's level**: neither the block nor
the stretch it steps over publishes anything, so the number of parameters standing before any item
is what it was. -/
theorem parLevel_move_block {A C B Δ : XSystem S α ι}
    (hΔ : ∀ it ∈ Δ, XItem.par it = none) (hC : ∀ it ∈ C, XItem.par it = none) (p : Sigma α) :
    parLevel (A ++ C ++ Δ ++ B) p = parLevel (A ++ Δ ++ C ++ B) p := by
  have hL : parLevel (A ++ C ++ Δ ++ B) p = parLevel (A ++ B) p := by
    rw [parLevel_insert_block hΔ (A ++ C) B p]
    exact parLevel_insert_block hC A B p
  have hR : parLevel (A ++ Δ ++ C ++ B) p = parLevel (A ++ B) p := by
    rw [parLevel_insert_block hC (A ++ Δ) B p]
    exact parLevel_insert_block hΔ A B p
  rw [hL, hR]

/-- **And no constraint's arity.** Three cases, and each reads the same on both sides: a constraint
of the prefix is found before either block, one of the blocks has the prefix's own parameter count
whichever block it sits in, and one of the suffix counts the same parameters either way. -/
theorem dedLevel_move_block {A C B Δ : XSystem S α ι}
    (hΔ : ∀ it ∈ Δ, XItem.par it = none) (hC : ∀ it ∈ C, XItem.par it = none) (p : Sigma α) :
    dedLevel (A ++ C ++ Δ ++ B) p = dedLevel (A ++ Δ ++ C ++ B) p := by
  classical
  by_cases hA : p ∈ xDed A
  · have hL : dedLevel (A ++ C ++ Δ ++ B) p = dedLevel A p := by
      have he : A ++ C ++ Δ ++ B = A ++ (C ++ Δ ++ B) := by simp
      rw [he, dedLevel_append_of_mem A _ p hA]
    have hR : dedLevel (A ++ Δ ++ C ++ B) p = dedLevel A p := by
      have he : A ++ Δ ++ C ++ B = A ++ (Δ ++ C ++ B) := by simp
      rw [he, dedLevel_append_of_mem A _ p hA]
    rw [hL, hR]
  · by_cases hCD : p ∈ xDed (C ++ Δ)
    · have hpar : ∀ it ∈ C ++ Δ, XItem.par it = none := by
        intro it hit
        rcases List.mem_append.mp hit with h | h
        exacts [hC it h, hΔ it h]
      have hpar' : ∀ it ∈ Δ ++ C, XItem.par it = none := by
        intro it hit
        rcases List.mem_append.mp hit with h | h
        exacts [hΔ it h, hC it h]
      have hDC : p ∈ xDed (Δ ++ C) := by
        rw [xDed_append] at hCD ⊢
        exact hCD.symm
      have hL : dedLevel (A ++ C ++ Δ ++ B) p = nPars A := by
        have he : A ++ C ++ Δ ++ B = A ++ (C ++ Δ) ++ B := by simp
        rw [he]
        exact dedLevel_append_block hpar hA hCD
      have hR : dedLevel (A ++ Δ ++ C ++ B) p = nPars A := by
        have he : A ++ Δ ++ C ++ B = A ++ (Δ ++ C) ++ B := by simp
        rw [he]
        exact dedLevel_append_block hpar' hA hDC
      rw [hL, hR]
    · rw [xDed_append] at hCD
      have hnC : p ∉ xDed C := fun hc => hCD (Or.inl hc)
      have hnΔ : p ∉ xDed Δ := fun hc => hCD (Or.inr hc)
      have hdC : ∀ jt ∈ C, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := fun jt hjt =>
        ⟨hC jt hjt, fun hc => hnC (List.mem_map.mpr ⟨jt, hjt, hc⟩)⟩
      have hdΔ : ∀ jt ∈ Δ, XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := fun jt hjt =>
        ⟨hΔ jt hjt, fun hc => hnΔ (List.mem_map.mpr ⟨jt, hjt, hc⟩)⟩
      have hL : dedLevel (A ++ C ++ Δ ++ B) p = dedLevel (A ++ B) p := by
        rw [dedLevel_insert_block hdΔ (A ++ C) B]
        exact dedLevel_insert_block hdC A B
      have hR : dedLevel (A ++ Δ ++ C ++ B) p = dedLevel (A ++ B) p := by
        rw [dedLevel_insert_block hdC (A ++ Δ) B]
        exact dedLevel_insert_block hdΔ A B
      rw [hL, hR]

variable [Kinds S]

/-- The variable a constraint introduces is introduced nowhere else. -/
theorem not_mem_xDed_of_dedVar {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (hwf : XSysWF (Γ₁ ++ it :: Γ₂)) (hd : XItem.dedVar it = some p) :
    p ∉ xDed Γ₁ ∧ p ∉ xDed Γ₂ := by
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro hwf (XItem.mem_intro_of_bound (bound_of_dedVar hd))
  exact ⟨fun hc => h1 (xBound_subset_xIntro Γ₁ (xDed_subset_xBound Γ₁ hc)),
    fun hc => h2 (xBound_subset_xIntro Γ₂ (xDed_subset_xBound Γ₂ hc))⟩

/-- **In a well-formed system, only one item covers at a given variable.** -/
theorem covered_of_xCovers {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    (hwf : XSysWF (Γ₁ ++ it :: Γ₂)) {p x : Sigma α} (hd : XItem.dedVar it = some p)
    (h : XCovers (Γ₁ ++ it :: Γ₂) p x) : x ∈ XItem.covered it := by
  obtain ⟨jt, hjt, hd', hx⟩ := h
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro hwf (XItem.mem_intro_of_bound (bound_of_dedVar hd))
  rcases List.mem_append.mp hjt with hjt | hjt
  · exact absurd (mem_xIntro_of_mem hjt (XItem.mem_intro_of_bound (bound_of_dedVar hd'))) h1
  · rcases List.mem_cons.mp hjt with rfl | hjt
    · exact hx
    · exact absurd (mem_xIntro_of_mem hjt (XItem.mem_intro_of_bound (bound_of_dedVar hd'))) h2

/-- **The positional side condition of `Project` is the thesis' `maxpar(M) ≤ ar(X)`.** A recipe the
prefix covers needs no parameter published after the constraint the prefix ends at. -/
theorem maxpar_le_dedLevel_of_recipeOpen {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) {υ : S.Srt} {M : Term S α υ}
    (hM : XRecipeOpen Γ₁ M) :
    maxpar (Γ₁ ++ XItem.ded X t :: Γ₂) M
      ≤ dedLevel (Γ₁ ++ XItem.ded X t :: Γ₂) (⟨τ, X⟩ : Sigma α) := by
  obtain ⟨hXA, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t) hwf rfl
  rw [dedLevel_append_ded hXA, maxpar]
  refine Finset.sup_le fun q hq => ?_
  rcases hM.2 hq with hp | hp
  · rw [parLevel_append_of_mem Γ₁ _ q hp]
    exact parLevel_le_nPars Γ₁ q
  · have h1 : q ∉ xPars (Γ₁ ++ XItem.ded X t :: Γ₂) := fun hc =>
      hwf.not_mem_xDed hc (by rw [xDed_append]; exact Or.inl hp)
    have h2 : parLevel (Γ₁ ++ XItem.ded X t :: Γ₂) q = 0 := by
      by_contra hc
      exact h1 ((parLevel_pos_iff _ q).mp (by omega))
    omega

/-- **The same with the disjointness given directly** rather than read off well-formedness. This is
what a system built by *inserting a block* needs: its well-formedness is known only once the step's
record has been applied, and the arities are read before that. -/
theorem maxar_le_nPars_of_recipeOpen {Γ₁ Γ₂ : XSystem S α ι}
    (hdisj : ∀ z ∈ xPars Γ₁, z ∉ xDed (Γ₁ ++ Γ₂)) {υ : S.Srt} {M : Term S α υ}
    (hM : XRecipeOpen Γ₁ M) : maxar (Γ₁ ++ Γ₂) M ≤ nPars Γ₁ := by
  rw [maxar]
  refine Finset.sup_le fun q hq => ?_
  rcases hM.2 hq with hp | hp
  · rw [dedLevel_eq_zero_of_not_mem (hdisj q hp)]
    exact Nat.zero_le _
  · rw [dedLevel_append_of_mem Γ₁ _ q hp]
    exact dedLevel_le_nPars Γ₁ q

/-- And the thesis' `maxar(M) ≤ ar(X)`. -/
theorem maxar_le_dedLevel_of_recipeOpen {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂)) {υ : S.Srt} {M : Term S α υ}
    (hM : XRecipeOpen Γ₁ M) :
    maxar (Γ₁ ++ XItem.ded X t :: Γ₂) M
      ≤ dedLevel (Γ₁ ++ XItem.ded X t :: Γ₂) (⟨τ, X⟩ : Sigma α) := by
  obtain ⟨hXA, -⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t) hwf rfl
  rw [dedLevel_append_ded hXA, maxar]
  refine Finset.sup_le fun q hq => ?_
  rcases hM.2 hq with hp | hp
  · have h1 : q ∉ xDed (Γ₁ ++ XItem.ded X t :: Γ₂) := fun hc =>
      hwf.not_mem_xDed (by rw [xPars_append]; exact Or.inl hp) hc
    rw [dedLevel_eq_zero_of_not_mem h1]
    exact Nat.zero_le _
  · rw [dedLevel_append_of_mem Γ₁ _ q hp]
    exact dedLevel_le_nPars Γ₁ q

/-- **A well-formed system introduces a constraint variable on one side of a split only.** -/
theorem not_mem_xDed_of_mem_xDed {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ Γ₂)) {p : Sigma α}
    (h₁ : p ∈ xDed Γ₁) (h₂ : p ∈ xDed Γ₂) : False := by
  obtain ⟨jt, hjt, hdj⟩ := List.mem_map.mp h₁
  obtain ⟨it, hit, hdi⟩ := List.mem_map.mp h₂
  obtain ⟨B₁, B₂, hB⟩ := List.append_of_mem hjt
  obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hit
  exact hwf.intro_ne (Γ₁ := B₁) (Γ₂ := B₂ ++ A₁) (Γ₃ := A₂) (by rw [hB, hA]; simp)
    (XItem.mem_intro_of_bound (bound_of_dedVar hdj))
    (XItem.mem_intro_of_bound (bound_of_dedVar hdi))

/-- **The first-order variables of a rule legal at a position are covered by that position's
prefix.** This is Proposition 4.19's invariant read forwards: the constraint it produces for a
variable of the value either occurs in the recipe — and then the prefix introduces it, the recipe
being legal there — or has its arity below what the prefix publishes, and
`nPars_le_dedLevel_of_not_mem` puts it in the prefix again. Either way the constraint that covers
the variable stands before the position, which is `Project`'s and `Fail`'s side condition
`var(t) ⊆ var(𝒞₁)`. -/
theorem subset_xCovered_of_xRuleOk {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ Γ₂)) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (hok : XRuleOk (Γ₁ ++ Γ₂) M t)
    (hM : ↑M.varFinset ⊆ xPars Γ₁ ∪ xDed Γ₁) (hle : maxpar (Γ₁ ++ Γ₂) M ≤ nPars Γ₁) :
    Val.vars t ⊆ xCovered Γ₁ := by
  intro x hx
  obtain ⟨p, hcov, hcase⟩ := hok.2 x hx
  have hded : p ∈ xDed (Γ₁ ++ Γ₂) := mem_xDed_of_xCovers hcov
  have hp₁ : p ∈ xDed Γ₁ := by
    rcases hcase with hmem | hlt
    · rcases hM hmem with hpar | hp
      · exact (hwf.not_mem_xDed (by rw [xPars_append]; exact Or.inl hpar) hded).elim
      · exact hp
    · by_contra hc
      have h1 := nPars_le_dedLevel_of_not_mem Γ₁ Γ₂ p hc hded
      omega
  obtain ⟨it, hit, hd, hxit⟩ := hcov
  rcases List.mem_append.mp hit with hit₁ | hit₂
  · exact Set.mem_biUnion hit₁ hxit
  · exact (not_mem_xDed_of_mem_xDed hwf hp₁ (List.mem_map.mpr ⟨it, hit₂, hd⟩)).elim

/-! ### The end of an arity zone

Finding 111: a block of constraints inserted inside a zone has to go **after** every constraint
of that zone the system already has, or `Coalesce` — which keeps the constraint that comes first —
can prefer one of the block's and leave the system's own constraint resolved to it, at another
position. The position always exists, which is what this says; moving a given step to it is the
other half, and needs the solution to survive a par-free block's being moved — true, because a
prefix is read only through its parameters, and not proved yet. -/

/-- **The end of an arity zone.** Any split of a well-formed system can be pushed to the right
until every constraint after it has a **strictly greater** arity, and without crossing a parameter,
so a block of constraints inserted there keeps the arity it would have had. This is the position
finding 111 asks the `Context` rules to insert their block at: every constraint of the block's own
arity then stands **before** it, and `Coalesce` — which keeps the constraint that comes first —
prefers the system's own. -/
theorem exists_zone_end {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ Γ₂)) :
    ∃ C B : XSystem S α ι, Γ₂ = C ++ B ∧ (∀ it ∈ C, XItem.par it = none) ∧
      nPars (Γ₁ ++ C) = nPars Γ₁ ∧
      ∀ p ∈ xDed B, nPars (Γ₁ ++ C) < dedLevel (Γ₁ ++ C ++ B) p := by
  obtain ⟨C, D, hCD, hC, hD⟩ := exists_par_split Γ₂
  subst hCD
  refine ⟨C, D, rfl, hC, ?_, fun p hp => ?_⟩
  · rw [nPars_append, nPars_eq_zero_of_par_none hC]
    omega
  cases D with
  | nil => exact absurd hp (by simp [xDed])
  | cons jt rest =>
    have hjt : XItem.par jt ≠ none := hD jt rest rfl
    have hdv : XItem.dedVar jt = none := by
      cases jt <;> simp_all [XItem.par, XItem.dedVar]
    have hprest : p ∈ xDed rest := by
      obtain ⟨kt, hkt, hkp⟩ := List.mem_map.mp hp
      rcases List.mem_cons.mp hkt with rfl | hk
      · exact absurd hkp (by rw [hdv]; simp)
      · exact List.mem_map.mpr ⟨kt, hk, hkp⟩
    -- the parameter `jt` stands between the split and the constraint
    have hnotA : p ∉ xDed (Γ₁ ++ C ++ [jt]) := by
      obtain ⟨kt, hkt, hkp⟩ := List.mem_map.mp hprest
      obtain ⟨A', B', hrest⟩ := List.append_of_mem hkt
      subst hrest
      have hwf' : XSysWF ((Γ₁ ++ C ++ jt :: A') ++ kt :: B') := by
        have he : (Γ₁ ++ C ++ jt :: A') ++ kt :: B'
            = Γ₁ ++ (C ++ jt :: (A' ++ kt :: B')) := by simp
        rw [he]
        exact hwf
      have h1 := (not_mem_xDed_of_dedVar hwf' hkp).1
      intro hc
      obtain ⟨lt, hlt, hlp⟩ := List.mem_map.mp hc
      refine h1 (List.mem_map.mpr ⟨lt, ?_, hlp⟩)
      rcases List.mem_append.mp hlt with h | h
      · exact List.mem_append_left _ h
      · rw [List.mem_singleton] at h
        exact List.mem_append_right _ (by rw [h]; exact List.mem_cons_self ..)
    have hle := nPars_le_dedLevel_of_not_mem (Γ₁ ++ C ++ [jt]) rest p hnotA (by
      rw [xDed_append]
      exact Or.inr hprest)
    have hnp : nPars (Γ₁ ++ C ++ [jt]) = nPars (Γ₁ ++ C) + 1 := by
      rw [nPars_append]
      have h1 : nPars [jt] = 1 := by
        cases jt <;> simp_all [nPars, XItem.par]
      rw [h1]
    rw [hnp] at hle
    have heq : (Γ₁ ++ C ++ [jt]) ++ rest = Γ₁ ++ C ++ (jt :: rest) := by simp
    rw [heq] at hle
    omega

end Arities

/-! ## Substituting the recipes

The pre-resolution rules substitute the recipes. That changes no value, no level and no constraint,
so the covering survives untouched; what has to be checked is the condition `X ⪯ M` after the
substitution, and that is where each rule's own arity side condition comes in. -/

section SubstSo

theorem forall₂_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) (xSubstSo ρ Γ) Γ :=
  forall₂_map_of_selectors (XItem.par_substSo ρ) (XItem.dedVar_substSo ρ) Γ

/-- A recipe that is not a second-order variable does not become one. -/
theorem notSoVar_subst {ρ : Subst S α α} {Γ Γ' : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) (hsub : xPars Γ ⊆ xPars Γ')
    (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2) :
    ∀ y : α τ, M.subst ρ = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ' := by
  intro y hy
  cases M with
  | var z =>
    have hz := h z rfl
    rw [Term.subst_var, hpars ⟨τ, z⟩ hz, Term.var.injEq] at hy
    exact hsub (hy ▸ hz)
  | app f hf Ms =>
    rw [Term.subst_app] at hy
    exact absurd hy (by simp)

variable [DecidableEq (Sigma α)] {ρ : Subst S α α}

theorem xCovers_substSo {Γ : XSystem S α ι} {p x : Sigma α} (h : XCovers Γ p x) :
    XCovers (xSubstSo ρ Γ) p x := by
  obtain ⟨it, hit, hd, hx⟩ := h
  refine ⟨XItem.substSo ρ it, List.mem_map.mpr ⟨it, hit, rfl⟩, ?_, ?_⟩
  · rw [XItem.dedVar_substSo]
    exact hd
  · rw [XItem.covered_substSo]
    exact hx

/-- Where a recipe mentioned a variable, it mentions the variables of that variable's image. -/
theorem mem_varFinset_subst_of_mem {τ : S.Srt} {M : Term S α τ} {p q : Sigma α}
    (hp : p ∈ M.varFinset) (hq : q ∈ (ρ p.1 p.2).varFinset) : q ∈ (M.subst ρ).varFinset := by
  rw [Term.varFinset_subst, Finset.mem_biUnion]
  exact ⟨p, hp, hq⟩

end SubstSo

/-! ## Coalesce

The constraint that goes is resolved to the one that stays, which asks for the **same** value and
comes first. So what the vanishing constraint covered the staying one covers, with a smaller arity;
and where a recipe mentioned the vanishing variable it now mentions the staying one. This is the
thesis' "la propriété découle des conditions sur les arités des variables". -/

section Coalesce

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Coalesce keeps a system stratified.** -/
theorem xStrat_coalesce {A Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) (hX₁ : XItem.ded X₁ t ∈ A)
    (hwf : XSysWF (A ++ XItem.ded X₂ t :: Γ₃)) (h : XStrat (A ++ XItem.ded X₂ t :: Γ₃)) :
    XStrat (xSubstSo (oneSubst X₂ (Term.var X₁))
      (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) := by
  classical
  set ρ : Subst S α α := oneSubst X₂ (Term.var X₁) with hρ
  set Γ : XSystem S α ι := A ++ XItem.ded X₂ t :: Γ₃ with hΓ
  set Γ'' : XSystem S α ι := A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ with hΓ''
  -- the levels of the two systems agree, the vanishing variable's apart
  have hparseq : xPars Γ'' = xPars Γ := by
    rw [hΓ, hΓ'']
    exact xPars_replace (by simp [XItem.par])
  have hparlev : ∀ q : Sigma α, parLevel Γ'' q = parLevel Γ q := by
    intro q
    have h1 : parLevel? (A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) q = parLevel? (A ++ Γ₃) q :=
      parLevel?_insert (it := XItem.solSo X₂ (Term.var X₁)) (by simp [XItem.par]) A Γ₃ q
    have h2 : parLevel? (A ++ XItem.ded X₂ t :: Γ₃) q = parLevel? (A ++ Γ₃) q :=
      parLevel?_insert (it := XItem.ded X₂ t) (by simp [XItem.par]) A Γ₃ q
    rw [hΓ, hΓ'', parLevel, parLevel, h1, h2]
  have hmaxeq : ∀ {υ : S.Srt} (M : Term S α υ), maxpar Γ'' M = maxpar Γ M :=
    fun M => Finset.sup_congr rfl fun q _ => hparlev q
  -- the variable the step resolves is a constraint's, so not a parameter, and introduced once
  have hX₂ded : (⟨τ, X₂⟩ : Sigma α) ∈ xDed Γ := by
    rw [hΓ]
    exact List.mem_map.mpr ⟨XItem.ded X₂ t, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hX₂par : (⟨τ, X₂⟩ : Sigma α) ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hX₂ded
  have hρpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hρ]
    exact oneSubst_of_ne X₂ (Term.var X₁) p.2 fun hc => hX₂par (hc ▸ hp)
  obtain ⟨hX₂A, hX₂Γ₃⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) hwf rfl
  -- and the staying constraint comes first
  have hle : dedLevel Γ (⟨τ, X₁⟩ : Sigma α) ≤ dedLevel Γ (⟨τ, X₂⟩ : Sigma α) := by
    rw [hΓ, dedLevel_append_ded hX₂A,
      dedLevel_append_of_mem A _ _ (List.mem_map.mpr ⟨XItem.ded X₁ t, hX₁, rfl⟩)]
    exact dedLevel_le_nPars A _
  have hdedeq : ∀ p : Sigma α, p ≠ (⟨τ, X₂⟩ : Sigma α) → dedLevel Γ'' p = dedLevel Γ p := by
    intro p hp
    rw [hΓ, hΓ'']
    have h1 := dedLevel_replace_block (Γ₁ := A) (Γ₂ := Γ₃)
      (Δ := [XItem.solSo X₂ (Term.var X₁)]) (it := XItem.ded X₂ t) (p := p) (by simp [XItem.par])
      (by simpa [XItem.dedVar] using fun hc => hp hc.symm) (by simp [XItem.par, XItem.dedVar])
    simpa using h1
  -- the condition, rule by rule
  have hmain : ∀ {υ : S.Srt} (M : Term S α υ) (v : Val S α ι υ),
      XRuleOk Γ M v → XRuleOk (xSubstSo ρ Γ'') (M.subst ρ) v := by
    intro υ M v hr
    refine ⟨notSoVar_subst hr.1 (by rw [xPars_substSo, hparseq]) hρpars, fun x hx => ?_⟩
    obtain ⟨p, hcov, hdisj⟩ := hr.2 x hx
    have hmaxle : maxpar Γ M ≤ maxpar (xSubstSo ρ Γ'') (M.subst ρ) := by
      rw [maxpar_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substSo ρ Γ'')),
        hmaxeq (M.subst ρ)]
      exact maxpar_le_maxpar_subst hρpars M
    by_cases hp2 : p = (⟨τ, X₂⟩ : Sigma α)
    · -- the vanishing constraint: what it covered, the staying one covers
      have hxt : x ∈ Val.vars t := by
        have h1 : XCovers Γ (⟨τ, X₂⟩ : Sigma α) x := hp2 ▸ hcov
        exact covered_of_xCovers (it := XItem.ded X₂ t) hwf rfl (hΓ ▸ h1)
      refine ⟨⟨τ, X₁⟩, xCovers_substSo ⟨XItem.ded X₁ t, List.mem_append_left _ hX₁, rfl, hxt⟩, ?_⟩
      rcases hdisj with hd | hd
      · refine Or.inl (mem_varFinset_subst_of_mem (hp2 ▸ hd) ?_)
        rw [hρ, oneSubst_self]
        simp
      · refine Or.inr ?_
        have h1 : dedLevel (xSubstSo ρ Γ'') (⟨τ, X₁⟩ : Sigma α) = dedLevel Γ ⟨τ, X₁⟩ := by
          rw [dedLevel_forall₂ (forall₂_substSo ρ Γ''), hdedeq _ hne]
        rw [h1, hp2] at *
        omega
    · -- any other constraint stays, and the recipe keeps the variable
      obtain ⟨jt, hjt, hd, hxx⟩ := hcov
      have hjt' : jt ∈ Γ'' := by
        rw [hΓ] at hjt
        rcases List.mem_append.mp hjt with hj | hj
        · rw [hΓ'']
          exact List.mem_append_left _ hj
        · rcases List.mem_cons.mp hj with rfl | hj
          · exfalso
            refine hp2 ?_
            have h1 : (some (⟨τ, X₂⟩ : Sigma α)) = some p := hd
            exact (Option.some.inj h1).symm
          · rw [hΓ'']
            exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
      refine ⟨p, xCovers_substSo ⟨jt, hjt', hd, hxx⟩, ?_⟩
      rcases hdisj with hd' | hd'
      · refine Or.inl (mem_varFinset_subst_of_mem hd' ?_)
        rw [hρ, oneSubst_of_ne X₂ (Term.var X₁) p.2 hp2, Term.varFinset_var]
        simp
      · refine Or.inr ?_
        have h1 : dedLevel (xSubstSo ρ Γ'') p = dedLevel Γ p := by
          rw [dedLevel_forall₂ (forall₂_substSo ρ Γ''), hdedeq p hp2]
        omega
  -- every item of the new system is an old one with its recipes substituted
  intro jt hjt
  obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
  have hcase : kt = XItem.solSo X₂ (Term.var X₁) ∨ kt ∈ Γ := by
    rw [hΓ'' ] at hkt
    rcases List.mem_append.mp hkt with hk | hk
    · exact Or.inr (hΓ ▸ List.mem_append_left _ hk)
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl rfl
      · exact Or.inr (hΓ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  rcases hcase with rfl | hold
  · trivial
  · cases kt with
    | pub w => trivial
    | know M t' => exact hmain M t' (h _ hold)
    | _ => trivial

end Coalesce

/-! ## Imitate

The constraints the rule inserts stand where the one it resolves stood, so they have its arity; and
the recipe it records is the public symbol applied to their variables, so a recipe that mentioned
the resolved variable now mentions them. -/

section Imitate

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Imitate keeps a system stratified.** -/
theorem xStrat_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xIntro (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
    (h : XStrat (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)) :
    XStrat (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)) := by
  classical
  set t₀ : Val S α ι τ := fun j => .app f hf fun i => ts i j with ht₀
  set N : Term S α τ := .app f hf fun i => .var (Xs i) with hN
  set ρ : Subst S α α := oneSubst X N with hρ
  set B : XSystem S α ι :=
    (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ [XItem.solSo X N] with hB
  set Γ : XSystem S α ι := Γ₁ ++ XItem.ded X t₀ :: Γ₂ with hΓ
  have hlist : Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ XItem.solSo X N :: Γ₂
      = Γ₁ ++ B ++ Γ₂ := by rw [hB]; simp
  rw [hlist]
  -- the block publishes nothing
  have hBpar : ∀ jt ∈ B, XItem.par jt = none := by
    intro jt hjt
    rw [hB] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      rfl
    · obtain rfl : jt = XItem.solSo X N := by simpa using hj
      rfl
  -- the fresh variables it introduces are new, so they are not the ones the old rules use
  have hBded : ∀ p ∈ xIntro Γ, ∀ jt ∈ B, XItem.dedVar jt ≠ some p := by
    intro p hp jt hjt
    rw [hB] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      intro hc
      obtain rfl : (⟨S.argSort f i, Xs i⟩ : Sigma α) = p := Option.some.inj hc
      exact hXs i hp
    · obtain rfl : jt = XItem.solSo X N := by simpa using hj
      simp [XItem.dedVar]
  -- so the levels are those of the old system
  have hparlev : ∀ q : Sigma α, parLevel (Γ₁ ++ B ++ Γ₂) q = parLevel Γ q := by
    intro q
    rw [hΓ]
    exact parLevel_replace_block (by simp [XItem.par]) hBpar q
  have hmaxeq : ∀ {υ : S.Srt} (M : Term S α υ), maxpar (Γ₁ ++ B ++ Γ₂) M = maxpar Γ M :=
    fun M => Finset.sup_congr rfl fun q _ => hparlev q
  have hsingle : Γ₁ ++ XItem.ded X t₀ :: Γ₂ = Γ₁ ++ [XItem.ded X t₀] ++ Γ₂ := by simp
  have hparseq : xPars (Γ₁ ++ B ++ Γ₂) = xPars Γ := by
    rw [hΓ, hsingle, xPars_insert hBpar,
      xPars_insert (Δ := [XItem.ded X t₀]) (by simp [XItem.par])]
  -- the resolved variable is a constraint's, hence not a parameter
  have hXded : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := by
    rw [hΓ]
    exact List.mem_map.mpr ⟨XItem.ded X t₀, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hρpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hρ]
    exact oneSubst_of_ne X N p.2 fun hc => hwf.not_mem_xDed (hc ▸ hp) hXded
  obtain ⟨hXA, hXΓ₂⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
  -- the fresh constraints have the arity of the one they replace
  have hfresh : ∀ i, dedLevel (Γ₁ ++ B ++ Γ₂) (⟨S.argSort f i, Xs i⟩ : Sigma α) = nPars Γ₁ := by
    intro i
    refine dedLevel_append_block hBpar (fun hc => hXs i ?_) ?_
    · rw [hΓ]
      exact xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc))
    · rw [hB]
      exact List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i),
        List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩), rfl⟩
  have hXlev : dedLevel Γ (⟨τ, X⟩ : Sigma α) = nPars Γ₁ := by
    rw [hΓ]
    exact dedLevel_append_ded hXA
  -- the condition, rule by rule
  have hmain : ∀ {υ : S.Srt} (M : Term S α υ) (v : Val S α ι υ),
      XRuleOk Γ M v → XRuleOk (xSubstSo ρ (Γ₁ ++ B ++ Γ₂)) (M.subst ρ) v := by
    intro υ M v hr
    refine ⟨notSoVar_subst hr.1 (by rw [xPars_substSo, hparseq]) hρpars, fun x hx => ?_⟩
    obtain ⟨p, hcov, hdisj⟩ := hr.2 x hx
    have hmaxle : maxpar Γ M ≤ maxpar (xSubstSo ρ (Γ₁ ++ B ++ Γ₂)) (M.subst ρ) := by
      rw [maxpar_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
        (forall₂_substSo ρ (Γ₁ ++ B ++ Γ₂))), hmaxeq (M.subst ρ)]
      exact maxpar_le_maxpar_subst hρpars M
    have hpintro : p ∈ xIntro Γ :=
      xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDed_of_xCovers hcov))
    by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
    · -- what the resolved constraint covered, the fresh ones cover
      have hxt : x ∈ Val.vars t₀ :=
        covered_of_xCovers (it := XItem.ded X t₀) hwf rfl (hΓ ▸ (hpX ▸ hcov))
      rw [ht₀, Val.vars_app] at hxt
      obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxt
      refine ⟨⟨S.argSort f i, Xs i⟩, xCovers_substSo ⟨XItem.ded (Xs i) (ts i), ?_, rfl, hxi⟩, ?_⟩
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [hB]
        exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      · rcases hdisj with hd | hd
        · refine Or.inl (mem_varFinset_subst_of_mem (hpX ▸ hd) ?_)
          rw [hρ, oneSubst_self, hN, Term.varFinset_app, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ i, by rw [Term.varFinset_var]; simp⟩
        · refine Or.inr ?_
          have h1 : dedLevel (xSubstSo ρ (Γ₁ ++ B ++ Γ₂)) (⟨S.argSort f i, Xs i⟩ : Sigma α)
              = nPars Γ₁ := by
            rw [dedLevel_forall₂ (forall₂_substSo ρ (Γ₁ ++ B ++ Γ₂)), hfresh i]
          rw [hpX, hXlev] at hd
          omega
    · -- and every other constraint stays, with its arity
      obtain ⟨jt, hjt, hd, hxx⟩ := hcov
      have hjt' : jt ∈ Γ₁ ++ B ++ Γ₂ := by
        rw [hΓ] at hjt
        rcases List.mem_append.mp hjt with hj | hj
        · exact List.mem_append_left _ (List.mem_append_left _ hj)
        · rcases List.mem_cons.mp hj with rfl | hj
          · exfalso
            refine hpX ?_
            have h1 : (some (⟨τ, X⟩ : Sigma α)) = some p := hd
            exact (Option.some.inj h1).symm
          · exact List.mem_append_right _ hj
      refine ⟨p, xCovers_substSo ⟨jt, hjt', hd, hxx⟩, ?_⟩
      rcases hdisj with hd' | hd'
      · refine Or.inl (mem_varFinset_subst_of_mem hd' ?_)
        rw [hρ, oneSubst_of_ne X N p.2 hpX, Term.varFinset_var]
        simp
      · refine Or.inr ?_
        have h1 : dedLevel (xSubstSo ρ (Γ₁ ++ B ++ Γ₂)) p = dedLevel Γ p := by
          rw [dedLevel_forall₂ (forall₂_substSo ρ (Γ₁ ++ B ++ Γ₂)), hΓ]
          exact dedLevel_replace_block (by simp [XItem.par])
            (by simpa [XItem.dedVar] using fun hc => hpX hc.symm)
            (fun jt hjt => ⟨hBpar jt hjt, hBded p hpintro jt hjt⟩)
        omega
  -- every item of the new system is an old one, or one of the block
  intro jt hjt
  obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
  have hcase : kt ∈ B ∨ kt ∈ Γ := by
    rcases List.mem_append.mp hkt with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact Or.inr (hΓ ▸ List.mem_append_left _ hk)
      · exact Or.inl hk
    · exact Or.inr (hΓ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk))
  rcases hcase with hnew | hold
  · rw [hB] at hnew
    rcases List.mem_append.mp hnew with hk | hk
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hk
      trivial
    · obtain rfl : kt = XItem.solSo X N := by simpa using hk
      trivial
  · cases kt with
    | pub w => trivial
    | know M t' => exact hmain M t' (h _ hold)
    | _ => trivial

end Imitate

/-! ## Project

The case the thesis spells out. The constraint the rule resolves vanishes, and what it covered is
covered again through the environment rule the step uses: the unifier identifies the two values, so
a variable of the constraint's value is, after the unifier, a variable of the rule's value — and
Proposition 4.19 on *that* rule gives a constraint below its recipe `M`. Then the thesis' four
cases,
closed by the step's own side condition `XRecipeOpen Γ₁ M`, which is `maxpar(M) ≤ ar(X)` and
`maxar(M) ≤ ar(X)` together. -/

section Project

variable [DecidableEq (Sigma α)]

/-- The levels of the system `Project` builds are those of the old one: it replaces the constraint
by a record, substitutes the recipes and the values, and appends the records of `σ` — none of which
publishes a parameter. -/
theorem parLevel_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)} (q : Sigma α) :
    parLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) q = parLevel (Γ₁ ++ XItem.ded X t₀ :: Γ₂) q := by
  have h1 : parLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo (ι := ι) xs μ) q
      = parLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) q := by
    have h2 := parLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ) par_eq_none_of_mem_records
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) [] q
    simpa using h2
  have h3 : parLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) q
      = parLevel (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) q :=
    parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
      (forall₂_substFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))) q
  have h4 : parLevel (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) q
      = parLevel (Γ₁ ++ XItem.solSo X M :: Γ₂) q :=
    parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
      (forall₂_substSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) q
  have h5 : parLevel? (Γ₁ ++ XItem.solSo X M :: Γ₂) q = parLevel? (Γ₁ ++ Γ₂) q :=
    parLevel?_insert (it := XItem.solSo X M) (by simp [XItem.par]) Γ₁ Γ₂ q
  have h6 : parLevel? (Γ₁ ++ XItem.ded X t₀ :: Γ₂) q = parLevel? (Γ₁ ++ Γ₂) q :=
    parLevel?_insert (it := XItem.ded X t₀) (by simp [XItem.par]) Γ₁ Γ₂ q
  rw [h1, h3, h4, parLevel, parLevel, h5, h6]

theorem maxpar_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)} {υ : S.Srt} (N : Term S α υ) :
    maxpar (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) N = maxpar (Γ₁ ++ XItem.ded X t₀ :: Γ₂) N :=
  Finset.sup_congr rfl fun q _ => parLevel_project (t₀ := t₀) (xs := xs) q

/-- And so is the arity of every constraint but the one it resolves. -/
theorem dedLevel_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)} {p : Sigma α}
    (hp : p ≠ (⟨τ, X⟩ : Sigma α)) :
    dedLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ XItem.ded X t₀ :: Γ₂) p := by
  have h1 : dedLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo (ι := ι) xs μ) p
      = dedLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) p := by
    have h2 := dedLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ) (dedVar_ne_of_mem_records p)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) []
    simpa using h2
  have h3 : dedLevel (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) p
      = dedLevel (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) p :=
    dedLevel_forall₂ (forall₂_substFo μ
      (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) p
  have h4 : dedLevel (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) p
      = dedLevel (Γ₁ ++ XItem.solSo X M :: Γ₂) p :=
    dedLevel_forall₂ (forall₂_substSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) p
  have h5 : dedLevel (Γ₁ ++ XItem.solSo X M :: Γ₂) p = dedLevel (Γ₁ ++ XItem.ded X t₀ :: Γ₂) p := by
    have h6 := dedLevel_replace_block (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Δ := [XItem.solSo X M])
      (it := XItem.ded X t₀) (p := p) (by simp [XItem.par])
      (by simpa [XItem.dedVar] using fun hc => hp hc.symm) (by simp [XItem.par, XItem.dedVar])
    simpa using h6
  rw [h1, h3, h4, h5]

theorem xPars_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)} :
    xPars (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) = xPars (Γ₁ ++ XItem.ded X t₀ :: Γ₂) := by
  rw [xPars_append_none par_eq_none_of_mem_records, xPars_substFo, xPars_substSo]
  exact (xPars_replace (by simp [XItem.par])).symm

variable [Kinds S]

/-- **Project keeps a system stratified.** -/
theorem xStrat_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ t : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) (h : XStrat (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X t₀ :: Γ₂) M t) (hleg : XRecipeOpen Γ₁ M)
    (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) t₀) :
    XStrat (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) := by
  classical
  set ρ : Subst S α α := oneSubst X M with hρ
  set Γ : XSystem S α ι := Γ₁ ++ XItem.ded X t₀ :: Γ₂ with hΓ
  set Γr : XSystem S α ι := Γ₁ ++ XItem.solSo X M :: Γ₂ with hΓr
  set Γs : XSystem S α ι := xSubstFo μ (xSubstSo ρ Γr) ++ xRecordsFo xs μ with hΓs
  -- the records publish nothing and introduce nothing
  have hRecpar : ∀ jt ∈ xRecordsFo (ι := ι) xs μ, XItem.par jt = none := by
    intro jt hjt
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    rfl
  have hRecded : ∀ (p : Sigma α), ∀ jt ∈ xRecordsFo (ι := ι) xs μ,
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  -- the levels of the new system are those of the old
  have hparlev : ∀ q : Sigma α, parLevel Γs q = parLevel Γ q := fun q => by
    rw [hΓs, hΓr, hΓ, hρ]
    exact parLevel_project (t₀ := t₀) (xs := xs) q
  have hmaxeq : ∀ {υ : S.Srt} (N : Term S α υ), maxpar Γs N = maxpar Γ N :=
    fun N => Finset.sup_congr rfl fun q _ => hparlev q
  have hdedeq : ∀ p : Sigma α, p ≠ (⟨τ, X⟩ : Sigma α) → dedLevel Γs p = dedLevel Γ p := by
    intro p hp
    rw [hΓs, hΓr, hΓ, hρ]
    exact dedLevel_project (t₀ := t₀) (xs := xs) hp
  have hparseq : xPars Γs = xPars Γ := by
    rw [hΓs, hΓr, hΓ, hρ]
    exact xPars_project (t₀ := t₀) (xs := xs)
  -- the resolved variable is a constraint's, hence not a parameter, and introduced once
  have hXded : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := by
    rw [hΓ]
    exact List.mem_map.mpr ⟨XItem.ded X t₀, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hρpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hρ]
    exact oneSubst_of_ne X M p.2 fun hc => hwf.not_mem_xDed (hc ▸ hp) hXded
  obtain ⟨hXA, hXΓ₂⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
  -- the two readings of the step's side condition
  have hmaxparM : maxpar Γ M ≤ dedLevel Γ (⟨τ, X⟩ : Sigma α) := by
    rw [hΓ]
    exact maxpar_le_dedLevel_of_recipeOpen (hΓ ▸ hwf) hleg
  have hmaxarM : maxar Γ M ≤ dedLevel Γ (⟨τ, X⟩ : Sigma α) := by
    rw [hΓ]
    exact maxar_le_dedLevel_of_recipeOpen (hΓ ▸ hwf) hleg
  -- a constraint that is not the resolved one survives, and covers the images of what it covered
  have hcovnew : ∀ p y z : Sigma α, XCovers Γ p y → p ≠ (⟨τ, X⟩ : Sigma α) →
      z ∈ (μ y.1 y.2).varFinset → XCovers Γs p z := by
    intro p y z hcov hp hz
    obtain ⟨jt, hjt, hd, hy⟩ := hcov
    have hjtr : jt ∈ Γr := by
      rw [hΓ] at hjt
      rcases List.mem_append.mp hjt with hj | hj
      · rw [hΓr]
        exact List.mem_append_left _ hj
      · rcases List.mem_cons.mp hj with rfl | hj
        · exfalso
          refine hp ?_
          have h1 : (some (⟨τ, X⟩ : Sigma α)) = some p := hd
          exact (Option.some.inj h1).symm
        · rw [hΓr]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    refine ⟨XItem.substFo μ (XItem.substSo ρ jt), ?_, ?_, ?_⟩
    · rw [hΓs]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨XItem.substSo ρ jt,
        List.mem_map.mpr ⟨jt, hjtr, rfl⟩, rfl⟩)
    · rw [XItem.dedVar_substFo, XItem.dedVar_substSo]
      exact hd
    · rw [XItem.covered_substFo, XItem.covered_substSo]
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
  -- the condition, rule by rule
  have hmain : ∀ {υ : S.Srt} (M₀ : Term S α υ) (s₀ : Val S α ι υ),
      XRuleOk Γ M₀ s₀ → XRuleOk Γs (M₀.subst ρ) (Val.isubst (diag μ) s₀) := by
    intro υ M₀ s₀ hr
    refine ⟨notSoVar_subst hr.1 (by rw [hparseq]) hρpars, fun z hz => ?_⟩
    rw [Val.vars_isubst_diag] at hz
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p, hcov, hdisj⟩ := hr.2 y hy
    have hmaxle : maxpar Γ M₀ ≤ maxpar Γs (M₀.subst ρ) := by
      rw [hmaxeq (M₀.subst ρ)]
      exact maxpar_le_maxpar_subst hρpars M₀
    by_cases hpX : p = (⟨τ, X⟩ : Sigma α)
    · -- the resolved constraint: its value is the rule's, up to the unifier
      have hyt₀ : y ∈ Val.vars t₀ :=
        covered_of_xCovers (it := XItem.ded X t₀) hwf rfl (hΓ ▸ (hpX ▸ hcov))
      have hzt₀ : z ∈ Val.vars (Val.isubst (diag μ) t₀) := by
        rw [Val.vars_isubst_diag]
        exact Set.mem_iUnion₂.mpr ⟨y, hyt₀, hz⟩
      rw [← hunif, Val.vars_isubst_diag] at hzt₀
      obtain ⟨y', hy', hz'⟩ := Set.mem_iUnion₂.mp hzt₀
      obtain ⟨p', hcov', hdisj'⟩ := (xRuleOk_of_xRule h hrule).2 y' hy'
      -- the rule's own covering constraints are not the resolved one
      have hp'X : p' ≠ (⟨τ, X⟩ : Sigma α) := by
        intro hc
        rcases hdisj' with hd | hd
        · exact hX (hc ▸ hd)
        · rw [hc] at hd
          omega
      refine ⟨p', hcovnew p' y' z hcov' hp'X hz', ?_⟩
      -- the thesis' four cases
      rcases hdisj with hdX | hdX
      · -- `X ∈ var(M₀)`: the recipe now mentions `M`
        rcases hdisj' with hd | hd
        · refine Or.inl (mem_varFinset_subst_of_mem (hpX ▸ hdX) ?_)
          rw [hρ, oneSubst_self]
          exact hd
        · refine Or.inr ?_
          have h1 : maxpar Γ M ≤ maxpar Γ (M₀.subst ρ) := by
            rw [maxpar_subst]
            have h2 : maxpar Γ (ρ (⟨τ, X⟩ : Sigma α).1 (⟨τ, X⟩ : Sigma α).2)
                ≤ M₀.varFinset.sup fun q => maxpar Γ (ρ q.1 q.2) :=
              Finset.le_sup (f := fun q => maxpar Γ (ρ q.1 q.2)) (hpX ▸ hdX)
            rw [hρ, oneSubst_self] at h2
            exact h2
          have h3 : dedLevel Γs p' = dedLevel Γ p' := hdedeq p' hp'X
          have h4 : maxpar Γ (M₀.subst ρ) = maxpar Γs (M₀.subst ρ) := (hmaxeq (M₀.subst ρ)).symm
          omega
      · -- `ar(X) < maxpar(M₀)`: the arity of the new constraint is small enough
        refine Or.inr ?_
        have h3 : dedLevel Γs p' = dedLevel Γ p' := hdedeq p' hp'X
        rcases hdisj' with hd | hd
        · have h5 : dedLevel Γ p' ≤ maxar Γ M := dedLevel_le_maxar hd
          rw [hpX] at hdX
          omega
        · rw [hpX] at hdX
          omega
    · -- any other constraint survives, with its arity
      refine ⟨p, hcovnew p y z hcov hpX hz, ?_⟩
      rcases hdisj with hd | hd
      · refine Or.inl (mem_varFinset_subst_of_mem hd ?_)
        rw [hρ, oneSubst_of_ne X M p.2 hpX, Term.varFinset_var]
        simp
      · refine Or.inr ?_
        have h1 : dedLevel Γs p = dedLevel Γ p := hdedeq p hpX
        omega
  -- every item of the new system is an old one, the resolved record, or a record of `σ`
  intro jt hjt
  rw [hΓs] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · obtain ⟨kt', hkt', rfl⟩ := List.mem_map.mp hj
    obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hkt'
    have hcase : kt = XItem.solSo X M ∨ kt ∈ Γ := by
      rw [hΓr] at hkt
      rcases List.mem_append.mp hkt with hk | hk
      · exact Or.inr (hΓ ▸ List.mem_append_left _ hk)
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr (hΓ ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hk))
    rcases hcase with rfl | hold
    · trivial
    · cases kt with
      | pub w => trivial
      | know M₀ s₀ => exact hmain M₀ s₀ (h _ hold)
      | _ => trivial
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
    trivial

end Project

/-! ## Constrain

The rule drops an equation, adds a normalisation condition, substitutes the values and records the
unifier — four steps the layers above already cover. -/

section Constrain

variable [DecidableEq (Sigma α)]

/-- Dropping an item that publishes nothing and introduces nothing keeps a system stratified: it is
not an item any constraint covers at, and it moves no level. -/
theorem xStrat_remove {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} (h : XStrat (Γ₁ ++ it :: Γ₂))
    (hpar : XItem.par it = none) (hded : XItem.dedVar it = none) : XStrat (Γ₁ ++ Γ₂) := by
  have hparlev : ∀ q : Sigma α, parLevel (Γ₁ ++ Γ₂) q = parLevel (Γ₁ ++ it :: Γ₂) q := by
    intro q
    rw [parLevel, parLevel, parLevel?_insert hpar Γ₁ Γ₂ q]
  have hmono : ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
      XRuleOk (Γ₁ ++ it :: Γ₂) M t → XRuleOk (Γ₁ ++ Γ₂) M t := by
    intro τ M t hr
    refine xRuleOk_mono hr ?_ ?_ ?_ (le_of_eq (Finset.sup_congr rfl fun q _ => (hparlev q).symm))
    · have h1 : xPars (Γ₁ ++ [it] ++ Γ₂) = xPars (Γ₁ ++ Γ₂) :=
        xPars_insert (by simpa using hpar)
      rw [show Γ₁ ++ it :: Γ₂ = Γ₁ ++ [it] ++ Γ₂ by simp, h1]
    · intro p x hc
      obtain ⟨jt, hjt, hd, hx⟩ := hc
      rcases List.mem_append.mp hjt with hj | hj
      · exact ⟨jt, List.mem_append_left _ hj, hd, hx⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd (hded.symm.trans hd) (by simp)
        · exact ⟨jt, List.mem_append_right _ hj, hd, hx⟩
    · intro q _
      rw [dedLevel, dedLevel, dedLevel?_insert hpar (by rw [hded]; simp) Γ₁ Γ₂]
  intro jt hjt
  have hold : jt ∈ Γ₁ ++ it :: Γ₂ := by
    rcases List.mem_append.mp hjt with hj | hj
    · exact List.mem_append_left _ hj
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  cases jt with
  | pub w => trivial
  | know M t => exact hmono (h _ hold)
  | _ => trivial

/-- **Constrain keeps a system stratified.** -/
theorem xStrat_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} (h : XStrat (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XStrat (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have h1 : XStrat (Γ₁ ++ Γ₂) := xStrat_remove h rfl rfl
  have h2 : XStrat (Γ₁ ++ Γ₂ ++ [XItem.norm u]) := h1.append fun jt hjt => by
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    trivial
  refine (h2.substFo μ).append fun jt hjt => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
  trivial

end Constrain

/-! ## Narrowing

The replacement leaves the constraints alone — that is Proposition 4.16 — so the covering is
untouched; and the variables it does introduce are the rule's right-hand side's, which the unifier
sends inside the variables of the term it replaced, and those the old rule already carried. No
recipe and no level moves. -/

section Narrowing

theorem exists_mem_of_forall₂_left {β γ : Type*} {R : β → γ → Prop} :
    ∀ {as : List β} {bs : List γ}, List.Forall₂ R as bs → ∀ {a : β}, a ∈ as → ∃ b ∈ bs, R a b
  | _, _, .nil, a, ha => absurd ha (by simp)
  | _, _, .cons hhd htl, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hhd⟩
    · obtain ⟨b, hb, hR⟩ := exists_mem_of_forall₂_left htl ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

variable [DecidableEq (Sigma α)] {ρ : ElemRepl S α} {μ : Subst S α α}
  {xs : List (Sigma α)} {l : Term S α (S.resSort ρ.head)}

/-- **Narrowing keeps a system stratified.** -/
theorem xStrat_narrowing {Γ Γ' : XSystem S α ι}
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hnorm₀ : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ (t i).subterms)
    (hok : XNpsOk Γ) (h : XStrat Γ) :
    XStrat (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  classical
  -- the replacement changes no constraint's term: Proposition 4.16
  have hcovitem : ∀ it ∈ Γ, ∀ jt : XItem S α ι, XItem.Narrows ρ it jt →
      XItem.covered jt = XItem.covered it := by
    intro it hit jt hnarrow
    cases hnarrow with
    | ded X hrep =>
      have ht : _ = _ := funext fun i =>
        eq_of_synReplaces (hrep i) (not_mem_subterms_of_ded hok hnorm₀ hit i)
      change Val.vars _ = Val.vars _
      rw [ht]
    | _ => rfl
  -- the blocks the rule adds publish nothing and introduce nothing
  have hNpar : ∀ jt ∈ xNorms (ι := ι) ρ, XItem.par jt = none := by
    intro jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    rfl
  have hNded : ∀ (p : Sigma α), ∀ jt ∈ xNorms (ι := ι) ρ,
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  have hRecpar : ∀ jt ∈ xRecordsFo (ι := ι) xs μ, XItem.par jt = none := by
    intro jt hjt
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    rfl
  have hRecded : ∀ (p : Sigma α), ∀ jt ∈ xRecordsFo (ι := ι) xs μ,
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  have hsel : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Γ' :=
    hnar.imp fun _ _ hit => ⟨(XItem.par_narrows hit).symm, (XItem.dedVar_narrows hit).symm⟩
  -- so the levels of the new system are those of the old
  have hparlev : ∀ q : Sigma α,
      parLevel (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) q = parLevel Γ q := by
    intro q
    have h1 : parLevel (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo (ι := ι) xs μ) q
        = parLevel (xSubstFo μ (Γ' ++ xNorms ρ)) q := by
      have h2 := parLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ) hRecpar
        (xSubstFo μ (Γ' ++ xNorms ρ)) [] q
      simpa using h2
    have h3 : parLevel (xSubstFo μ (Γ' ++ xNorms ρ)) q = parLevel (Γ' ++ xNorms ρ) q :=
      parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
        (forall₂_substFo μ (Γ' ++ xNorms ρ))) q
    have h4 : parLevel (Γ' ++ xNorms (ι := ι) ρ) q = parLevel Γ' q := by
      have h5 := parLevel_insert_block (Δ := xNorms (ι := ι) ρ) hNpar Γ' [] q
      simpa using h5
    rw [h1, h3, h4, parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hsel) q]
  have hmaxeq : ∀ {υ : S.Srt} (N : Term S α υ),
      maxpar (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) N = maxpar Γ N :=
    fun N => Finset.sup_congr rfl fun q _ => hparlev q
  have hdedlev : ∀ p : Sigma α,
      dedLevel (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) p = dedLevel Γ p := by
    intro p
    have h1 : dedLevel (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo (ι := ι) xs μ) p
        = dedLevel (xSubstFo μ (Γ' ++ xNorms ρ)) p := by
      have h2 := dedLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ) (hRecded p)
        (xSubstFo μ (Γ' ++ xNorms ρ)) []
      simpa using h2
    have h3 : dedLevel (xSubstFo μ (Γ' ++ xNorms ρ)) p = dedLevel (Γ' ++ xNorms ρ) p :=
      dedLevel_forall₂ (forall₂_substFo μ (Γ' ++ xNorms ρ)) p
    have h4 : dedLevel (Γ' ++ xNorms (ι := ι) ρ) p = dedLevel Γ' p := by
      have h5 := dedLevel_insert_block (Δ := xNorms (ι := ι) ρ) (hNded p) Γ' []
      simpa using h5
    rw [h1, h3, h4, dedLevel_forall₂ hsel p]
  have hparseq : xPars (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) = xPars Γ := by
    rw [xPars_append_none hRecpar, xPars_substFo, xPars_append_none hNpar, xPars_forall₂ hnar]
  -- the condition, rule by rule
  have hmain : ∀ {υ : S.Srt} (M₀ : Term S α υ) (s₀ s₀' : Val S α ι υ),
      (∀ i, SynReplaces ρ (s₀ i) (s₀' i)) → XRuleOk Γ M₀ s₀ →
      XRuleOk (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) M₀ (Val.isubst (diag μ) s₀') := by
    intro υ M₀ s₀ s₀' hrep hr
    refine ⟨fun y hy => hparseq ▸ hr.1 y hy, fun z hz => ?_⟩
    rw [Val.vars_isubst_diag] at hz
    have hz' : z ∈ imgVars μ (Val.vars s₀) :=
      imgVars_vars_synReplaces (l := l) hrep hrvars hunif hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz'
    obtain ⟨p, hcov, hdisj⟩ := hr.2 y hy
    refine ⟨p, ?_, ?_⟩
    · -- the covering constraint survives, asking for the same value
      obtain ⟨kt, hkt, hd, hyk⟩ := hcov
      obtain ⟨kt', hkt', hnarrowk⟩ := exists_mem_of_forall₂_left hnar hkt
      refine ⟨XItem.substFo μ kt', ?_, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨kt',
          List.mem_append_left _ hkt', rfl⟩)
      · rw [XItem.dedVar_substFo, XItem.dedVar_narrows hnarrowk]
        exact hd
      · rw [XItem.covered_substFo, hcovitem kt hkt kt' hnarrowk]
        exact Set.mem_iUnion₂.mpr ⟨y, hyk, hzy⟩
    · rcases hdisj with hd | hd
      · exact Or.inl hd
      · refine Or.inr ?_
        rw [hdedlev p, hmaxeq M₀]
        exact hd
  -- every item of the new system is a narrowed one, a normalisation condition, or a record
  intro nt hnt
  rcases List.mem_append.mp hnt with hn | hn
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hn
    rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hj
      cases hnarrow with
      | pub w => trivial
      | know M₀ hrep => exact hmain M₀ _ _ hrep (h _ hit)
      | _ => trivial
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      trivial
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hn
    trivial

end Narrowing

/-! ## The shape of the `Context` rules

Both `Context` rules insert a block that publishes nothing and whose constraints are fresh, then
substitute the values and record the unifier. The rules already in the system keep their condition
through that — which is all `Context-2` needs, since the block it inserts carries no environment
rule. -/

section Insertion

variable {μ : Subst S α α} {xs : List (Sigma α)}

theorem xPars_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none) :
    xPars (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) = xPars (Γ₁ ++ Γ₂) := by
  rw [xPars_append_none par_eq_none_of_mem_records, xPars_substFo, xPars_insert hpar]

variable [DecidableEq (Sigma α)]

/-- The levels of the system such a step builds are those of the old one. -/
theorem parLevel_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (q : Sigma α) :
    parLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) q = parLevel (Γ₁ ++ Γ₂) q := by
  have h1 : parLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) q
      = parLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) q := by
    have h2 := parLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ) par_eq_none_of_mem_records
      (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) [] q
    simpa using h2
  have h3 : parLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) q = parLevel (Γ₁ ++ Δ ++ Γ₂) q :=
    parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
      (forall₂_substFo μ (Γ₁ ++ Δ ++ Γ₂))) q
  rw [h1, h3, parLevel_insert_block hpar Γ₁ Γ₂ q]

theorem maxpar_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    {υ : S.Srt} (N : Term S α υ) :
    maxpar (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) N = maxpar (Γ₁ ++ Γ₂) N :=
  Finset.sup_congr rfl fun q _ => parLevel_insert_substFo hpar q

/-- **The records and the unifier leave every arity where it was**, read at *any* variable — not
only at one the old system constrains. The substitution of values changes no constraint, and the
records introduce none; so the system to read the arities of a step's own fresh constraints in is
the block-inserted one. -/
theorem dedLevel_substFo_records {Θ : XSystem S α ι} {p : Sigma α} :
    dedLevel (xSubstFo μ Θ ++ xRecordsFo xs μ) p = dedLevel Θ p := by
  have h1 : dedLevel (xSubstFo μ Θ ++ xRecordsFo (ι := ι) xs μ) p = dedLevel (xSubstFo μ Θ) p := by
    have h2 := dedLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ)
      (dedVar_ne_of_mem_records p) (xSubstFo μ Θ) []
    simpa using h2
  rw [h1]
  exact dedLevel_forall₂ (forall₂_substFo μ Θ) p

/-- And so the arities a recipe mentions are the same read either way. -/
theorem maxar_substFo_records {Θ : XSystem S α ι} {υ : S.Srt} (N : Term S α υ) :
    maxar (xSubstFo μ Θ ++ xRecordsFo xs μ) N = maxar Θ N :=
  Finset.sup_congr rfl fun _ _ => dedLevel_substFo_records

theorem dedLevel_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hfresh : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    {p : Sigma α} (hp : p ∈ xDed (Γ₁ ++ Γ₂)) :
    dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ Γ₂) p := by
  have h1 : dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) p
      = dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) p := by
    have h2 := dedLevel_insert_block (Δ := xRecordsFo (ι := ι) xs μ)
      (dedVar_ne_of_mem_records p) (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) []
    simpa using h2
  have h3 : dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂)) p = dedLevel (Γ₁ ++ Δ ++ Γ₂) p :=
    dedLevel_forall₂ (forall₂_substFo μ (Γ₁ ++ Δ ++ Γ₂)) p
  rw [h1, h3, dedLevel_insert_block
    (fun jt hjt => ⟨hpar jt hjt, fun hc => hfresh jt hjt p hc hp⟩) Γ₁ Γ₂]

/-- **The same, read at a variable the block does not introduce** — which needs no membership
hypothesis at all: the records and the unifier move nothing (`dedLevel_substFo_records`), and the
inserted block publishes no parameter, so the only variable whose arity it can move is one of its
own constraints. This is the form the seventh component reads, where the variable is one `var*(Σ)`
carries and the block's constraints are the step's fresh ones. -/
theorem dedLevel_insert_substFo_of_ne {Γ₁ Γ₂ Δ : XSystem S α ι}
    (hpar : ∀ jt ∈ Δ, XItem.par jt = none) {p : Sigma α}
    (hd : ∀ jt ∈ Δ, XItem.dedVar jt ≠ some p) :
    dedLevel (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ Γ₂) p := by
  rw [dedLevel_substFo_records,
    dedLevel_insert_block (fun jt hjt => ⟨hpar jt hjt, hd jt hjt⟩) Γ₁ Γ₂]

/-- **The general step of the two `Context` rules.** -/
theorem xStrat_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} (h : XStrat (Γ₁ ++ Γ₂))
    (hpar : ∀ jt ∈ Δ, XItem.par jt = none)
    (hfresh : ∀ jt ∈ Δ, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hnew : ∀ jt ∈ Δ, XItem.StratOk (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ)
      (XItem.substFo μ jt)) :
    XStrat (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  have hparseq := xPars_insert_substFo (Γ₁ := Γ₁) (Γ₂ := Γ₂) (μ := μ) (xs := xs) hpar
  -- the old rules keep their condition
  have hmain : ∀ {υ : S.Srt} (M₀ : Term S α υ) (s₀ : Val S α ι υ), XRuleOk (Γ₁ ++ Γ₂) M₀ s₀ →
      XRuleOk (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) M₀ (Val.isubst (diag μ) s₀) := by
    intro υ M₀ s₀ hr
    refine ⟨fun y hy => hparseq ▸ hr.1 y hy, fun z hz => ?_⟩
    rw [Val.vars_isubst_diag] at hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p, hcov, hdisj⟩ := hr.2 y hy
    refine ⟨p, ?_, ?_⟩
    · obtain ⟨kt, hkt, hd, hyk⟩ := hcov
      have hkt' : kt ∈ Γ₁ ++ Δ ++ Γ₂ := by
        rcases List.mem_append.mp hkt with hk | hk
        · exact List.mem_append_left _ (List.mem_append_left _ hk)
        · exact List.mem_append_right _ hk
      refine ⟨XItem.substFo μ kt, List.mem_append_left _ (List.mem_map.mpr ⟨kt, hkt', rfl⟩), ?_, ?_⟩
      · rw [XItem.dedVar_substFo]
        exact hd
      · rw [XItem.covered_substFo]
        exact Set.mem_iUnion₂.mpr ⟨y, hyk, hzy⟩
    · rcases hdisj with hd | hd
      · exact Or.inl hd
      · refine Or.inr ?_
        rw [dedLevel_insert_substFo hpar hfresh (mem_xDed_of_xCovers hcov),
          maxpar_insert_substFo hpar M₀]
        exact hd
  -- every item of the new system is an old one, one of the block, or a record
  intro nt hnt
  rcases List.mem_append.mp hnt with hn | hn
  · obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hn
    have hcase : kt ∈ Δ ∨ kt ∈ Γ₁ ++ Γ₂ := by
      rcases List.mem_append.mp hkt with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact Or.inr (List.mem_append_left _ hk)
        · exact Or.inl hk
      · exact Or.inr (List.mem_append_right _ hk)
    rcases hcase with hk | hold
    · exact hnew kt hk
    · cases kt with
      | pub w => trivial
      | know M₀ s₀ => exact hmain M₀ s₀ (h _ hold)
      | _ => trivial
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hn
    trivial

end Insertion

/-! ## Context-2

The block it inserts carries no environment rule — fresh constraints, normalisation conditions and
the equation between the two recipes — so nothing has to be checked of it. -/

section Context2

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- The blocks the `Context` rules insert publish nothing — read at the rule-free part the two
blocks share, the constraints, the normality conditions and the equation. -/
theorem par_eq_none_of_mem_blockFree {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {Zs : List (Sigma α)} {υ : S.Srt}
    {A B : Term S α υ} :
    ∀ jt ∈ d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B],
      XItem.par jt = none := by
  intro jt hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      rfl
  · obtain rfl : jt = XItem.eqn Zs A B := by simpa using hj
    rfl

/-- `Context-2`'s block is that shape. -/
theorem par_eq_none_of_mem_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} :
    ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', XItem.par jt = none :=
  par_eq_none_of_mem_blockFree d

/-- And their constraints are the fresh ones the rule chose. -/
theorem dedVar_of_mem_blockFree {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {Zs : List (Sigma α)} {υ : S.Srt}
    {A B : Term S α υ} :
    ∀ jt ∈ d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B],
      ∀ p : Sigma α, XItem.dedVar jt = some p → ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩ := by
  intro jt hjt p hp
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      exact ⟨q, hq, (Option.some.inj hp).symm⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      exact absurd hp (by simp [XItem.dedVar])
  · obtain rfl : jt = XItem.eqn Zs A B := by simpa using hj
    exact absurd hp (by simp [XItem.dedVar])

/-- `Context-2`'s block is that shape. -/
theorem dedVar_of_mem_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} :
    ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α, XItem.dedVar jt = some p →
      ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩ :=
  dedVar_of_mem_blockFree d

/-- **A `Context-2` step moves no arity that the old system's variables carry**: its block's
constraints are the fresh `Yⱼ`, which are no variables of the old system at all. -/
theorem dedLevel_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    {p : Sigma α} (hp : p ∈ xVars (Γ₁ ++ Γ₂)) :
    dedLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) p
      = dedLevel (Γ₁ ++ Γ₂) p := by
  refine dedLevel_insert_substFo_of_ne (par_eq_none_of_mem_block₂ d) fun jt hjt hc => ?_
  obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hc
  exact hYnew q (List.mem_append_left _ hq) hp

/-- **Context-2 keeps a system stratified.** -/
theorem xStrat_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (h : XStrat (Γ₁ ++ Γ₂)) :
    XStrat (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  refine xStrat_insert_substFo h (par_eq_none_of_mem_block₂ d) (fun jt hjt p hp hc => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  · intro jt hjt
    rw [Decomp.block₂] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
        trivial
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
        trivial
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
        simpa using hj
      trivial

/-- **The environment rules of the system a `Context-2` step builds are the old ones**: its block
publishes no parameter and derives no rule. -/
theorem xRule_block₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRule (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂) M t) : XRule (Γ₁ ++ Γ₂) M t := by
  have hsplit : ∀ jt : XItem S α ι, jt ∈ Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂ →
      jt ∈ Γ₁ ++ Γ₂ ∨ jt ∈ d.block₂ (ι := ι) Ys rcp ctx' := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact (List.mem_append.mp hj).imp (List.mem_append_left _) id
    · exact Or.inl (List.mem_append_right _ hj)
  rcases hsplit _ h with hj | hj
  · exact hj
  · rw [Decomp.block₂] at hj
    rcases List.mem_append.mp hj with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp hj
        exact absurd hq (by simp)
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp hj
        exact absurd hq (by simp)
    · simp at hj

/-- **So `Context-2` leaves both of the per-rule conditions the inversion of a constraint's
derivation needs** exactly where the old system had them — which is the rule's whole point: it
learns no new rule, so its offered recipe derives the reduct from the facts the system already
had (finding 59). -/
theorem xRulesLegal_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    XRulesLegal (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂) := by
  have hparsΘ : xPars (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂) = xPars (Γ₁ ++ Γ₂) := by
    simp [xPars_append]
  have hmono : xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)
      ⊆ xPars (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂)
        ∪ xDed (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂) := by
    simp only [xPars_append, xDed_append]
    intro p hp
    simp only [Set.mem_union] at hp ⊢
    tauto
  intro ν M t hrule
  have hold := xRule_block₂ d hrule
  refine ⟨fun y hy => ?_, RecipeIn.mono hmono (hwf.xRecipeOpen_of_xRule hold)⟩
  rw [hparsΘ]
  exact (xRuleOk_of_xRule hstrat hold).1 y hy

theorem xRuleOkOn_context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    ∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν),
      XRule (Γ₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ₂) M t → XRuleOkOn (Γ₁ ++ Γ₂) M t :=
  fun _ _ _ hrule => (xRuleOk_of_xRule hstrat (xRule_block₂ d hrule)).on

end Context2

/-! ## Context-1

The block carries one environment rule: the recipe the context builds out of the reused ones, for
the value the rewrite rule's right-hand side gives. Its variables are variables of the matched
subterms, which the unifier identifies with the values of the reused rules — and Proposition 4.19 on
*those* gives constraints below their recipes, which the context's recipe contains. This is the
thesis' "ce cas se traite de la même manière que Narrowing, du fait que `var(r) ⊆ var(l₁,…,lₘ)`". -/

section Context1

variable [DecidableEq (Sigma α)]

/-- A hole's own recipe is inside the recipe the context builds. -/
theorem varFinset_subset_of_holeIn {rc : Subst S (Hole S α) α} {q : Sigma (Hole S α)} :
    ∀ {τ₀ : S.Srt} {D : Term S (Hole S α) τ₀}, HoleIn q D →
      (rc q.1 q.2).varFinset ⊆ (D.subst rc).varFinset
  | _, .var x, hq => by
    obtain rfl : q = ⟨_, x⟩ := hq
    rw [Term.subst_var]
  | _, .app f hf ts, hq => by
    obtain ⟨i, hi⟩ := hq
    rw [Term.subst_app]
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, varFinset_subset_of_holeIn hi hp⟩

theorem maxpar_le_of_holeIn {Γ : XSystem S α ι} {τ₀ : S.Srt} {D : Term S (Hole S α) τ₀}
    {rc : Subst S (Hole S α) α} {q : Sigma (Hole S α)} (hq : HoleIn q D) :
    maxpar Γ (rc q.1 q.2) ≤ maxpar Γ (D.subst rc) :=
  Finset.sup_mono (varFinset_subset_of_holeIn hq)

variable [Kinds S] {μ : Subst S α α} {xs : List (Sigma α)}

/-- The block `Context-1` inserts publishes nothing. -/
theorem par_eq_none_of_mem_block₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} :
    ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, XItem.par jt = none := by
  intro jt hjt
  rw [Decomp.block₁] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      rfl
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      rfl
  · rcases List.mem_cons.mp hj with rfl | hj
    · rfl
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      rfl

/-- **The constraints of the block a `Context-1` step inserts are its own**, the other two items
being a published rule and an equation. -/
theorem mem_constraints_of_mem_block₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ}
    (h : XItem.ded Y u ∈ d.block₁ (ι := ι) Ys rcp rcp' r) :
    XItem.ded Y u ∈ d.constraints (ι := ι) Ys := by
  rw [Decomp.block₁] at h
  rcases List.mem_append.mp h with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · exact hj
    · rw [Decomp.norms] at hj
      obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with heq | heq
    exacts [absurd heq (by simp), absurd heq (by simp)]

/-- And its constraints are the fresh ones the rule chose. -/
theorem dedVar_of_mem_block₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} :
    ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α, XItem.dedVar jt = some p →
      ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩ := by
  intro jt hjt p hp
  rw [Decomp.block₁] at hjt
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      exact ⟨q, hq, (Option.some.inj hp).symm⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      exact absurd hp (by simp [XItem.dedVar])
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hp (by simp [XItem.dedVar])
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      exact absurd hp (by simp [XItem.dedVar])

/-- **And nor does a `Context-1` step**, for the same reason: the rule it adds introduces nothing
and its constraints are the fresh `Yⱼ`. -/
theorem dedLevel_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    {p : Sigma α} (hp : p ∈ xVars (Γ₁ ++ Γ₂)) :
    dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) p
      = dedLevel (Γ₁ ++ Γ₂) p := by
  refine dedLevel_insert_substFo_of_ne (par_eq_none_of_mem_block₁ d) fun jt hjt hc => ?_
  obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hc
  exact hYnew q (List.mem_append_left _ hq) hp

/-- **Context-1 keeps a system stratified.** -/
theorem xStrat_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms) ∨
      r.varFinset = ∅)
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (h : XStrat (Γ₁ ++ Γ₂)) :
    XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  refine xStrat_insert_substFo h (par_eq_none_of_mem_block₁ d) (fun jt hjt p hp hc => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  · intro jt hjt
    rw [Decomp.block₁] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
        trivial
      · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
        trivial
    · rcases List.mem_cons.mp hj with rfl | hj
      · -- the rule the step derives
        refine ⟨fun y hy => ?_, fun z hz => ?_⟩
        · -- the recipe is a public context applied, so not a variable
          exfalso
          cases hctx : d.ctx with
          | var m => exact hproper m hctx
          | app g hg ms =>
            rw [hctx, Term.subst_app] at hy
            exact absurd hy (by simp)
        · -- and its value's variables are those of a matched subterm
          rw [Val.vars_isubst_diag] at hz
          obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
          obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hy
          rcases hr with ⟨q, hq, hsub⟩ | hnil
          · have hyq : y ∈ (q.2).varFinset :=
              Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hyi)
            have hz' : z ∈ Val.vars (Val.isubst (diag μ) (fun _ => q.2 : Val S α ι q.1)) := by
              rw [Val.vars_isubst_diag]
              exact Set.mem_iUnion₂.mpr ⟨y, Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hyq⟩, hzy⟩
            rw [← hunif q hq, Val.vars_isubst_diag] at hz'
            obtain ⟨y', hy', hzy'⟩ := Set.mem_iUnion₂.mp hz'
            obtain ⟨p, hcov, hdisj⟩ := (xRuleOk_of_xRule h (hrules q hq)).2 y' hy'
            refine ⟨p, ?_, ?_⟩
            · obtain ⟨kt, hkt, hd, hyk⟩ := hcov
              have hkt' : kt ∈ Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂ := by
                rcases List.mem_append.mp hkt with hk | hk
                · exact List.mem_append_left _ (List.mem_append_left _ hk)
                · exact List.mem_append_right _ hk
              refine ⟨XItem.substFo μ kt,
                List.mem_append_left _ (List.mem_map.mpr ⟨kt, hkt', rfl⟩), ?_, ?_⟩
              · rw [XItem.dedVar_substFo]
                exact hd
              · rw [XItem.covered_substFo]
                exact Set.mem_iUnion₂.mpr ⟨y', hyk, hzy'⟩
            · -- the context's recipe contains the reused one
              have hqpars : q ∈ d.pars := by
                rw [Decomp.pars]
                exact List.mem_append_left _ (List.mem_append_left _ hq)
              have hhole : HoleIn q d.ctx := d.holeIn_of_mem_pars hqpars
              have hrcp : rcp' q.1 q.2 = rcp q.1 q.2 := hsame q (List.mem_append_left _ hq)
              rcases hdisj with hd | hd
              · refine Or.inl ?_
                have h1 := varFinset_subset_of_holeIn (rc := rcp') hhole
                rw [hrcp] at h1
                exact h1 hd
              · refine Or.inr ?_
                have h1 := maxpar_le_of_holeIn (Γ := Γ₁ ++ Γ₂) (rc := rcp') hhole
                rw [hrcp] at h1
                have hfr : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p : Sigma α,
                    XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
                  intro jt hjt p hp hc
                  obtain ⟨q', hq', rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
                  exact hYnew q' (List.mem_append_left _ hq')
                    (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
                rw [dedLevel_insert_substFo (par_eq_none_of_mem_block₁ d) hfr
                    (mem_xDed_of_xCovers hcov),
                  maxpar_insert_substFo (par_eq_none_of_mem_block₁ d)]
                omega
          · rw [hnil] at hyi
            exact absurd hyi (by simp)
      · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
          simpa using hj
        trivial

/-! ### What the block satisfies before the unifier

`xSysWF_context₁` and `xStrat_context₁` above are statements about the system the step leaves once
the unifier has run, and that is not an accident of their formulation: the rule a `Context-1` step
derives has the rewrite rule's own right-hand side for its value, and the system covers those
variables only through the unifier (finding 60). The facts the designated constraint's derivation
is read in, on the other hand, live in the system **before** it. What that reading needs is the two
per-rule conditions below, and both hold where the block stands. -/

/-- A proper decomposition's context is an application, so no reading of it is a variable. -/
theorem subst_ctx_ne_var {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} (hproper : d.Proper)
    (rc : Subst S (Hole S α) α) (y : α τ₀) : d.ctx.subst rc ≠ Term.var y := by
  cases hctx : d.ctx with
  | var m => exact absurd hctx (hproper m)
  | app g hg ms =>
    rw [Term.subst_app]
    simp

/-- **The environment rules of the system a `Context-1` step builds** are the old ones and the rule
the step derives: the block publishes no parameter, and its other items — the fresh constraints, the
normalisation conditions, the equation between the two readings of the recipe — carry no rule. -/
theorem xRule_block₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ}
    (h : XRule (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) M t) :
    XRule (Γ₁ ++ Γ₂) M t ∨
      (XItem.know M t : XItem S α ι) = XItem.know (d.ctx.subst rcp') (fun _ => r) := by
  have hsplit : ∀ jt : XItem S α ι, jt ∈ Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂ →
      jt ∈ Γ₁ ++ Γ₂ ∨ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact (List.mem_append.mp hj).imp (List.mem_append_left _) id
    · exact Or.inl (List.mem_append_right _ hj)
  rcases hsplit _ h with hj | hj
  · exact Or.inl hj
  · rw [Decomp.block₁] at hj
    rcases List.mem_append.mp hj with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp hj
        exact absurd hq (by simp)
      · obtain ⟨q, -, hq⟩ := List.mem_map.mp hj
        exact absurd hq (by simp)
    · rcases List.mem_cons.mp hj with hq | hj
      · exact Or.inr hq
      · simp at hj

/-- **A `Context-1` step leaves every environment rule's recipe legal where it stands.** This is
the part of well-formedness that inverting a constraint's derivation uses, and unlike
well-formedness itself it holds of the block before the unifier has run: the rule the step derives
has the decomposition's public context for its recipe, read over the matched rules' own recipes,
the fresh constraints' variables, and closed public terms at the holes the right-hand side does not
see. -/
theorem xRulesLegal_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    XRulesLegal (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) := by
  have hparsΘ : xPars (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) = xPars (Γ₁ ++ Γ₂) := by
    simp [xPars_append]
  have hmono : xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)
      ⊆ xPars (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂)
        ∪ xDed (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) := by
    simp only [xPars_append, xDed_append]
    intro p hp
    simp only [Set.mem_union] at hp ⊢
    tauto
  have hmono₁ : xPars Γ₁ ∪ xDed Γ₁
      ⊆ xPars (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂)
        ∪ xDed (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) := by
    simp only [xPars_append, xDed_append]
    intro p hp
    simp only [Set.mem_union] at hp ⊢
    tauto
  have hmemC : ∀ q ∈ d.ys, XItem.ded (Ys q) (fun _ => q.2 : Val S α ι q.1)
      ∈ Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂ := by
    intro q hq
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    rw [Decomp.block₁]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  intro ν M t hrule
  rcases xRule_block₁ d hrule with hold | heq
  · -- a rule of the old system: its recipe is legal there, and the block publishes no parameter
    refine ⟨fun y hy => ?_, RecipeIn.mono hmono (hwf.xRecipeOpen_of_xRule hold)⟩
    rw [hparsΘ]
    exact (xRuleOk_of_xRule hstrat hold).1 y hy
  · -- the rule the step derives
    obtain ⟨rfl, hM, -⟩ : ν = τ₀ ∧ HEq M (d.ctx.subst rcp') ∧ HEq t (fun _ => r : Val S α ι τ₀) :=
      by simpa using heq
    obtain rfl : M = d.ctx.subst rcp' := eq_of_heq hM
    refine ⟨fun y hy => absurd hy (subst_ctx_ne_var hproper rcp' y), recipeIn_ctx d ?_ ?_ ?_⟩
    · intro q hq
      rw [hsame q (List.mem_append_left _ hq)]
      exact RecipeIn.mono hmono₁ (hleg q hq)
    · intro q hq
      rw [hsame q (List.mem_append_right _ hq), hfresh q (List.mem_append_left _ hq)]
      exact recipeIn_var_Ys (hmemC q hq)
    · intro q hq
      refine ⟨(hzpub q hq).1, ?_⟩
      rw [(hzpub q hq).2]
      exact fun p hp => absurd hp (by simp)

/-- **And it leaves every environment rule satisfying Proposition 4.19 at the variables the old
system covers.** The rule the step derives satisfies it vacuously: its value is the rewrite rule's
own right-hand side, whose variables the renaming convention keeps out of the old system. This, and
not the new system's stratification, is what Lemma 4.20's ranking reads. -/
theorem xRuleOkOn_context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    (hrfresh : ∀ p ∈ r.varFinset, p ∉ xCovered (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    ∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν),
      XRule (Γ₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ₂) M t → XRuleOkOn (Γ₁ ++ Γ₂) M t := by
  intro ν M t hrule
  rcases xRule_block₁ d hrule with hold | heq
  · exact (xRuleOk_of_xRule hstrat hold).on
  · obtain ⟨rfl, hM, ht⟩ : ν = τ₀ ∧ HEq M (d.ctx.subst rcp') ∧ HEq t (fun _ => r : Val S α ι τ₀) :=
      by simpa using heq
    obtain rfl : M = d.ctx.subst rcp' := eq_of_heq hM
    obtain rfl : t = fun _ => r := eq_of_heq ht
    refine ⟨fun y hy => absurd hy (subst_ctx_ne_var hproper rcp' y), fun x hx hxcov => ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact absurd hxcov (hrfresh x (Finset.mem_coe.mp hi))

end Context1

/-! ## Proposition 4.19, sharp

Every system reachable from an initial one is stratified in the thesis' own sense: every environment
rule's recipe is not a second-order variable, and every first-order variable of its value is covered
by a constraint *below that recipe in the pre-order*. The three invariants of §4.3 travel together:
`Coalesce`, `Imitate` and `Project` need well-formedness — a variable is introduced once — and
`Narrowing` needs Proposition 4.16. -/

section Prop419

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **Proposition 4.19 (the stratification invariant), in the form the thesis states it.** -/
theorem xStrat_of_derivation {R : Rules S α} {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) : XStrat Γ := by
  induction hder with
  | refl => exact xStrat_ofCSystem hwf₀
  | @tail Δ Δ' hder' hstep ih =>
    have hok := xNpsOk_of_derivation hder'
    have hwf := xSysWF_of_derivation hwf₀ hder'
    cases hstep with
    | pre hpre =>
      cases hpre with
      | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
        have h1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
            = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
        have h2 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
            = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
        rw [h2]
        exact xStrat_coalesce hne (List.mem_append_right _ (List.mem_cons_self ..))
          (h1 ▸ hwf) (h1 ▸ ih)
      | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
        exact xStrat_imitate (fun i hc => hXs i (mem_xVars_of_mem_xIntro hc)) hwf ih
      | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif =>
        exact xStrat_project hwf ih hrule hleg hX hunif
    | main hmain =>
      cases hmain with
      | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm =>
        exact xStrat_narrowing hrvars hunif hnar hnorm hok ih
      | constrain hunif => exact xStrat_constrain ih
      | @relate Γ τ X₀ M₀ t₀ hrule hX₀ => exact ih.relate X₀ M₀ t₀
      | discard hded hN => exact ih.discard
      | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub
          hzc hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew =>
        refine xStrat_context₁ d hproper ?_ hrules hsame hunif
          (fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
            mem_xVars_of_mem_xIntro id))) ih
        rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
        · exact Or.inl ⟨q, hq, hsub⟩
        · exact Or.inr hcl
      | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh
          μ xs hunif hμ hsupp hxs hleg hcovls hYnew =>
        exact xStrat_context₂ d
          (fun q hq hc => hYnew q hq (Or.inl (((Set.mem_union ..).mp hc).imp
            mem_xVars_of_mem_xIntro id))) ih

/-- **The invariant as the pre-order, for a reachable system.** This is the form §4.3.5 and §4.4
use: every variable of an environment rule's value is covered by a constraint `X ▷? t'` with
`X ⪯ M`. -/
theorem xPrec_of_derivation {R : Rules S α} {Γ₀ : CSystem S α ι} (hwf₀ : SysWF Γ₀)
    {Γ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Γ) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hrule : XRule Γ M t) :
    (∀ y : α τ, M = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
      ∀ x ∈ Val.vars t, ∃ p, XCovers Γ p x ∧ XPrec Γ (Term.var p.2) M := by
  have hr := xRuleOk_of_xRule (xStrat_of_derivation hwf₀ hder) hrule
  exact ⟨hr.1, fun x hx => xPrec_of_xRuleOk (xSysWF_of_derivation hwf₀ hder) hr hx⟩

end Prop419

end Procedure
