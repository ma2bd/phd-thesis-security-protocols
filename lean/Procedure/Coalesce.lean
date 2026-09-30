import Procedure.Discard

/-!
# §4.4's `Coalesce`: the assignment rebuilt

`Coalesce` resolves one of two constraints on the same value to the other, keeping the one of
smaller arity: `X₂ := X₁`. The assignment has to follow, since nothing says `X₁λ = X₂λ`; the
thesis builds `λ'` by a case analysis on the two recipes, and in each case by Lemma 4.18 — read
the *other* constraints as a system of second-order equations in which `X₂` occurs (a rule of `Φ`
may name it), and replace `X₂` by `X₁`'s own recipe.

This file carries out the case where `maxpar(X₁λ) ≤ maxpar(X₂λ)` and `X₂λ` is not a subterm of
`X₁λ` — the thesis' case 2, whose two inputs are the hypotheses here. The case `X₁λ = X₂λ` needs
no construction (`XSatBy.coalesce` applies to `λ` itself), and the third case is this one with the
roles of the two recipes exchanged.

The machinery is `Procedure/Discard.lean`'s: the contexts a derivation is
(`Procedure/Witness.lean`), Lemma 4.18, and `exists_xSatBy_of_constraints` to read the
constraints' conditions back as satisfaction of the whole system.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section SoSys

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The constraints of a system, read as a system of second-order equations.** The variables the
system constrains, less two — the pair `Coalesce` acts on, which Lemma 4.18 needs outside the
system it solves — are sent to the contexts their derivations are. -/
theorem exists_soSys_coalesce {Γ : XSystem S α ι} {τ₀ : S.Srt} {Y₁ Y₂ : α τ₀}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (U₀ : SoSys S α) (C : Subst S α α),
      (∀ p : Sigma α, p ∈ U₀.vars ↔
        (p ∈ xDed Γ ∧ p ≠ ⟨τ₀, Y₁⟩ ∧ p ≠ ⟨τ₀, Y₂⟩)) ∧
      U₀.rhs = C ∧
      (∀ p ∈ xDed Γ, (C p.1 p.2).subst rc = rc p.1 p.2) ∧
      (∀ p ∈ xDed Γ, ∀ y : α p.1, C p.1 p.2 = Term.var y → (⟨p.1, y⟩ : Sigma α) ∈ xPars Γ) ∧
      (∀ p ∈ xDed Γ, RecipeIn (xPars Γ ∪ xDed Γ) (C p.1 p.2)) ∧
      (∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ), XItem.ded x s ∈ Γ →
        ∀ rc' : Subst S α α, RcOk rc' Γ →
          XDed (xFacts rc' lv Γ) ((C τ x).subst rc') (Val.isubst lv s)) := by
  classical
  have key : ∀ (τ : S.Srt) (x : α τ), ∃ C : Term S α τ,
      (⟨τ, x⟩ : Sigma α) ∈ xDed Γ →
        C.subst rc = rc τ x ∧
        (∀ y : α τ, C = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
        RecipeIn (xPars Γ ∪ xDed Γ) C ∧
        ∀ s : Val S α ι τ, XItem.ded x s ∈ Γ → ∀ rc' : Subst S α α, RcOk rc' Γ →
          XDed (xFacts rc' lv Γ) (C.subst rc') (Val.isubst lv s) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xDed Γ
    · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hx
      obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
      obtain ⟨C, hC1, hC2, hC3, hC4⟩ :=
        exists_ctx_of_xDed' hwf hstrat hrc (xDed_of_xSatBy hsat hit)
      refine ⟨C, fun _ => ⟨hC1, hC2, hC3, fun s' hs' rc' hrc' => ?_⟩⟩
      obtain rfl : s' = s := eq_of_ded_mem hwf hs' hit
      exact hC4 rc' hrc'
    · exact ⟨Term.var x, fun hc => absurd hc hx⟩
  choose C hC using key
  refine ⟨⟨(xDedList Γ).filter fun p => decide (p ≠ ⟨τ₀, Y₁⟩ ∧ p ≠ ⟨τ₀, Y₂⟩), C⟩,
    C, fun p => ?_, rfl, fun p hp => (hC p.1 p.2 hp).1, fun p hp => (hC p.1 p.2 hp).2.1,
    fun p hp => (hC p.1 p.2 hp).2.2.1, fun τ x s hit rc' hrc' => ?_⟩
  · rw [List.mem_filter, mem_xDedList, decide_eq_true_eq]
  · exact (hC τ x (List.mem_map.mpr ⟨_, hit, rfl⟩)).2.2.2 s hit rc' hrc'

end SoSys

/-! ## The assignment the step leaves -/

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The assignment survives a `Coalesce` step**, in the thesis' case 2: the recipe kept needs no
more parameters than the one resolved, and does not hold it. Lemma 4.18 then moves the other
constraints from the second recipe to the first, and the record `X₂ := X₁` is satisfied by
construction. -/
theorem exists_xSatBy_coalesce {Γ Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hmaxle : maxpar Γ (rc τ X₁) ≤ maxpar Γ (rc τ X₂))
    (hnotsub : (⟨τ, rc τ X₂⟩ : STerm S α) ∉ (rc τ X₁).subterms)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ rc' : Subst S α α,
      RcOk rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) ∧
      XSatBy E R false rc' lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  classical
  -- the two constraints of the step
  have hitX₁ : XItem.ded X₁ t ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ := by
    rw [hdec]
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hX₁d : (⟨τ, X₁⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hitX₁, rfl⟩
  have hX₂d : (⟨τ, X₂⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hitX₂, rfl⟩
  -- the constraints as a system of equations
  obtain ⟨U₀, C, hvars, hrhs, hCsubst, hCshape, hCleg, hCded⟩ :=
    exists_soSys_coalesce (Y₁ := X₁) (Y₂ := X₂) hwf hstrat hrc hsat
  have hX₁not : (⟨τ, X₁⟩ : Sigma α) ∉ U₀.vars := fun hc => ((hvars _).mp hc).2.1 rfl
  have hX₂not : (⟨τ, X₂⟩ : Sigma α) ∉ U₀.vars := fun hc => ((hvars _).mp hc).2.2 rfl
  -- Lemma 4.18's hypotheses
  have hsc : SoClosed (oneSubst X₂ (C τ X₂)) rc :=
    soClosed_oneSubst (hCsubst _ hX₂d).symm
  have hsol : (U₀.substRhs (oneSubst X₂ (C τ X₂))).Solves rc := by
    intro p hp
    rw [SoSys.rhs_substRhs, hrhs, subst_substSo hsc, hCsubst p ((hvars p).mp hp).1]
  have hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₂ (C τ X₂))).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars := by
    intro p hp y hy hc
    rw [SoSys.rhs_substRhs, hrhs] at hy
    obtain ⟨z, hz, hσ⟩ := eq_var_of_subst_eq_var hy
    have hzpar : (⟨p.1, z⟩ : Sigma α) ∈ xPars Γ := hCshape p ((hvars p).mp hp).1 z hz
    have hne : (⟨p.1, z⟩ : Sigma α) ≠ ⟨τ, X₂⟩ := fun hcc =>
      hwf.not_mem_xDed hzpar (hcc ▸ hX₂d)
    rw [oneSubst_of_ne X₂ (C τ X₂) z hne] at hσ
    obtain rfl : z = y := by simpa using hσ
    exact hwf.not_mem_xDed hzpar ((hvars _).mp hc).1
  have hMN : ∀ q ∈ (C τ X₁).varFinset,
      (⟨τ, (C τ X₂).subst rc⟩ : STerm S α) ∉ (rc q.1 q.2).subterms := by
    intro q hq hcon
    rw [hCsubst _ hX₂d] at hcon
    refine hnotsub ?_
    have h1 : (⟨q.1, rc q.1 q.2⟩ : STerm S α) ∈ ((C τ X₁).subst rc).subterms :=
      mem_subterms_of_mem_varFinset hq
    rw [hCsubst _ hX₁d] at h1
    exact Term.subterms_subset h1 hcon
  -- the assignment Lemma 4.18 builds, and the one the record asks for
  obtain ⟨lam1, hsol₁, hoff, hMeq, hNeq, hchange, hEqv, hmax₁, hvarinc⟩ :=
    SoSys.exists_solves_substRhs (X₀ := (⟨τ, X₂⟩ : Sigma α)) (M := C τ X₂) (N := C τ X₁)
      hsol hnv hMN
  have hlam1X₁ : lam1 τ X₁ = rc τ X₁ := hoff _ hX₁not
  have hNeq' : (C τ X₁).subst lam1 = rc τ X₁ := by rw [hNeq, hCsubst _ hX₁d]
  set lam : Subst S α α := compSo (oneSubst X₂ (Term.var X₁)) lam1 with hlamdef
  have hlamX₂ : lam τ X₂ = lam1 τ X₁ := by
    rw [hlamdef, compSo, oneSubst_self, Term.subst_var]
  have hlamne : ∀ p : Sigma α, p ≠ (⟨τ, X₂⟩ : Sigma α) → lam p.1 p.2 = lam1 p.1 p.2 := by
    intro p hp
    rw [hlamdef, compSo, oneSubst_of_ne X₂ (Term.var X₁) p.2 hp, Term.subst_var]
  -- the resolved recipe does not occur in the one kept
  have hX₂notC₁ : (⟨τ, X₂⟩ : Sigma α) ∉ (C τ X₁).varFinset := by
    intro hcon
    exact hMN _ hcon (by rw [hCsubst _ hX₂d]; exact Term.self_mem_subterms _)
  have hC₁lam : (C τ X₁).subst lam = rc τ X₁ := by
    rw [← hNeq']
    refine Term.subst_congr fun q hq => ?_
    exact hlamne q fun hc => hX₂notC₁ (hc ▸ hq)
  -- every constraint's recipe is its context read under the new assignment
  have hkey : ∀ p ∈ U₀.vars, lam p.1 p.2 = (C p.1 p.2).subst lam := by
    intro p hp
    have h1 : lam1 p.1 p.2 = ((C p.1 p.2).subst (oneSubst X₂ (C τ X₁))).subst lam1 := by
      have h2 := hsol₁ p hp
      rwa [SoSys.rhs_substRhs, hrhs] at h2
    rw [hlamne p fun hc => hX₂not (hc ▸ hp), h1, hlamdef, Term.subst_subst]
    refine Term.subst_congr fun q hq => ?_
    by_cases hqX₂ : q = (⟨τ, X₂⟩ : Sigma α)
    · rw [hqX₂, oneSubst_self, compSo, oneSubst_self, Term.subst_var, hNeq', hlam1X₁]
    · rw [oneSubst_of_ne _ _ _ hqX₂, Term.subst_var, compSo, oneSubst_of_ne _ _ _ hqX₂,
        Term.subst_var]
  -- the new assignment fixes the parameters
  have hrclam : RcOk lam Γ := by
    intro q hq
    have hqne : q ≠ (⟨τ, X₂⟩ : Sigma α) := fun hc => hwf.not_mem_xDed hq (hc ▸ hX₂d)
    rw [hlamne q hqne, hoff q fun hc => hwf.not_mem_xDed hq ((hvars q).mp hc).1]
    exact hrc q hq
  have hX₁₂ : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ := by
    intro hc
    obtain rfl : X₁ = X₂ := by simpa using hc
    exact hnotsub (Term.self_mem_subterms _)
  -- the constraint the step keeps holds under the new assignment, and so the other one does
  have hX₁ded : XDed (xFacts lam lv Γ) (rc τ X₁) (Val.isubst lv t) := by
    rw [← hC₁lam]
    exact hCded τ X₁ t hitX₁ lam hrclam
  have hded₂ : ∀ (υ : S.Srt) (Y : α υ) (s : Val S α ι υ), XItem.ded Y s ∈ Γ →
      XDed (xFacts lam lv Γ) (lam υ Y) (Val.isubst lv s) := by
    intro υ Y s hit
    have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    by_cases hY₂ : (⟨υ, Y⟩ : Sigma α) = ⟨τ, X₂⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hY₂
      obtain rfl : Y = X₂ := by simpa using hY₂
      obtain rfl : s = t := eq_of_ded_mem hwf hit hitX₂
      rw [hlamX₂, hlam1X₁]
      exact hX₁ded
    · by_cases hY₁ : (⟨υ, Y⟩ : Sigma α) = ⟨τ, X₁⟩
      · obtain rfl : υ = τ := congrArg Sigma.fst hY₁
        obtain rfl : Y = X₁ := by simpa using hY₁
        obtain rfl : s = t := eq_of_ded_mem hwf hit hitX₁
        rw [hlamne _ hY₂, hlam1X₁]
        exact hX₁ded
      · rw [hkey _ ((hvars _).mpr ⟨hYd, hY₁, hY₂⟩)]
        exact hCded υ Y s hit lam hrclam
  -- the new recipes are legal, by induction on the rank of the dependency
  have hrank : (U₀.substRhs (oneSubst X₂ (C τ X₁))).RankOk
      (U₀.substRhs (oneSubst X₂ (C τ X₁))).rank :=
    SoSys.rankOk_of_acyclic
      (SoSys.acyclic_substRhs (X₀ := (⟨τ, X₂⟩ : Sigma α)) (N := C τ X₁) hsol hnv hMN)
  have hlegrc : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc p.1 p.2) := fun p hp =>
    recipeIn_of_xSatBy hsat hp
  have hC₁leg : RecipeIn (xPars Γ ∪ xDed Γ) (C τ X₁) := hCleg _ hX₁d
  have hmain : ∀ p ∈ U₀.vars,
      (∀ q ∈ U₀.vars, (U₀.substRhs (oneSubst X₂ (C τ X₁))).rank q
            < (U₀.substRhs (oneSubst X₂ (C τ X₁))).rank p →
          RecipeIn (xPars Γ) (lam1 q.1 q.2)) →
      RecipeIn (xPars Γ) (lam1 p.1 p.2) := by
    intro p hp ih
    have hrhsleg : RecipeIn (xPars Γ ∪ xDed Γ)
        ((U₀.substRhs (oneSubst X₂ (C τ X₁))).rhs p.1 p.2) := by
      rw [SoSys.rhs_substRhs, hrhs]
      refine recipeIn_subst (hCleg p ((hvars p).mp hp).1).1 fun r hr => ?_
      by_cases hrX : r = (⟨τ, X₂⟩ : Sigma α)
      · rw [hrX, oneSubst_self]
        exact hC₁leg
      · rw [oneSubst_of_ne X₂ (C τ X₁) r.2 hrX]
        refine ⟨pubTerm_var _, fun q hq => ?_⟩
        obtain rfl : q = r := by simpa using hq
        exact (hCleg p ((hvars p).mp hp).1).2 hr
    rw [hsol₁ p hp]
    refine recipeIn_subst hrhsleg.1 fun q hq => ?_
    by_cases hqv : q ∈ U₀.vars
    · exact ih q hqv (hrank p hp q hq hqv)
    · rcases hrhsleg.2 hq with hqp | hqd
      · rw [hoff q hqv, hrc q hqp]
        refine ⟨pubTerm_var _, fun r hr => ?_⟩
        obtain rfl : r = q := by simpa using hr
        exact hqp
      · rw [hoff q hqv]
        exact hlegrc q hqd
  have hall : ∀ n : ℕ, ∀ p ∈ U₀.vars,
      (U₀.substRhs (oneSubst X₂ (C τ X₁))).rank p ≤ n → RecipeIn (xPars Γ) (lam1 p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      intro p hp hrk
      exact hmain p hp fun q hq hlt => absurd (lt_of_lt_of_le hlt hrk) (Nat.not_lt_zero _)
    | succ n ih =>
      intro p hp hrk
      exact hmain p hp fun q hq hlt => ih q hq (by omega)
  have hleglam : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (lam p.1 p.2) := by
    intro p hp
    by_cases hp₂ : p = (⟨τ, X₂⟩ : Sigma α)
    · rw [hp₂, hlamX₂, hlam1X₁]
      exact hlegrc _ hX₁d
    · rw [hlamne p hp₂]
      by_cases hp₁ : p = (⟨τ, X₁⟩ : Sigma α)
      · rw [hp₁, hlam1X₁]
        exact hlegrc _ hX₁d
      · exact hall _ p ((hvars p).mpr ⟨hp, hp₁, hp₂⟩) le_rfl
  -- and ask for no more parameters than the old ones
  have hmaxinput : maxpar Γ ((C τ X₁).subst rc) ≤ maxpar Γ ((C τ X₂).subst rc) := by
    rw [hCsubst _ hX₁d, hCsubst _ hX₂d]
    exact hmaxle
  have hmaxlam : ∀ p ∈ xDed Γ, maxpar Γ (lam p.1 p.2) ≤ maxpar Γ (rc p.1 p.2) := by
    intro p hp
    by_cases hp₂ : p = (⟨τ, X₂⟩ : Sigma α)
    · rw [hp₂, hlamX₂, hlam1X₁]
      exact hmaxle
    · rw [hlamne p hp₂]
      exact hmax₁ hmaxinput p
  -- so the whole system is satisfied, once the records are patched
  obtain ⟨rc₂, hnorec, hrec, hrcok₂, hsat₂⟩ :=
    exists_xSatBy_of_constraints hwf hsat hrclam hded₂ hleglam hmaxlam
  have hrc₂eq : rc₂ τ X₂ = rc₂ τ X₁ := by
    rw [hnorec τ X₂ fun M => not_solSo_of_ded_mem hwf hitX₂,
      hnorec τ X₁ fun M => not_solSo_of_ded_mem hwf hitX₁, hlamX₂, hlamne _ hX₁₂]
  -- and the parameters are those of the system the step started from
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  have hparsΓ' : xPars (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) = xPars Γ := by
    rw [xPars_substSo, hdec, hassoc, hassoc,
      xPars_eq_of_par_none (it := (XItem.solSo X₂ (Term.var X₁) : XItem S α ι)) rfl,
      xPars_eq_of_par_none (it := (XItem.ded X₂ t : XItem S α ι)) rfl]
  refine ⟨rc₂, fun q hq => hrcok₂ q (by rw [← hparsΓ']; exact hq), ?_⟩
  exact XSatBy.coalesce hrc₂eq (hdec ▸ hsat₂)

end Main

end Procedure
