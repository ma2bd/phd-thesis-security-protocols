import Procedure.Discard
import Procedure.LinkStep

/-!
# §4.4's `Coalesce`: the assignment rebuilt

`Coalesce` resolves one of two constraints on the same value to the other, keeping the one of
smaller arity: `X₂ := X₁`. The assignment has to follow, since nothing says `X₁λ = X₂λ`; the thesis
builds `λ'` by a case analysis on the two recipes, and in each case by `lem:so_unif` — read the
*other* constraints as a system of second-order equations in which `X₂` occurs (a rule of `Φ` may
name it), and replace `X₂` by `X₁`'s own recipe.

This file carries out the case where `maxpar(X₁λ) ≤ maxpar(X₂λ)` and `X₂λ` is not a subterm of
`X₁λ` — the thesis' case 2, whose two inputs are the hypotheses here. The case `X₁λ = X₂λ` needs
no construction (`XSatBy.coalesce` applies to `λ` itself), and the third case is this one with the
roles of the two recipes exchanged.

The machinery is `Procedure/Discard.lean`'s: the contexts a derivation is
(`Procedure/Witness.lean`), `lem:so_unif`, and `exists_xSatBy_of_constraints` to read the
constraints' conditions back as satisfaction of the whole system.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section SoSys

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The constraints of a system, read as a system of second-order equations.** The variables the
system constrains, less two — the pair `Coalesce` acts on, which `lem:so_unif` needs outside the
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
      (XTotStratSys Γ → ∀ p ∈ xDed Γ, XTotStrat Γ (C p.1 p.2)) ∧
      (∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ), XItem.ded x s ∈ Γ →
        ∀ rc' : Subst S α α, RcOk rc' Γ →
          XDed (xFacts rc' lv Γ) ((C τ x).subst rc') (Val.isubst lv s)) := by
  classical
  have key : ∀ (τ : S.Srt) (x : α τ), ∃ C : Term S α τ,
      (⟨τ, x⟩ : Sigma α) ∈ xDed Γ →
        C.subst rc = rc τ x ∧
        (∀ y : α τ, C = Term.var y → (⟨τ, y⟩ : Sigma α) ∈ xPars Γ) ∧
        RecipeIn (xPars Γ ∪ xDed Γ) C ∧
        (XTotStratSys Γ → XTotStrat Γ C) ∧
        ∀ s : Val S α ι τ, XItem.ded x s ∈ Γ → ∀ rc' : Subst S α α, RcOk rc' Γ →
          XDed (xFacts rc' lv Γ) (C.subst rc') (Val.isubst lv s) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xDed Γ
    · obtain ⟨it, hit, hd⟩ := List.mem_map.mp hx
      obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
      obtain ⟨C, hC1, hC2, hC3, hCt, hC4⟩ :=
        exists_ctx_of_xDed' hwf hstrat hrc (xDed_of_xSatBy hsat hit)
      refine ⟨C, fun _ => ⟨hC1, hC2, hC3, fun htot => xTotStrat_of_forall (hCt
        fun ν M t hrule q hq => dedLevel_lt_of_totStrat (xTotStrat_of_xRule htot hrule) hq),
        fun s' hs' rc' hrc' => ?_⟩⟩
      obtain rfl : s' = s := eq_of_ded_mem hwf hs' hit
      exact hC4 rc' hrc'
    · exact ⟨Term.var x, fun hc => absurd hc hx⟩
  choose C hC using key
  refine ⟨⟨(xDedList Γ).filter fun p => decide (p ≠ ⟨τ₀, Y₁⟩ ∧ p ≠ ⟨τ₀, Y₂⟩), C⟩,
    C, fun p => ?_, rfl, fun p hp => (hC p.1 p.2 hp).1, fun p hp => (hC p.1 p.2 hp).2.1,
    fun p hp => (hC p.1 p.2 hp).2.2.1, fun htot p hp => (hC p.1 p.2 hp).2.2.2.1 htot,
    fun τ x s hit rc' hrc' => ?_⟩
  · rw [List.mem_filter, mem_xDedList, decide_eq_true_eq]
  · exact (hC τ x (List.mem_map.mpr ⟨_, hit, rfl⟩)).2.2.2.2 s hit rc' hrc'

/-- **The same, with one right-hand side given.** The two `Context` rules do not read the designated
constraint's context off its own derivation: the step's premise names it — the public context with
the redex at a position, abstracted at a fresh variable `W` (the thesis' `C₀[W]_p`) — and it is that
context the system must carry, `W` being the variable `lem:so_unif` then substitutes at. So the
system is `exists_soSys_coalesce`'s, overridden at that one constraint; nothing is excluded from its
variables, the hole being fresh. -/
theorem exists_soSys_override {Γ : XSystem S α ι} {τ₀ : S.Srt} {X₀ : α τ₀} {W : Sigma α}
    (A : Term S α τ₀) (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hWd : W ∉ xDed Γ) :
    ∃ (U₀ : SoSys S α) (C : Subst S α α), (∀ p : Sigma α, p ∈ U₀.vars ↔ p ∈ xDed Γ) ∧
      U₀.rhs = C ∧ C τ₀ X₀ = A ∧
      (∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → (C p.1 p.2).subst rc = rc p.1 p.2) ∧
      (∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → ∀ y : α p.1, C p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∈ xPars Γ) ∧
      (∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → RecipeIn (xPars Γ ∪ xDed Γ) (C p.1 p.2)) ∧
      (XTotStratSys Γ →
        ∀ p ∈ xDed Γ, p ≠ (⟨τ₀, X₀⟩ : Sigma α) → XTotStrat Γ (C p.1 p.2)) ∧
      ∀ (τ : S.Srt) (x : α τ) (s : Val S α ι τ), XItem.ded x s ∈ Γ →
        (⟨τ, x⟩ : Sigma α) ≠ ⟨τ₀, X₀⟩ → ∀ rc' : Subst S α α, RcOk rc' Γ →
          XDed (xFacts rc' lv Γ) ((C τ x).subst rc') (Val.isubst lv s) := by
  obtain ⟨U₀, C, hvars, hrhs, hCsubst, hCshape, hCleg, hCtot, hCded⟩ :=
    exists_soSys_coalesce (τ₀ := W.1) (Y₁ := W.2) (Y₂ := W.2) hwf hstrat hrc hsat
  have hne : ∀ p : Sigma α, p ∈ xDed Γ → p ≠ W := fun p hp hc => hWd (hc ▸ hp)
  refine ⟨⟨U₀.vars, updT C X₀ A⟩, updT C X₀ A, fun p => ?_, rfl, updT_self C X₀ A,
    fun p hp hpX => ?_, fun p hp hpX => ?_, fun p hp hpX => ?_, fun htot p hp hpX => ?_,
    fun τ x s hit hxX rc' hrc' => ?_⟩
  · rw [hvars p]
    exact ⟨fun h => h.1, fun h => ⟨h, hne p h, hne p h⟩⟩
  · rw [updT_of_ne C X₀ A p.2 hpX]
    exact hCsubst p hp
  · rw [updT_of_ne C X₀ A p.2 hpX]
    exact hCshape p hp
  · rw [updT_of_ne C X₀ A p.2 hpX]
    exact hCleg p hp
  · rw [updT_of_ne C X₀ A p.2 hpX]
    exact hCtot htot p hp
  · rw [updT_of_ne C X₀ A x hxX]
    exact hCded τ x s hit rc' hrc'

end SoSys

section Cases

variable [DecidableEq (Sigma α)]

/-- **The thesis' three cases are exhaustive.** Either the two recipes are the same, or one of them
needs no more parameters than the other and does not hold it — which is what the construction asks:
if it did hold it, it would be a *proper* subterm, and then it is the other one that needs no more
parameters and cannot hold it, by size. -/
theorem coalesce_cases (Γ : XSystem S α ι) {τ : S.Srt} (a b : Term S α τ) :
    a = b ∨ (maxpar Γ a ≤ maxpar Γ b ∧ (⟨τ, b⟩ : STerm S α) ∉ a.subterms) ∨
      (maxpar Γ b ≤ maxpar Γ a ∧ (⟨τ, a⟩ : STerm S α) ∉ b.subterms) := by
  classical
  by_cases hab : a = b
  · exact Or.inl hab
  by_cases hba : (⟨τ, b⟩ : STerm S α) ∈ a.subterms
  · refine Or.inr (Or.inr ⟨maxpar_le_of_mem_subterms hba, fun hc => ?_⟩)
    have h1 : b.size < a.size := by
      rcases eq_or_isProperSubterm_of_mem_subterms hba with heq | h
      · exact absurd (by simpa using heq : b = a).symm hab
      · exact Term.size_lt_of_isProperSubterm h
    have h2 : a.size ≤ b.size := Term.size_le_of_mem_subterms hc
    omega
  · by_cases hmax : maxpar Γ a ≤ maxpar Γ b
    · exact Or.inr (Or.inl ⟨hmax, hba⟩)
    · exact Or.inr (Or.inr ⟨by omega, fun hc => hmax (maxpar_le_of_mem_subterms hc)⟩)

end Cases

/-! ## The levels the step leaves alone -/

section Arities

variable [DecidableEq (Sigma α)]

/-- **And the arity of every constraint but the one it resolves is the same**, which is the sharp
form `xLevelsOk_coalesce` weakens: the step replaces one item by a record, which neither publishes
nor constrains. -/
theorem dedLevel_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {p : Sigma α} (hp : p ≠ (⟨τ, X₂⟩ : Sigma α)) :
    dedLevel (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) p
      = dedLevel (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) p := by
  set A : XSystem S α ι := Γ₁ ++ XItem.ded X₁ t :: Γ₂ with hA
  have hold : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = A ++ XItem.ded X₂ t :: Γ₃ := by simp [hA]
  have hnew : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = A ++ [XItem.solSo X₂ (Term.var X₁)] ++ Γ₃ := by simp [hA]
  rw [dedLevel_forall₂ (forall₂_substSo _ _) p, hnew, hold]
  refine dedLevel_replace_block (it := XItem.ded X₂ t) rfl
    (by simpa [XItem.dedVar] using fun hc => hp hc.symm) fun jt hjt => ?_
  obtain rfl : jt = XItem.solSo (ι := ι) X₂ (Term.var X₁) := by simpa using hjt
  exact ⟨rfl, by simp [XItem.dedVar]⟩

end Arities

section Levels

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The levels `Coalesce` leaves alone**, which is the `hlev` hypothesis of its lemma: the
constraint it resolves becomes a record, which publishes nothing and introduces nothing, so no
parameter moves and the only arity that changes is that variable's own — and it has none in the new
system. -/
theorem xLevelsOk_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XLevelsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  classical
  set A : XSystem S α ι := Γ₁ ++ XItem.ded X₁ t :: Γ₂ with hA
  have hold : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = A ++ XItem.ded X₂ t :: Γ₃ := by simp [hA]
  have hnew : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = A ++ [XItem.solSo X₂ (Term.var X₁)] ++ Γ₃ := by simp [hA]
  have hpar : ∀ jt ∈ [XItem.solSo (ι := ι) X₂ (Term.var X₁)], XItem.par jt = none := by
    intro jt hjt
    obtain rfl : jt = XItem.solSo X₂ (Term.var X₁) := by simpa using hjt
    rfl
  refine ⟨fun q => ?_, fun p hp hp' => ?_⟩
  · rw [parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) (forall₂_substSo _ _)) q, hnew,
      hold, parLevel_replace_block (it := XItem.ded X₂ t) rfl hpar q]
  rw [dedLevel_forall₂ (forall₂_substSo _ _) p, hnew, hold]
  by_cases hpX : p = (⟨τ, X₂⟩ : Sigma α)
  · subst hpX
    refine absurd hp' ?_
    rw [xDed_substSo, hnew, xDed_append, xDed_append]
    intro hc
    obtain ⟨h1, h2⟩ :=
      not_mem_xDed_of_dedVar (Γ₁ := A) (it := XItem.ded X₂ t) (hold ▸ hwf) rfl
    rcases hc with (hc | hc) | hc
    · exact h1 hc
    · obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
      obtain rfl : jt = XItem.solSo X₂ (Term.var X₁) := by simpa using hjt
      exact absurd hdv (by simp [XItem.dedVar])
    · exact h2 hc
  · refine dedLevel_replace_block (it := XItem.ded X₂ t) rfl
      (by simpa [XItem.dedVar] using fun hc => hpX hc.symm) fun jt hjt => ?_
    obtain rfl : jt = XItem.solSo X₂ (Term.var X₁) := by simpa using hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩


/-- **And the record it applies is legal at the arities**, read at the same shape: this is
`xRecordOk_coalesce` with the two constraints' positions written as the rule writes them. It is what
gives the equations a phase carries their total stratification at the system the step leaves
(`xTotStratEqn_subst`). -/
theorem xRecordOk_coalesce' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XRecordOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      (oneSubst X₂ (Term.var X₁)) := by
  have hlev := xLevelsOk_coalesce (ι := ι) (X₁ := X₁) (X₂ := X₂) (t := t) hwf
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  rw [hassoc (XItem.ded X₂ t)] at hwf
  rw [hassoc (XItem.ded X₂ t), hassoc (XItem.solSo X₂ (Term.var X₁))] at hlev
  rw [hassoc (XItem.ded X₂ t), hassoc (XItem.solSo X₂ (Term.var X₁))]
  exact xRecordOk_coalesce hwf hlev

/-- **And so is the excused form of `prop:total_strat_regles` that the step carries**, at the same
shape: this is `xTotStratBut_coalesce` with the two constraints' positions written as the rule
writes them, which is how the dispatch of the three lemmas hands the step in. -/
theorem xTotStratBut_coalesce' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hwf' : XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (htot : XTotStratBut (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) e) :
    XTotStratBut (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      (eSubst (oneSubst X₂ (Term.var X₁)) e) := by
  have hlev := xLevelsOk_coalesce (ι := ι) (X₁ := X₁) (X₂ := X₂) (t := t) hwf
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  rw [hassoc (XItem.ded X₂ t)] at hwf htot
  rw [hassoc (XItem.ded X₂ t), hassoc (XItem.solSo X₂ (Term.var X₁))] at hlev
  rw [hassoc (XItem.solSo X₂ (Term.var X₁))] at hwf' ⊢
  exact xTotStratBut_coalesce hwf hwf' hlev htot

/-- **And so is what the phase carries about the excused rule itself**, at the same shape: the
record's own reading of `cor:appl_relate`'s second conclusion (`xAwayOk_of_record`), with the
re-association `xPrecOf_xVnps_coalesce` is stated up to. -/
theorem xAwayOk_coalesce' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hwf' : XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (haway : XAwayOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) e) :
    XAwayOk (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      (eSubst (oneSubst X₂ (Term.var X₁)) e) := by
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  have hprec := xPrecOf_xVnps_coalesce (A := Γ₁ ++ XItem.ded X₁ t :: Γ₂)
    (by rw [← hassoc]; exact hwf) (by rw [← hassoc]; exact hwf')
  rw [← hassoc (XItem.ded X₂ t), ← hassoc (XItem.solSo X₂ (Term.var X₁))] at hprec
  exact xAwayOk_of_record (xLevelsOk_coalesce hwf) (xRecordOk_coalesce' hwf) hprec haway

/-- **A constraint the step leaves is one the old system had, and not the one it resolved.** -/
theorem mem_xDed_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    {p : Sigma α} (hp : p ∈ xDed (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :
    p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) ∧
      p ≠ (⟨τ, X₂⟩ : Sigma α) := by
  set A : XSystem S α ι := Γ₁ ++ XItem.ded X₁ t :: Γ₂ with hA
  have hold : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = A ++ XItem.ded X₂ t :: Γ₃ := by simp [hA]
  have hnew : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = A ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp [hA]
  rw [xDed_substSo, hnew, xDed_eq_of_dedVar_none (it := XItem.solSo X₂ (Term.var X₁)) rfl] at hp
  obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar (Γ₁ := A) (it := XItem.ded X₂ t) (hold ▸ hwf) rfl
  rw [xDed_append] at hp
  refine ⟨?_, ?_⟩
  · rw [hold, xDed_append]
    rcases hp with hc | hc
    · exact Or.inl hc
    · exact Or.inr (List.mem_cons_of_mem _ hc)
  · rintro rfl
    exact hp.elim h1 h2

end Levels

/-! ## The assignment the step leaves -/

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The construction both cases of the thesis' proof use**: the recipe of one of the two
constraints — `Xa`'s, the one that needs *more* parameters and does not sit inside the other — is
replaced by the other's, and the remaining constraints follow it by `lem:so_unif`. The assignment it
builds identifies the two recipes, which is what the record `X₂ := X₁` asks. -/
theorem exists_xSatBy_replace_recipe {Γ : XSystem S α ι} {τ : S.Srt} {Xa Xb : α τ}
    {t : Val S α ι τ} (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hita : XItem.ded Xa t ∈ Γ) (hitb : XItem.ded Xb t ∈ Γ)
    (hmaxle : maxpar Γ (rc τ Xb) ≤ maxpar Γ (rc τ Xa))
    (hnotsub : (⟨τ, rc τ Xa⟩ : STerm S α) ∉ (rc τ Xb).subterms)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ rc' : Subst S α α, RcOk rc' Γ ∧ XSatBy E R false rc' lv Γ ∧ rc' τ Xa = rc' τ Xb ∧
      (∀ p : Sigma α, XEqv ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι)
        (rc' p.1 p.2) (rc p.1 p.2)) ∧
      (∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) ∧
      (∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        (⟨τ, rc τ Xa⟩ : STerm S α) ∈ (rc p.1 p.2).subterms) ∧
      (∀ p ∈ xDed Γ, ↑(rc' p.1 p.2).varFinset ⊆ xPars Γ) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs → SoAvoids rc' Zs := by
  classical
  have hXad : (⟨τ, Xa⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hita, rfl⟩
  have hXbd : (⟨τ, Xb⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hitb, rfl⟩
  -- the constraints as a system of equations, the two of the step left out
  obtain ⟨U₀, C, hvars, hrhs, hCsubst, hCshape, hCleg, -, hCded⟩ :=
    exists_soSys_coalesce (Y₁ := Xa) (Y₂ := Xb) hwf hstrat hrc hsat
  have hXanot : (⟨τ, Xa⟩ : Sigma α) ∉ U₀.vars := fun hc => ((hvars _).mp hc).2.1 rfl
  have hXbnot : (⟨τ, Xb⟩ : Sigma α) ∉ U₀.vars := fun hc => ((hvars _).mp hc).2.2 rfl
  -- `lem:so_unif`'s hypotheses
  have hsc : SoClosed (oneSubst Xa (C τ Xa)) rc := soClosed_oneSubst (hCsubst _ hXad).symm
  have hsol : (U₀.substRhs (oneSubst Xa (C τ Xa))).Solves rc := by
    intro p hp
    rw [SoSys.rhs_substRhs, hrhs, subst_substSo hsc, hCsubst p ((hvars p).mp hp).1]
  have hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst Xa (C τ Xa))).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars := by
    intro p hp y hy hc
    rw [SoSys.rhs_substRhs, hrhs] at hy
    obtain ⟨z, hz, hσ⟩ := eq_var_of_subst_eq_var hy
    have hzpar : (⟨p.1, z⟩ : Sigma α) ∈ xPars Γ := hCshape p ((hvars p).mp hp).1 z hz
    have hne : (⟨p.1, z⟩ : Sigma α) ≠ ⟨τ, Xa⟩ := fun hcc =>
      hwf.not_mem_xDed hzpar (hcc ▸ hXad)
    rw [oneSubst_of_ne Xa (C τ Xa) z hne] at hσ
    obtain rfl : z = y := by simpa using hσ
    exact hwf.not_mem_xDed hzpar ((hvars _).mp hc).1
  have hMN : ∀ q ∈ (C τ Xb).varFinset,
      (⟨τ, (C τ Xa).subst rc⟩ : STerm S α) ∉ (rc q.1 q.2).subterms := by
    intro q hq hcon
    rw [hCsubst _ hXad] at hcon
    refine hnotsub ?_
    have h1 : (⟨q.1, rc q.1 q.2⟩ : STerm S α) ∈ ((C τ Xb).subst rc).subterms :=
      mem_subterms_of_mem_varFinset hq
    rw [hCsubst _ hXbd] at h1
    exact Term.subterms_subset h1 hcon
  -- the assignment `lem:so_unif` builds, read through the record
  obtain ⟨lam1, hsol₁, hoff, hMeq, hNeq, hchange, hEqv, hmax₁, hvarinc⟩ :=
    SoSys.exists_solves_substRhs (X₀ := (⟨τ, Xa⟩ : Sigma α)) (M := C τ Xa) (N := C τ Xb)
      hsol hnv hMN
  have hNeq' : (C τ Xb).subst lam1 = rc τ Xb := by rw [hNeq, hCsubst _ hXbd]
  set lam : Subst S α α := compSo (oneSubst Xa (C τ Xb)) lam1 with hlamdef
  have hlamXa : lam τ Xa = rc τ Xb := by
    rw [hlamdef, compSo, oneSubst_self, hNeq']
  have hlamne : ∀ p : Sigma α, p ≠ (⟨τ, Xa⟩ : Sigma α) → lam p.1 p.2 = lam1 p.1 p.2 := by
    intro p hp
    rw [hlamdef, compSo, oneSubst_of_ne Xa (C τ Xb) p.2 hp, Term.subst_var]
  have hlamXb : lam τ Xb = rc τ Xb := by
    have hne : (⟨τ, Xb⟩ : Sigma α) ≠ ⟨τ, Xa⟩ := by
      intro hc
      obtain rfl : Xb = Xa := by simpa using hc
      exact hnotsub (Term.self_mem_subterms _)
    rw [hlamne _ hne, hoff _ hXbnot]
  -- every constraint's recipe is its context read under the new assignment
  have hkey : ∀ p ∈ U₀.vars, lam p.1 p.2 = (C p.1 p.2).subst lam := by
    intro p hp
    have h1 : lam1 p.1 p.2 = ((C p.1 p.2).subst (oneSubst Xa (C τ Xb))).subst lam1 := by
      have h2 := hsol₁ p hp
      rwa [SoSys.rhs_substRhs, hrhs] at h2
    rw [hlamne p fun hc => hXanot (hc ▸ hp), h1, hlamdef, Term.subst_subst]
    rfl
  -- the replaced recipe does not occur in the one that replaces it
  have hXanotCb : (⟨τ, Xa⟩ : Sigma α) ∉ (C τ Xb).varFinset := by
    intro hcon
    exact hMN _ hcon (by rw [hCsubst _ hXad]; exact Term.self_mem_subterms _)
  have hCblam : (C τ Xb).subst lam = rc τ Xb := by
    rw [← hNeq']
    exact Term.subst_congr fun q hq => hlamne q fun hc => hXanotCb (hc ▸ hq)
  -- the new assignment fixes the parameters
  have hrclam : RcOk lam Γ := by
    intro q hq
    have hqne : q ≠ (⟨τ, Xa⟩ : Sigma α) := fun hc => hwf.not_mem_xDed hq (hc ▸ hXad)
    rw [hlamne q hqne, hoff q fun hc => hwf.not_mem_xDed hq ((hvars q).mp hc).1]
    exact hrc q hq
  -- the constraint whose recipe is kept holds, and so the other one does
  have hXbded : XDed (xFacts lam lv Γ) (rc τ Xb) (Val.isubst lv t) := by
    rw [← hCblam]
    exact hCded τ Xb t hitb lam hrclam
  have hded₂ : ∀ (υ : S.Srt) (Y : α υ) (s : Val S α ι υ), XItem.ded Y s ∈ Γ →
      XDed (xFacts lam lv Γ) (lam υ Y) (Val.isubst lv s) := by
    intro υ Y s hit
    have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    by_cases hYa : (⟨υ, Y⟩ : Sigma α) = ⟨τ, Xa⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hYa
      obtain rfl : Y = Xa := by simpa using hYa
      obtain rfl : s = t := eq_of_ded_mem hwf hit hita
      rw [hlamXa]
      exact hXbded
    · by_cases hYb : (⟨υ, Y⟩ : Sigma α) = ⟨τ, Xb⟩
      · obtain rfl : υ = τ := congrArg Sigma.fst hYb
        obtain rfl : Y = Xb := by simpa using hYb
        obtain rfl : s = t := eq_of_ded_mem hwf hit hitb
        rw [hlamXb]
        exact hXbded
      · rw [hkey _ ((hvars _).mpr ⟨hYd, hYa, hYb⟩)]
        exact hCded υ Y s hit lam hrclam
  -- the new recipes are legal, by induction on the rank of the dependency
  have hrank : (U₀.substRhs (oneSubst Xa (C τ Xb))).RankOk
      (U₀.substRhs (oneSubst Xa (C τ Xb))).rank :=
    SoSys.rankOk_of_acyclic
      (SoSys.acyclic_substRhs (X₀ := (⟨τ, Xa⟩ : Sigma α)) (N := C τ Xb) hsol hnv hMN)
  have hlegrc : ∀ p ∈ xDed Γ, RecipeIn (xPars Γ) (rc p.1 p.2) := fun p hp =>
    recipeIn_of_xSatBy hsat hp
  have hCbleg : RecipeIn (xPars Γ ∪ xDed Γ) (C τ Xb) := hCleg _ hXbd
  have hmain : ∀ p ∈ U₀.vars,
      (∀ q ∈ U₀.vars, (U₀.substRhs (oneSubst Xa (C τ Xb))).rank q
            < (U₀.substRhs (oneSubst Xa (C τ Xb))).rank p →
          RecipeIn (xPars Γ) (lam1 q.1 q.2)) →
      RecipeIn (xPars Γ) (lam1 p.1 p.2) := by
    intro p hp ih
    have hrhsleg : RecipeIn (xPars Γ ∪ xDed Γ)
        ((U₀.substRhs (oneSubst Xa (C τ Xb))).rhs p.1 p.2) := by
      rw [SoSys.rhs_substRhs, hrhs]
      refine recipeIn_subst (hCleg p ((hvars p).mp hp).1).1 fun r hr => ?_
      by_cases hrX : r = (⟨τ, Xa⟩ : Sigma α)
      · rw [hrX, oneSubst_self]
        exact hCbleg
      · rw [oneSubst_of_ne Xa (C τ Xb) r.2 hrX]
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
      (U₀.substRhs (oneSubst Xa (C τ Xb))).rank p ≤ n → RecipeIn (xPars Γ) (lam1 p.1 p.2) := by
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
    by_cases hpa : p = (⟨τ, Xa⟩ : Sigma α)
    · rw [hpa, hlamXa]
      exact hlegrc _ hXbd
    · rw [hlamne p hpa]
      by_cases hpb : p = (⟨τ, Xb⟩ : Sigma α)
      · rw [hpb, hoff _ hXbnot]
        exact hlegrc _ hXbd
      · exact hall _ p ((hvars p).mpr ⟨hp, hpa, hpb⟩) le_rfl
  -- and ask for no more parameters than the old ones
  have hmaxinput : maxpar Γ ((C τ Xb).subst rc) ≤ maxpar Γ ((C τ Xa).subst rc) := by
    rw [hCsubst _ hXbd, hCsubst _ hXad]
    exact hmaxle
  have hmaxlam : ∀ p ∈ xDed Γ, maxpar Γ (lam p.1 p.2) ≤ maxpar Γ (rc p.1 p.2) := by
    intro p hp
    by_cases hpa : p = (⟨τ, Xa⟩ : Sigma α)
    · rw [hpa, hlamXa]
      exact hmaxle
    · rw [hlamne p hpa]
      exact hmax₁ hmaxinput p
  -- so the whole system is satisfied, once the records are patched
  obtain ⟨rc₂, hnorec, hrec, hrcok₂, hsat₂⟩ :=
    exists_xSatBy_of_constraints hwf hsat hrclam hded₂ hleglam hmaxlam
  -- what the measure comparison reads off the construction: the equation between the two recipes
  have hstep : XEqv ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι) (rc τ Xa) (rc τ Xb) := by
    have h := XEqv.step (Γ := ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι)) (Zs := [])
      (M := rc τ Xa) (N := rc τ Xb) (List.mem_singleton_self _) Term.idSubst fun υ y _ => rfl
    rwa [Term.subst_id, Term.subst_id] at h
  have hinput : XEqv ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι)
      ((C τ Xa).subst rc) ((C τ Xb).subst rc) := by
    rw [hCsubst _ hXad, hCsubst _ hXbd]
    exact hstep
  have hEqvlam : ∀ p : Sigma α, XEqv ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι)
      (lam p.1 p.2) (rc p.1 p.2) := by
    intro p
    by_cases hpa : p = (⟨τ, Xa⟩ : Sigma α)
    · rw [hpa, hlamXa]
      exact hstep.symm
    · rw [hlamne p hpa]
      exact hEqv hinput p
  have hmaxlamall : ∀ p : Sigma α, maxpar Γ (lam p.1 p.2) ≤ maxpar Γ (rc p.1 p.2) := by
    intro p
    by_cases hpa : p = (⟨τ, Xa⟩ : Sigma α)
    · rw [hpa, hlamXa]
      exact hmaxle
    · rw [hlamne p hpa]
      exact hmax₁ hmaxinput p
  have hchangelam : ∀ p : Sigma α, lam p.1 p.2 ≠ rc p.1 p.2 →
      (⟨τ, rc τ Xa⟩ : STerm S α) ∈ (rc p.1 p.2).subterms := by
    intro p hne
    by_cases hpa : p = (⟨τ, Xa⟩ : Sigma α)
    · rw [hpa]
      exact Term.self_mem_subterms _
    · rw [hlamne p hpa] at hne
      have h := hchange p hne
      rwa [hCsubst _ hXad] at h
  -- off the constraints, the assignment is the old one
  have hlamoff : ∀ p : Sigma α, p ∉ xDed Γ → lam p.1 p.2 = rc p.1 p.2 := by
    intro p hp
    rw [hlamne p fun hc => hp (hc ▸ hXad), hoff p fun hc => hp ((hvars p).mp hc).1]
  refine ⟨rc₂, hrcok₂, hsat₂, ?_, fun p => ?_, fun p => ?_, fun p hne => ?_, fun p hp => ?_, ?_⟩
  · rw [hnorec τ Xa fun M => not_solSo_of_ded_mem hwf hita,
      hnorec τ Xb fun M => not_solSo_of_ded_mem hwf hitb, hlamXa, hlamXb]
  · by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ Γ
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM]
      exact XEqv.subst_congr_of_vars fun q _ => hEqvlam q
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩]
      exact hEqvlam p
  · by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ Γ
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM]
      exact maxpar_subst_le_subst fun q _ => hmaxlamall q
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩]
      exact hmaxlamall p
  · by_cases hres : ∃ M : Term S α p.1, XItem.solSo p.2 M ∈ Γ
    · obtain ⟨M, hM⟩ := hres
      rw [hrec p.1 p.2 M hM, eq_subst_of_solSo_mem hsat hM] at hne
      rw [eq_subst_of_solSo_mem hsat hM]
      have hex : ∃ q ∈ M.varFinset, lam q.1 q.2 ≠ rc q.1 q.2 := by
        by_contra hc
        push Not at hc
        exact hne (Term.subst_congr hc)
      obtain ⟨q, hq, hqne⟩ := hex
      exact Term.subterms_subset (mem_subterms_of_mem_varFinset (σ := rc) hq) (hchangelam q hqne)
    · rw [hnorec p.1 p.2 fun M hM => hres ⟨M, hM⟩] at hne
      exact hchangelam p hne
  · -- the new recipes of the constraints read the parameters only
    obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
    obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
    rw [hnorec p.1 p.2 fun M => not_solSo_of_ded_mem hwf hit]
    exact (hleglam p hp).2
  · -- and they avoid the variables the equations bind, as the old ones did
    intro Zs υ A B hit hav
    have hnotZ : ∀ q : Sigma α, q ∈ xPars Γ → q ∉ Zs := fun q hq hc =>
      (not_mem_of_mem_binders hwf hit hc).1 hq
    refine ⟨fun q hq => ?_, fun υ' y hy r hr => ?_⟩
    · obtain ⟨hqp, hqd, hqs⟩ := not_mem_of_mem_binders hwf hit hq
      rw [hnorec q.1 q.2 hqs, hlamoff q hqd]
      exact hav.1 q hq
    · -- the image of a variable outside the binders mentions none of them
      by_cases hres : ∃ M : Term S α υ', XItem.solSo y M ∈ Γ
      · obtain ⟨M, hM⟩ := hres
        rw [hrec υ' y M hM, Term.varFinset_subst, Finset.mem_biUnion] at hr
        obtain ⟨q, hqM, hr⟩ := hr
        rcases varFinset_subset_of_solSo_mem hwf hM (Finset.mem_coe.mpr hqM) with hq | hq
        · rw [hlamoff q fun hc => hwf.not_mem_xDed hq hc, hrc q hq, Term.varFinset_var,
            Finset.mem_singleton] at hr
          exact hnotZ r (hr ▸ hq)
        · exact hnotZ r ((hleglam q hq).2 (Finset.mem_coe.mpr hr))
      · rw [hnorec υ' y fun M hM => hres ⟨M, hM⟩] at hr
        by_cases hyd : (⟨υ', y⟩ : Sigma α) ∈ xDed Γ
        · exact hnotZ r ((hleglam _ hyd).2 (Finset.mem_coe.mpr hr))
        · rw [hlamoff ⟨υ', y⟩ hyd] at hr
          exact hav.2 υ' y hy r hr

/-- **The assignment survives a `Coalesce` step.** The thesis' case analysis is complete: either the
two recipes already agree, and the assignment does not move, or one of them is replaced by the other
(`exists_xSatBy_replace_recipe`), the cases being exhaustive by `coalesce_cases`. -/
theorem exists_xSatBy_coalesce {Γ Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ rc' : Subst S α α,
      RcOk rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) ∧
      XSatBy E R false rc' lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hitX₁ : XItem.ded X₁ t ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ := by
    rw [hdec]
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_right _ (List.mem_cons_self ..)
  -- the parameters of the system the step produces are those of the one it started from
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  have hparsΓ' : xPars (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) = xPars Γ := by
    rw [xPars_substSo, hdec, hassoc, hassoc,
      xPars_eq_of_par_none (it := (XItem.solSo X₂ (Term.var X₁) : XItem S α ι)) rfl,
      xPars_eq_of_par_none (it := (XItem.ded X₂ t : XItem S α ι)) rfl]
  -- the construction, in whichever of the three cases holds
  obtain ⟨rc', hrcok', hsat', heq'⟩ :
      ∃ rc' : Subst S α α, RcOk rc' Γ ∧ XSatBy E R false rc' lv Γ ∧ rc' τ X₂ = rc' τ X₁ := by
    rcases coalesce_cases Γ (rc τ X₁) (rc τ X₂) with heq | ⟨hmax, hnot⟩ | ⟨hmax, hnot⟩
    · exact ⟨rc, hrc, hsat, heq.symm⟩
    · obtain ⟨rc', h₁, h₂, h₃, -⟩ :=
        exists_xSatBy_replace_recipe (Xa := X₂) (Xb := X₁) hwf hstrat hrc hitX₂ hitX₁ hmax hnot hsat
      exact ⟨rc', h₁, h₂, h₃⟩
    · obtain ⟨rc', h₁, h₂, h₃, -⟩ :=
        exists_xSatBy_replace_recipe (Xa := X₁) (Xb := X₂) hwf hstrat hrc hitX₁ hitX₂ hmax hnot hsat
      exact ⟨rc', h₁, h₂, h₃.symm⟩
  exact ⟨rc', fun q hq => hrcok' q (by rw [← hparsΓ']; exact hq),
    XSatBy.coalesce heq' (hdec ▸ hsat')⟩

end Main

/-! ## The equations the step's recipes need

The third component of the measure asks that the recipe the step moves be `⋈`-equal to the one it
replaces over equations the system *already* has — nothing in `Coalesce` records one. The thesis
asks for that by a hypothesis: no quadruple is missing an equation. This section reads it off.
-/

section Eqns

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A satisfied constraint's derivation, read over the system's own totally stratified rules.**
This is the global reading of what the thesis' `cor:appl_*` give in restricted form: the third
conclusion of `cor:appl_relate` to `cor:appl_narrowing` says the derivation can be read over a
*subset* of the frame, which is what `exists_eqns_replace_recipe` is stated over. -/
theorem exists_syn_strat_of_sat {Γ : XSystem S α ι} (hstrat : XTotStratSys Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {Y : α τ} {u : Val S α ι τ}
    (hit : XItem.ded Y u ∈ Γ) :
    ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Y ∧
      Val.isubst lv w = Val.isubst lv u ∧ XDed (xFactsStrat Γ) N w := by
  obtain ⟨N, w, hN, hw, hded⟩ := exists_syn_of_xDed hrc (xDed_of_xSatBy hsat hit)
  refine ⟨N, w, hN, hw, hded.mono fun q hq => ?_⟩
  obtain ⟨it, hit', hfact⟩ := List.mem_map.mp hq
  exact ⟨it, hit', hstrat it hit', hfact⟩

variable [Nonempty ι]

/-- **The recipes of two constraints on one value are identified by equations the system has**, as
soon as no quadruple is missing one: the two derivations read as written are two derivations of one
value, so `exists_eqns_of_rSet_empty` gives the subset; `XEqv.cut` carries it to every recipe the
step moved; and the subset is read the same under either assignment, its equations being totally
stratified (`eq_rc_of_mem_eqn`). What comes out is exactly what `rFun_le_of_step'` asks of a step
that moves the recipes. -/
theorem exists_eqns_replace_recipe {Γ Ψ : XSystem S α ι} {τ : S.Srt} {Xa Xb : α τ}
    {t : Val S α ι τ} {rc' : Subst S α α} {F : Set (XFact S α ι)}
    (hΨ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ)
    (htot : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B)
    (hrc : RcOk rc Γ) (hrc' : RcOk rc' Γ)
    (hwf : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hvars : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars Γ ∨ p ∈ xDed Γ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hdeda : ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Xa ∧
      Val.isubst lv w = Val.isubst lv t ∧ XDed F N w)
    (hdedb : ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Xb ∧
      Val.isubst lv w = Val.isubst lv t ∧ XDed F N w)
    (hmaxle : maxpar Γ (rc τ Xb) ≤ maxpar Γ (rc τ Xa))
    (heqv₁ : ∀ p : Sigma α, XEqv ([XItem.eqn [] (rc τ Xa) (rc τ Xb)] : XSystem S α ι)
      (rc' p.1 p.2) (rc p.1 p.2))
    (hchange : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      (⟨τ, rc τ Xa⟩ : STerm S α) ∈ (rc p.1 p.2).subterms) :
    ∃ Ψ₀ : XSystem S α ι,
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀ → (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ) ∧
      (∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2)) ∧
      ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2) := by
  classical
  -- the two constraints' derivations, read over the rules the restriction allows
  obtain ⟨Na, wa, hNa, hwa, hdeda⟩ := hdeda
  obtain ⟨Nb, wb, hNb, hwb, hdedb⟩ := hdedb
  have hPa : P ⟨τ, Val.isubst lv wa⟩ := by
    rw [hwa]
    exact hPt
  obtain ⟨Ψ₀, hsub, hAB, hmax⟩ :=
    exists_eqns_of_rSet_empty_on hPclosed hempty hdeda hdedb (hwa.trans hwb.symm) hPa
  rw [hNa, hNb] at hAB hmax
  -- dropping what is not an equation only lowers the bound
  have hfiltle : maxparEqns Γ (xSubstSo rc (Ψ₀.filter XItem.isEqn))
      ≤ maxparEqns Γ (xSubstSo rc Ψ₀) := by
    refine maxparEqns_le fun jt hjt => ?_
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
    exact le_maxparEqns_of_mem (List.mem_map.mpr ⟨it, (List.mem_filter.mp hit).1, rfl⟩)
  have hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns Γ (xSubstSo rc (Ψ₀.filter XItem.isEqn)) ≤ maxpar Γ (rc p.1 p.2) := by
    intro p hne
    refine le_trans hfiltle (le_trans hmax ?_)
    rw [max_eq_left hmaxle]
    exact maxpar_le_of_mem_subterms (hchange p hne)
  -- only its equations matter, and they are the system's own
  refine ⟨Ψ₀.filter XItem.isEqn,
    fun Zs υ A B hmem => hsub (List.mem_filter.mp hmem).1, ?_, hmove⟩
  · -- every recipe the step moved is identified, the one equation it used being proved by them
    intro p
    have hAB' : XEqv (xSubstSo rc (Ψ₀.filter XItem.isEqn)) (rc τ Xa) (rc τ Xb) := by
      refine XEqv.congr_eqns (fun Zs υ A B hmem => ?_) hAB
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      exact List.mem_map.mpr ⟨XItem.eqn Zs A₁ B₁,
        List.mem_filter.mpr ⟨hmem₁, by simp [XItem.isEqn]⟩, rfl⟩
    have hswap : xSubstSo rc' (Ψ₀.filter XItem.isEqn) = xSubstSo rc (Ψ₀.filter XItem.isEqn) := by
      refine xSubstSo_congr_recipeVars fun it hit q hq => ?_
      obtain ⟨hitΨ, hiteqn⟩ := List.mem_filter.mp hit
      cases it with
      | eqn Zs A B =>
        refine eq_rc_of_mem_eqn (Ψ₀ := Ψ₀.filter XItem.isEqn) hrc hrc' hwf hmove
          (List.mem_filter.mpr ⟨hitΨ, hiteqn⟩) (htot _ _ _ _ (hsub hitΨ))
          (havoid _ _ _ _ (hΨ _ _ _ _ (hsub hitΨ))).1
          (havoid _ _ _ _ (hΨ _ _ _ _ (hsub hitΨ))).2
          (hvars _ _ _ _ (hΨ _ _ _ _ (hsub hitΨ))) ?_
        rw [XItem.recipeVars] at hq
        rcases hq with h | h
        · exact Finset.mem_union_left _ (Finset.mem_coe.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_coe.mp h)
      | _ => exact absurd hiteqn (by simp [XItem.isEqn])
    rw [hswap]
    exact XEqv.cut hAB' (heqv₁ p)

/-- **The assignment a `Coalesce` step leaves, with what the measure reads off it.** The
construction is the one of `exists_xSatBy_coalesce`; what is added is the family of equations the
system already has that identifies the recipe the step moved with the one it kept, which is what the
third component of the measure asks for — and in the case where the two recipes were equal already
there is nothing to identify, the assignment not moving. -/
theorem exists_xSatBy_eqns_coalesce {Γ Γ₁ Γ₂ Γ₃ Ψ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {F : Set (XFact S α ι)}
    (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hΨ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ)
    (htoteqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hveqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars Γ ∨ p ∈ xDed Γ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hdedF : ∀ Y : α τ, XItem.ded Y t ∈ Γ →
      ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Y ∧
        Val.isubst lv w = Val.isubst lv t ∧ XDed F N w)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (rc' : Subst S α α) (Ψ₀ : XSystem S α ι), RcOk rc' Γ ∧ XSatBy E R false rc' lv Γ ∧
      rc' τ X₂ = rc' τ X₁ ∧
      (∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2)) ∧
      (∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) ∧
      (∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
        maxparEqns Γ (xSubstSo rc Ψ₀) ≤ maxpar Γ (rc p.1 p.2)) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀ → (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc' Zs := by
  have hitX₁ : XItem.ded X₁ t ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ := by
    rw [hdec]
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_right _ (List.mem_cons_self ..)
  rcases coalesce_cases Γ (rc τ X₁) (rc τ X₂) with heq | ⟨hmax, hnot⟩ | ⟨hmax, hnot⟩
  · -- the recipes were equal already: the assignment does not move
    exact ⟨rc, [], hrc, hsat, heq.symm, fun p => .refl _, fun p => le_rfl,
      fun p hne => absurd rfl hne, fun Zs υ A B hmem => absurd hmem (by simp),
      fun Zs υ A B hit => havoid Zs υ A B hit⟩
  · obtain ⟨rc', hrcok', hsat', heq', heqv₁, hmaxpar, hchange, hclosed, havoid'⟩ :=
      exists_xSatBy_replace_recipe (Xa := X₂) (Xb := X₁) hwf hstrat hrc hitX₂ hitX₁ hmax hnot hsat
    obtain ⟨Ψ₀, hΨ₀, heqv, hmove⟩ :=
      exists_eqns_replace_recipe (Xa := X₂) (Xb := X₁) hΨ htoteqn hrc hrcok' hwfrc hveqn
        (fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩)
        hPclosed hempty hPt (hdedF X₂ hitX₂) (hdedF X₁ hitX₁) hmax heqv₁ hchange
    exact ⟨rc', Ψ₀, hrcok', hsat', heq', heqv, hmaxpar, hmove, hΨ₀,
      fun Zs υ A B hit => havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩
  · obtain ⟨rc', hrcok', hsat', heq', heqv₁, hmaxpar, hchange, hclosed, havoid'⟩ :=
      exists_xSatBy_replace_recipe (Xa := X₁) (Xb := X₂) hwf hstrat hrc hitX₁ hitX₂ hmax hnot hsat
    obtain ⟨Ψ₀, hΨ₀, heqv, hmove⟩ :=
      exists_eqns_replace_recipe (Xa := X₁) (Xb := X₂) hΨ htoteqn hrc hrcok' hwfrc hveqn
        (fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩)
        hPclosed hempty hPt (hdedF X₁ hitX₁) (hdedF X₂ hitX₂) hmax heqv₁ hchange
    exact ⟨rc', Ψ₀, hrcok', hsat', heq'.symm, heqv, hmaxpar, hmove, hΨ₀,
      fun Zs υ A B hit => havoid' Zs υ A B hit (havoid Zs υ A B hit)⟩

end Eqns

/-! ## The measure at the recipes the step leaves -/

section Meas

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`Coalesce` does not raise the measure, read at the recipes it leaves.** The comparisons of
`Procedure/Reduce.lean` are for an assignment of recipes that does not move, which is right for the
step's first, second and fourth components and wrong for the third: the step replaces one
constraint's recipe by the other's. So the third component is `lem:rfun` in its general form, with
the equations `exists_eqns_replace_recipe` reads off the system. -/
theorem measLe_coalesce' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    {rc' : Subst S α α} {Ψ₀ : XSystem S α ι}
    (hfin : RFinite (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) rc lv)
    (hfin' : RFinite (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) rc' lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hstrat' : XTotStratSys (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hrc' : compSo (oneSubst X₂ (Term.var X₁)) rc' = rc')
    (hX₂ : (⟨τ, X₂⟩ : Sigma α)
      ∉ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
    (hFvars : ∀ q ∈ xFactsStrat (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      ↑(q.2.1).varFinset ⊆ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        ∪ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) →
      SoAvoids rc Zs ∧ SoAvoids rc' Zs)
    (hpars : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      rc p.1 p.2 = Term.var p.2)
    (hwf : ∀ p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      maxpar (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) p)
    (hpars' : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      rc' p.1 p.2 = Term.var p.2)
    (hwf' : ∀ p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      maxpar (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (rc' p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) p)
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (hmaxpar : ∀ p : Sigma α,
      maxpar (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (rc' p.1 p.2)
        ≤ maxpar (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (rc p.1 p.2))
    (hmove : ∀ p : Sigma α, rc' p.1 p.2 ≠ rc p.1 p.2 →
      maxparEqns (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (xSubstSo rc Ψ₀)
        ≤ maxpar (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) (rc p.1 p.2))
    (hΨ₀ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀ →
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    MeasLe R (measOf R rc' lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
      (measOf R rc lv (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) := by
  have hsplit : ∀ jt : XItem S α ι, Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ jt :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ jt :: Γ₃ := by
    intro jt
    simp
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)),
      oneSubst X₂ (Term.var X₁) p.1 p.2 = Term.var p.2 :=
    fun p hp => oneSubst_of_ne X₂ (Term.var X₁) p.2 fun hc => hX₂ (hc ▸ hp)
  refine measLe_of_components (MultiLe.of_le tMulti_le_coalesce) ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · refine rFun_le_of_step' (ρ := oneSubst X₂ (Term.var X₁)) (μ := Term.idSubst) (Ψ₀ := Ψ₀)
      hlev hfin hfin' hrc' (compFo_id lv) (fun _ _ _ _ => rfl) heqv hmaxpar hmove havoid hFvars
      hpars hwf hpars' hwf' (xFactsStrat_coalesce hstrat hparsρ) ?_
    -- the equations of the old system and of the family are the new system's
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    rcases List.mem_append.mp hmem₁ with h | h
    · exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, hΨ₀ Zs υ A₁ B₁ h, rfl⟩)
    · exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, h, rfl⟩)
  · rw [measOf, measOf]
    change cCount (xSubstSo (oneSubst X₂ (Term.var X₁)) _) ≤ cCount _
    rw [cCount_xSubstSo, hsplit, hsplit]
    exact le_of_eq (cCount_replace rfl)

end Meas

/-! ## The thesis' lemma -/

section Comp

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Fintype ι] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The thesis' `Coalesce` lemma**, in the three conclusions this development has: the step
applies, the assignment survives it, and the measure does not rise. Two of its hypotheses are the
thesis' own and belong to the rule: the two constraints ask for the same value, and no quadruple is
missing an equation — which is what `Relate` arranges and what the progression lemma will supply.
The rest are the invariants a reachable system has. -/
theorem comp_coalesce {Γ Γ₁ Γ₂ Γ₃ Ψ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {F : Set (XFact S α ι)}
    (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    {e : Option ((υ : S.Srt) × Term S α υ)} (htotsys : XTotStratBut Γ e)
    (hΨ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ)
    (htoteqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hveqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars Γ ∨ p ∈ xDed Γ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hdedF : ∀ Y : α τ, XItem.ded Y t ∈ Γ →
      ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Y ∧
        Val.isubst lv w = Val.isubst lv t ∧ XDed F N w)
    (hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ)
    (hfin : RFinite Γ rc lv)
    (hfin' : ∀ rc' : Subst S α α, RFinite (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) rc' lv)
    (hstrat' : e = none → XTotStratSys (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hlev : XLevelsOk Γ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hsat : XSatBy E R false rc lv Γ) :
    XStep Γ (some (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) ∧
      ∃ rc' : Subst S α α,
        RcOk rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) ∧
        XSatBy E R false rc' lv (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) ∧
        (e = none → MeasLe R (measOf R rc' lv (xSubstSo (oneSubst X₂ (Term.var X₁))
            (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
            (measOf R rc lv Γ) ∧
          rFun (xSubstSo (oneSubst X₂ (Term.var X₁))
              (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) rc' lv
            ≤ rFun Γ rc lv) ∧
        (∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2)) ∧
        (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc' Zs) ∧
        XLinkStep rc Γ rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) ∧
        ∀ (k : ℕ) (υ : S.Srt) (u : Val S α ι υ),
          rStar (xSubstSo (oneSubst X₂ (Term.var X₁))
              (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) rc' lv
              (xFactsAway (xSubstSo (oneSubst X₂ (Term.var X₁))
                (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) k
                (eSubst (oneSubst X₂ (Term.var X₁)) e))
              (xSubstSo (oneSubst X₂ (Term.var X₁)) Ψ) u
            ⊆ quadSubst (oneSubst X₂ (Term.var X₁)) Term.idSubst ''
                rStar Γ rc lv (xFactsAway Γ k e) Ψ u := by
  subst hdec
  have hitX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) := by
    refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hXbd : (⟨τ, X₂⟩ : Sigma α)
      ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    List.mem_map.mpr ⟨_, hitX₂, rfl⟩
  have hassoc : ∀ it : XItem S α ι,
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ it :: Γ₃) : XSystem S α ι)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ it :: Γ₃ := fun it => by simp
  have hparsmod : xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      = xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
    rw [hassoc, hassoc,
      xPars_eq_of_par_none (it := (XItem.solSo X₂ (Term.var X₁) : XItem S α ι)) rfl,
      xPars_eq_of_par_none (it := (XItem.ded X₂ t : XItem S α ι)) rfl]
  refine ⟨.coalesce hne, ?_⟩
  obtain ⟨rc', Ψ₀, hrcok', hsat', heq', heqv, hmaxpar, hmove, hΨ₀, havoid'⟩ :=
    exists_xSatBy_eqns_coalesce rfl hwf hstrat hrc hΨ htoteqn hwfrc hveqn havoid hPclosed
      hempty hPt hdedF hsat
  -- the record the step keeps is absorbed by the assignment it leaves
  have hcompSo : compSo (oneSubst X₂ (Term.var X₁)) rc' = rc' := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X₂⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hy
      obtain rfl : y = X₂ := by simpa using hy
      rw [compSo, oneSubst_self, Term.subst_var]
      exact heq'.symm
    · rw [compSo, oneSubst_of_ne X₂ (Term.var X₁) y hy, Term.subst_var]
  have hrcok'' : RcOk rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
    intro q hq
    rw [xPars_substSo, hparsmod] at hq
    exact hrcok' q hq
  have hX₂par : (⟨τ, X₂⟩ : Sigma α)
      ∉ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) := by
    rw [hparsmod]
    exact fun hc => hwf.not_mem_xDed hc hXbd
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t ::
      (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)),
      oneSubst X₂ (Term.var X₁) p.1 p.2 = Term.var p.2 :=
    fun p hp => oneSubst_of_ne X₂ (Term.var X₁) p.2 fun hc => hX₂par (hc ▸ hp)
  have havoid₂ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) →
      SoAvoids rc Zs ∧ SoAvoids rc' Zs :=
    fun Zs υ A B hit => ⟨havoid Zs υ A B hit, havoid' Zs υ A B hit⟩
  -- the family the step used is one of the equations the phase carries
  have hΨ₀Γ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀ →
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    fun Zs υ A B hit => hΨ Zs υ A B (hΨ₀ Zs υ A B hit)
  have hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      oneSubst X₂ (Term.var X₁) p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine hparsρ p ?_
    rw [hparsmod]
    exact hp
  refine ⟨rc', hrcok'', XSatBy.coalesce heq' hsat', fun he => ⟨?_, ?_⟩,
    hmaxpar, havoid', xLinkStep_coalesce heq' hΨ₀Γ heqv havoid havoid', fun k υ u => ?_⟩
  · subst he
    exact measLe_coalesce' hfin (hfin' rc') (xTotStratSys_of_but_none hwf htotsys)
      (hstrat' rfl) hlev hcompSo hX₂par hFvars havoid₂ hrc
      hwfrc hrcok' (fun p hp => le_trans (hmaxpar p) (hwfrc p hp)) heqv hmaxpar hmove hΨ₀Γ
  · subst he
    refine rFun_le_of_step' (ρ := oneSubst X₂ (Term.var X₁)) (μ := Term.idSubst) (Ψ₀ := Ψ₀)
      hlev hfin (hfin' rc') hcompSo (compFo_id lv) (fun _ _ _ _ => rfl) heqv hmaxpar hmove
      havoid₂
      hFvars hrc hwfrc hrcok' (fun p hp => le_trans (hmaxpar p) (hwfrc p hp))
      (xFactsStrat_coalesce (xTotStratSys_of_but_none hwf htotsys) hparsρ) ?_
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    rcases List.mem_append.mp hmem₁ with h | h
    · exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, hΨ₀Γ Zs υ A₁ B₁ h, rfl⟩)
    · exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, h, rfl⟩)
  -- and the quadruples the step leaves at those equations are the images of the old ones
  · refine rStar_le_of_step (ρ := oneSubst X₂ (Term.var X₁)) (μ := Term.idSubst) (Ψ₀ := Ψ₀)
      hlev hcompSo (compFo_id lv) (fun _ _ _ _ => rfl) heqv hmaxpar hmove
      (fun Zs υ A B hit => havoid₂ Zs υ A B (hΨ Zs υ A B hit))
      (fun q hq => xTotStrat_of_mem_xFactsStrat hq.1) (fun q hq => hFvars q hq.1) hrc hwfrc
      hrcok' (fun p hp => le_trans (hmaxpar p) (hwfrc p hp))
      (xFactsAway_coalesce_but hwf htotsys hlev hparsΓ hparsρ) ?_
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    rcases List.mem_append.mp hmem₁ with h | h
    · exact List.mem_map.mpr ⟨_, hΨ₀ Zs υ A₁ B₁ h, rfl⟩
    · exact List.mem_map.mpr ⟨_, h, rfl⟩

end Comp

/-! ## The equations a phase carries -/

section Eqns

/-- **A list of equations stays one under a substitution of recipes.** -/
theorem isEqn_substSo {ρ : Subst S α α} {Ψ : XSystem S α ι} (h : ∀ it ∈ Ψ, XItem.isEqn it) :
    ∀ it ∈ xSubstSo ρ Ψ, XItem.isEqn it := by
  intro it hit
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  have hj := h jt hjt
  cases jt with
  | eqn Zs A B => rfl
  | _ => exact absurd hj (by simp [XItem.isEqn])

variable [DecidableEq (Sigma α)]

/-- **The equations a phase carries**: a list of equations of the system, each one totally
stratified. This is the thesis' `Ψ` in `Rfun*(λ, Φ₁, Ψ, t)` — the equations the system had *before*
the main rule that opened the phase, which are the ones `prop:total_strat_equations` covers, the one
that rule records being in flight until the constraint it created is resolved. -/
structure XEqnsOk (Ψ Γ : XSystem S α ι) : Prop where
  /-- Every item of it is an equation. -/
  isEqn : ∀ it ∈ Ψ, XItem.isEqn it
  /-- They are the system's own. -/
  mem : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
    (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ
  /-- And each is totally stratified. -/
  tot : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
    (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B

/-- **So the list is a sublist of the system**, which is what the quadruples' congruence reads. -/
theorem XEqnsOk.sub {Ψ Γ : XSystem S α ι} (h : XEqnsOk Ψ Γ) : ∀ it ∈ Ψ, it ∈ Γ := by
  intro it hit
  have hiseqn := h.isEqn it hit
  cases it with
  | eqn Zs A B => exact h.mem Zs _ A B hit
  | _ => exact absurd hiseqn (by simp [XItem.isEqn])

/-- **Every equation of the system is one it may carry**, which is the form the phase has where no
main rule has recorded one. -/
theorem xEqnsOk_self {Γ : XSystem S α ι} (htot : XTotStratEqns Γ) :
    XEqnsOk (Γ.filter XItem.isEqn) Γ := by
  refine ⟨fun it hit => (List.mem_filter.mp hit).2, fun Zs υ A B hit =>
    (List.mem_filter.mp hit).1, fun Zs υ A B hit => htot _ (List.mem_filter.mp hit).1⟩

end Eqns

end Procedure
