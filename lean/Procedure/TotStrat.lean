import Procedure.Vnps

/-!
# §4.3.5's last two statements: the rules and the equations a standard derivation generates

Propositions 4.26 and 4.27 say what the environment rules and the equations of a system reached by a
standard derivation look like: each of them is *totally stratified* — it needs a parameter published
later than the constraint of any of its variables — unless it is the one the last `Context` or
`Relate` step has just created and the system is not pre-resolved yet. §4.4's measure and §4.5's
termination both rest on this.

The thesis' proof has two halves. One is bookkeeping: the condition survives every rule, because the
recipes only ever get substituted by images legal at each variable's own arity. The other is the
`Context-1` case, where the rule the step *adds* is not totally stratified until the pre-resolution
phase that follows has finished — and that is where Corollary 4.25 is used.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Totally stratified recipes

The definition the two `prop:total_strat_*` are about: a recipe is *totally stratified* when it
needs a parameter published later than the constraint of any of its variables. On such recipes the
stratification pre-order is total — `M ⪯ N` is then just `maxpar(M) ≤ maxpar(N)` — which is what
§4.4's measure rests on. And the condition survives the substitutions the rules apply: that is the
first line of the thesis' proof of Proposition 4.26, and the arithmetic behind it is the same
two-system reading of a step's record as Lemma 4.23's. -/

section TotStrat

variable [DecidableEq (Sigma α)]

/-- **Totally stratified** (the definition following Proposition 4.26). -/
def XTotStrat (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  maxar Γ M < maxpar Γ M

/-- The condition read on an item: the environment rules are the `pub` and `know` items, the recipe
of a `pub` item being the parameter it publishes. -/
def XItem.TotStratOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .pub (τ := τ) w _ => XTotStrat Γ (Term.var w : Term S α τ)
  | .know M _ => XTotStrat Γ M
  | _ => True

/-- **Every environment rule of the system is totally stratified**: condition (i) of
Proposition 4.26, read on the whole system. -/
def XTotStratSys (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.TotStratOk Γ it

/-- **On a totally stratified recipe the pre-order is the comparison of the parameter levels**, so
`⪯` is total there. -/
theorem xPrec_iff_of_totStrat {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (hM : XTotStrat Γ M) :
    XPrec Γ M N ↔ maxpar Γ M ≤ maxpar Γ N := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun p hp => Or.inr ?_⟩⟩
  have h1 : dedLevel Γ p ≤ maxar Γ M := dedLevel_le_maxar hp
  rw [XTotStrat] at hM
  omega

variable [Kinds S]

/-- **Total stratification survives a step's record**: the images are legal at each variable's own
arity, so no variable of the new recipe has a constraint later than a parameter the old one already
needed. -/
theorem xTotStrat_subst {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hwf' : XSysWF Γ')
    (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {τ : S.Srt} {M : Term S α τ}
    (hopen : ∀ p ∈ M.varFinset, p ∈ xPars Γ ∨ p ∈ xDed Γ) (hM : XTotStrat Γ M) :
    XTotStrat Γ' (M.subst ρ) := by
  rw [XTotStrat] at hM
  have hmaxpar : maxpar Γ M ≤ maxpar Γ' (M.subst ρ) := by
    have h1 : maxpar Γ M ≤ maxpar Γ (M.subst ρ) := maxpar_le_maxpar_subst hrec.1 M
    have h2 : maxpar Γ (M.subst ρ) = maxpar Γ' (M.subst ρ) :=
      Finset.sup_congr rfl fun q _ => (hlev.1 q).symm
    omega
  have hle : maxar Γ' (M.subst ρ) ≤ maxar Γ M := by
    rw [maxar_subst]
    refine Finset.sup_le fun p hp => ?_
    rcases hopen p hp with hpar | hded
    · -- a parameter is left alone, and no constraint introduces it
      have hfix : ρ p.1 p.2 = Term.var p.2 := hrec.1 p hpar
      have hpos : 0 < parLevel Γ' p := by
        rw [hlev.1 p]
        exact (parLevel_pos_iff Γ p).mpr hpar
      have hnd : p ∉ xDed Γ' := fun hc =>
        hwf'.not_mem_xDed ((parLevel_pos_iff Γ' p).mp hpos) hc
      rw [hfix, maxar_var, dedLevel_eq_zero_of_not_mem hnd]
      exact Nat.zero_le _
    · -- and a constraint's variable receives a recipe legal at its own arity
      exact le_trans (hrec.2 p hded).2 (dedLevel_le_maxar hp)
  rw [XTotStrat]
  omega

end TotStrat

/-! ## What a rule does to the environment rules

Every rule but `Context-1` leaves the environment rules as they were, with their recipes
substituted by what the step records: nothing else happens to them, since `Discard` only removes
one and the `Context` rules' blocks carry at most the one `Context-1` adds. That, together with the
levels of the old constraints not moving, is all it takes for total stratification to travel. -/

section Keeps

variable {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

/-- The environment rules of a substituted system come from the system's own. -/
theorem mem_know_of_mem_xSubstSo {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XItem.know M t ∈ xSubstSo ρ Γ) :
    ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ ∧ M = M₀.subst ρ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | know M' t' =>
    have heq' : XItem.know (M'.subst ρ) t' = XItem.know M t := heq
    simp only [XItem.know.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    exact ⟨M', by rw [← eq_of_heq h3]; exact hit, (eq_of_heq h2).symm⟩
  | _ => exact absurd heq (by simp [XItem.substSo])

theorem mem_know_of_mem_xSubstFo {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XItem.know M t ∈ xSubstFo μ Γ) :
    ∃ t₀ : Val S α ι τ, XItem.know M t₀ ∈ Γ ∧ t = Val.isubst (diag μ) t₀ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | know M' t' =>
    have heq' : XItem.know M' (Val.isubst (diag μ) t') = XItem.know M t := heq
    simp only [XItem.know.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    refine ⟨t', ?_, (eq_of_heq h3).symm⟩
    rw [← eq_of_heq h2]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substFo])

variable [DecidableEq (Sigma α)]

/-- **The environment rules of the new system are the old ones, with the recipes substituted.** -/
def XKnowFrom (Γ Γ' : XSystem S α ι) (ρ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ' →
    ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XItem.know M₀ t₀ ∈ Γ ∧ M = M₀.subst ρ

variable [Kinds S]

/-- A `pub` item is totally stratified by itself: it publishes a parameter, and a parameter is no
constraint's variable. -/
theorem totStratOk_pub (hwf : XSysWF Γ) {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (hit : XItem.pub w t ∈ Γ) : XTotStrat Γ (Term.var w : Term S α τ) := by
  have hpar : (⟨τ, w⟩ : Sigma α) ∈ xPars Γ := mem_xPars_of_mem hit
  have hnd : (⟨τ, w⟩ : Sigma α) ∉ xDed Γ := fun hc => hwf.not_mem_xDed hpar hc
  rw [XTotStrat, maxar_var, maxpar_var, dedLevel_eq_zero_of_not_mem hnd]
  exact (parLevel_pos_iff Γ _).mpr hpar

/-- The identity is a legal record whenever the levels have not moved. -/
theorem xRecordOk_idSubst (hwf : XSysWF Γ) (hlev : XLevelsOk Γ Γ') :
    XRecordOk Γ Γ' Term.idSubst := by
  refine ⟨fun p _ => rfl, fun p hp => ?_⟩
  have hnp : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hp
  have h0 : parLevel Γ p = 0 := by
    by_contra hc
    exact hnp ((parLevel_pos_iff Γ p).mp (by omega))
  rw [Term.idSubst, maxpar_var, maxar_var, hlev.1 p, h0]
  exact ⟨Nat.zero_le _, hlev.2 p hp⟩

/-- **Total stratification travels to the next system.** -/
theorem xTotStratSys_of_keeps (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (hknow : XKnowFrom Γ Γ' ρ) (htot : XTotStratSys Γ) :
    XTotStratSys Γ' := by
  intro it hit
  cases it with
  | pub w t => exact totStratOk_pub hwf' hit
  | know M t =>
    obtain ⟨M₀, t₀, hmem, rfl⟩ := hknow M t hit
    refine xTotStrat_subst hwf' hlev hrec ?_ (htot _ hmem)
    intro p hp
    exact (hwf.xRecipeOpen_of_xRule (Or.inr hmem)).2 (Finset.mem_coe.mpr hp)
  | _ => trivial

end Keeps

end Procedure
