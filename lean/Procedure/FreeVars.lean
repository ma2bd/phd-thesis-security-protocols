import Procedure.Context

/-!
# §4.4's `Normalize-free-variables`: the move that belongs to the assignment alone

`lem:comp_norm_free_vars` is the one lemma of §4.4 that is not about a rule: the system does not
move at all (`Σ' = Σ`), only the assignment does. A variable `x₀` the system mentions in an equation
or a disequation but that **no deduction constraint asks for** is one the stratification invariant
keeps out of the environment rules too (`prop:inv_strat` — `xRuleOk_of_xRule`), so nothing the facts
or the constraints read depends on it: replacing `x₀λ` by its `R`-normal form leaves every item
satisfied, and strictly lowers the measure's first component, which counts the reducible terms of
`Σλ`.

That the other items survive is `Procedure/Context.lean`'s `xRunsFrom_reduces`, the `Context` rules'
own bookkeeping: an assignment whose values only *reduce* keeps the equations and disequations (a
reduction is sound for `E`), and keeps the normalisation conditions and the records of `σ` because
what they constrain is normal already, so the reduction is empty there. What this file adds is the
two ends: the facts do not move (`xFacts_congr_lv_of_ruleVars`, at `x₀ ∉ var(Φ)`) and the
constraints do not either (`x₀` is not one of their variables), and the strict decrease, read off
the one item that mentions `x₀`.

This is the entry point of `lem:comp_prio`'s third case, sub-case (a) — and the reason the
progression lemma concludes with `Σ ⟹* Σ'` rather than with a step: here the derivation is empty and
it is `λ` that progresses.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## The normalised assignment -/

/-- **The assignment that normalises every value**: it exists because `R` terminates, and the lemma
below moves `λ` to it at one variable. -/
noncomputable def normLv {R : Rules S α} (hterm : Terminating R)
    (lw : Subst S α α) : Subst S α α :=
  fun τ y => (ARS.exists_normalForm (hterm τ) (lw τ y)).choose

theorem reflTransGen_normLv {R : Rules S α} (hterm : Terminating R)
    (lw : Subst S α α) (τ : S.Srt) (y : α τ) :
    Relation.ReflTransGen (Step R) (lw τ y) (normLv hterm lw τ y) :=
  (ARS.exists_normalForm (hterm τ) (lw τ y)).choose_spec.1

theorem normal_normLv {R : Rules S α} (hterm : Terminating R)
    (lw : Subst S α α) (τ : S.Srt) (y : α τ) :
    Normal R (normLv hterm lw τ y) :=
  (ARS.exists_normalForm (hterm τ) (lw τ y)).choose_spec.2

/-! ## Lemma `lem:comp_norm_free_vars` -/

section Norm

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
  {rc : Subst S α α} {lv : Subst S α α}

/-- **The thesis' `Normalize-free-variables` lemma**: a variable no constraint asks for, whose value
is reducible, may be normalised — the system keeps its solution and the measure drops. `hfree` is
the thesis' `x₀ ∈ var(𝒞) - var(𝒞_▷)`, read as the condition it really uses, and `hmem` is the
`var(𝒞)` half, which has to name an item the measure reads for the first component to drop. -/
theorem comp_norm_free_vars (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hterm : Terminating R)
    {Γ : XSystem S α} (hstrat : XStrat Γ) (hnps : XNpsOk Γ) (hres : XPreResolved Γ)
    (hsat : XSatBy E R false rc lv Γ) {τ₀ : S.Srt} {x₀ : α τ₀}
    (hfree : ∀ (υ : S.Srt) (X : α υ) (t : Term S α υ), XItem.ded X t ∈ Γ →
      (⟨τ₀, x₀⟩ : Sigma α) ∉ t.varFinset)
    (hmem : ∃ it ∈ Γ, ∃ q ∈ XItem.measVals it, (⟨τ₀, x₀⟩ : Sigma α) ∈ q.2.varFinset)
    (hnn : ¬ Normal R (lv τ₀ x₀)) :
    ∃ lv' : Subst S α α, XSatBy E R false rc lv' Γ ∧
      MultiLt R (tMulti R lv' Γ) (tMulti R lv Γ) := by
  classical
  set lv' := updVars lv {(⟨τ₀, x₀⟩ : Sigma α)} (normLv hterm lv) with hlv'
  -- the assignment moves at `x₀` only, and there by reduction
  have hne : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ≠ ⟨τ₀, x₀⟩ → lv' υ y = lv υ y :=
    fun υ y h => by rw [hlv']; exact updVars_of_not_mem (by simpa using h)
  have hx₀ : lv' τ₀ x₀ = normLv hterm lv τ₀ x₀ := by
    rw [hlv']
    exact updVars_of_mem (by simp)
  have hred : ∀ (υ : S.Srt) (y : α υ),
      Relation.ReflTransGen (Step R) (lv υ y) (lv' υ y) := by
    intro υ y
    by_cases h : (⟨υ, y⟩ : Sigma α) ∈ ({⟨τ₀, x₀⟩} : Finset (Sigma α))
    · rw [hlv', updVars_of_mem h]
      exact reflTransGen_normLv hterm lv υ y
    · rw [hlv', updVars_of_not_mem h]
  -- the stratification invariant keeps `x₀` out of the environment rules
  have hrulefree : ∀ (υ : S.Srt) (M : Term S α υ) (t : Term S α υ), XRule Γ M t →
      (⟨τ₀, x₀⟩ : Sigma α) ∉ t.varFinset := by
    intro υ M t hrule hc
    obtain ⟨p, ⟨it, hit, hdv, hcov⟩, -⟩ :=
      (xRuleOk_of_xRule hstrat hrule).2 _ (Finset.mem_coe.mpr hc)
    cases it with
    | ded X t' => exact hfree _ X t' hit (Finset.mem_coe.mp hcov)
    | _ => simp [XItem.covered] at hcov
  -- so the facts do not move
  have hfacts : xFacts rc lv' Γ = xFacts rc lv Γ := by
    refine xFacts_congr_lv_of_ruleVars fun it hit p hp => hne p.1 p.2 fun hcp => ?_
    cases it with
    | know M t => exact hrulefree _ M t hit (Finset.mem_coe.mp (hcp ▸ hp))
    | _ => simp [XItem.ruleVars] at hp
  -- the records of `σ` bind normal values, and the recipes do not move at all
  have hsolnorm : ∀ (υ : S.Srt) (y : α υ) (t : Term S α υ), XItem.solFo y t ∈ Γ →
      Normal R (t.subst lv) :=
    fun υ y t hit => normal_of_mem_solFo hsat hnps hit
  have hrec : ∀ (υ : S.Srt) (X : α υ) (M : Term S α υ), XItem.solSo X M ∈ Γ →
      rc υ X = M.subst rc := by
    intro υ X M hit
    obtain ⟨Θ, Θ', hsplit⟩ := List.append_of_mem hit
    exact hsat.ok_of_eq hsplit
  -- and the constraints read neither the facts nor `x₀`
  have hded : ∀ (υ : S.Srt) (X y : α υ) (pre tail : XSystem S α),
      Γ = pre ++ XItem.ded X (Term.var y) :: tail →
      XItemOk E R false rc lv' Γ pre (XItem.ded X (Term.var y) : XItem S α) := by
    intro υ X y pre tail hsplit
    have hok := hsat.ok_of_eq hsplit
    simp only [XItemOk] at hok ⊢
    have hyne : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ₀, x₀⟩ := by
      intro hcy
      refine hfree υ X (Term.var y)
        (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)) ?_
      rw [← hcy]
      simp
    refine ⟨hok.1, ?_⟩
    have hval : (Term.var y : Term S α υ).subst lv' = (Term.var y).subst lv := by
      rw [Term.subst_var, Term.subst_var, hne υ y hyne]
    rw [hfacts, hval]
    exact hok.2
  -- so every item of the system holds again
  have hsat' : XSatBy E R false rc lv' Γ :=
    xRunsFrom_reduces (Γ' := Γ) (rc' := rc) hRE hres (fun q _ => hred q.1 q.2) hsolnorm
      hded hrec (Δ := Γ) (p := []) (tail := []) (by simp) hsat
  refine ⟨lv', hsat', ?_⟩
  -- and the item that mentions `x₀` carries a term the measure loses
  obtain ⟨it, hit, q, hq, hvar⟩ := hmem
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  refine multiLt_tMulti_of_lv hred (multiLt_itemTerms_of_lv hred hq ⟨?_, ?_⟩)
  · intro hc
    have h1 : lv' τ₀ x₀ = lv τ₀ x₀ :=
      subst_eq_of_subst_eq (t := q.2) hc ⟨τ₀, x₀⟩ hvar
    have hnormal : Normal R (lv' τ₀ x₀) := by
      rw [hx₀]
      exact normal_normLv hterm lv τ₀ x₀
    exact hnn (h1 ▸ hnormal)
  · intro hc
    exact hnn (normal_of_mem_subterms hc (mem_subterms_of_mem_varFinset hvar))

end Norm

end Procedure
