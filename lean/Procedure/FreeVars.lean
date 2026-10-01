import Procedure.Context

/-!
# §4.4's `Normalize-free-variables`: the move that belongs to the assignment alone

`lem:comp_norm_free_vars` is the one lemma of §4.4 that is not about a rule: the system does not
move at all (`Σ' = Σ`), only the assignment does. A variable `x₀` the system mentions in an equation
or a disequation but that **no deduction constraint asks for** is one the stratification invariant
keeps out of the environment rules too (Proposition 4.19 — `xRuleOk_of_xRule`), so nothing the facts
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
progression lemma concludes with `Σ ⟹* Σ'` rather than with a step: here the derivation is empty
and it is `λ` that progresses.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The normalised assignment -/

/-- **The assignment that normalises every value**, component by component: it exists because `R`
terminates, and the lemma below moves `λ` to it at one variable. -/
noncomputable def normLv {R : Rules S α} (hterm : Terminating R)
    (lw : ∀ τ : S.Srt, α τ → Val S α ι τ) : ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun τ y i => (ARS.exists_normalForm (hterm τ) (lw τ y i)).choose

theorem reflTransGen_normLv {R : Rules S α} (hterm : Terminating R)
    (lw : ∀ τ : S.Srt, α τ → Val S α ι τ) (τ : S.Srt) (y : α τ) (i : ι) :
    Relation.ReflTransGen (Step R) (lw τ y i) (normLv hterm lw τ y i) :=
  (ARS.exists_normalForm (hterm τ) (lw τ y i)).choose_spec.1

theorem normal_normLv {R : Rules S α} (hterm : Terminating R)
    (lw : ∀ τ : S.Srt, α τ → Val S α ι τ) (τ : S.Srt) (y : α τ) (i : ι) :
    Normal R (normLv hterm lw τ y i) :=
  (ARS.exists_normalForm (hterm τ) (lw τ y i)).choose_spec.2

/-! ## Lemma `lem:comp_norm_free_vars` -/

section Norm

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Subsingleton ι] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The thesis' `Normalize-free-variables` lemma**: a variable no constraint asks for, whose value
is reducible, may be normalised — the system keeps its solution and the measure drops. `hfree` is
the thesis' `x₀ ∈ var(𝒞) - var(𝒞_⊩)`, read as the condition it really uses, and `hmem` is the
`var(𝒞)` half, which has to name an item the measure reads for the first component to drop. -/
theorem comp_norm_free_vars (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hterm : Terminating R)
    {Γ : XSystem S α ι} (hstrat : XStrat Γ) (hnps : XNpsOk Γ) (hres : XPreResolved Γ)
    (hsat : XSatBy E R false rc lv Γ) {τ₀ : S.Srt} {x₀ : α τ₀}
    (hfree : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ), XItem.ded X t ∈ Γ →
      (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t)
    (hmem : ∃ it ∈ Γ, ∃ q ∈ XItem.measVals it, (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars q.2)
    (i₀ : ι) (hnn : ¬ Normal R (lv τ₀ x₀ i₀)) :
    ∃ lv' : ∀ τ : S.Srt, α τ → Val S α ι τ, XSatBy E R false rc lv' Γ ∧
      MeasLt R (measOf R rc lv' Γ) (measOf R rc lv Γ) := by
  classical
  set lv' := updVars lv {(⟨τ₀, x₀⟩ : Sigma α)} (normLv hterm lv) with hlv'
  -- the assignment moves at `x₀` only, and there by reduction
  have hne : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ≠ ⟨τ₀, x₀⟩ → lv' υ y = lv υ y :=
    fun υ y h => by rw [hlv']; exact updVars_of_not_mem (by simpa using h)
  have hx₀ : lv' τ₀ x₀ = normLv hterm lv τ₀ x₀ := by
    rw [hlv']
    exact updVars_of_mem (by simp)
  have hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i) := by
    intro υ y i
    by_cases h : (⟨υ, y⟩ : Sigma α) ∈ ({⟨τ₀, x₀⟩} : Finset (Sigma α))
    · rw [hlv', updVars_of_mem h]
      exact reflTransGen_normLv hterm lv υ y i
    · rw [hlv', updVars_of_not_mem h]
  -- the stratification invariant keeps `x₀` out of the environment rules
  have hrulefree : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t := by
    intro υ M t hrule hc
    obtain ⟨p, ⟨it, hit, hdv, hcov⟩, -⟩ := (xRuleOk_of_xRule hstrat hrule).2 _ hc
    cases it with
    | ded X t' => exact hfree _ X t' hit hcov
    | _ => simp [XItem.covered] at hcov
  -- so the facts do not move
  have hfacts : xFacts rc lv' Γ = xFacts rc lv Γ := by
    refine xFacts_congr_lv_of_ruleVars fun it hit p hp => hne p.1 p.2 fun hcp => ?_
    cases it with
    | pub w t => exact hrulefree _ (Term.var w) t (Or.inl ⟨w, rfl, hit⟩) (hcp ▸ hp)
    | know M t => exact hrulefree _ M t (Or.inr hit) (hcp ▸ hp)
    | _ => simp [XItem.ruleVars] at hp
  -- the records of `σ` bind normal values, and the recipes do not move at all
  have hsolnorm : ∀ (υ : S.Srt) (y : α υ) (t : Val S α ι υ), XItem.solFo y t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i) :=
    fun υ y t hit i => normal_of_mem_solFo hsat hnps
      (fun u _ i j => by rw [Subsingleton.elim i j]) hit i
  have hrec : ∀ (υ : S.Srt) (X : α υ) (M : Term S α υ), XItem.solSo X M ∈ Γ →
      rc υ X = M.subst rc := by
    intro υ X M hit
    obtain ⟨Θ, Θ', hsplit⟩ := List.append_of_mem hit
    exact hsat.ok_of_eq hsplit
  -- and the constraints read neither the facts nor `x₀`
  have hded : ∀ (υ : S.Srt) (X y : α υ) (pre tail : XSystem S α ι),
      Γ = pre ++ XItem.ded X (fun _ => Term.var y) :: tail →
      XItemOk E R false rc lv' Γ pre (XItem.ded X (fun _ => Term.var y) : XItem S α ι) := by
    intro υ X y pre tail hsplit
    have hok := hsat.ok_of_eq hsplit
    simp only [XItemOk] at hok ⊢
    have hyne : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ₀, x₀⟩ := by
      intro hcy
      refine hfree υ X (fun _ => Term.var y)
        (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)) ?_
      rw [← hcy]
      exact Set.mem_iUnion.mpr ⟨i₀, by simp⟩
    refine ⟨hok.1, ?_⟩
    have hval : Val.isubst lv' (fun _ => Term.var y : Val S α ι υ)
        = Val.isubst lv (fun _ => Term.var y) := by
      rw [isubst_var, isubst_var, hne υ y hyne]
    rw [hfacts, hval]
    exact hok.2
  -- so every item of the system holds again
  have hsat' : XSatBy E R false rc lv' Γ :=
    xRunsFrom_reduces (Γ' := Γ) (rc' := rc) hRE hres (fun q _ i => hred q.1 q.2 i) hsolnorm
      hded hrec (Δ := Γ) (p := []) (tail := []) (by simp) hsat
  refine ⟨lv', hsat', ?_⟩
  -- and the item that mentions `x₀` carries a term the measure loses
  obtain ⟨it, hit, q, hq, hvar⟩ := hmem
  obtain ⟨i₁, hvar'⟩ := Set.mem_iUnion.mp hvar
  rw [Subsingleton.elim i₁ i₀] at hvar'
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  refine measLt_of_t (multiLt_tMulti_of_lv hred (multiLt_itemTerms_of_lv hred hq ⟨i₀, ?_, ?_⟩))
  · intro hc
    have h1 : lv' τ₀ x₀ i₀ = lv τ₀ x₀ i₀ :=
      subst_eq_of_subst_eq (t := q.2 i₀) (σ := fun υ y => lv' υ y i₀)
        (σ' := fun υ y => lv υ y i₀) hc ⟨τ₀, x₀⟩ (Finset.mem_coe.mp hvar')
    have hnormal : Normal R (lv' τ₀ x₀ i₀) := by
      rw [hx₀]
      exact normal_normLv hterm lv τ₀ x₀ i₀
    exact hnn (h1 ▸ hnormal)
  · intro hc
    exact hnn (normal_of_mem_subterms hc
      (mem_subterms_of_mem_varFinset (Finset.mem_coe.mp hvar')))

end Norm

end Procedure
