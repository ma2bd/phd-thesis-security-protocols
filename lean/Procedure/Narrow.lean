import Procedure.Rank
import Procedure.Discard

/-!
# §4.4's `Narrowing`: the assignment rebuilt

`Narrowing` guesses a reduction inside the values: a subterm `t₀` of the frame and the constraints
is matched against a rewrite rule and replaced by that rule's right-hand side. The assignment has to
follow, because the constraints now ask for other values — and what they ask for is described by the
first-order problem

```
x₁ =? C₁[t₁{t₀ ↦ r},…,t_m{t₀ ↦ r}]   …   x_n =? C_n[t₁{t₀ ↦ r},…]
```

where the `Cᵢ` are the public contexts the old derivations are and the `tⱼ` the values of the rules
they used. That problem is in DAG-solved form — Lemma 4.20, whose second half
(`Procedure/Rank.lean`) is the measure that says so — and `Procedure/SoUnif.lean`'s unfolding solves
it. A value here is an `ι`-indexed family, so the problem splits into one problem over *terms* per
index, the variables being shared, and the unfolding applies index by index.

This file builds that assignment and reads the constraints' conditions back off it. The
assignment it returns is free off the variables the constraints ask for: the step's own rewrite
rule has variables of its own, and what they are worth is the caller's business (the thesis'
`μ₀`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Narrow

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}

/-- **The assignment a `Narrowing` step leaves, at the constraints.** Every constraint of the system
the step produces is satisfied by it, the recipes being the ones the step does not touch; and every
value only grows by reduction, which is the thesis' `xᵢλ ⟶*_R xᵢλ'`. The step's rewrite rule is
asked to be an `R`-reduction at every instance, which is what it is: a rule of `R` read through the
substitution the step guessed. -/
theorem exists_lv_narrows (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hstep : ∀ σ : Subst S α α, Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst σ) (ρ.target.subst σ))
    (hfresh : ∀ p ∈ ρ.target.varFinset, p ∉ xVars Γ)
    (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (hlv₀ : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv₀ τ y i)) :
    ∃ lv' : ∀ τ : S.Srt, α τ → Val S α ι τ,
      (∀ (τ : S.Srt) (X x : α τ), XItem.ded X (fun _ => Term.var x) ∈ Γ →
        XDed (xFacts rc lv' Γ') (rc τ X) (Val.isubst lv' (fun _ => Term.var x))) ∧
      (∀ (τ : S.Srt) (y : α τ), (∀ X : α τ, XItem.ded X (fun _ => Term.var y) ∉ Γ) →
        lv' τ y = lv₀ τ y) ∧
      ∀ (τ : S.Srt) (y : α τ) (i : ι),
        Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i) := by
  classical
  have hrc' : RcOk rc Γ' := by
    intro q hq
    rw [xPars_forall₂ hnar] at hq
    exact hrc q hq
  -- the variable each constraint asks for
  have keyask : ∀ (τ : S.Srt) (X : α τ), ∃ x : α τ,
      ∀ t : Val S α ι τ, XItem.ded X t ∈ Γ → t = fun _ => Term.var x := by
    intro τ X
    by_cases h : ∃ t : Val S α ι τ, XItem.ded X t ∈ Γ
    · obtain ⟨t, hit⟩ := h
      obtain ⟨x, rfl⟩ := hres.varRhs _ hit
      exact ⟨x, fun t' hit' => eq_of_ded_mem hwf hit' hit⟩
    · exact ⟨X, fun t hit => absurd ⟨t, hit⟩ h⟩
  choose askOf haskOf using keyask
  -- and the data of the constraint that asks for a given variable
  have key : ∀ (τ : S.Srt) (y : α τ), ∃ (X : α τ) (w w' : Val S α ι τ),
      ∀ X₀ : α τ, XItem.ded X₀ (fun _ => Term.var y) ∈ Γ →
        X₀ = X ∧ Val.isubst lv w = lv τ y ∧
          Val.vars w' ⊆ Val.vars w ∪ ↑ρ.target.varFinset ∧
          (∀ z ∈ Val.vars w, ∃ q : XFact S α ι,
            q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ ∧ z ∈ Val.vars q.2.2 ∧
              (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ (rc τ X).subterms) ∧
          (∀ lv'' : ∀ υ : S.Srt, α υ → Val S α ι υ,
            XDed (xFacts rc lv'' Γ') (rc τ X) (Val.isubst lv'' w')) ∧
          ∀ lv'' : ∀ υ : S.Srt, α υ → Val S α ι υ,
            (∀ q ∈ Val.vars w, ∀ i : ι,
              Relation.ReflTransGen (Step R) (lv q.1 q.2 i) (lv'' q.1 q.2 i)) →
            ∀ i : ι,
              Relation.ReflTransGen (Step R) (Val.isubst lv w i) (Val.isubst lv'' w' i) := by
    intro τ y
    by_cases h : ∃ X : α τ, XItem.ded X (fun _ => Term.var y) ∈ Γ
    · obtain ⟨X, hit⟩ := h
      obtain ⟨C, w, w', hC, hw, hsub, hused, hder, hredw⟩ :=
        exists_symb_of_narrows hnar hrc (xDed_of_xSatBy hsat hit)
      refine ⟨X, w, w', fun X₀ hit₀ =>
        ⟨?_, ?_, hsub, ?_, fun lv'' => ?_, fun lv'' hlv'' => hredw lv'' (fun i => hstep _) hlv''⟩⟩
      · have h1 : (⟨τ, X₀⟩ : Sigma α) = ⟨τ, X⟩ := eq_of_asked_eq hres hit₀ hit rfl
        simpa using h1
      · rw [hw]
        rfl
      · intro z hz
        obtain ⟨q, hq, hzq, hqsub⟩ := hused z hz
        exact ⟨q, hq, hzq, hqsub⟩
      · rw [← hC]
        exact hder rc lv'' hrc'
    · exact ⟨y, fun _ => Term.var y, fun _ => Term.var y, fun X₀ hit₀ => absurd ⟨X₀, hit₀⟩ h⟩
  choose Xof wof w'of hof using key
  -- the variables the problem constrains
  set asked : List (Sigma α) := (xDedList Γ).map fun p => (⟨p.1, askOf p.1 p.2⟩ : Sigma α)
    with haskeddef
  have hasked_mem : ∀ (τ : S.Srt) (X x : α τ), XItem.ded X (fun _ => Term.var x) ∈ Γ →
      (⟨τ, x⟩ : Sigma α) ∈ asked := by
    intro τ X x hit
    have hax : askOf τ X = x := by
      have h1 := haskOf τ X _ hit
      have h2 := congrFun h1 (Classical.arbitrary ι)
      exact (Term.var.inj h2).symm
    rw [haskeddef]
    refine List.mem_map.mpr ⟨⟨τ, X⟩, mem_xDedList.mpr (List.mem_map.mpr ⟨_, hit, rfl⟩), ?_⟩
    rw [hax]
  have hasked_ded : ∀ p ∈ asked, ∃ X : α p.1, XItem.ded X (fun _ => Term.var p.2) ∈ Γ := by
    intro p hp
    rw [haskeddef] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨it, hit, hd⟩ := List.mem_map.mp (mem_xDedList.mp hq)
    obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
    obtain ⟨x, rfl⟩ := hres.varRhs _ hit
    have hax : askOf q.1 q.2 = x := by
      have h1 := haskOf q.1 q.2 _ hit
      have h2 := congrFun h1 (Classical.arbitrary ι)
      exact (Term.var.inj h2).symm
    rw [hax]
    exact ⟨q.2, hit⟩
  -- the problem, index by index, and its acyclicity
  set U : ι → SoSys S α := fun j => ⟨asked, fun τ y => (w'of τ y) j⟩ with hUdef
  have hacy : ∀ j : ι, ∀ p ∈ (U j).vars, ¬ Relation.TransGen (U j).Dep p p := by
    intro j
    refine fun p hp => acyclic_of_lex (f := fun q : Sigma α => maxpar Γ (rc q.1 (Xof q.1 q.2)))
      (g := fun q : Sigma α => (rc q.1 (Xof q.1 q.2)).size) ?_ p
    rintro q₁ q₂ ⟨hq₁, hq₂, hdep⟩
    obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
    obtain ⟨X₁, hit₁⟩ := hasked_ded q₁ hq₁
    obtain ⟨rfl, -, hsub, hused, -, -⟩ := hof q₂.1 q₂.2 X₂ hit₂
    obtain ⟨rfl, -, -, -, -, -⟩ := hof q₁.1 q₁.2 X₁ hit₁
    -- the dependency lies in the old value, the rule's own variables being fresh
    have hq₁w : q₁ ∈ Val.vars (wof q₂.1 q₂.2) := by
      have h1 : q₁ ∈ Val.vars (w'of q₂.1 q₂.2) :=
        Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hdep⟩
      rcases hsub h1 with h2 | h2
      · exact h2
      · refine absurd ?_ (hfresh q₁ (Finset.mem_coe.mp h2))
        exact mem_xVars_of_mem_xValVars (Set.mem_biUnion hit₁
          (by rw [XItem.valVars]
              exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
                rw [Finset.mem_coe, Term.varFinset_var]
                exact Finset.mem_singleton_self _⟩))
    obtain ⟨p, hcovp, hlt⟩ :=
      covering_lt_of_uses hwf hstrat hrc hlevel hused q₁ hq₁w
    obtain rfl : p = (⟨q₁.1, Xof q₁.1 q₁.2⟩ : Sigma α) :=
      eq_of_xCovers_of_preResolved hres hit₁ hcovp
    rcases hlt with hlt | ⟨hle, hps⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hps⟩
  -- so it has a solution, index by index
  have hsol : ∀ j : ι, ∃ σ : Subst S α α, (U j).Solves σ ∧
      ∀ p : Sigma α, p ∉ (U j).vars → σ p.1 p.2 = lv₀ p.1 p.2 j := by
    intro j
    have hrank := SoSys.rankOk_of_acyclic (hacy j)
    obtain ⟨k, hk⟩ := SoSys.exists_rank_bound (U j)
    refine ⟨(U j).newSol k (fun υ z => lv₀ υ z j), SoSys.solves_newSol
      (SoSys.pow_solves hrank hk) _, fun p hp => SoSys.newSol_of_not_mem hp⟩
  choose σ hσsol hσoff using hsol
  set lv' : ∀ τ : S.Srt, α τ → Val S α ι τ := fun τ y j => σ j τ y with hlv'def
  -- what the problem's equations say, at the variables the constraints ask for and off them
  have hon : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ asked →
      lv' τ x = Val.isubst lv' (w'of τ x) := by
    intro τ x hx
    funext j
    have h1 := hσsol j ⟨τ, x⟩ hx
    simpa [Val.isubst, hUdef, hlv'def] using h1
  have hoff : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ∉ asked → lv' τ y = lv₀ τ y := by
    intro τ y hy
    funext j
    rw [hlv'def]
    exact hσoff j ⟨τ, y⟩ hy
  -- the reductions, by the induction the same measure gives
  have main : ∀ p : Sigma α, p ∈ asked → ∀ i : ι,
      Relation.ReflTransGen (Step R) (lv p.1 p.2 i) (lv' p.1 p.2 i) := by
    refine fun p => induction_of_lex
      (Dep := fun q₁ q₂ : Sigma α =>
        q₁ ∈ asked ∧ q₂ ∈ asked ∧ q₁ ∈ Val.vars (wof q₂.1 q₂.2))
      (f := fun q : Sigma α => maxpar Γ (rc q.1 (Xof q.1 q.2)))
      (g := fun q : Sigma α => (rc q.1 (Xof q.1 q.2)).size)
      (P := fun q : Sigma α => q ∈ asked → ∀ i : ι,
        Relation.ReflTransGen (Step R) (lv q.1 q.2 i) (lv' q.1 q.2 i)) ?_ ?_ p
    · -- a value is built from values the same comparison ranks below it
      rintro q₁ q₂ ⟨hq₁, hq₂, hdep⟩
      obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
      obtain ⟨X₁, hit₁⟩ := hasked_ded q₁ hq₁
      obtain ⟨rfl, -, -, hused, -, -⟩ := hof q₂.1 q₂.2 X₂ hit₂
      obtain ⟨rfl, -, -, -, -, -⟩ := hof q₁.1 q₁.2 X₁ hit₁
      obtain ⟨p, hcovp, hlt⟩ := covering_lt_of_uses hwf hstrat hrc hlevel hused q₁ hdep
      obtain rfl : p = (⟨q₁.1, Xof q₁.1 q₁.2⟩ : Sigma α) :=
        eq_of_xCovers_of_preResolved hres hit₁ hcovp
      rcases hlt with hlt | ⟨hle, hps⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hps⟩
    · -- so it suffices that the replacement is a reduction and the values it reaches into reduce
      rintro q₂ hdown hq₂ i
      obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
      obtain ⟨rfl, hw, -, -, -, hredw⟩ := hof q₂.1 q₂.2 X₂ hit₂
      rw [← hw, hon q₂.1 q₂.2 hq₂]
      refine hredw lv' (fun q hq i' => ?_) i
      by_cases hqa : q ∈ asked
      · exact hdown q ⟨hqa, hq₂, hq⟩ hqa i'
      · rw [hoff q.1 q.2 hqa]
        exact hlv₀ q.1 q.2 i'
  refine ⟨lv', fun τ X x hit => ?_, fun τ y hy => ?_, fun τ y i => ?_⟩
  · -- the constraint's condition, which is what the problem's equation says
    obtain ⟨rfl, -, -, -, hder, -⟩ := hof τ x X hit
    rw [isubst_var, hon τ x (hasked_mem τ _ x hit)]
    exact hder _
  · -- off the variables the constraints ask for, the assignment is the one given
    refine hoff τ y fun hc => ?_
    obtain ⟨X, hit⟩ := hasked_ded ⟨τ, y⟩ hc
    exact hy X hit
  · -- and everywhere, the value only grew by reduction
    by_cases hya : (⟨τ, y⟩ : Sigma α) ∈ asked
    · exact main ⟨τ, y⟩ hya i
    · rw [hoff τ y hya]
      exact hlv₀ τ y i

end Narrow

end Procedure
