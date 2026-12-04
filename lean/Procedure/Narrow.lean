import Procedure.Rank
import Procedure.Discard
import Procedure.Diagonal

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
they used. That problem is in DAG-solved form — `lem:rank`, whose second half
(`Procedure/Rank.lean`) is the measure that says so — and `Procedure/SoUnif.lean`'s unfolding solves
it.

This file builds that assignment, reads the constraints' conditions back off it, and then carries
the *whole* system across the step. The assignment it builds is free off the variables the
constraints ask for: the step's own rewrite rule has variables of its own, and what they are worth
is the caller's business (the thesis' `μ₀`).

What the other items need is the one property the construction gives besides the constraints: every
value only grows by *reduction*, `xᵢλ ⟶*_R xᵢλ'`. The equations and disequations follow because a
reduction is an `E`-equality as soon as `R` is sound for `E`; the normalisation conditions and the
records follow because what they constrain is normal already, so the reduction there is empty —
which is where `prop:inv_calN` comes in, the records of `σ` being subterms of the normalised terms.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

section Asked

variable [DecidableEq (Sigma α)] {Γ : XSystem S α}

/-- **A variable a constraint asks for is a variable of the system**, that constraint's own value
mentioning it. -/
theorem mem_xVars_of_ded {υ : S.Srt} {X y : α υ}
    (hit : XItem.ded X (Term.var y) ∈ Γ) : (⟨υ, y⟩ : Sigma α) ∈ xVars Γ := by
  refine mem_xVars_of_mem_xValVars (Set.mem_biUnion hit ?_)
  rw [XItem.valVars, Finset.mem_coe, Term.varFinset_var]
  exact Finset.mem_singleton_self _

end Asked

section Narrow

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : Subst S α α} {Γ Γ' : XSystem S α} {ρ : ElemRepl S α}

/-- **The first-order problem a pre-resolved system describes, solved.** Each constraint asks for a
variable and its derivation says what that variable is — a value built from the values of the rules
the derivation uses, which other constraints ask for. `lem:rank`'s second half ranks those below the
constraint's own recipe (`covering_lt_of_uses`), so the problem is acyclic and can be *unfolded*:
it is a first-order system, which `Procedure/SoUnif.lean`'s machinery solves.

What the caller supplies, constraint by constraint, is the value its derivation computes (`wof`),
the value the step replaces it by (`w'of`, whose variables are the old ones and the fresh ones of
`b`), the facts the new derivation reads (`F`, which may depend on the assignment being built), and
the two properties that make the unfolding work: the old value is the assignment's (`hof`'s second
clause) and the replacement is a *reduction* once the variables it reaches are settled (the last
clause). The one delicate point is that the reduction has to hold at the assignment being built, and
that is proved rather than assumed: the variables of the redex `a` are settled, those the
replacement reaches being dependencies of the value it fires in and their instances being normal
already (`hnorm₀`). -/
theorem exists_lv_of_symb (hwf : XSysWF Γ) (hres : XPreResolved Γ)
    {υ₀ : S.Srt} {a b : Term S α υ₀} (hfresh : ∀ p ∈ b.varFinset, p ∉ xVars Γ)
    (hnorm₀ : ∀ p ∈ a.varFinset, Normal R (lv p.1 p.2))
    (lv₀ : Subst S α α)
    (hlv₀ : ∀ (τ : S.Srt) (y : α τ),
      Relation.ReflTransGen (Step R) (lv τ y) (lv₀ τ y))
    (hagree₀ : ∀ p ∈ a.varFinset, lv₀ p.1 p.2 = lv p.1 p.2)
    (hkey₀ : Relation.ReflTransGen (Step R) (a.subst lv₀) (b.subst lv₀))
    (F : Subst S α α → Set (XFact S α))
    (Xof : ∀ τ : S.Srt, α τ → α τ) (wof w'of : Subst S α α)
    (hof : ∀ (τ : S.Srt) (y : α τ) (X₀ : α τ), XItem.ded X₀ (Term.var y) ∈ Γ →
      X₀ = Xof τ y ∧
        Relation.ReflTransGen (Step R) (lv τ y) ((wof τ y).subst lv) ∧
        (w'of τ y).varFinset ⊆ (wof τ y).varFinset ∪ b.varFinset ∧
        (∀ z ∈ (wof τ y).varFinset, ∀ Y : α z.1, XItem.ded Y (Term.var z.2) ∈ Γ →
          maxpar Γ (rc z.1 Y) < maxpar Γ (rc τ (Xof τ y)) ∨
            (maxpar Γ (rc z.1 Y) ≤ maxpar Γ (rc τ (Xof τ y)) ∧
              (rc z.1 Y).size < (rc τ (Xof τ y)).size)) ∧
        (∀ lv'' : Subst S α α,
          XDed (F lv'') (rc τ (Xof τ y)) ((w'of τ y).subst lv'')) ∧
        ∀ lv'' : Subst S α α,
          ((∀ p ∈ a.varFinset, p ∈ (wof τ y).varFinset) →
            Relation.ReflTransGen (Step R) (a.subst lv'') (b.subst lv'')) →
          (∀ q ∈ (wof τ y).varFinset,
            Relation.ReflTransGen (Step R) (lv q.1 q.2) (lv'' q.1 q.2)) →
          Relation.ReflTransGen (Step R) ((wof τ y).subst lv) ((w'of τ y).subst lv'')) :
    ∃ lv' : Subst S α α,
      (∀ (τ : S.Srt) (X x : α τ), XItem.ded X (Term.var x) ∈ Γ →
        XDed (F lv') (rc τ X) (lv' τ x)) ∧
      (∀ (τ : S.Srt) (y : α τ), (∀ X : α τ, XItem.ded X (Term.var y) ∉ Γ) →
        lv' τ y = lv₀ τ y) ∧
      (∀ (τ : S.Srt) (X x : α τ), XItem.ded X (Term.var x) ∈ Γ →
        lv' τ x = (w'of τ x).subst lv') ∧
      (∀ (τ : S.Srt) (y : α τ),
        Relation.ReflTransGen (Step R) (lv τ y) (lv' τ y)) ∧
      ∀ V : Set (Sigma α),
        (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
          w'of p.1 p.2 = wof p.1 p.2 ∧ ↑(wof p.1 p.2).varFinset ⊆ V ∧
            (wof p.1 p.2).subst lv₀ = lv₀ p.1 p.2) →
        ∀ p ∈ V, lv' p.1 p.2 = lv₀ p.1 p.2 := by
  classical
  -- the variable each constraint asks for
  have keyask : ∀ (τ : S.Srt) (X : α τ), ∃ x : α τ,
      ∀ t : Term S α τ, XItem.ded X t ∈ Γ → t = Term.var x := by
    intro τ X
    by_cases h : ∃ t : Term S α τ, XItem.ded X t ∈ Γ
    · obtain ⟨t, hit⟩ := h
      obtain ⟨x, rfl⟩ := hres.varRhs _ hit
      exact ⟨x, fun t' hit' => eq_of_ded_mem hwf hit' hit⟩
    · exact ⟨X, fun t hit => absurd ⟨t, hit⟩ h⟩
  choose askOf haskOf using keyask
  -- the variables the problem constrains
  set asked : List (Sigma α) := (xDedList Γ).map fun p => (⟨p.1, askOf p.1 p.2⟩ : Sigma α)
    with haskeddef
  have hasked_mem : ∀ (τ : S.Srt) (X x : α τ), XItem.ded X (Term.var x) ∈ Γ →
      (⟨τ, x⟩ : Sigma α) ∈ asked := by
    intro τ X x hit
    have hax : askOf τ X = x := (Term.var.inj (haskOf τ X _ hit)).symm
    rw [haskeddef]
    refine List.mem_map.mpr ⟨⟨τ, X⟩, mem_xDedList.mpr (List.mem_map.mpr ⟨_, hit, rfl⟩), ?_⟩
    rw [hax]
  have hasked_ded : ∀ p ∈ asked, ∃ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ := by
    intro p hp
    rw [haskeddef] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨it, hit, hd⟩ := List.mem_map.mp (mem_xDedList.mp hq)
    obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
    obtain ⟨x, rfl⟩ := hres.varRhs _ hit
    have hax : askOf q.1 q.2 = x := (Term.var.inj (haskOf q.1 q.2 _ hit)).symm
    rw [hax]
    exact ⟨q.2, hit⟩
  -- the problem and its acyclicity
  set U : SoSys S α := ⟨asked, w'of⟩ with hUdef
  have hacy : ∀ p ∈ U.vars, ¬ Relation.TransGen U.Dep p p := by
    refine fun p hp => acyclic_of_lex (f := fun q : Sigma α => maxpar Γ (rc q.1 (Xof q.1 q.2)))
      (g := fun q : Sigma α => (rc q.1 (Xof q.1 q.2)).size) ?_ p
    rintro q₁ q₂ ⟨hq₁, hq₂, hdep⟩
    obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
    obtain ⟨X₁, hit₁⟩ := hasked_ded q₁ hq₁
    obtain ⟨rfl, -, hsub, hrank, -, -⟩ := hof q₂.1 q₂.2 X₂ hit₂
    obtain ⟨rfl, -, -, -, -, -⟩ := hof q₁.1 q₁.2 X₁ hit₁
    -- the dependency lies in the old value, the rule's own variables being fresh
    have hq₁w : q₁ ∈ (wof q₂.1 q₂.2).varFinset := by
      rcases Finset.mem_union.mp (hsub hdep) with h2 | h2
      · exact h2
      · exact absurd (mem_xVars_of_ded hit₁) (hfresh q₁ h2)
    exact hrank q₁ hq₁w (Xof q₁.1 q₁.2) hit₁
  -- so it has a solution
  have hrank := SoSys.rankOk_of_acyclic hacy
  obtain ⟨k, hk⟩ := SoSys.exists_rank_bound U
  set lv' : Subst S α α := U.newSol k lv₀ with hlv'def
  -- what the problem's equations say, at the variables the constraints ask for and off them
  have hon : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ asked →
      lv' τ x = (w'of τ x).subst lv' := fun τ x hx =>
    SoSys.solves_newSol (SoSys.pow_solves hrank hk) lv₀ ⟨τ, x⟩ hx
  have hoff : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ∉ asked → lv' τ y = lv₀ τ y :=
    fun τ y hy => SoSys.newSol_of_not_mem (p := ⟨τ, y⟩) hy
  -- a value is built from values the same comparison ranks below it
  have hlex : ∀ q₁ q₂ : Sigma α,
      (q₁ ∈ asked ∧ q₂ ∈ asked ∧ q₁ ∈ (wof q₂.1 q₂.2).varFinset) →
      maxpar Γ (rc q₁.1 (Xof q₁.1 q₁.2)) < maxpar Γ (rc q₂.1 (Xof q₂.1 q₂.2)) ∨
        (maxpar Γ (rc q₁.1 (Xof q₁.1 q₁.2)) ≤ maxpar Γ (rc q₂.1 (Xof q₂.1 q₂.2)) ∧
          (rc q₁.1 (Xof q₁.1 q₁.2)).size < (rc q₂.1 (Xof q₂.1 q₂.2)).size) := by
    rintro q₁ q₂ ⟨hq₁, hq₂, hdep⟩
    obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
    obtain ⟨X₁, hit₁⟩ := hasked_ded q₁ hq₁
    obtain ⟨rfl, -, -, hrank, -, -⟩ := hof q₂.1 q₂.2 X₂ hit₂
    obtain ⟨rfl, -, -, -, -, -⟩ := hof q₁.1 q₁.2 X₁ hit₁
    exact hrank q₁ hdep (Xof q₁.1 q₁.2) hit₁
  -- where the replacement changed nothing, the assignment does not move either
  have stable : ∀ V : Set (Sigma α),
      (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
        w'of p.1 p.2 = wof p.1 p.2 ∧ ↑(wof p.1 p.2).varFinset ⊆ V ∧
          (wof p.1 p.2).subst lv₀ = lv₀ p.1 p.2) →
      ∀ p ∈ V, lv' p.1 p.2 = lv₀ p.1 p.2 := by
    intro V hV
    refine fun p => induction_of_lex
      (Dep := fun q₁ q₂ : Sigma α =>
        q₁ ∈ asked ∧ q₂ ∈ asked ∧ q₁ ∈ (wof q₂.1 q₂.2).varFinset)
      (f := fun q : Sigma α => maxpar Γ (rc q.1 (Xof q.1 q.2)))
      (g := fun q : Sigma α => (rc q.1 (Xof q.1 q.2)).size)
      (P := fun q : Sigma α => q ∈ V → lv' q.1 q.2 = lv₀ q.1 q.2) hlex ?_ p
    rintro q₂ hdown hq₂V
    by_cases hq₂ : q₂ ∈ asked
    · obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
      obtain ⟨heq, hsubV, hval⟩ := hV q₂ hq₂V X₂ hit₂
      have hvals : ∀ q ∈ (wof q₂.1 q₂.2).varFinset, lv' q.1 q.2 = lv₀ q.1 q.2 := by
        intro q hq
        by_cases hqa : q ∈ asked
        · exact hdown q ⟨hqa, hq₂, hq⟩ (hsubV (Finset.mem_coe.mpr hq))
        · exact hoff q.1 q.2 hqa
      refine Eq.trans ?_ hval
      rw [hon q₂.1 q₂.2 hq₂, heq]
      exact Term.subst_congr fun q hq => hvals q hq
    · exact hoff q₂.1 q₂.2 hq₂
  -- the reductions, by the induction the same measure gives
  have main : ∀ p : Sigma α, p ∈ asked →
      Relation.ReflTransGen (Step R) (lv p.1 p.2) (lv' p.1 p.2) := by
    refine fun p => induction_of_lex
      (Dep := fun q₁ q₂ : Sigma α =>
        q₁ ∈ asked ∧ q₂ ∈ asked ∧ q₁ ∈ (wof q₂.1 q₂.2).varFinset)
      (f := fun q : Sigma α => maxpar Γ (rc q.1 (Xof q.1 q.2)))
      (g := fun q : Sigma α => (rc q.1 (Xof q.1 q.2)).size)
      (P := fun q : Sigma α => q ∈ asked →
        Relation.ReflTransGen (Step R) (lv q.1 q.2) (lv' q.1 q.2)) hlex ?_ p
    · -- so it suffices that the replacement is a reduction and the values it reaches into reduce
      rintro q₂ hdown hq₂
      obtain ⟨X₂, hit₂⟩ := hasked_ded q₂ hq₂
      obtain ⟨rfl, hw, -, -, -, hredw⟩ := hof q₂.1 q₂.2 X₂ hit₂
      rw [hon q₂.1 q₂.2 hq₂]
      refine hw.trans (hredw lv' (fun hsub => ?_) (fun q hq => ?_))
      · -- the redex's variables are settled: the ones it reaches are dependencies, and normal
        have hag : ∀ p ∈ a.varFinset, lv' p.1 p.2 = lv₀ p.1 p.2 := by
          intro p hp
          by_cases hpa : p ∈ asked
          · rw [hagree₀ p hp]
            exact ((hnorm₀ p hp).eq_of_reflTransGen (hdown p ⟨hpa, hq₂, hsub p hp⟩ hpa)).symm
          · rw [hoff p.1 p.2 hpa]
        have h1 : a.subst lv' = a.subst lv₀ := Term.subst_congr fun p hp => hag p hp
        have h2 : b.subst lv' = b.subst lv₀ :=
          Term.subst_congr fun p hp => by
            refine hoff p.1 p.2 fun hc => ?_
            obtain ⟨X, hit⟩ := hasked_ded p hc
            exact hfresh p hp (mem_xVars_of_ded hit)
        rw [h1, h2]
        exact hkey₀
      · by_cases hqa : q ∈ asked
        · exact hdown q ⟨hqa, hq₂, hq⟩ hqa
        · rw [hoff q.1 q.2 hqa]
          exact hlv₀ q.1 q.2
  refine ⟨lv', fun τ X x hit => ?_, fun τ y hy => ?_,
    fun τ X x hit => hon τ x (hasked_mem τ X x hit), fun τ y => ?_, stable⟩
  · -- the constraint's condition, which is what the problem's equation says
    obtain ⟨rfl, -, -, -, hder, -⟩ := hof τ x X hit
    rw [hon τ x (hasked_mem τ _ x hit)]
    exact hder _
  · -- off the variables the constraints ask for, the assignment is the one given
    refine hoff τ y fun hc => ?_
    obtain ⟨X, hit⟩ := hasked_ded ⟨τ, y⟩ hc
    exact hy X hit
  · -- and everywhere, the value only grew by reduction
    by_cases hya : (⟨τ, y⟩ : Sigma α) ∈ asked
    · exact main ⟨τ, y⟩ hya
    · rw [hoff τ y hya]
      exact hlv₀ τ y

/-- **The assignment a `Narrowing` step leaves, at the constraints.** Every constraint of the system
the step produces is satisfied by it, the recipes being the ones the step does not touch; and every
value only grows by reduction, which is the thesis' `xᵢλ ⟶*_R xᵢλ'`.

The step's rewrite rule is asked to be an `R`-reduction **at the assignment given**, which is what
the thesis' premises give: the redex's instance `t₀λ` is `lμ₀`, and the rule of `R` applies to it.
That the same holds at the assignment being built is *proved*, not assumed, and this is the one
place the construction has to be careful: the reduction at the new assignment justifies the
replacement inside a value, and it is only available once the variables of the redex are settled —
which they are, those the replacement reaches being dependencies of the value it fires in, and their
instances being normal already (`hnorm₀`). -/
theorem exists_lv_narrows (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hfresh : ∀ p ∈ ρ.target.varFinset, p ∉ xVars Γ)
    (hnorm₀ : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, Normal R (lv p.1 p.2))
    (hkey : Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv) (ρ.target.subst lv)) :
    ∃ lv' : Subst S α α,
      (∀ (τ : S.Srt) (X x : α τ), XItem.ded X (Term.var x) ∈ Γ →
        XDed (xFacts rc lv' Γ') (rc τ X) (lv' τ x)) ∧
      (∀ (τ : S.Srt) (y : α τ), (∀ X : α τ, XItem.ded X (Term.var y) ∉ Γ) →
        lv' τ y = lv τ y) ∧
      (∀ (τ : S.Srt) (y : α τ),
        Relation.ReflTransGen (Step R) (lv τ y) (lv' τ y)) ∧
      ∀ V : Set (Sigma α),
        (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
          ∀ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u →
            (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc p.1 X).subterms →
            (∀ z ∈ u.varFinset, z ∈ V) ∧
              (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
                (ν : S.Srt) × Term S α ν) ∉ u.subterms) →
        ∀ p ∈ V, lv' p.1 p.2 = lv p.1 p.2 := by
  classical
  have hrc' : RcOk rc Γ' := by
    intro q hq
    rw [xPars_forall₂ hnar] at hq
    exact hrc q hq
  -- and the data of the constraint that asks for a given variable
  have key : ∀ (τ : S.Srt) (y : α τ), ∃ (X : α τ) (w w' : Term S α τ),
      ∀ X₀ : α τ, XItem.ded X₀ (Term.var y) ∈ Γ →
        X₀ = X ∧ Relation.ReflTransGen (Step R) (lv τ y) (w.subst lv) ∧
          w'.varFinset ⊆ w.varFinset ∪ ρ.target.varFinset ∧
          (∀ z ∈ w.varFinset, ∀ Y : α z.1, XItem.ded Y (Term.var z.2) ∈ Γ →
            maxpar Γ (rc z.1 Y) < maxpar Γ (rc τ X) ∨
              (maxpar Γ (rc z.1 Y) ≤ maxpar Γ (rc τ X) ∧
                (rc z.1 Y).size < (rc τ X).size)) ∧
          (∀ lv'' : Subst S α α,
            XDed (xFacts rc lv'' Γ') (rc τ X) (w'.subst lv'')) ∧
          (∀ lv'' : Subst S α α,
            ((∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ w.varFinset) →
              Relation.ReflTransGen (Step R)
                ((Term.app ρ.head rfl ρ.args).subst lv'') (ρ.target.subst lv'')) →
            (∀ q ∈ w.varFinset,
              Relation.ReflTransGen (Step R) (lv q.1 q.2) (lv'' q.1 q.2)) →
            Relation.ReflTransGen (Step R) (w.subst lv) (w'.subst lv'')) ∧
          (∀ z ∈ w.varFinset, ∃ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u ∧
            z ∈ u.varFinset ∧
              (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc τ X).subterms) ∧
          w.subst lv = lv τ y ∧
          ((∀ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u →
            (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc τ X).subterms →
            (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
              (ν : S.Srt) × Term S α ν) ∉ u.subterms) → w' = w) := by
    intro τ y
    by_cases h : ∃ X : α τ, XItem.ded X (Term.var y) ∈ Γ
    · obtain ⟨X, hit⟩ := h
      obtain ⟨C, w, w', hC, hw, hsub, hused, hder, hredw, hfixw⟩ :=
        exists_symb_of_narrows hnar hrc (xDed_of_xSatBy hsat hit)
      refine ⟨X, w, w', fun X₀ hit₀ => ⟨?_, ?_, hsub, ?_, fun lv'' => ?_, hredw,
        fun z hz => ?_, hw, hfixw⟩⟩
      · have h1 : (⟨τ, X₀⟩ : Sigma α) = ⟨τ, X⟩ := eq_of_asked_eq hres hit₀ hit rfl
        simpa using h1
      · rw [hw]
        rfl
      · -- `lem:rank`'s second half, at the variables the value is built from
        intro z hz Y hitY
        obtain ⟨p, hcovp, hlt⟩ := covering_lt_of_uses hwf hrc hlevel
          (fun ν M t hrule => (xRuleOk_of_xRule hstrat hrule).on) hused z hz
          (mem_xCovered_of_ded_var hitY)
        obtain rfl : p = (⟨z.1, Y⟩ : Sigma α) := eq_of_xCovers_of_preResolved hres hitY hcovp
        rcases hlt with hlt | ⟨hle, hps⟩
        · exact Or.inl hlt
        · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hps⟩
      · rw [← hC]
        exact hder rc lv'' hrc'
      · -- the variables the value is built from are those of the rules the recipe reads
        obtain ⟨q, hq, hzq, hsubq⟩ := hused z hz
        obtain ⟨M, u, hrule, hM, hu⟩ := exists_xRule_of_mem_xFacts (fun _ _ => rfl) hq
        rw [Term.subst_id] at hM hu
        refine ⟨q.1, M, u, hrule, ?_, ?_⟩
        · rw [hu]
          exact hzq
        · rw [← hM]
          exact hsubq
    · exact ⟨y, Term.var y, Term.var y, fun X₀ hit₀ => absurd ⟨X₀, hit₀⟩ h⟩
  choose Xof wof w'of hof using key
  have hof6 : ∀ (τ : S.Srt) (y : α τ) (X₀ : α τ),
      XItem.ded X₀ (Term.var y) ∈ Γ →
      X₀ = Xof τ y ∧
        Relation.ReflTransGen (Step R) (lv τ y) ((wof τ y).subst lv) ∧
        (w'of τ y).varFinset ⊆ (wof τ y).varFinset ∪ ρ.target.varFinset ∧
        (∀ z ∈ (wof τ y).varFinset, ∀ Y : α z.1, XItem.ded Y (Term.var z.2) ∈ Γ →
          maxpar Γ (rc z.1 Y) < maxpar Γ (rc τ (Xof τ y)) ∨
            (maxpar Γ (rc z.1 Y) ≤ maxpar Γ (rc τ (Xof τ y)) ∧
              (rc z.1 Y).size < (rc τ (Xof τ y)).size)) ∧
        (∀ lv'' : Subst S α α,
          XDed (xFacts rc lv'' Γ') (rc τ (Xof τ y)) ((w'of τ y).subst lv'')) ∧
        ∀ lv'' : Subst S α α,
          ((∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ (wof τ y).varFinset) →
            Relation.ReflTransGen (Step R)
              ((Term.app ρ.head rfl ρ.args).subst lv'') (ρ.target.subst lv'')) →
          (∀ q ∈ (wof τ y).varFinset,
            Relation.ReflTransGen (Step R) (lv q.1 q.2) (lv'' q.1 q.2)) →
          Relation.ReflTransGen (Step R) ((wof τ y).subst lv) ((w'of τ y).subst lv'') := by
    intro τ y X₀ hit₀
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -⟩ := hof τ y X₀ hit₀
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨lv', hcon, hoff, -, hred, hstable⟩ :=
    exists_lv_of_symb hwf hres hfresh hnorm₀ lv (fun _ _ => .refl) (fun _ _ => rfl) hkey
      (fun lv'' => xFacts rc lv'' Γ') Xof wof w'of hof6
  refine ⟨lv', hcon, hoff, hred, fun V hV p hp => hstable V (fun q hq X hitX => ?_) p hp⟩
  have hVq := hV q hq X hitX
  obtain ⟨rfl, -, -, -, -, -, hvarsrule, hwval, hfixw⟩ := hof q.1 q.2 X hitX
  refine ⟨hfixw fun υ M u hrule hsubt => (hVq υ M u hrule hsubt).2, fun z hz => ?_, hwval⟩
  obtain ⟨υ, M, u, hrule, hzu, hsubt⟩ := hvarsrule z (Finset.mem_coe.mp hz)
  exact (hVq υ M u hrule hsubt).1 z hzu

end Narrow

/-! ## The unifier the step applies -/

section Absorb

variable [DecidableEq (Sigma α)] {R : Rules S α}
  {lv lv' : Subst S α α} {Γ : XSystem S α} {ρ : ElemRepl S α}

/-- **A variable of the redex has a normal instance**, being a variable of one of the arguments the
step records as reduced. -/
theorem normal_of_mem_varFinset_args
    (hargs : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv))
    {p : Sigma α} (hp : p ∈ (Term.app ρ.head rfl ρ.args).varFinset) :
    Normal R (lv p.1 p.2) := by
  rw [Term.varFinset_app, Finset.mem_biUnion] at hp
  obtain ⟨k, -, hk⟩ := hp
  exact normal_of_mem_subterms (hargs k) (mem_subterms_of_mem_varFinset (σ := lv) hk)

/-- **The assignment a `Narrowing` step leaves unifies what the step unified**, so it absorbs the
step's own unifier — which is what `XSatBy.narrowing` asks of it. The redex's instance is unchanged
because its variables had normal instances already, and the rule's own variables are untouched
because they are fresh for the system; so the new assignment unifies the redex with the rule's
left-hand side just as the old one did, and a most general unifier has it as an instance. -/
theorem compFo_narrows {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
    (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)])
    (hmatch : (Term.app ρ.head rfl ρ.args).subst lv = l.subst lv)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hnorm₀ : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, Normal R (lv p.1 p.2))
    (hred : ∀ (τ : S.Srt) (y : α τ),
      Relation.ReflTransGen (Step R) (lv τ y) (lv' τ y))
    (hfix : ∀ p : Sigma α, p ∉ xVars Γ → lv' p.1 p.2 = lv p.1 p.2) :
    compFo μ lv' = lv' := by
  refine compFo_of_mgu hmgu fun e he => ?_
  obtain rfl : e = (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α) :=
    List.mem_singleton.mp he
  have h1 : (Term.app ρ.head rfl ρ.args).subst lv' = (Term.app ρ.head rfl ρ.args).subst lv :=
    Term.subst_congr fun p hp => ((hnorm₀ p hp).eq_of_reflTransGen (hred p.1 p.2)).symm
  have h2 : l.subst lv' = l.subst lv :=
    Term.subst_congr fun p hp => hfix p (hlfresh p hp)
  change (Term.app ρ.head rfl ρ.args).subst lv' = l.subst lv'
  rw [h1, h2]
  exact hmatch

end Absorb

/-! ## The satisfaction the step leaves -/

section Transfer

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv lv' : Subst S α α} {Γ Γ' : XSystem S α} {ρ : ElemRepl S α}

/-- **An item of the system a `Narrowing` step leaves holds under the new assignment.** The
constraints hold by construction; the equations and disequations because the assignment only moved
by reduction and `R` is sound for `E`; and the normalisation conditions and the records because what
they constrain is normal already, so that the reduction is empty there. -/
theorem XItemOk.narrows (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hres : XPreResolved Γ)
    (hkey : Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv') (ρ.target.subst lv'))
    (hred : ∀ (τ : S.Srt) (y : α τ),
      Relation.ReflTransGen (Step R) (lv τ y) (lv' τ y))
    (hcon : ∀ (τ : S.Srt) (X x : α τ), XItem.ded X (Term.var x) ∈ Γ →
      XDed (xFacts rc lv' Γ') (rc τ X) (lv' τ x))
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Term S α τ), XItem.solFo x t ∈ Γ →
      Normal R (t.subst lv))
    {pre pre' : XSystem S α} (hpars : xPars pre = xPars pre')
    {it it' : XItem S α} (hmem : it ∈ Γ) (hnarr : XItem.Narrows ρ it it')
    (h : XItemOk E R false rc lv Γ pre it) : XItemOk E R false rc lv' Γ' pre' it' := by
  have hconv : ∀ {υ : S.Srt} {s s' : Term S α υ}, SynReplaces ρ s s' →
      Conv E (s.subst lv) (s'.subst lv') := fun hrep =>
    conv_of_reflTransGen_sound hRE (reflTransGen_of_replaces hkey hred hrep)
  cases hnarr with
  | pub w => exact trivial
  | know M _ => exact trivial
  | eqn Zs M N => exact trivial
  | @ded υ X t t' hrep =>
    obtain ⟨y, rfl⟩ := hres.varRhs _ hmem
    obtain rfl : t' = Term.var y := hrep.var_inv
    exact ⟨xRecipe_mono hpars.subset h.1, hcon υ X y hmem⟩
  | eq hu hv =>
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hconv hu))
      (Relation.EqvGen.trans _ _ _ h (hconv hv))
  | neq hu hv =>
    exact fun hc => h (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ (hconv hu) hc) (Relation.EqvGen.symm _ _ (hconv hv)))
  | @norm υ t =>
    change Normal R (t.subst lv')
    rw [← h.eq_of_reflTransGen (reflTransGen_isubst hred t)]
    exact h
  | @solFo υ y t =>
    change lv' υ y = t.subst lv'
    have hn : Normal R (t.subst lv) := hsol υ y t hmem
    have hnx : Normal R (lv υ y) := h ▸ hn
    rw [← hnx.eq_of_reflTransGen (hred υ y),
      ← hn.eq_of_reflTransGen (reflTransGen_isubst hred t)]
    exact h
  | solSo X M => exact h

/-- **The run the step leaves**, item by item: the replacement changes no parameter, so each item
of the new system is read at the same arity as the one it comes from. -/
theorem xRunsFrom_narrows
    (hitem : ∀ (pre pre' : XSystem S α) (it it' : XItem S α), xPars pre = xPars pre' →
      it ∈ Γ → XItem.Narrows ρ it it' → XItemOk E R false rc lv Γ pre it →
      XItemOk E R false rc lv' Γ' pre' it') :
    ∀ {Δ Δ' : XSystem S α}, List.Forall₂ (XItem.Narrows ρ) Δ Δ' → Δ ⊆ Γ →
      ∀ pre pre' : XSystem S α, xPars pre = xPars pre' →
        XRunsFrom E R false rc lv Γ pre Δ → XRunsFrom E R false rc lv' Γ' pre' Δ' := by
  intro Δ Δ' hnar
  induction hnar with
  | nil => intro _ _ _ _ _; exact trivial
  | @cons it it' Δ₀ Δ₀' hhd htl ih =>
    intro hsub pre pre' hpars h
    refine ⟨hitem pre pre' it it' hpars (hsub (List.mem_cons_self ..)) hhd h.1,
      ih (fun jt hjt => hsub (List.mem_cons_of_mem _ hjt)) (pre ++ [it]) (pre' ++ [it']) ?_ h.2⟩
    rw [xPars_append, xPars_append, hpars,
      xPars_forall₂ (List.Forall₂.cons hhd (List.Forall₂.nil))]

/-- **The bookkeeping that follows the replacement**: the step records the narrowed term's
arguments as reduced and applies the unifier. This is `Constrain`'s shape — a normalisation
condition and a unifier — with the conditions read under the assignment the replacement left. -/
theorem XSatBy.narrowing {μ : Subst S α α} (xs : List (Sigma α)) (hlv : compFo μ lv = lv)
    (hμ : FoOk μ (Γ ++ xNorms ρ))
    (hargs : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv))
    (hsat : XSatBy E R false rc lv Γ) :
    XSatBy E R false rc lv (xSubstFo μ (Γ ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  refine XSatBy.substFo_records hlv hμ xs
    (XSatBy.append_tail (XRunsFrom.of_forall_mem fun it hit => ?_) hsat)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  exact hargs i

end Transfer

section Total

/-! ## The system the replacement leaves

`Narrowing`'s premise names the system `Σ{t₀ ↦ r}` as a *relation* — `Forall₂ (XItem.Narrows ρ)` —
because the replacement is defined inductively, not as a function. What the progression lemma needs
is that such a system exists, which is §2.5's `Replaces.total` read item by item. -/

/-- **A term has a replacement.** -/
theorem exists_synReplaces_val {ρ : ElemRepl S α} {τ : S.Srt} (t : Term S α τ) :
    ∃ t' : Term S α τ, SynReplaces ρ t t' :=
  Replaces.total (E := (∅ : Rules S α)) ρ t

/-- **And so has an item**: the equations, the normalisation conditions and the records of `σ` keep
theirs, as §4.1.2 asks. -/
theorem exists_narrows {ρ : ElemRepl S α} (it : XItem S α) :
    ∃ jt : XItem S α, XItem.Narrows ρ it jt := by
  cases it with
  | pub w => exact ⟨_, .pub w⟩
  | ded X t => obtain ⟨t', ht⟩ := exists_synReplaces_val (ρ := ρ) t; exact ⟨_, .ded X ht⟩
  | know M t => obtain ⟨t', ht⟩ := exists_synReplaces_val (ρ := ρ) t; exact ⟨_, .know M ht⟩
  | eq u v =>
    obtain ⟨u', hu⟩ := exists_synReplaces_val (ρ := ρ) u
    obtain ⟨v', hv⟩ := exists_synReplaces_val (ρ := ρ) v
    exact ⟨_, .eq hu hv⟩
  | neq u v =>
    obtain ⟨u', hu⟩ := exists_synReplaces_val (ρ := ρ) u
    obtain ⟨v', hv⟩ := exists_synReplaces_val (ρ := ρ) v
    exact ⟨_, .neq hu hv⟩
  | eqn Zs M N => exact ⟨_, .eqn Zs M N⟩
  | norm t => exact ⟨_, .norm t⟩
  | solFo x t => exact ⟨_, .solFo x t⟩
  | solSo X M => exact ⟨_, .solSo X M⟩

/-- **So the whole system has one.** -/
theorem exists_narrows_system {ρ : ElemRepl S α} :
    ∀ Γ : XSystem S α, ∃ Γ'' : XSystem S α, List.Forall₂ (XItem.Narrows ρ) Γ Γ''
  | [] => ⟨[], List.Forall₂.nil⟩
  | it :: Γ => by
    obtain ⟨jt, hjt⟩ := exists_narrows (ρ := ρ) it
    obtain ⟨Γ'', hΓ⟩ := exists_narrows_system Γ
    exact ⟨jt :: Γ'', List.Forall₂.cons hjt hΓ⟩

end Total

/-! ## The rule the step is guessed from

`lem:comp_prio`'s third case picks a term `t₀ = f(t₁,…,tₙ)` of the system whose instance is not
`R`-reduced and whose arguments' instances are, and the thesis reads off it: "il existe une règle
fraîche `l → r` issue de `R` telle que `t₀λ = lμ₀`". Two sentences are packed in there. The redex is
at the **root** (`exists_rule_of_not_normal`), so some rule of `R` matches it; and the rule is taken
**fresh**, which is a property of `R` and of the system, not something the encoding can produce — so
it is a hypothesis here, as the same convention is a premise of the rules.

What the step then runs on is not `λ` but `λ ⊎ μ₀`, the assignment extended at the rule's own
variables by the matcher — the `Context` rules' `λ ⊎ μ₀` exactly. The extension is invisible to the
system (`XSatBy.congr_lv`), and under it the match is an equality of *values*, which is the form
`exists_xSatBy_narrowing` and `XMainStep.narrowing` read. -/

section Variant

variable [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {R : Rules S α}

/-- **§4.1's "fresh rule drawn from `R`", discharged.** If `R` is closed under
renaming its rules' variables — which is what taking the rules *up to renaming* means — then every
match of a rule of `R` is a match of a rule of `R` whose variables avoid any finite set. This is the
hypothesis `exists_fresh_match` and the progression lemma's third case take; what it costs is an
injective family of fresh variables (`exists_fresh_holes`, read at the rule's variables *as terms*)
and the update at such a family (`updFam`), which is the matcher read on the variant. -/
theorem exists_fresh_variant
    (hRren : ∀ (ν : S.Srt) (l r : Term S α ν), (⟨ν, l, r⟩ : Rule S α) ∈ R →
      ∀ ren : Subst S α α, (∀ p : Sigma α, ∃ y : α p.1, ren p.1 p.2 = Term.var y) →
        (⟨ν, l.subst ren, r.subst ren⟩ : Rule S α) ∈ R)
    (hRvars : ∀ (ν : S.Srt) (l r : Term S α ν), (⟨ν, l, r⟩ : Rule S α) ∈ R →
      r.varFinset ⊆ l.varFinset)
    {V : Set (Sigma α)} (hV : V.Finite) (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α)
    (hR : (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R) :
    ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
      l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ V) ∧
      ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) := by
  classical
  -- one fresh variable per variable of the rule, the variables read as holes
  have hnd : (l₀.varFinset.toList.map fun p => (⟨p.1, Term.var p.2⟩ : Sigma (Hole S α))).Nodup := by
    refine List.Nodup.map (fun p p' h => ?_) (Finset.nodup_toList _)
    have h1 : p.1 = p'.1 := congrArg (fun q : Sigma (Hole S α) => q.1) h
    obtain ⟨υ', y⟩ := p
    obtain ⟨υ'', y'⟩ := p'
    subst h1
    simpa using h
  obtain ⟨Ys, hYfresh, hYinj⟩ := exists_fresh_holes _ hnd hV
  have hmemq : ∀ p ∈ l₀.varFinset, (⟨p.1, Term.var p.2⟩ : Sigma (Hole S α))
      ∈ l₀.varFinset.toList.map fun p' => (⟨p'.1, Term.var p'.2⟩ : Sigma (Hole S α)) :=
    fun p hp => List.mem_map.mpr ⟨p, Finset.mem_toList.mpr hp, rfl⟩
  -- the renaming, and the matcher read on the variant
  refine ⟨l₀.subst (fun ν y => Term.var (Ys ⟨ν, Term.var y⟩)),
    r₀.subst (fun ν y => Term.var (Ys ⟨ν, Term.var y⟩)),
    updFam Term.idSubst (fun k : {p : Sigma α // p ∈ l₀.varFinset} => k.1.1)
      (fun k => Ys ⟨k.1.1, Term.var k.1.2⟩) (fun k => σ₀ k.1.1 k.1.2),
    hRren υ l₀ r₀ hR _ (fun p => ⟨Ys ⟨p.1, Term.var p.2⟩, rfl⟩), ?_, ?_, ?_⟩
  · -- the variant's instance under it is the rule's own
    have hinj : ∀ k k' : {p : Sigma α // p ∈ l₀.varFinset},
        (⟨k.1.1, Ys ⟨k.1.1, Term.var k.1.2⟩⟩ : Sigma α)
          = ⟨k'.1.1, Ys ⟨k'.1.1, Term.var k'.1.2⟩⟩ → k = k' := by
      intro k k' heq
      have h1 := hYinj _ (hmemq k.1 k.2) _ (hmemq k'.1 k'.2) heq
      refine Subtype.ext ?_
      have h2 : k.1.1 = k'.1.1 := congrArg (fun q : Sigma (Hole S α) => q.1) h1
      obtain ⟨⟨ν, y⟩, hy⟩ := k
      obtain ⟨⟨ν', y'⟩, hy'⟩ := k'
      subst h2
      simpa using h1
    rw [Term.subst_subst]
    refine Term.subst_congr fun p hp => ?_
    rw [Term.subst_var]
    exact updFam_of_mem hinj ⟨p, Finset.mem_coe.mp hp⟩
  · -- its variables are the fresh ones
    intro p hp
    rw [Term.varFinset_subst] at hp
    obtain ⟨x, hx, hpx⟩ := Finset.mem_biUnion.mp hp
    rw [Term.varFinset_var, Finset.mem_singleton] at hpx
    subst hpx
    exact hYfresh _ (hmemq x hx)
  · -- and the right-hand side still has no others
    intro p hp
    rw [Finset.mem_coe, Term.varFinset_subst] at hp
    obtain ⟨x, hx, hpx⟩ := Finset.mem_biUnion.mp hp
    rw [Finset.mem_coe, Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨x, hRvars υ l₀ r₀ hR hx, hpx⟩

end Variant

section Redex

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
  {lv : Subst S α α}

/-- **The fresh rule the redex matches, and the assignment that matches it.** `hfresh` is §4.1's
"fresh rule drawn from `R`", read where it is used: every match of a rule of `R`
is a match of a rule of `R` whose left-hand side avoids the system's variables. -/
theorem exists_fresh_match {Γ : XSystem S α} {f : S.Op}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hst : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ)
    (hargs : ∀ i, Normal R ((ws i).subst lv))
    (hred : ¬ Normal R ((Term.app f rfl ws).subst lv)) :
    ∃ (l r : Term S α (S.resSort f)) (lv₀ : Subst S α α),
      (⟨S.resSort f, l, r⟩ : Rule S α) ∈ R ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) ∧
        (∀ p ∈ xVars Γ, lv₀ p.1 p.2 = lv p.1 p.2) ∧
        (Term.app f rfl ws).subst lv₀ = l.subst lv₀ := by
  classical
  -- the redex is at the root, so a rule of `R` matches it
  have hred' : ¬ Normal R (Term.app f rfl fun i => (ws i).subst lv) := by
    rw [← Term.subst_app]
    exact hred
  obtain ⟨l₀, r₀, σ₀, hR₀, heq₀⟩ := exists_rule_of_not_normal hargs hred'
  -- and a fresh rule of `R` matches it too
  obtain ⟨l, r, σ, hR, hmatchσ, hlfresh, hrvars⟩ := hfresh _ l₀ r₀ σ₀ hR₀
  -- the assignment extended at the rule's variables by the matcher
  refine ⟨l, r, updVars lv l.varFinset σ, hR, hlfresh, hrvars, ?_, ?_⟩
  · exact fun p hp => updVars_of_not_mem fun hc => hlfresh p hc hp
  -- under it the match is an equality of terms, the redex's variables being the system's
  have hwsvars : ∀ p ∈ (Term.app f rfl ws).varFinset, p ∈ xVars Γ :=
    fun p hp => mem_xVars_of_mem_varFinset_xSt hst hp
  exact subst_updVars_eq_of_match (fun p hp hc => hlfresh p hc (hwsvars p hp))
    (fun _ hp => hp) (by rw [Term.subst_app, ← heq₀, ← hmatchσ])

end Redex

/-! ## `cor:appl_narrowing`'s third conclusion -/

section RFun

variable {ρ : ElemRepl S α}

/-- **A rule of the frame survives the replacement**, its recipe untouched. -/
theorem exists_xRule_narrowing {Γ Γ'' : XSystem S α} {μ : Subst S α α}
    {xs : List (Sigma α)} (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    {τ : S.Srt} {M : Term S α τ} {t : Term S α τ} (h : XRule Γ M t) :
    ∃ t' : Term S α τ, XRule (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) M t' := by
  obtain ⟨jt, hjt, hnarrow⟩ := exists_mem_of_forall₂_left hnar h
  obtain ⟨t', rfl, -⟩ := hnarrow.know_fwd
  exact ⟨t'.subst μ,
    List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, rfl⟩)⟩

variable [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : Subst S α α}

/-- **The thesis' `var(Φ₁)`**: a variable the value of a rule below the cut mentions. -/
def xFrameVars (Γ : XSystem S α) (k : ℕ) : Set (Sigma α) :=
  {p | ∃ (τ : S.Srt) (M : Term S α τ) (t : Term S α τ), XRule Γ M t ∧ maxpar Γ M ≤ k ∧
    p ∈ t.varFinset}

/-- It is a set of value variables, which is where the matcher's agreement is read. -/
theorem xFrameVars_subset_xValVars {Γ : XSystem S α} {k : ℕ} :
    xFrameVars Γ k ⊆ xValVars Γ := by
  rintro p ⟨τ, M, t, hrule, -, hp⟩
  exact Set.mem_biUnion hrule (Finset.mem_coe.mpr hp)

/-- **A constraint on a variable the frame below the cut mentions sits *strictly* below the cut.**
This is the stratification half of the arity chase `lem:comp_narrowing` and `lem:comp_context` both
run: the rule the variable comes from is totally stratified, so both readings of `X ⪯ M` put the
constraint's arity below that rule's `maxpar`, which the cut bounds. -/
theorem dedLevel_lt_of_mem_xFrameVars {Γ : XSystem S α} {k : ℕ}
    (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    {p : Sigma α} (hp : p ∈ xFrameVars Γ k) {X : α p.1}
    (hitX : XItem.ded X (Term.var p.2) ∈ Γ) :
    dedLevel Γ (⟨p.1, X⟩ : Sigma α) < k := by
  obtain ⟨τ₁, M₁, t₁, hrule₁, hmax₁, hp₁⟩ := hp
  obtain ⟨q, hcov, hcase⟩ := (xRuleOk_of_xRule hstrat hrule₁).2 p hp₁
  obtain rfl : q = (⟨p.1, X⟩ : Sigma α) := eq_of_xCovers_of_preResolved hres hitX hcov
  rcases hcase with hin | hlt
  · rcases xTotStrat_of_xRule htot hrule₁ with hnone | hlt'
    · rw [hnone] at hin
      exact absurd hin (by simp)
    · exact lt_of_lt_of_le (lt_of_le_of_lt (dedLevel_le_maxar hin) hlt') hmax₁
  · exact lt_of_lt_of_le hlt hmax₁

/-- **And it is closed under what a constraint's own derivation reads.** This is the arity chase the
last paragraph of `lem:comp_narrowing`'s proof runs: a variable of `var(Φ₁)` is asked for by a
constraint whose arity is *below* the `maxpar` of the rule it comes from — strictly, the rule being
totally stratified — so every rule the constraint's recipe reads stays below the cut, and with it
every variable of that rule's value. The redex is then nowhere in those values, which is the
hypothesis `hk`. -/
theorem xFrameVars_closed {Γ : XSystem S α} {k : ℕ}
    (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hk : ∀ (τ : S.Srt) (M : Term S α τ) (t : Term S α τ), XRule Γ M t →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
        (ν : S.Srt) × Term S α ν) ∈ t.subterms → k < maxpar Γ M) :
    ∀ p ∈ xFrameVars Γ k, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
      ∀ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u →
        (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc p.1 X).subterms →
        (∀ z ∈ u.varFinset, z ∈ xFrameVars Γ k) ∧
          (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
            (ν : S.Srt) × Term S α ν) ∉ u.subterms := by
  intro p hp X hitX υ M u hrule hsubt
  -- the constraint that asks for the variable sits strictly below the cut
  have hlt := dedLevel_lt_of_mem_xFrameVars hstrat htot hres hp hitX
  -- so every rule its recipe reads stays below the cut
  have hle : maxpar Γ M ≤ k := by
    have h1 : maxpar Γ M ≤ maxpar Γ (M.subst rc) := maxpar_le_maxpar_subst hrc M
    have h2 : maxpar Γ (M.subst rc) ≤ maxpar Γ (rc p.1 X) := maxpar_le_of_mem_subterms hsubt
    have h3 : maxpar Γ (rc p.1 X) ≤ dedLevel Γ (⟨p.1, X⟩ : Sigma α) :=
      hlevel _ (List.mem_map.mpr ⟨_, hitX, rfl⟩)
    omega
  refine ⟨fun z hz => ⟨υ, M, u, hrule, hle, hz⟩, fun hc => ?_⟩
  have hgt := hk υ M u hrule hc
  omega

variable [Kinds S]

/-- **`cor:appl_narrowing`'s second conclusion, as the cut the restricted frame is taken at.** The
corollary bounds the arity of every constraint a further pre-resolution step could touch by the
`maxpar` of *any* rule whose value held the redex; so the largest of those arities is below it, and
**strictly** — the rule being totally stratified, both readings of `X ⪯ M` give a strict bound. The
bound is read on a system a pre-resolution rule can still fire on, which is where the corollary says
anything at all: on a pre-resolved one `vnps` is empty. -/
theorem sup_dedLevel_lt_maxpar_narrowing {Γ Γ'' Δ : XSystem S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hdec : Δ = xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ)
    (hwf' : XSysWF Δ) (htot' : XTotStratSys Δ) (hstrat : XStrat Γ) (hpre : XPreResolved Γ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xValVars Γ)
    (hres' : ¬ XPreResolved Δ)
    {τ : S.Srt} {M : Term S α τ} {t : Term S α τ} (hrule : XRule Γ M t)
    (hredex : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
      (ν : S.Srt) × Term S α ν) ∈ t.subterms) :
    (xVnps Δ).sup (dedLevel Δ) < maxpar Γ M := by
  subst hdec
  have hprec := xPrec_xVnps_narrowing hpre hstrat hnar hrule hredex hsupp hxs hμvars hlfresh
  obtain ⟨t', hrule'⟩ := exists_xRule_narrowing (μ := μ) (xs := xs) hnar hrule
  have htotM := xTotStrat_of_xRule htot' hrule'
  -- a rule whose value held the redex has a parameter, and the arities stay strictly below it
  have hbound : ∀ Z ∈ xVnps (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ),
      dedLevel (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) Z
        < maxpar (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) M := by
    intro Z hZ
    rcases hprec Z hZ with hin | hlt
    · rcases htotM with hnone | hlt'
      · rw [hnone] at hin
        exact absurd hin (by simp)
      · exact lt_of_le_of_lt (dedLevel_le_maxar hin) hlt'
    · exact hlt
  obtain ⟨Y, hY⟩ := xVnps_nonempty_of_not_preResolved hwf' hres'
  rw [← maxpar_congr_levels (xLevelsOk_narrowing hnar) M]
  exact (Finset.sup_lt_iff (lt_of_le_of_lt (Nat.zero_le _) (hbound Y hY))).mpr hbound

/-- **`cor:appl_narrowing`'s third conclusion, in the form the phase reads it**: the quadruples the
system a `Narrowing` step leaves owes over the restricted frame are the images of those it owed
before, so if there were none there are none. Three things make it work: the cut at `k` keeps only
the rules the replacement did not touch (`xFactsBelow_subset_narrowing`), the step records no
equation (`mem_eqn_narrowing`), and the assignment does not move where the frame's values are read
(`hagree`). -/
theorem rStar_eq_empty_narrowing {Γ Γ'' : XSystem S α} {μ : Subst S α α}
    {xs : List (Sigma α)} {k : ℕ} {Ψ : XSystem S α}
    {lv' : Subst S α α}
    (htot : XTotStratSys Γ) (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (hlv' : compFo μ lv' = lv')
    (hk : ∀ (τ : S.Srt) (M : Term S α τ) (t : Term S α τ), XRule Γ M t →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
        (ν : S.Srt) × Term S α ν) ∈ t.subterms → k < maxpar Γ M)
    (hagree : ∀ (τ : S.Srt) (M : Term S α τ) (t : Term S α τ), XRule Γ M t →
      maxpar Γ M ≤ k → ∀ p ∈ t.varFinset, lv' p.1 p.2 = lv p.1 p.2)
    (hΨ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α) ∈ Ψ → (XItem.eqn Zs A B : XItem S α) ∈ Γ)
    {υ : S.Srt} {u : Term S α υ} (hempty : rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅) :
    rStar (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) rc lv'
      (xFactsBelow (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) k)
      ((xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ).filter XItem.isEqn) u = ∅ := by
  have h0 : rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅ :=
    Set.subset_eq_empty (rStar_mono_facts fun r hr => hr.1) hempty
  have h1 : quadSubst Term.idSubst μ '' rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅ := by
    rw [h0, Set.image_empty]
  refine Set.subset_eq_empty ?_ h1
  rw [rStar_congr_levels (xLevelsOk_narrowing hnar)]
  refine subset_trans (rStar_anti_eqns fun Zs ν A B hΨ₀ =>
    List.mem_filter.mpr ⟨mem_eqn_narrowing hnar (hΨ Zs ν A B hΨ₀), rfl⟩) ?_
  refine subset_trans (rStar_mono_facts (xFactsBelow_subset_narrowing htot hnar hk)) ?_
  refine subset_trans ?_ (rStar_subst_subset_of_agree (ρ := Term.idSubst)
    (F := xFactsBelow Γ k) (Ψ := Ψ) (lv' := lv') (compSo_id rc) hlv'
    fun q hq p hp => hagree q.1 q.2.1 q.2.2 (xRule_of_mem_xFactsStrat hq.1) hq.2.1 p
      (Finset.mem_coe.mp hp))
  rw [xSubstSo_id]

end RFun

/-! ## `Narrowing`'s half of `prop:completude` -/

section Sat

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : Subst S α α} {Γ Γ' : XSystem S α} {ρ : ElemRepl S α}

/-- **A `Narrowing` step keeps the system satisfied.** The recipes are untouched — the step moves
the values, not the derivations — and the assignment is the one the constraints' first-order problem
gives, which only grows the values by reduction. The last hypothesis is what `prop:inv_calN` buys:
what the records of `σ` bind is already normal, so the reduction leaves them where they were
(`normal_of_mem_solFo` derives it from `XNpsOk`). -/
theorem exists_xSatBy_narrows (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : XSysWF Γ)
    (hstrat : XStrat Γ) (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hkey : Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv) (ρ.target.subst lv))
    (hfresh : ∀ p ∈ ρ.target.varFinset, p ∉ xVars Γ)
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Term S α τ), XItem.solFo x t ∈ Γ →
      Normal R (t.subst lv))
    (hargs : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv)) :
    ∃ lv' : Subst S α α, XSatBy E R false rc lv' Γ' ∧
      (∀ (τ : S.Srt) (y : α τ), Relation.ReflTransGen (Step R) (lv τ y) (lv' τ y)) ∧
      (∀ p : Sigma α, p ∉ xVars Γ → lv' p.1 p.2 = lv p.1 p.2) ∧
      (∀ V : Set (Sigma α),
        (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
          ∀ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u →
            (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc p.1 X).subterms →
            (∀ z ∈ u.varFinset, z ∈ V) ∧
              (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
                (ν : S.Srt) × Term S α ν) ∉ u.subterms) →
        ∀ p ∈ V, lv' p.1 p.2 = lv p.1 p.2) ∧
      ∀ (μ : Subst S α α) (xs : List (Sigma α)), compFo μ lv' = lv' → FoOk μ (Γ' ++ xNorms ρ) →
        XSatBy E R false rc lv' (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  have hnorm₀ : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, Normal R (lv p.1 p.2) :=
    fun p hp => normal_of_mem_varFinset_args hargs hp
  obtain ⟨lv', hcon, hoff, hred, hstable⟩ :=
    exists_lv_narrows hwf hstrat hres hrc hlevel hsat hnar hfresh hnorm₀ hkey
  -- the redex's variables were normal, so the reduction left them alone: the rule still applies
  have hkey' : Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv') (ρ.target.subst lv') := by
    have h1 : (Term.app ρ.head rfl ρ.args).subst lv' = (Term.app ρ.head rfl ρ.args).subst lv :=
      Term.subst_congr fun p hp => ((hnorm₀ p hp).eq_of_reflTransGen (hred p.1 p.2)).symm
    have h2 : ρ.target.subst lv' = ρ.target.subst lv :=
      Term.subst_congr fun p hp =>
        hoff p.1 p.2 fun X hit => hfresh p hp (mem_xVars_of_ded hit)
    rw [h1, h2]
    exact hkey
  have hitem : ∀ (pre pre' : XSystem S α) (it it' : XItem S α), xPars pre = xPars pre' →
      it ∈ Γ → XItem.Narrows ρ it it' → XItemOk E R false rc lv Γ pre it →
      XItemOk E R false rc lv' Γ' pre' it' :=
    fun pre pre' it it' hpars hmem hnarr hok =>
      XItemOk.narrows hRE hres hkey' hred hcon hsol hpars hmem hnarr hok
  have hsat' : XSatBy E R false rc lv' Γ' :=
    xRunsFrom_narrows hitem hnar (fun _ h => h) [] [] rfl hsat
  -- the arguments the step records were normal already, so the reduction left them alone
  have hargs' : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv') := by
    intro i
    have h1 : Relation.ReflTransGen (Step R) ((ρ.args i).subst lv) ((ρ.args i).subst lv') :=
      reflTransGen_isubst hred (ρ.args i)
    rw [← (hargs i).eq_of_reflTransGen h1]
    exact hargs i
  exact ⟨lv', hsat', hred,
    fun p hp => hoff p.1 p.2 fun X hit => hp (mem_xVars_of_ded hit), hstable,
    fun μ xs hlv hμ => XSatBy.narrowing xs hlv hμ hargs' hsat'⟩

/-- **The assignment a `Narrowing` step leaves, with the rule still firing under it.** This is the
construction the thesis' `Narrowing` lemma rests on, read at no particular item: from the
invariants, the rule and the match the step was guessed from, and the unifier's *most*-generality,
it returns the new assignment — satisfying the system the step produces, every value a reduct of the
old one — together with the reduction the rule still performs under it, which is where the measure's
first component is spent. Which item the decrease is read at is the caller's business, and that is
the point: the thesis applies the lemma at an environment rule, an equality or a disequality
constraint, never at a deduction constraint, whose value is a *variable* in the pre-resolved system
the progression lemma runs it on. -/
theorem exists_xSatBy_narrowing {Γ Γ'' : XSystem S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} (xs : List (Sigma α))
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hmatch : (Term.app ρ.head rfl ρ.args).subst lv = l.subst lv)
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)])
    (hμ : FoOk μ (Γ'' ++ xNorms ρ))
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Term S α τ), XItem.solFo x t ∈ Γ →
      Normal R (t.subst lv))
    (hargs : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv)) :
    ∃ lv' : Subst S α α,
      XSatBy E R false rc lv' (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ) ∧
        compFo μ lv' = lv' ∧
        (∀ (υ : S.Srt) (y : α υ),
          Relation.ReflTransGen (Step R) (lv υ y) (lv' υ y)) ∧
        (∀ V : Set (Sigma α),
          (∀ p ∈ V, ∀ X : α p.1, XItem.ded X (Term.var p.2) ∈ Γ →
            ∀ (υ : S.Srt) (M : Term S α υ) (u : Term S α υ), XRule Γ M u →
              (⟨υ, M.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∈ (rc p.1 X).subterms →
              (∀ z ∈ u.varFinset, z ∈ V) ∧
                (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
                  (ν : S.Srt) × Term S α ν) ∉ u.subterms) →
          ∀ p ∈ V, lv' p.1 p.2 = lv p.1 p.2) ∧
        Relation.TransGen (Step R)
          ((Term.app ρ.head rfl ρ.args).subst lv') (ρ.target.subst lv') := by
  have hfresh : ∀ p ∈ ρ.target.varFinset, p ∉ xVars Γ := fun p hp => hlfresh p (hrvars hp)
  have hnorm₀ : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, Normal R (lv p.1 p.2) :=
    fun p hp => normal_of_mem_varFinset_args hargs hp
  -- the rule applies to the redex's instance, which is the match the step was guessed from
  have hkey : Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv) (ρ.target.subst lv) := by
    rw [hmatch]
    exact .single (Step.rule _ hR)
  obtain ⟨lv', hsat', hred, hfix, hstable, hμclause⟩ :=
    exists_xSatBy_narrows hRE hwf hstrat hres hrc hlevel hsat hnar hkey hfresh hsol hargs
  -- the new assignment still unifies the redex with the rule, so it absorbs the unifier
  have hlvabs : compFo μ lv' = lv' := compFo_narrows hmgu hmatch hlfresh hnorm₀ hred hfix
  -- and the rule still applies under it, in one step
  have hkeyt : Relation.TransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst lv') (ρ.target.subst lv') := by
    have h0 : (Term.app ρ.head rfl ρ.args).subst lv' = (Term.app ρ.head rfl ρ.args).subst lv :=
      Term.subst_congr fun p hp => ((hnorm₀ p hp).eq_of_reflTransGen (hred p.1 p.2)).symm
    have h1 : (Term.app ρ.head rfl ρ.args).subst lv' = l.subst lv := h0.trans hmatch
    have h2 : ρ.target.subst lv' = ρ.target.subst lv :=
      Term.subst_congr fun p hp => hfix p (hfresh p hp)
    rw [h1, h2]
    exact .single (Step.rule _ hR)
  exact ⟨lv', hμclause μ xs hlvabs hμ, hlvabs, hred, hstable, hkeyt⟩

/-- **The thesis' `Narrowing` lemma, less the step itself**: the assignment survives the step and
the measure drops. The step is `XMainStep.narrowing`, whose side conditions are its own business;
what is asked here is what the thesis' proof of the lemma uses — the invariants, the rule and the
match the step was guessed from, the occurrence of the redex in the value that guess came from, and
the unifier's *most*-generality, which is what lets the new assignment absorb it. This is the form
with the decrease read at a *constraint*; the general one above is `exists_xSatBy_narrowing`, and
the per-item strict comparisons of `Procedure/Reduce.lean` are what the other items take. -/
theorem exists_xSatBy_measLt_narrowing {Γ₁ Γ₂ Γ₁'' Γ₂'' : XSystem S α}
    {τ₀ : S.Srt} {X : α τ₀} {u u' : Term S α τ₀} {l : Term S α (S.resSort ρ.head)}
    {μ : Subst S α α} (xs : List (Sigma α))
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hwf : XSysWF (Γ₁ ++ XItem.ded X u :: Γ₂)) (hstrat : XStrat (Γ₁ ++ XItem.ded X u :: Γ₂))
    (hres : XPreResolved (Γ₁ ++ XItem.ded X u :: Γ₂)) (hrc : RcOk rc (Γ₁ ++ XItem.ded X u :: Γ₂))
    (hlevel : ∀ p ∈ xDed (Γ₁ ++ XItem.ded X u :: Γ₂),
      maxpar (Γ₁ ++ XItem.ded X u :: Γ₂) (rc p.1 p.2)
        ≤ dedLevel (Γ₁ ++ XItem.ded X u :: Γ₂) p)
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.ded X u :: Γ₂))
    (hnar₁ : List.Forall₂ (XItem.Narrows ρ) Γ₁ Γ₁'')
    (hrep : SynReplaces ρ u u')
    (hnar₂ : List.Forall₂ (XItem.Narrows ρ) Γ₂ Γ₂'')
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hmatch : (Term.app ρ.head rfl ρ.args).subst lv = l.subst lv)
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars (Γ₁ ++ XItem.ded X u :: Γ₂))
    (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)])
    (hμ : FoOk μ ((Γ₁'' ++ XItem.ded X u' :: Γ₂'') ++ xNorms ρ))
    (hsol : ∀ (τ : S.Srt) (x : α τ) (t : Term S α τ),
      XItem.solFo x t ∈ (Γ₁ ++ XItem.ded X u :: Γ₂) → Normal R (t.subst lv))
    (hargs : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv))
    (hm : HasMatch (∅ : Rules S α) ρ u) :
    ∃ lv' : Subst S α α,
      XSatBy E R false rc lv'
          (xSubstFo μ ((Γ₁'' ++ XItem.ded X u' :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ) ∧
        MeasLt R (measOf R rc lv'
            (xSubstFo μ ((Γ₁'' ++ XItem.ded X u' :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ))
          (measOf R rc lv (Γ₁ ++ XItem.ded X u :: Γ₂)) := by
  have hnar : List.Forall₂ (XItem.Narrows ρ) (Γ₁ ++ XItem.ded X u :: Γ₂)
      (Γ₁'' ++ XItem.ded X u' :: Γ₂'') :=
    List.rel_append hnar₁ (List.Forall₂.cons (XItem.Narrows.ded X hrep) hnar₂)
  obtain ⟨lv', hsat', hlvabs, hred, -, hkeyt⟩ :=
    exists_xSatBy_narrowing xs hRE hwf hstrat hres hrc hlevel hsat hnar hR hmatch hrvars hlfresh
      hmgu hμ hsol hargs
  refine ⟨lv', hsat', measLt_narrowing hlvabs hkeyt.to_reflTransGen hred hnar₁ hnar₂ ?_⟩
  exact multiLt_itemTerms_ded hkeyt.to_reflTransGen hred hrep
    (exists_wit_of_hasMatch hsub hkeyt hred hrep hm)

/-! ## `lem:comp_prio`'s third case, at a non-variable term

The case picks a term of the system whose instance still reduces, **minimal** for the subterm
order, and dispatches on its shape. When it is not a variable, `Narrowing` is the rule: the redex is
at the root (minimality makes the arguments' instances reduced), a fresh rule of `R` matches it, the
unifier of the two is the step's `μ`, and the replacement `Σ{t₀ ↦ r}` is the system it produces.
This is that case, assembled — with the decrease read at the item the term was found in, which is
where the thesis reads it ("`t₀` est sous-terme de `Φ`, de `𝒞_=` ou de `𝒞_≠`"). -/

section Prio

/-- **The third case of the progression lemma, at a given rule and a given unifier**: the step, the
assignment and the measure, read at a rule of `R` the redex matches and at a most general unifier of
the two with a given listing of its support.

Splitting the case here leaves the step's two free choices to the caller — which copy of the rule,
and which listing of the unifier's support — and exposes the datum the step was built from, which a
derivation the enumerators make has to compare with the enumerator's own. The replacement itself is
*not* a choice: `XItem.Narrows` determines the system the step leaves, which is what the `Γ''` the
conclusion exposes records. -/
theorem exists_narrowing_of_unifier {Γ : XSystem S α} {it : XItem S α}
    {ρ : ElemRepl S α} {υ₀ : S.Srt} {w : Term S α υ₀} {l : Term S α (S.resSort ρ.head)}
    {lv₀ : Subst S α α} {μ : Subst S α α} {xs : List (Sigma α)}
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hit : it ∈ Γ) (hq : (⟨υ₀, w⟩ : (τ : S.Srt) × Term S α τ) ∈ XItem.measVals it)
    (hoccur : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ w.subterms)
    (hargs : ∀ i, Normal R ((ρ.args i).subst lv))
    (hred : ¬ Normal R ((Term.app ρ.head rfl ρ.args).subst lv))
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hrvarsS : (↑ρ.target.varFinset : Set (Sigma α)) ⊆ (↑l.varFinset : Set (Sigma α)))
    (hoff : ∀ p ∈ xVars Γ, lv₀ p.1 p.2 = lv p.1 p.2)
    (hmatch : (Term.app ρ.head rfl ρ.args).subst lv₀ = l.subst lv₀)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset) (hnd : xs.Nodup)
    (himg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)]) :
    ∃ (Γ'' Γ' : XSystem S α) (lv' : Subst S α α),
      List.Forall₂ (XItem.Narrows ρ) Γ Γ'' ∧
      Γ' = xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ ∧
      XNarrowPrem R Γ Γ'' ρ l μ xs ∧
      XNarrowStep R Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        ∀ Ψ : XSystem S α,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅ := by
  classical
  -- the term is one of the system's
  have hst : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ :=
    Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) hoccur
  have hsat₀ : XSatBy E R false rc lv₀ Γ := hsat.congr_lv hoff
  -- the redex's variables are the system's, the rule's are fresh
  have ht₀vars : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ xPhiVars Γ :=
    fun p hp => mem_xPhiVars_of_mem_varFinset_xSt hst hp
  have hVsep : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset, p ∉ xIntro Γ := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hsep p (xPhiVars_subset_xValVars Γ (ht₀vars p hp))
    · exact fun hc => hlfresh p hp (mem_xVars_of_mem_xIntro hc)
  have hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ := fun p hp => hVsep p (hxs p hp)
  have hvfo : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ :=
    fun p hp hc => hVsep p hp (xSolved_subset_xIntro _ hc)
  have hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ :=
    fun p hp q hqq => ⟨himg p hp q hqq,
      fun hc => hVsep q (hvars p hp q hqq) (xSolved_subset_xIntro _ hc)⟩
  have hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ :=
    hmgu.unifies _ (List.mem_cons_self ..)
  -- the system the replacement leaves, split at the item the redex was found in
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  obtain ⟨Γ₁'', hnar₁⟩ := exists_narrows_system (ρ := ρ) Γ₁
  obtain ⟨Γ₂'', hnar₂⟩ := exists_narrows_system (ρ := ρ) Γ₂
  obtain ⟨jt, hjt⟩ := exists_narrows (ρ := ρ) it
  have hnar : List.Forall₂ (XItem.Narrows ρ) (Γ₁ ++ it :: Γ₂) (Γ₁'' ++ jt :: Γ₂'') :=
    List.rel_append hnar₁ (List.Forall₂.cons hjt hnar₂)
  -- the bookkeeping the step's premises ask for
  have hintro : xIntro (Γ₁'' ++ jt :: Γ₂'' ++ xNorms ρ) = xIntro (Γ₁ ++ it :: Γ₂) := by
    rw [xIntro_append, xIntro_forall₂ hnar]
    have hnorms : xIntro (xNorms ρ) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_
      obtain ⟨jt', hjt', hp'⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt'
      exact absurd hp' (by simp [XItem.intro, XItem.bound])
    rw [hnorms, Set.union_empty]
  have hμfo : FoOk μ (Γ₁'' ++ jt :: Γ₂'' ++ xNorms ρ) := by
    intro p hp
    refine hsupp p fun hc => hxsfresh p hc ?_
    rw [← hintro]
    exact xSolved_subset_xIntro _ hp
  have hsol : ∀ (υ : S.Srt) (x : α υ) (t : Term S α υ),
      XItem.solFo x t ∈ (Γ₁ ++ it :: Γ₂) → Normal R (t.subst lv₀) :=
    fun υ x t hmem => normal_of_mem_solFo hsat₀ hnps hmem
  have hargs₀ : ∀ i : Fin (S.arity ρ.head), Normal R ((ρ.args i).subst lv₀) := by
    intro i
    have h1 : (ρ.args i).subst lv₀ = (ρ.args i).subst lv := by
      refine Term.subst_congr fun p hp => ?_
      have hpp : p ∈ (Term.app ρ.head rfl ρ.args).varFinset := by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
      exact hoff p (mem_xVars_of_mem_xValVars (xPhiVars_subset_xValVars _ (ht₀vars p hpp)))
    rw [h1]
    exact hargs i
  have hnormN : ∀ (υ : S.Srt) (t : Term S α υ), XItem.norm t ∈ (Γ₁ ++ it :: Γ₂) →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ t.subterms := by
    intro υ t hmem hc
    refine hred ?_
    have hn : Normal R (t.subst lv) := normal_of_mem_norm hsat hmem
    have hsubt := Term.mem_subterms_subst lv hc
    exact normal_of_mem_subterms hn hsubt
  -- and the step, the assignment and the measure
  refine ⟨Γ₁'' ++ jt :: Γ₂'',
    xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ, ?_⟩
  obtain ⟨lv', hsat', hlvabs', hred', hstable, hkeyt⟩ :=
    exists_xSatBy_narrowing xs hRE hwf hstrat hres hrc hlevel hsat₀ hnar hR hmatch
      (Finset.coe_subset.mp hrvarsS) hlfresh hmgu hμfo hsol hargs₀
  -- the step publishes the parameters the system published, so the recipes stay legal
  have hpars : xPars (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ)
      = xPars (Γ₁ ++ it :: Γ₂) := by
    rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
      xPars_xNorms, Set.union_empty, xPars_forall₂ hnar]
  -- the invariants of the system the step leaves, which `cor:appl_narrowing`'s bound is read on
  have hwf' : XSysWF (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ) :=
    xSysWF_narrowing (Finset.coe_subset.mp hrvarsS) hunif hnar hnormN hnd hxsfresh hnps hwf
  have htot' := xTotStratSys_narrowing hnar hwf hwf' htot
  have hlfvals : ∀ p ∈ l.varFinset, p ∉ xValVars (Γ₁ ++ it :: Γ₂) :=
    fun p hp hc => hlfresh p hp (mem_xVars_of_mem_xValVars hc)
  have hprem : XNarrowPrem R (Γ₁ ++ it :: Γ₂) (Γ₁'' ++ jt :: Γ₂'') ρ l μ xs :=
    ⟨hR, hRvar _ l ρ.target hR, Finset.coe_subset.mp hrvarsS, hunif, hnar, hμfo, hsupp, hxs,
      hnormN, hnd, hxsfresh, hμimg, hvfo, hlfresh, ht₀vars, hvars, hmgu, hst⟩
  refine ⟨lv', hnar, rfl, hprem, hprem.toStep,
    RcOk.mono hpars.subset hrc, hsat', ?_, fun Ψ hΨ hres' υ u hempty => ?_⟩
  · -- the first component drops, the extension of the assignment having changed nothing
    have hcongr : tMulti R lv₀ (Γ₁ ++ it :: Γ₂) = tMulti R lv (Γ₁ ++ it :: Γ₂) := by
      refine tMulti_congr_lv fun q hq' => Term.subst_congr fun p hp => ?_
      obtain ⟨jt', hjt', hq''⟩ := List.mem_flatMap.mp hq'
      exact hoff p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hjt'
        (vars_subset_valVars_of_mem_measVals hq'' (Finset.mem_coe.mpr hp))))
    rw [← hcongr]
    refine tMulti_lt_narrowing hlvabs' hkeyt.to_reflTransGen hred' hnar₁ hnar₂ ?_
    exact multiLt_itemTerms_narrows_mem hsub hkeyt hred' hjt hq
      (hasMatch_of_mem_subterms hoccur matches_self)
  -- and the assignment does not move where the restricted frame's values are read
  have hk : ∀ (τ : S.Srt) (M : Term S α τ) (t : Term S α τ), XRule (Γ₁ ++ it :: Γ₂) M t →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ :
        (ν : S.Srt) × Term S α ν) ∈ t.subterms →
      (xVnps (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ)).sup
          (dedLevel (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ) ++ xRecordsFo xs μ))
        < maxpar (Γ₁ ++ it :: Γ₂) M :=
    fun τ M t hrule hredex => sup_dedLevel_lt_maxpar_narrowing rfl hwf' htot' hstrat hres hnar
      hsupp hxs hvars hlfvals hres' hrule hredex
  refine rStar_eq_empty_narrowing htot hnar hlvabs' hk (fun τ M t hrule hmax p hp => ?_) hΨ hempty
  have hpV : p ∈ xFrameVars (Γ₁ ++ it :: Γ₂) _ := ⟨τ, M, t, hrule, hmax, hp⟩
  rw [hstable (xFrameVars (Γ₁ ++ it :: Γ₂) _)
    (xFrameVars_closed hstrat htot hres hrc hlevel hk) p hpV]
  exact hoff p (mem_xVars_of_mem_xValVars (xFrameVars_subset_xValVars hpV))

/-- **The third case of the progression lemma, at a non-variable term**: a `Narrowing` step applies
at the redex, the assignment survives it and the measure drops. `hfresh` is §4.1's renaming
convention and `hsep` the separation of the kinds of variable that `Fail` and `Project` also ask
for; everything else is the invariants and the redex itself.

The rule it matches and the unifier it records are the abstract ones;
`exists_narrowing_of_unifier` is the same case with those choices left open. -/
theorem exists_narrowing_of_redex {Γ : XSystem S α} {it : XItem S α} {f : S.Op}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {υ₀ : S.Srt} {w : Term S α υ₀}
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hit : it ∈ Γ) (hq : (⟨υ₀, w⟩ : (τ : S.Srt) × Term S α τ) ∈ XItem.measVals it)
    (hoccur : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ w.subterms)
    (hargs : ∀ i, Normal R ((ws i).subst lv))
    (hred : ¬ Normal R ((Term.app f rfl ws).subst lv)) :
    ∃ (Γ' : XSystem S α) (lv' : Subst S α α),
      XNarrowStep R Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        ∀ Ψ : XSystem S α,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅ := by
  classical
  -- the term is one of the system's, so a fresh rule matches it under `λ ⊎ μ₀`
  have hst : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ :=
    Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) hoccur
  obtain ⟨l, r, lv₀, hR, hlfresh, hrvarsS, hoff, hmatch⟩ :=
    exists_fresh_match hfresh hst hargs hred
  -- the unifier of the redex and the rule, which the extended assignment absorbs
  obtain ⟨μ, xs, -, hsupp, hxsv, hnd, himg, hvarsv, -, hmgu⟩ :=
    exists_unifier_of_subst_eq hmatch
  obtain ⟨-, Γ', lv', -, -, -, hstep, hrc', hsat', hlt, htr⟩ :=
    exists_narrowing_of_unifier (ρ := ⟨f, ws, r⟩) hsub hRE hRvar hwf hstrat htot hres hrc hnps
      hlevel hsat hsep hit hq hoccur hargs hred hR hlfresh hrvarsS hoff hmatch hsupp
      hxsv hnd himg hvarsv hmgu
  exact ⟨Γ', lv', hstep, hrc', hsat', hlt, htr⟩

/-- **The same case, reporting what it recorded.** The unifier comes from the caller (`hunifier`),
and what the caller gets back is whatever it says a step with those premises buys (`hcov`) — which
on the search's side is the step's covering. -/
theorem exists_narrowing_of_redex_cov {Γ : XSystem S α} {it : XItem S α} {f : S.Op}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {υ₀ : S.Srt} {w : Term S α υ₀}
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hit : it ∈ Γ) (hq : (⟨υ₀, w⟩ : (τ : S.Srt) × Term S α τ) ∈ XItem.measVals it)
    (hoccur : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ w.subterms)
    (hargs : ∀ i, Normal R ((ws i).subst lv))
    (hred : ¬ Normal R ((Term.app f rfl ws).subst lv))
    {QP : ∀ {υ : S.Srt}, Term S α υ → Term S α υ → Subst S α α → List (Sigma α) → Prop}
    {MCov : XSystem S α → XSystem S α → Prop}
    (hunifier : ∀ (lv₂ : Subst S α α) {υ : S.Srt} {t t₀ : Term S α υ},
      t.subst lv₂ = t₀.subst lv₂ →
      ∃ (μ : Subst S α α) (xs : List (Sigma α)), QP t t₀ μ xs ∧
        t.subst μ = t₀.subst μ ∧
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs, p ∈ ↑t.varFinset ∪ ↑t₀.varFinset) ∧ xs.Nodup ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ ↑t.varFinset ∪ ↑t₀.varFinset) ∧
        compFo μ lv₂ = lv₂ ∧ Mgu μ [(⟨υ, t, t₀⟩ : Rule S α)])
    (hcov : ∀ {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
      {xs : List (Sigma α)} {Γ'' : XSystem S α},
      QP (Term.app ρ.head rfl ρ.args) l μ xs →
      XNarrowPrem R Γ Γ'' ρ l μ xs →
      MCov Γ (xSubstFo μ (Γ'' ++ xNorms ρ) ++ xRecordsFo xs μ)) :
    ∃ (Γ' : XSystem S α) (lv' : Subst S α α),
      XNarrowStep R Γ Γ' ∧ MCov Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        ∀ Ψ : XSystem S α,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅ := by
  classical
  -- the term is one of the system's, so a fresh rule matches it under `λ ⊎ μ₀`
  have hst : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ :=
    Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) hoccur
  obtain ⟨l, r, lv₀, hR, hlfresh, hrvarsS, hoff, hmatch⟩ :=
    exists_fresh_match hfresh hst hargs hred
  -- the unifier of the redex and the rule, which the extended assignment absorbs
  obtain ⟨μ, xs, hQ, -, hsupp, hxsv, hnd, himg, hvarsv, -, hmgu⟩ := hunifier lv₀ hmatch
  obtain ⟨Γ'', Γ', lv', -, rfl, hprem, hstep, hrc', hsat', hlt, htr⟩ :=
    exists_narrowing_of_unifier (ρ := ⟨f, ws, r⟩) hsub hRE hRvar hwf hstrat htot hres hrc hnps
      hlevel hsat hsep hit hq hoccur hargs hred hR hlfresh hrvarsS hoff hmatch hsupp
      hxsv hnd himg hvarsv hmgu
  exact ⟨_, lv', hstep, hcov hQ hprem, hrc', hsat', hlt, htr⟩

end Prio

end Sat

end Procedure
