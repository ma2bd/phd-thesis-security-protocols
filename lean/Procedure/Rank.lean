import Procedure.Witness
import Procedure.Measure
import Procedure.Nps

/-!
# §4.3.3's Lemma 4.20, second half: the dependency between the constraints decreases

Lemma 4.20's first half says that the first-order problem a satisfied system's constraints describe
is in DAG-solved form, which in this encoding is `XSysWF`'s positional discipline (finding 24). Its
second half is the *measure* that says so, and it is what §4.4's constructions need: along the
dependency — a constraint asks for a value the derivation of another constraint computes — the
recipes get smaller, either in the parameters they need or, those being equal, as subterms.

The dependency is read on the values, the conclusion on the recipes, and what bridges them is
Proposition 4.19 in its sharp form (`XStrat`): every variable an environment rule's value mentions
is covered by a constraint `X ⪯ M`, so either `X` occurs in the rule's recipe — and then `Xλ` is a
*proper* subterm of the recipe the derivation builds, the rule's recipe not being a second-order
variable — or its arity is below the parameters the rule needs, and `Xλ`, being legal at that arity,
needs strictly fewer.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Rank

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **Lemma 4.20's second half.** -/
theorem covering_lt_of_uses {Γf : XSystem S α ι} (hwf : XSysWF Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hstrat : ∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν), XRule Γf M t → XRuleOkOn Γ M t)
    {τ υ : S.Srt} {P : Term S α τ} {w : Val S α ι υ}
    (hused : ∀ x ∈ Val.vars w, ∃ q : XFact S α ι,
      q ∈ xFacts Term.idSubst (dsubstVars S α ι) Γf ∧ x ∈ Val.vars q.2.2 ∧
        (⟨q.1, (q.2.1).subst rc⟩ : (υ : S.Srt) × Term S α υ) ∈ P.subterms) :
    ∀ x ∈ Val.vars w, x ∈ xCovered Γ → ∃ p : Sigma α, XCovers Γ p x ∧
      (maxpar Γ (rc p.1 p.2) < maxpar Γ P ∨
        (maxpar Γ (rc p.1 p.2) ≤ maxpar Γ P ∧ IsProperSubterm (rc p.1 p.2) P)) := by
  intro x hx hxcov
  obtain ⟨q, hq, hxq, hsub⟩ := hused x hx
  -- the rule the derivation used is an item of the system, and stratification covers the variable
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hq
  have hrule : XRuleOkOn Γ q.2.1 q.2.2 := by
    cases it with
    | @pub τ' w' u =>
      have hf : some (⟨τ', (Term.var w', Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι)
          = some q := hfact
      simp only [Option.some.injEq, Val.isubst_dsubstVars] at hf
      subst hf
      exact hstrat _ _ _ (Or.inl ⟨w', rfl, hit⟩)
    | @know τ' M u =>
      have hf : some (⟨τ', (M.subst Term.idSubst,
          Val.isubst (dsubstVars S α ι) u)⟩ : XFact S α ι) = some q := hfact
      simp only [Option.some.injEq, Val.isubst_dsubstVars, Term.subst_id] at hf
      subst hf
      exact hstrat _ _ _ (Or.inr hit)
    | _ => exact absurd hfact (by simp [XItem.fact])
  obtain ⟨p, hcov, hp⟩ := hrule.2 x hxq hxcov
  refine ⟨p, hcov, ?_⟩
  -- the rule's recipe needs no more parameters than the recipe the derivation builds
  have hmaxsub : maxpar Γ ((q.2.1).subst rc) ≤ maxpar Γ P := maxpar_le_of_mem_subterms hsub
  rcases hp with hp | hp
  · -- the constraint's variable occurs in the rule's recipe: its image is a proper subterm
    have hpded : p ∈ xDed Γ := mem_xDed_of_xCovers hcov
    have hnv : ∀ y : α q.1, q.2.1 ≠ Term.var y := by
      intro y hy
      rw [hy, Term.varFinset_var, Finset.mem_singleton] at hp
      exact hwf.not_mem_xDed (hrule.1 y hy) (hp ▸ hpded)
    have hps : IsProperSubterm (rc p.1 p.2) ((q.2.1).subst rc) :=
      isProperSubterm_subst_of_mem_varFinset hnv hp
    refine Or.inr ⟨le_trans (maxpar_le_of_mem_subterms
      (mem_subterms_of_isProperSubterm hps)) hmaxsub, ?_⟩
    rcases eq_or_isProperSubterm_of_mem_subterms hsub with heq | hlt
    · obtain ⟨rfl, heq2⟩ := Sigma.mk.injEq .. ▸ heq
      exact (eq_of_heq heq2 : (q.2.1).subst rc = P) ▸ hps
    · exact hps.trans hlt
  · -- or its arity is below the parameters the rule needs
    refine Or.inl (lt_of_le_of_lt (hlevel p (mem_xDed_of_xCovers hcov)) ?_)
    exact lt_of_lt_of_le hp (le_trans (maxpar_le_maxpar_subst hrc _) hmaxsub)



/-- **Lemma 4.20's second half, read off a derivation.** -/
theorem exists_covering_lt_of_xDed (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    {τ : S.Srt} {P : Term S α τ} {v : Val S α ι τ} (h : XDed (xFacts rc lv Γ) P v) :
    ∃ w : Val S α ι τ, Val.isubst lv w = v ∧
      ∀ x ∈ Val.vars w, x ∈ xCovered Γ → ∃ p : Sigma α, XCovers Γ p x ∧
        (maxpar Γ (rc p.1 p.2) < maxpar Γ P ∨
          (maxpar Γ (rc p.1 p.2) ≤ maxpar Γ P ∧ IsProperSubterm (rc p.1 p.2) P)) := by
  obtain ⟨w, hw, hused⟩ := exists_symb_of_xDed hrc h
  exact ⟨w, hw, covering_lt_of_uses hwf hrc hlevel
    (fun ν M t hrule => (xRuleOk_of_xRule hstrat hrule).on) hused⟩

end Rank

/-! ## The first-order problem a pre-resolved system describes

`Narrowing`'s construction solves the first-order problem the constraints of a pre-resolved system
describe: each constraint asks for a variable, and the value its derivation computes says what that
variable is. Lemma 4.20's second half is what makes the problem *acyclic*, once the constraint that
covers a variable is read off pre-resolvedness — there each variable is asked by exactly one
constraint.
-/

section PreResolved

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **In a pre-resolved system the constraint that covers a variable is the one that asks for
it.** -/
theorem eq_of_xCovers_of_preResolved (hres : XPreResolved Γ) {τ : S.Srt} {Y y : α τ}
    (hitY : XItem.ded Y (fun _ => Term.var y) ∈ Γ) {p : Sigma α}
    (hcov : XCovers Γ p (⟨τ, y⟩ : Sigma α)) : p = ⟨τ, Y⟩ := by
  obtain ⟨it, hit, hd, hy⟩ := hcov
  obtain ⟨s, rfl⟩ := exists_val_of_dedVar hd
  obtain ⟨z, rfl⟩ : ∃ z : α p.1, s = fun _ => Term.var z := hres.varRhs _ hit
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
  rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hi
  have hzy : (⟨p.1, z⟩ : Sigma α) = ⟨τ, y⟩ := hi.symm
  by_cases hne : (XItem.ded p.2 (fun _ => Term.var z) : XItem S α ι)
      = XItem.ded Y (fun _ => Term.var y)
  · have h1 : (some ⟨p.1, p.2⟩ : Option (Sigma α)) = some ⟨τ, Y⟩ := congrArg XItem.dedVar hne
    exact Option.some.inj h1
  · -- two constraints asking for the same variable would cover it both, which is forbidden
    have hmem₁ : (⟨τ, y⟩ : Sigma α)
        ∈ XItem.covered (XItem.ded p.2 (fun _ => Term.var z) : XItem S α ι) := by
      rw [XItem.covered]
      exact Set.mem_iUnion.mpr ⟨i, by
        rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton]
        exact hzy.symm⟩
    have hmem₂ : (⟨τ, y⟩ : Sigma α)
        ∈ XItem.covered (XItem.ded Y (fun _ => Term.var y) : XItem S α ι) := by
      rw [XItem.covered]
      exact Set.mem_iUnion.mpr ⟨i, by
        rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton]⟩
    obtain ⟨Δ₁, Δ₂, Δ₃, hs⟩ := exists_split hit hitY hne
    rcases hs with hs | hs
    · exact absurd hmem₂ (Set.disjoint_left.mp (hres.disj Δ₁ Δ₂ Δ₃ _ _ hs) hmem₁)
    · exact absurd hmem₁ (Set.disjoint_left.mp (hres.disj Δ₁ Δ₂ Δ₃ _ _ hs) hmem₂)

/-- **The first-order problem a pre-resolved satisfied system describes is acyclic**: the value one
constraint's derivation computes mentions only variables that constraints with a *smaller*
recipe ask for — smaller in the parameters it needs or, those being equal, in size. This is
Lemma 4.20's second half in the form `Narrowing`'s construction uses it: the measure is what
lets the values be defined by an induction along the constraints. -/
theorem exists_val_lt_of_ded [Kinds S] {E R : Rules S α} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ)
    (hres : XPreResolved Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) {τ : S.Srt} {X x : α τ}
    (hit : XItem.ded X (fun _ => Term.var x) ∈ Γ) :
    ∃ w : Val S α ι τ, Val.isubst lv w = lv τ x ∧
      ∀ (υ : S.Srt) (Y y : α υ), XItem.ded Y (fun _ => Term.var y) ∈ Γ →
        (⟨υ, y⟩ : Sigma α) ∈ Val.vars w →
          maxpar Γ (rc υ Y) < maxpar Γ (rc τ X) ∨
            (maxpar Γ (rc υ Y) ≤ maxpar Γ (rc τ X) ∧ (rc υ Y).size < (rc τ X).size) := by
  obtain ⟨w, hw, hcov⟩ :=
    exists_covering_lt_of_xDed hwf hstrat hrc hlevel (xDed_of_xSatBy hsat hit)
  refine ⟨w, ?_, fun υ Y y hitY hy => ?_⟩
  · rw [hw]
    rfl
  · obtain ⟨p, hcovp, hlt⟩ := hcov ⟨υ, y⟩ hy (mem_xCovered_of_ded_var hitY hy)
    obtain rfl : p = (⟨υ, Y⟩ : Sigma α) := eq_of_xCovers_of_preResolved hres hitY hcovp
    rcases hlt with hlt | ⟨hle, hsub⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨hle, Term.size_lt_of_isProperSubterm hsub⟩

/-- **Distinct constraints of a pre-resolved system ask for distinct variables.** The values being
`ι`-indexed families, this needs `ι` to have an index at all: for an empty `ι` every value is the
empty family and a constraint asks for nothing. -/
theorem eq_of_asked_eq [Nonempty ι] (hres : XPreResolved Γ) {τ υ : S.Srt} {X : α τ} {Y : α υ}
    {x : α τ}
    {y : α υ} (hitX : XItem.ded X (fun _ => Term.var x) ∈ Γ)
    (hitY : XItem.ded Y (fun _ => Term.var y) ∈ Γ) (h : (⟨τ, x⟩ : Sigma α) = ⟨υ, y⟩) :
    (⟨τ, X⟩ : Sigma α) = ⟨υ, Y⟩ := by
  refine eq_of_xCovers_of_preResolved hres hitY ⟨_, hitX, rfl, ?_⟩
  rw [XItem.covered, ← h]
  exact Set.mem_iUnion.mpr ⟨Classical.arbitrary _, by
    rw [Finset.mem_coe, Term.varFinset_var]
    exact Finset.mem_singleton_self _⟩

/-- **A relation that decreases a pair of numbers lexicographically has no cycle.** This is how the
measure of Lemma 4.20's second half gives the acyclicity an unfolding asks for. -/
theorem acyclic_of_lex {A : Type*} {Dep : A → A → Prop} {f g : A → ℕ}
    (h : ∀ a b : A, Dep a b → f a < f b ∨ (f a ≤ f b ∧ g a < g b)) (a : A) :
    ¬ Relation.TransGen Dep a a := by
  have key : ∀ a b : A, Relation.TransGen Dep a b → f a < f b ∨ (f a ≤ f b ∧ g a < g b) := by
    intro a b hab
    induction hab with
    | single hd => exact h _ _ hd
    | tail _ hd ih =>
      rcases ih with h1 | ⟨h1, h1'⟩ <;> rcases h _ _ hd with h2 | ⟨h2, h2'⟩ <;> omega
  intro hc
  rcases key a a hc with h1 | ⟨h1, h2⟩ <;> omega

/-- **The same comparison gives an induction principle.** A property a point inherits from the
points it depends on then holds everywhere, the lexicographic measure being well founded. This is
how `Narrowing` proves the reductions its new assignment realises: the value of a constrained
variable reduces because the values it is built from do. -/
theorem induction_of_lex {A : Type*} {Dep : A → A → Prop} {f g : A → ℕ} {P : A → Prop}
    (h : ∀ a b : A, Dep a b → f a < f b ∨ (f a ≤ f b ∧ g a < g b))
    (hstep : ∀ b : A, (∀ a : A, Dep a b → P a) → P b) (a : A) : P a := by
  -- the inner measure, for a point all of whose strictly smaller outer measures are settled
  have inner : ∀ m : ℕ, (∀ b : A, f b < m → P b) → ∀ n : ℕ, ∀ b : A, f b ≤ m → g b ≤ n → P b := by
    intro m ihm n
    induction n with
    | zero =>
      intro b hm hn
      refine hstep b fun c hc => ?_
      rcases h _ _ hc with h1 | ⟨-, h2⟩
      · exact ihm c (by omega)
      · exact absurd hn (by omega)
    | succ n ihn =>
      intro b hm hn
      refine hstep b fun c hc => ?_
      rcases h _ _ hc with h1 | ⟨h1, h2⟩
      · exact ihm c (by omega)
      · exact ihn c (by omega) (by omega)
  -- and the outer one, which the inner induction settles
  have outer : ∀ m : ℕ, ∀ b : A, f b < m → P b := by
    intro m
    induction m with
    | zero => exact fun b hb => absurd hb (by omega)
    | succ m ihm => exact fun b hb => inner m ihm (g b) b (by omega) le_rfl
  exact outer (f a + 1) a (by omega)

end PreResolved

end Procedure
