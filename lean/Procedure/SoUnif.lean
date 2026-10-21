import Procedure.Arity
import Procedure.Standard

/-!
# §4.3.2's `lem:so_unif`: moving a solution along the pre-order

`lem:so_unif` motivates the stratification pre-order, and §4.4 uses it over and over: given a system
of second-order equations `X₁ =? M₁, …, Xₘ =? Mₘ` and a solution of the system where a variable `X₀`
of the right-hand sides has been replaced by a recipe `M`, it builds a solution of the system where
`X₀` has been replaced by a *more general* recipe `N` — one with `maxpar(Nλ) ≤ maxpar(Mλ)` whose
images do not hide `Mλ`. The new solution agrees with the old one away from the `Xᵢ`, and at the
`Xᵢ` it is related to it by the single equation `Mλ ⋈ Nλ`.

The construction is the thesis' "par induction sur ≺', il existe un unique λ'", read here as an
*unfolding*: a system of equations is a substitution read at the variables it constrains, and
unfolding it enough times gives a substitution that solves it, as soon as the dependency between
the variables is acyclic. This file builds that machinery; the acyclicity argument and the five
conclusions come after it.

This is `lem:so_unif`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## A congruence property of `⋈_Ψ`

Conclusion (e) of the lemma compares two substitutions through the equations, so it needs the
congruence `⋈_Ψ` is: substitutions related at each variable of a term build related instances of
it. This is a general property of `XEqv`, kept here for want of another user. -/

theorem XEqv.subst_congr_of_vars [DecidableEq (Sigma α)] {ι : Type} {Γ : XSystem S α ι}
    {σ σ' : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ},
      (∀ p ∈ t.varFinset, XEqv Γ (σ p.1 p.2) (σ' p.1 p.2)) → XEqv Γ (t.subst σ) (t.subst σ')
  | _, .var x, h => by
    rw [Term.subst_var, Term.subst_var]
    exact h ⟨_, x⟩ (by rw [Term.varFinset_var]; exact Finset.mem_singleton_self _)
  | _, .app f hf Ms, h => by
    rw [Term.subst_app, Term.subst_app]
    refine XEqv.app hf _ _ fun i => XEqv.subst_congr_of_vars fun p hp => h p ?_
    rw [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hp⟩

/-! ## Systems of second-order equations -/

/-- A system of equations `X =? ρ X`, one for each variable of `vars`: the shape `lem:so_unif`
solves. The right-hand sides are given by a substitution read at those variables, which makes "`λ`
solves the system" the equation `Xλ = (ρ X)λ`. -/
structure SoSys (S : Signature) (α : S.Srt → Type) where
  /-- The variables the system constrains, the thesis' `X₁,…,Xₘ`. -/
  vars : List (Sigma α)
  /-- Their right-hand sides. -/
  rhs : Subst S α α

namespace SoSys

/-- A substitution solves the system when it identifies each variable with its right-hand side. -/
def Solves (U : SoSys S α) (θ : Subst S α α) : Prop :=
  ∀ p ∈ U.vars, θ p.1 p.2 = (U.rhs p.1 p.2).subst θ

/-- The system with a substitution applied to its right-hand sides: the thesis' `U₀{X₀ ↦ M}`. -/
def substRhs (U : SoSys S α) (σ : Subst S α α) : SoSys S α :=
  ⟨U.vars, fun τ V => (U.rhs τ V).subst σ⟩

@[simp] theorem vars_substRhs (U : SoSys S α) (σ : Subst S α α) :
    (U.substRhs σ).vars = U.vars := rfl

@[simp] theorem rhs_substRhs (U : SoSys S α) (σ : Subst S α α) (τ : S.Srt) (V : α τ) :
    (U.substRhs σ).rhs τ V = (U.rhs τ V).subst σ := rfl

/-! ## Unfolding a system -/

section Unfold

variable [DecidableEq (Sigma α)]

/-- One unfolding: each variable of the system is replaced by its right-hand side, the others are
left alone. -/
noncomputable def step (U : SoSys S α) : Subst S α α := fun τ V =>
  if (⟨τ, V⟩ : Sigma α) ∈ U.vars then U.rhs τ V else Term.var V

/-- Unfolding `k` times. -/
noncomputable def pow (U : SoSys S α) : ℕ → Subst S α α
  | 0 => Term.idSubst
  | k + 1 => compSo (step U) (pow U k)

@[simp] theorem pow_zero (U : SoSys S α) : pow U 0 = Term.idSubst := rfl

theorem pow_succ (U : SoSys S α) (k : ℕ) : pow U (k + 1) = compSo (step U) (pow U k) := rfl

variable {U : SoSys S α}

theorem step_of_mem {p : Sigma α} (hp : p ∈ U.vars) : step U p.1 p.2 = U.rhs p.1 p.2 := by
  rw [step]
  simp [hp]

theorem step_of_not_mem {p : Sigma α} (hp : p ∉ U.vars) : step U p.1 p.2 = Term.var p.2 := by
  rw [step]
  simp [hp]

/-- A variable the system does not constrain is left alone by every unfolding. -/
theorem pow_of_not_mem {p : Sigma α} (hp : p ∉ U.vars) : ∀ k : ℕ,
    pow U k p.1 p.2 = Term.var p.2
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ, compSo, step_of_not_mem hp, Term.subst_var]
    exact pow_of_not_mem hp k

/-- And a variable it constrains is replaced by its right-hand side, unfolded one time less. -/
theorem pow_of_mem {p : Sigma α} (hp : p ∈ U.vars) (k : ℕ) :
    pow U (k + 1) p.1 p.2 = (U.rhs p.1 p.2).subst (pow U k) := by
  rw [pow_succ, compSo, step_of_mem hp]

/-- **The unfolding invents no variable**: a variable of an unfolded image is the variable itself,
or one of a right-hand side. -/
theorem varFinset_pow_subset : ∀ (k : ℕ) (p q : Sigma α), q ∈ (pow U k p.1 p.2).varFinset →
    q = p ∨ ∃ r ∈ U.vars, q ∈ (U.rhs r.1 r.2).varFinset
  | 0, p, q, hq => by
    rw [pow_zero, Term.idSubst, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inl hq
  | k + 1, p, q, hq => by
    by_cases hp : p ∈ U.vars
    · rw [pow_of_mem hp k, Term.varFinset_subst, Finset.mem_biUnion] at hq
      obtain ⟨r, hr, hq⟩ := hq
      rcases varFinset_pow_subset k r q hq with rfl | h
      · exact Or.inr ⟨p, hp, hr⟩
      · exact Or.inr h
    · rw [pow_of_not_mem hp (k + 1), Term.varFinset_var, Finset.mem_singleton] at hq
      exact Or.inl hq

/-- Only the variables the system constrains can see their image change. -/
theorem mem_vars_of_pow_subst_ne {lam : Subst S α α} {k : ℕ} {p : Sigma α}
    (h : (pow U k p.1 p.2).subst lam ≠ lam p.1 p.2) : p ∈ U.vars := by
  by_contra hp
  rw [pow_of_not_mem hp k, Term.subst_var] at h
  exact absurd rfl h

/-- **A measure witnessing that the system is acyclic**: a variable of the system occurring in a
right-hand side has smaller rank than the variable that right-hand side belongs to. -/
def RankOk (U : SoSys S α) (rank : Sigma α → ℕ) : Prop :=
  ∀ p ∈ U.vars, ∀ q ∈ (U.rhs p.1 p.2).varFinset, q ∈ U.vars → rank q < rank p

variable {rank : Sigma α → ℕ}

/-- **Enough unfoldings leave nothing to unfold.** -/
theorem not_mem_varFinset_pow (hrank : U.RankOk rank) : ∀ (k : ℕ) (p : Sigma α),
    (p ∈ U.vars → rank p < k) → ∀ q ∈ (pow U k p.1 p.2).varFinset, q ∉ U.vars := by
  intro k
  induction k with
  | zero =>
    intro p hp q hq
    rw [pow_zero] at hq
    rw [Term.idSubst, Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    exact fun hc => absurd (hp hc) (by omega)
  | succ k ih =>
    intro p hp q hq
    by_cases hmem : p ∈ U.vars
    · rw [pow_of_mem hmem k, Term.varFinset_subst, Finset.mem_biUnion] at hq
      obtain ⟨r, hr, hq⟩ := hq
      refine ih r (fun hc => ?_) q hq
      have h1 := hrank p hmem r hr hc
      have h2 := hp hmem
      omega
    · rw [pow_of_not_mem hmem (k + 1), Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact hmem

/-- So one more unfolding changes nothing. -/
theorem pow_stable (hrank : U.RankOk rank) : ∀ (k : ℕ) (p : Sigma α),
    (p ∈ U.vars → rank p < k) → pow U (k + 1) p.1 p.2 = pow U k p.1 p.2 := by
  intro k
  induction k with
  | zero =>
    intro p hp
    by_cases hmem : p ∈ U.vars
    · exact absurd (hp hmem) (by omega)
    · rw [pow_of_not_mem hmem 1, pow_of_not_mem hmem 0]
  | succ k ih =>
    intro p hp
    by_cases hmem : p ∈ U.vars
    · rw [pow_of_mem hmem (k + 1), pow_of_mem hmem k]
      refine subst_congr_of_vars fun υ y hy => ?_
      by_cases hr : (⟨υ, y⟩ : Sigma α) ∈ U.vars
      · refine ih ⟨υ, y⟩ (fun _ => ?_)
        have h1 := hrank p hmem ⟨υ, y⟩ hy hr
        have h2 := hp hmem
        omega
      · rw [pow_of_not_mem hr (k + 1), pow_of_not_mem hr k]
    · rw [pow_of_not_mem hmem (k + 2), pow_of_not_mem hmem (k + 1)]

/-- **And then the unfolding solves the system.** -/
theorem pow_solves (hrank : U.RankOk rank) {k : ℕ} (hk : ∀ p ∈ U.vars, rank p < k) :
    U.Solves (pow U k) := by
  intro p hp
  cases k with
  | zero => exact absurd (hk p hp) (by omega)
  | succ k =>
    rw [pow_of_mem hp k]
    refine subst_congr_of_vars fun υ y hy => ?_
    by_cases hr : (⟨υ, y⟩ : Sigma α) ∈ U.vars
    · refine (pow_stable hrank k ⟨υ, y⟩ (fun _ => ?_)).symm
      have h1 := hrank p hp ⟨υ, y⟩ hy hr
      have h2 := hk p hp
      omega
    · rw [pow_of_not_mem hr k, pow_of_not_mem hr (k + 1)]

end Unfold

/-! ## From acyclicity to a rank -/

section Acyclic

variable [DecidableEq (Sigma α)] {U : SoSys S α}

/-- The dependency between the variables a system constrains: `q` depends on `p` when it occurs in
`p`'s right-hand side. -/
def Dep (U : SoSys S α) (q p : Sigma α) : Prop :=
  q ∈ U.vars ∧ p ∈ U.vars ∧ q ∈ (U.rhs p.1 p.2).varFinset

/-- **A rank read off the dependency**: how many of the system's variables reach this one. When the
dependency has no cycles this decreases along it, which is all the unfolding needs. -/
noncomputable def rank (U : SoSys S α) (p : Sigma α) : ℕ :=
  haveI : DecidablePred fun q => Relation.TransGen U.Dep q p := fun _ => Classical.propDecidable _
  (U.vars.toFinset.filter fun q => Relation.TransGen U.Dep q p).card

/-- **Acyclicity gives the measure the unfolding asks for.** -/
theorem rankOk_of_acyclic (hacy : ∀ p ∈ U.vars, ¬ Relation.TransGen U.Dep p p) :
    U.RankOk U.rank := by
  classical
  intro p hp q hq hqv
  have hdep : U.Dep q p := ⟨hqv, hp, hq⟩
  refine Finset.card_lt_card ⟨?_, ?_⟩
  · intro s hs
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_filter]
    exact ⟨hs.1, hs.2.trans (Relation.TransGen.single hdep)⟩
  · intro hsub
    have hmem : q ∈ U.vars.toFinset.filter fun s => Relation.TransGen U.Dep s p := by
      rw [Finset.mem_filter]
      exact ⟨List.mem_toFinset.mpr hqv, Relation.TransGen.single hdep⟩
    have hq' := hsub hmem
    rw [Finset.mem_filter] at hq'
    exact hacy q hqv hq'.2

end Acyclic

/-! ## The acyclicity `lem:so_unif` rests on -/

section Acyclicity

variable [DecidableEq (Sigma α)]

/-- **The system with the more general recipe is acyclic.** A dependency `q ≺ p` of the new system
has one of two shapes: either `q` is a variable of the old right-hand side, and then `qλ` is a
*strict* subterm of `pλ`; or `q` is a variable of `N` while `X₀` occurs in the old right-hand side,
and then `Mλ` is a subterm of `pλ`. Steps of the second kind start at a variable of `N`, whose image
hypothesis (2) keeps clear of `Mλ`; so along a path, once `Mλ` is inside the image only steps of the
first kind remain — and those make the image strictly bigger, which no cycle can do. -/
theorem acyclic_substRhs {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms) :
    ∀ p ∈ U₀.vars, ¬ Relation.TransGen (U₀.substRhs (oneSubst X₀.2 N)).Dep p p := by
  classical
  -- the two shapes of a dependency of the new system
  have hcases : ∀ q p : Sigma α, (U₀.substRhs (oneSubst X₀.2 N)).Dep q p →
      q ∈ U₀.vars ∧ p ∈ U₀.vars ∧
        (q ∈ ((U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2).varFinset ∨
          (q ∈ N.varFinset ∧ X₀ ∈ (U₀.rhs p.1 p.2).varFinset)) := by
    rintro q p ⟨hqv, hpv, hq⟩
    refine ⟨hqv, hpv, ?_⟩
    rw [rhs_substRhs, Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨r, hr, hq⟩ := hq
    by_cases hrX : r = X₀
    · rw [hrX, oneSubst_self] at hq
      exact Or.inr ⟨hq, hrX ▸ hr⟩
    · rw [oneSubst_of_ne X₀.2 N r.2 hrX, Term.varFinset_var, Finset.mem_singleton] at hq
      refine Or.inl ?_
      rw [rhs_substRhs, Term.varFinset_subst, Finset.mem_biUnion]
      refine ⟨r, hr, ?_⟩
      rw [oneSubst_of_ne X₀.2 M r.2 hrX, Term.varFinset_var, Finset.mem_singleton]
      exact hq
  -- a variable of the old right-hand side has its image a strict subterm
  have hstrict : ∀ q p : Sigma α, p ∈ U₀.vars → q ∈ U₀.vars →
      q ∈ ((U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2).varFinset →
      IsProperSubterm (lam q.1 q.2) (lam p.1 p.2) := by
    intro q p hpv hqv hq
    have hnv' : ∀ y : α p.1, (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 ≠ Term.var y := by
      intro y hy
      rw [hy, Term.varFinset_var, Finset.mem_singleton] at hq
      exact hnv p hpv y hy (hq ▸ hqv)
    have h1 : lam p.1 p.2 = ((U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2).subst lam := hsol p hpv
    rw [h1]
    exact isProperSubterm_subst_of_mem_varFinset hnv' hq
  -- and when `X₀` occurs there, `Mλ` is inside the image
  have hinside : ∀ p : Sigma α, p ∈ U₀.vars → X₀ ∈ (U₀.rhs p.1 p.2).varFinset →
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms := by
    intro p hpv hX
    have h1 : lam p.1 p.2 = ((U₀.rhs p.1 p.2).subst (oneSubst X₀.2 M)).subst lam := hsol p hpv
    rw [h1, Term.subst_subst]
    have h2 := mem_subterms_of_mem_varFinset (σ := compSo (oneSubst X₀.2 M) lam) hX
    rw [compSo, oneSubst_self] at h2
    exact h2
  -- once `Mλ` is inside, the image only grows
  have hnotgood : ∀ q p : Sigma α, Relation.TransGen (U₀.substRhs (oneSubst X₀.2 N)).Dep q p →
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam q.1 q.2).subterms →
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms ∧
        (lam q.1 q.2).size < (lam p.1 p.2).size := by
    intro q p h
    induction h with
    | @single p hdep =>
      intro hin
      obtain ⟨hqv, hpv, hcase⟩ := hcases _ _ hdep
      rcases hcase with hi | ⟨hN, -⟩
      · have hps := hstrict _ _ hpv hqv hi
        exact ⟨subterms_subset_of_isProperSubterm hps hin, Term.size_lt_of_isProperSubterm hps⟩
      · exact absurd hin (hMN q hN)
    | @tail r p hqr hrp ih =>
      intro hin
      obtain ⟨hinr, hsr⟩ := ih hin
      obtain ⟨hrv, hpv, hcase⟩ := hcases _ _ hrp
      rcases hcase with hi | ⟨hN, -⟩
      · have hps := hstrict _ _ hpv hrv hi
        exact ⟨subterms_subset_of_isProperSubterm hps hinr,
          lt_trans hsr (Term.size_lt_of_isProperSubterm hps)⟩
      · exact absurd hinr (hMN _ hN)
  -- and while it is not inside, the steps grow the image too
  have hgood : ∀ q p : Sigma α, Relation.TransGen (U₀.substRhs (oneSubst X₀.2 N)).Dep q p →
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms →
      (lam q.1 q.2).size < (lam p.1 p.2).size := by
    intro q p h
    induction h with
    | @single p hdep =>
      intro hout
      obtain ⟨hqv, hpv, hcase⟩ := hcases _ _ hdep
      rcases hcase with hi | ⟨hN, hX⟩
      · exact Term.size_lt_of_isProperSubterm (hstrict _ _ hpv hqv hi)
      · exact absurd (hinside p hpv hX) hout
    | @tail r p hqr hrp ih =>
      intro hout
      obtain ⟨hrv, hpv, hcase⟩ := hcases _ _ hrp
      rcases hcase with hi | ⟨hN, hX⟩
      · have hps := hstrict _ _ hpv hrv hi
        refine lt_trans (ih fun hc => hout ?_) (Term.size_lt_of_isProperSubterm hps)
        exact subterms_subset_of_isProperSubterm hps hc
      · exact absurd (hinside p hpv hX) hout
  intro p hpv hcyc
  by_cases hin : (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms
  · exact absurd (hnotgood p p hcyc hin).2 (lt_irrefl _)
  · exact absurd (hgood p p hcyc hin) (lt_irrefl _)

end Acyclicity

/-! ## The solution the lemma builds -/

section NewSol

variable [DecidableEq (Sigma α)]

/-- **The solution of the new system**: the old one, read after the unfolding. -/
noncomputable def newSol (U : SoSys S α) (k : ℕ) (lam : Subst S α α) : Subst S α α :=
  compSo (pow U k) lam

/-- It solves the new system, as soon as the unfolding does. -/
theorem solves_newSol {U : SoSys S α} {k : ℕ} (h : U.Solves (pow U k)) (lam : Subst S α α) :
    U.Solves (U.newSol k lam) := by
  intro p hp
  rw [newSol, compSo, h p hp, Term.subst_subst]
  rfl

/-- And it agrees with the old one away from the variables the system constrains. -/
theorem newSol_of_not_mem {U : SoSys S α} {k : ℕ} {lam : Subst S α α} {p : Sigma α}
    (hp : p ∉ U.vars) : U.newSol k lam p.1 p.2 = lam p.1 p.2 := by
  rw [newSol, compSo, pow_of_not_mem hp k, Term.subst_var]

/-- **Where the old recipe is not hidden, the unfolding changes nothing.** This is the half of the
thesis' point (f) that conclusions (c) and (d) need: a variable whose image keeps clear of `Mλ` is
left alone, because the unfolding only ever reaches `N` through an occurrence of `X₀`, and such an
occurrence puts `Mλ` inside the image. -/
theorem pow_subst_eq_of_not_mem_subterms {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam) :
    ∀ (j : ℕ) (p : Sigma α),
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms →
      ((U₀.substRhs (oneSubst X₀.2 N)).pow j p.1 p.2).subst lam = lam p.1 p.2 := by
  intro j
  induction j with
  | zero =>
    intro p _
    rw [pow_zero, Term.idSubst, Term.subst_var]
  | succ j ih =>
    intro p hout
    by_cases hmem : p ∈ U₀.vars
    · have hpv : p ∈ (U₀.substRhs (oneSubst X₀.2 N)).vars := hmem
      have hlam : lam p.1 p.2 = (U₀.rhs p.1 p.2).subst (compSo (oneSubst X₀.2 M) lam) := by
        have h1 := hsol p hmem
        rw [rhs_substRhs, Term.subst_subst] at h1
        exact h1
      rw [pow_of_mem hpv j, rhs_substRhs, Term.subst_subst, Term.subst_subst, hlam]
      refine subst_congr_of_vars fun υ y hy => ?_
      by_cases hyX : (⟨υ, y⟩ : Sigma α) = X₀
      · -- an occurrence of `X₀` would put `Mλ` inside the image
        exfalso
        refine hout ?_
        rw [hlam]
        have h2 := mem_subterms_of_mem_varFinset (σ := compSo (oneSubst X₀.2 M) lam)
          (hyX ▸ hy : X₀ ∈ (U₀.rhs p.1 p.2).varFinset)
        rw [compSo, oneSubst_self] at h2
        exact h2
      · -- and any other variable is left alone, its image being a subterm of this one
        have hsub : (⟨υ, lam υ y⟩ : (ω : S.Srt) × Term S α ω) ∈ (lam p.1 p.2).subterms := by
          rw [hlam]
          have h3 := mem_subterms_of_mem_varFinset (σ := compSo (oneSubst X₀.2 M) lam) hy
          rw [compSo, oneSubst_of_ne X₀.2 M y hyX, Term.subst_var] at h3
          exact h3
        have hout' : (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam υ y).subterms :=
          fun hc => hout (Term.subterms_subset hsub hc)
        rw [compSo, oneSubst_of_ne X₀.2 N y hyX, oneSubst_of_ne X₀.2 M y hyX, Term.subst_var,
          Term.subst_var]
        exact ih ⟨υ, y⟩ hout'
    · rw [pow_of_not_mem (U := U₀.substRhs (oneSubst X₀.2 N)) hmem (j + 1), Term.subst_var]

/-- **The thesis' point (f)**: where the unfolding changes the image, the old recipe's value
is inside it — strictly, unless the variable's own right-hand side is where `X₀` occurs. -/
theorem pow_subst_ne_cases {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars) :
    ∀ (j : ℕ) (p : Sigma α),
      ((U₀.substRhs (oneSubst X₀.2 N)).pow j p.1 p.2).subst lam ≠ lam p.1 p.2 →
      (X₀ ∈ (U₀.rhs p.1 p.2).varFinset ∧
          (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms) ∨
        IsProperSubterm (M.subst lam) (lam p.1 p.2) := by
  classical
  intro j
  induction j with
  | zero =>
    intro p hne
    rw [pow_zero, Term.idSubst, Term.subst_var] at hne
    exact absurd rfl hne
  | succ j ih =>
    intro p hne
    by_cases hmem : p ∈ U₀.vars
    · have hpv : p ∈ (U₀.substRhs (oneSubst X₀.2 N)).vars := hmem
      have hlam : lam p.1 p.2 = (U₀.rhs p.1 p.2).subst (compSo (oneSubst X₀.2 M) lam) := by
        have h1 := hsol p hmem
        rw [rhs_substRhs, Term.subst_subst] at h1
        exact h1
      -- the change comes from a variable of the right-hand side
      have hex : ∃ r ∈ (U₀.rhs p.1 p.2).varFinset,
          (oneSubst X₀.2 N r.1 r.2).subst
              (fun υ x => ((U₀.substRhs (oneSubst X₀.2 N)).pow j υ x).subst lam)
            ≠ (compSo (oneSubst X₀.2 M) lam) r.1 r.2 := by
        by_contra hc
        push Not at hc
        refine hne ?_
        rw [pow_of_mem hpv j, rhs_substRhs, Term.subst_subst, Term.subst_subst, hlam]
        exact subst_congr_of_vars fun υ y hy => hc ⟨υ, y⟩ hy
      obtain ⟨r, hr, hrne⟩ := hex
      by_cases hrX : r = X₀
      · -- the occurrence of `X₀` puts `Mλ` inside the image
        refine Or.inl ⟨hrX ▸ hr, ?_⟩
        rw [hlam]
        have h2 := mem_subterms_of_mem_varFinset (σ := compSo (oneSubst X₀.2 M) lam)
          (hrX ▸ hr : X₀ ∈ (U₀.rhs p.1 p.2).varFinset)
        rw [compSo, oneSubst_self] at h2
        exact h2
      · -- otherwise the change is inside a strict subterm of the image
        refine Or.inr ?_
        have hrne' : ((U₀.substRhs (oneSubst X₀.2 N)).pow j r.1 r.2).subst lam ≠ lam r.1 r.2 := by
          intro hc
          refine hrne ?_
          rw [oneSubst_of_ne X₀.2 N r.2 hrX, Term.subst_var, compSo,
            oneSubst_of_ne X₀.2 M r.2 hrX, Term.subst_var]
          exact hc
        have hrv : r ∈ U₀.vars :=
          mem_vars_of_pow_subst_ne (U := U₀.substRhs (oneSubst X₀.2 N)) hrne'
        have hstrict : IsProperSubterm (lam r.1 r.2) (lam p.1 p.2) := by
          have h3 : lam p.1 p.2 = ((U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2).subst lam :=
            hsol p hmem
          have h4 : r ∈ ((U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2).varFinset := by
            rw [rhs_substRhs, Term.varFinset_subst, Finset.mem_biUnion]
            refine ⟨r, hr, ?_⟩
            rw [oneSubst_of_ne X₀.2 M r.2 hrX, Term.varFinset_var, Finset.mem_singleton]
          have hnv' : ∀ y : α p.1,
              (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 ≠ Term.var y := by
            intro y hy
            rw [hy, Term.varFinset_var, Finset.mem_singleton] at h4
            exact hnv p hmem y hy (h4 ▸ hrv)
          rw [h3]
          exact isProperSubterm_subst_of_mem_varFinset hnv' h4
        have hin : (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam r.1 r.2).subterms := by
          rcases ih r hrne' with ⟨-, hc⟩ | hc
          · exact hc
          · exact mem_subterms_of_isProperSubterm hc
        exact IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hin) hstrict
    · rw [pow_of_not_mem (U := U₀.substRhs (oneSubst X₀.2 N)) hmem (j + 1), Term.subst_var] at hne
      exact absurd rfl hne

/-- **Conclusion (b) of `lem:so_unif`, read variable by variable**: the unfolding leaves the image
of every variable of `M` alone. By point (f) a change would put `Mλ` inside that image, while the
image is already a node of `Mλ`; the two are then the same term, so `M` is that very variable and
its right-hand side is `X₀` itself — which makes the right-hand side of `M`'s equation the variable
`M` itself, one the system constrains, against hypothesis (1). -/
theorem pow_subst_eq_of_mem_varFinset {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars)
    (k : ℕ) {q : Sigma α} (hq : q ∈ M.varFinset) :
    ((U₀.substRhs (oneSubst X₀.2 N)).pow k q.1 q.2).subst lam = lam q.1 q.2 := by
  classical
  obtain ⟨τ₀, x₀⟩ := X₀
  by_contra hne
  have hqv : q ∈ U₀.vars :=
    mem_vars_of_pow_subst_ne (U := U₀.substRhs (oneSubst x₀ N)) hne
  have hsub : SubOrSelf (lam q.1 q.2) (M.subst lam) :=
    subOrSelf_of_mem_subterms (mem_subterms_of_mem_varFinset (σ := lam) hq)
  rcases pow_subst_ne_cases hsol hnv k q hne with ⟨hX₀, hin⟩ | hps
  · -- the old recipe's value is inside the image, and the image is a node of it
    by_cases hMv : ∀ y : α τ₀, M ≠ Term.var y
    · have hps : IsProperSubterm (lam q.1 q.2) (M.subst lam) :=
        isProperSubterm_subst_of_mem_varFinset hMv hq
      exact absurd (Term.size_lt_of_isProperSubterm
        (IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hin) hps)) (lt_irrefl _)
    · -- so `M` is the variable `q`, and its right-hand side mentions `X₀`
      push Not at hMv
      obtain ⟨y, rfl⟩ := hMv
      rw [Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      have hlam : lam τ₀ y
          = (U₀.rhs τ₀ y).subst (compSo (oneSubst x₀ (Term.var y : Term S α τ₀)) lam) := by
        have h1 := hsol ⟨τ₀, y⟩ hqv
        rw [rhs_substRhs, Term.subst_subst] at h1
        exact h1
      by_cases hRv : ∀ z : α τ₀, U₀.rhs τ₀ y ≠ Term.var z
      · -- the right-hand side is not a variable, so `Mλ` is a strict subterm of itself
        have hps := isProperSubterm_subst_of_mem_varFinset
          (σ := compSo (oneSubst x₀ (Term.var y : Term S α τ₀)) lam) hRv hX₀
        rw [← hlam, compSo, oneSubst_self, Term.subst_var] at hps
        exact absurd (Term.size_lt_of_isProperSubterm hps) (lt_irrefl _)
      · -- and if it is, it is `X₀`, so the equation's right-hand side is the variable `M`
        push Not at hRv
        obtain ⟨z, hRz⟩ := hRv
        rw [hRz, Term.varFinset_var, Finset.mem_singleton] at hX₀
        have hxz : x₀ = z := by simpa using hX₀
        subst hxz
        refine absurd hqv (hnv ⟨τ₀, y⟩ hqv y ?_)
        rw [rhs_substRhs, hRz, Term.subst_var, oneSubst_self]
  · exact absurd (Term.size_lt_of_isProperSubterm
      (IsProperSubterm.of_subOrSelf hsub hps)) (lt_irrefl _)

/-- **Conclusion (e)'s last item**: a variable whose image the unfolding changes has the old
recipe's value inside that image. This is point (f) with its two cases merged. -/
theorem mem_subterms_of_pow_subst_ne {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars) (j : ℕ) (p : Sigma α)
    (hne : ((U₀.substRhs (oneSubst X₀.2 N)).pow j p.1 p.2).subst lam ≠ lam p.1 p.2) :
    (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms := by
  rcases pow_subst_ne_cases hsol hnv j p hne with ⟨-, hin⟩ | hps
  · exact hin
  · exact mem_subterms_of_isProperSubterm hps

variable {ι : Type}

/-- **Conclusion (e)'s first item**: the unfolding moves an image only along the single equation
`Mλ ⋈ Nλ`. The unfolding replaces `X₀` by `N` — one use of the equation — and the other variables
by images the induction already relates. -/
theorem xEqv_pow_subst {Γ : XSystem S α ι} {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms)
    (heq : XEqv Γ (M.subst lam) (N.subst lam)) :
    ∀ (j : ℕ) (p : Sigma α),
      XEqv Γ (((U₀.substRhs (oneSubst X₀.2 N)).pow j p.1 p.2).subst lam) (lam p.1 p.2) := by
  intro j
  induction j with
  | zero =>
    intro p
    rw [pow_zero, Term.idSubst, Term.subst_var]
    exact XEqv.refl _
  | succ j ih =>
    intro p
    by_cases hmem : p ∈ U₀.vars
    · have hpv : p ∈ (U₀.substRhs (oneSubst X₀.2 N)).vars := hmem
      have hlam : lam p.1 p.2 = (U₀.rhs p.1 p.2).subst (compSo (oneSubst X₀.2 M) lam) := by
        have h1 := hsol p hmem
        rw [rhs_substRhs, Term.subst_subst] at h1
        exact h1
      rw [pow_of_mem hpv j, rhs_substRhs, Term.subst_subst, Term.subst_subst, hlam]
      refine XEqv.subst_congr_of_vars fun r _ => ?_
      by_cases hrX : r = X₀
      · -- the occurrence of `X₀` is where the equation is used
        subst hrX
        have hN : (N.subst fun υ x => ((U₀.substRhs (oneSubst r.2 N)).pow j υ x).subst lam)
            = N.subst lam :=
          subst_congr_of_vars fun υ y hy =>
            pow_subst_eq_of_not_mem_subterms hsol (N := N) j ⟨υ, y⟩ (hMN ⟨υ, y⟩ hy)
        rw [oneSubst_self, hN, compSo, oneSubst_self]
        exact heq.symm
      · -- and the other variables are related by the induction hypothesis
        rw [oneSubst_of_ne X₀.2 N r.2 hrX, Term.subst_var, compSo,
          oneSubst_of_ne X₀.2 M r.2 hrX, Term.subst_var]
        exact ih r
    · rw [pow_of_not_mem (U := U₀.substRhs (oneSubst X₀.2 N)) hmem (j + 1), Term.subst_var]
      exact XEqv.refl _

/-- **Conclusion (e)'s second item**: the unfolding never asks for more parameters, because the new
recipe does not — hypothesis (2) — and every other variable keeps the parameters of an image the
old solution already had. -/
theorem maxpar_pow_subst_le {Γ : XSystem S α ι} {U₀ : SoSys S α} {X₀ : Sigma α}
    {M N : Term S α X₀.1} {lam : Subst S α α}
    (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms)
    (hmax : maxpar Γ (N.subst lam) ≤ maxpar Γ (M.subst lam)) :
    ∀ (j : ℕ) (p : Sigma α),
      maxpar Γ (((U₀.substRhs (oneSubst X₀.2 N)).pow j p.1 p.2).subst lam)
        ≤ maxpar Γ (lam p.1 p.2) := by
  intro j
  induction j with
  | zero =>
    intro p
    rw [pow_zero, Term.idSubst, Term.subst_var]
  | succ j ih =>
    intro p
    by_cases hmem : p ∈ U₀.vars
    · have hpv : p ∈ (U₀.substRhs (oneSubst X₀.2 N)).vars := hmem
      have hlam : lam p.1 p.2 = (U₀.rhs p.1 p.2).subst (compSo (oneSubst X₀.2 M) lam) := by
        have h1 := hsol p hmem
        rw [rhs_substRhs, Term.subst_subst] at h1
        exact h1
      rw [pow_of_mem hpv j, rhs_substRhs, Term.subst_subst, Term.subst_subst, hlam]
      refine maxpar_subst_le_subst fun r _ => ?_
      by_cases hrX : r = X₀
      · subst hrX
        have hN : (N.subst fun υ x => ((U₀.substRhs (oneSubst r.2 N)).pow j υ x).subst lam)
            = N.subst lam :=
          subst_congr_of_vars fun υ y hy =>
            pow_subst_eq_of_not_mem_subterms hsol (N := N) j ⟨υ, y⟩ (hMN ⟨υ, y⟩ hy)
        rw [oneSubst_self, hN, compSo, oneSubst_self]
        exact hmax
      · rw [oneSubst_of_ne X₀.2 N r.2 hrX, Term.subst_var, compSo,
          oneSubst_of_ne X₀.2 M r.2 hrX, Term.subst_var]
        exact ih r
    · rw [pow_of_not_mem (U := U₀.substRhs (oneSubst X₀.2 N)) hmem (j + 1), Term.subst_var]

end NewSol

/-! ## `lem:so_unif`, so far -/

section Main

variable [DecidableEq (Sigma α)]

/-- The ranks of a system are bounded, so the unfolding can be iterated far enough. -/
theorem exists_rank_bound (U : SoSys S α) : ∃ k : ℕ, ∀ p ∈ U.vars, U.rank p < k := by
  classical
  refine ⟨U.vars.toFinset.card + 1, fun p _ => ?_⟩
  have h1 : U.rank p ≤ U.vars.toFinset.card := by
    rw [rank]
    exact Finset.card_filter_le _ _
  omega

/-- **`lem:so_unif`.** From a solution `λ` of the system where `X₀` is replaced by `M` — no
right-hand side being a variable *the system constrains*, and `Mλ` lying outside the images of `N`'s
variables — the unfolding of the system where `X₀` is replaced by `N`, composed with `λ`, is a
solution `λ'` of that system. It agrees with `λ` away from the variables the system constrains (d),
leaves `Mλ` (b) and `Nλ` (c) alone, changes an image only where `Mλ` is inside it, only along the
equation `Mλ ⋈ Nλ` — which by (b) and (c) is the equation `Mλ' ⋈ Nλ'` — and never asks for more
parameters, this last point under the other half of hypothesis (2). Conclusion (a) is about domains,
which this encoding does not track; in its place comes the last conclusion, that the unfolding
invents no variable — every variable of a new image is one of the old image or of a new right-hand
side's instance — which is how a caller knows the new recipes are still legal where the old ones
were. The thesis asks of the right-hand sides that none be a variable at all; that is more than its
own applications have, a constraint's recipe being allowed to be a bare parameter, and more than the
proof uses — what it needs is that a right-hand side which is a variable is not one of the variables
the system constrains. -/
theorem exists_solves_substRhs {U₀ : SoSys S α} {X₀ : Sigma α} {M N : Term S α X₀.1}
    {lam : Subst S α α} (hsol : (U₀.substRhs (oneSubst X₀.2 M)).Solves lam)
    (hnv : ∀ p ∈ U₀.vars, ∀ y : α p.1,
      (U₀.substRhs (oneSubst X₀.2 M)).rhs p.1 p.2 = Term.var y →
        (⟨p.1, y⟩ : Sigma α) ∉ U₀.vars)
    (hMN : ∀ p ∈ N.varFinset,
      (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∉ (lam p.1 p.2).subterms) :
    ∃ lam' : Subst S α α, (U₀.substRhs (oneSubst X₀.2 N)).Solves lam' ∧
      (∀ p : Sigma α, p ∉ U₀.vars → lam' p.1 p.2 = lam p.1 p.2) ∧
      M.subst lam' = M.subst lam ∧ N.subst lam' = N.subst lam ∧
      (∀ p : Sigma α, lam' p.1 p.2 ≠ lam p.1 p.2 →
        (⟨X₀.1, M.subst lam⟩ : (τ : S.Srt) × Term S α τ) ∈ (lam p.1 p.2).subterms) ∧
      (∀ {ι : Type} {Γ : XSystem S α ι}, XEqv Γ (M.subst lam) (N.subst lam) →
        ∀ p : Sigma α, XEqv Γ (lam' p.1 p.2) (lam p.1 p.2)) ∧
      (∀ {ι : Type} {Γ : XSystem S α ι}, maxpar Γ (N.subst lam) ≤ maxpar Γ (M.subst lam) →
        ∀ p : Sigma α, maxpar Γ (lam' p.1 p.2) ≤ maxpar Γ (lam p.1 p.2)) ∧
      (∀ p q : Sigma α, q ∈ (lam' p.1 p.2).varFinset →
        q ∈ (lam p.1 p.2).varFinset ∨ ∃ r ∈ U₀.vars,
          q ∈ (((U₀.rhs r.1 r.2).subst (oneSubst X₀.2 N)).subst lam).varFinset) := by
  classical
  have hrank : (U₀.substRhs (oneSubst X₀.2 N)).RankOk (U₀.substRhs (oneSubst X₀.2 N)).rank :=
    rankOk_of_acyclic (acyclic_substRhs hsol hnv hMN)
  obtain ⟨k, hk⟩ := exists_rank_bound (U₀.substRhs (oneSubst X₀.2 N))
  refine ⟨(U₀.substRhs (oneSubst X₀.2 N)).newSol k lam,
    solves_newSol (pow_solves hrank hk) lam, fun p hp => newSol_of_not_mem hp, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · refine subst_congr_of_vars fun υ y hy => ?_
    rw [newSol, compSo]
    exact pow_subst_eq_of_mem_varFinset hsol hnv (N := N) k hy
  · refine subst_congr_of_vars fun υ y hy => ?_
    rw [newSol, compSo]
    exact pow_subst_eq_of_not_mem_subterms hsol (N := N) k ⟨υ, y⟩ (hMN ⟨υ, y⟩ hy)
  · intro p hne
    rw [newSol, compSo] at hne
    exact mem_subterms_of_pow_subst_ne hsol hnv k p hne
  · intro _ _ heq p
    rw [newSol, compSo]
    exact xEqv_pow_subst hsol hMN heq k p
  · intro _ _ hmax p
    rw [newSol, compSo]
    exact maxpar_pow_subst_le hsol hMN hmax k p
  · intro p q hq
    rw [newSol, compSo, Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨s, hs, hq⟩ := hq
    rcases varFinset_pow_subset (U := U₀.substRhs (oneSubst X₀.2 N)) k p s hs with rfl | ⟨r, hr, hs⟩
    · exact Or.inl hq
    · refine Or.inr ⟨r, hr, ?_⟩
      rw [Term.varFinset_subst, Finset.mem_biUnion]
      exact ⟨s, hs, hq⟩

end Main

end SoSys

/-! ## Hypothesis (2) of `lem:so_unif`, read off the pre-order

The lemma's last paragraph: when `N ⪯ M` and `M` is not a variable of `N`, hypothesis (2) holds for
*every* well-formed solution. Its `maxpar` half is `lem:ordering`(3) (`XPrec.subst`); this section
proves the other half, which is `lem:ordering`(5). -/

section Prec

variable [DecidableEq (Sigma α)] {ι : Type} {Γ : XSystem S α ι} {σ : Subst S α α}

/-- **`lem:ordering`(5), the direction the completeness proof uses**: when `M₁ ⪯ M₂` and `M₂` is not
a variable of `M₁`, no image of a variable of `M₁` holds `M₂σ`. A variable of `M₁` is either a
parameter — and then its image is itself, so holding `M₂σ` would make `M₂` that parameter, which the
hypothesis forbids — or one of `M₂`'s, and then its image is a node of `M₂σ`, so holding `M₂σ` would
make the two equal, hence `M₂` that very variable — or of too small an arity for its image to need
the parameters `M₂σ` needs. The parameters are the case the thesis leaves out, reading `M₂` as a
term that is not a variable at all; here the level condition is asked of the second-order variables
only, which is all an assignment satisfies, and `M₂` is asked not to be a second-order variable,
which is what stratification gives. -/
theorem not_mem_subterms_subst_of_xPrec {τ₁ τ₂ : S.Srt} {M₁ : Term S α τ₁} {M₂ : Term S α τ₂}
    (h : XPrec Γ M₁ M₂) (hnot : ∀ y : α τ₂, M₂ = Term.var y → (⟨τ₂, y⟩ : Sigma α) ∉ M₁.varFinset)
    (hpar₂ : ∀ y : α τ₂, M₂ = Term.var y → (⟨τ₂, y⟩ : Sigma α) ∈ xPars Γ)
    (hpars : ∀ p ∈ xPars Γ, σ p.1 p.2 = Term.var p.2)
    (hlevel : ∀ p ∈ M₁.varFinset, p ∉ xPars Γ → maxpar Γ (σ p.1 p.2) ≤ dedLevel Γ p) :
    ∀ p ∈ M₁.varFinset,
      (⟨τ₂, M₂.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∉ (σ p.1 p.2).subterms := by
  classical
  intro p hp hin
  -- a parameter's image is itself, so the whole recipe would be that parameter
  by_cases hppar : p ∈ xPars Γ
  · rw [hpars p hppar, Term.subterms_var, Set.mem_singleton_iff, Sigma.mk.injEq] at hin
    obtain ⟨rfl, hin⟩ := hin
    have h2 : M₂.subst σ = Term.var p.2 := eq_of_heq hin
    cases hM : M₂ with
    | var z =>
      rw [hM, Term.subst_var, hpars ⟨_, z⟩ (hpar₂ z hM)] at h2
      obtain rfl : z = p.2 := by simpa using h2
      exact hnot p.2 hM hp
    | app f hf ts =>
      rw [hM, Term.subst_app] at h2
      exact absurd h2 (by simp)
  rcases h.2 p hp with hmem | hlt
  · by_cases hMv : ∀ y : α τ₂, M₂ ≠ Term.var y
    · have hps : IsProperSubterm (σ p.1 p.2) (M₂.subst σ) :=
        isProperSubterm_subst_of_mem_varFinset hMv hmem
      exact absurd (Term.size_lt_of_isProperSubterm
        (IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hin) hps)) (lt_irrefl _)
    · push Not at hMv
      obtain ⟨y, rfl⟩ := hMv
      rw [Term.varFinset_var, Finset.mem_singleton] at hmem
      exact hnot y rfl (hmem ▸ hp)
  · have h1 : maxpar Γ (M₂.subst σ) ≤ maxpar Γ (σ p.1 p.2) := maxpar_le_of_mem_subterms hin
    have h2 := hlevel p hp hppar
    have h3 : maxpar Γ M₂ ≤ maxpar Γ (M₂.subst σ) := maxpar_le_maxpar_subst hpars M₂
    omega

end Prec

end Procedure
