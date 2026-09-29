import Procedure.Arity

/-!
# §4.3.2's Lemma 4.18: moving a solution along the pre-order

Lemma 4.18 motivates the stratification pre-order, and §4.4 uses it over and over: given a system
of second-order equations `X₁ =? M₁, …, Xₘ =? Mₘ` and a solution of the system where a variable `X₀`
of the right-hand sides has been replaced by a recipe `M`, it builds a solution of the system where
`X₀` has been replaced by a *more general* recipe `N` — one with `maxpar(Nλ) ≤ maxpar(Mλ)` whose
images do not hide `Mλ`. The new solution agrees with the old one away from the `Xᵢ`, and at the `Xᵢ` it is
related to it by the single equation `Mλ ≐ Nλ`.

The construction is the thesis' "par induction sur ≺', il existe un unique λ'", read here as an
*unfolding*: a system of equations is a substitution read at the variables it constrains, and
unfolding it enough times gives a substitution that solves it, as soon as the dependency between
the variables is acyclic. This file builds that machinery; the acyclicity argument and the five
conclusions come after it.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## Systems of second-order equations -/

/-- A system of equations `X =? ρ X`, one for each variable of `vars`: the shape Lemma 4.18 solves.
The right-hand sides are given by a substitution read at those variables, which makes "`λ` solves
the system" the equation `Xλ = (ρ X)λ`. -/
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

end SoSys

end Procedure
