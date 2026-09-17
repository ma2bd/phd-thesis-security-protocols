import Mathlib.Basic.IsEmpty.Defs
import Mathlib.Logic.Equiv.Defs

/-!
# First-order terms

§2.1 of the thesis, minus sorts and minus positions.

* **Sorts** are left out on purpose: indexing `Term` by a sort would make it a dependent
  family and drag `HEq` into every proof. Sorts are only needed for the degeneracy side
  conditions of Corollaries 2.3/2.4 and can be added later as a `WellSorted` predicate.
* **Positions** (`pos`, `T|ₚ`, `T[T']ₚ`) are left out because the rewrite relation is
  defined as a congruence closure instead (see `Preliminaires.Rewriting`). They are only
  needed for critical pairs, which chapter 2 never uses.

Substitutions are total functions `α → Term S β`, so the thesis' bookkeeping about
domain, support and finiteness disappears.
-/

namespace Preliminaires

/-- A signature: function symbols with their number of arguments. -/
structure Signature where
  /-- The function symbols. -/
  Op : Type
  /-- The number of arguments of each symbol. -/
  arity : Op → Nat

/-- First-order terms over a signature `S` with variables in `α`. -/
inductive Term (S : Signature) (α : Type) where
  | /-- A variable. -/
    var : α → Term S α
  | /-- A function symbol applied to the right number of arguments. -/
    app : (f : S.Op) → (Fin (S.arity f) → Term S α) → Term S α

namespace Term

variable {S : Signature} {α β γ : Type}

/-- Applying a substitution to a term. -/
def subst (σ : α → Term S β) : Term S α → Term S β
  | .var x => σ x
  | .app f ts => .app f fun i => (ts i).subst σ

@[simp]
theorem subst_var (σ : α → Term S β) (x : α) : (Term.var x).subst σ = σ x := rfl

@[simp]
theorem subst_app (σ : α → Term S β) (f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    (Term.app f ts).subst σ = .app f fun i => (ts i).subst σ := rfl

/-- The identity substitution. -/
@[simp]
theorem subst_id (t : Term S α) : t.subst Term.var = t := by
  induction t with
  | var x => rfl
  | app f ts ih => exact congrArg _ (funext fun i => ih i)

/-- Substitution composes: this is `(T θ) λ = T (θ λ)` of §2.2. -/
theorem subst_subst (t : Term S α) (σ : α → Term S β) (τ : β → Term S γ) :
    (t.subst σ).subst τ = t.subst fun x => (σ x).subst τ := by
  induction t with
  | var x => rfl
  | app f ts ih => exact congrArg _ (funext fun i => ih i)

/-- A term without variables is unaffected by substitution. -/
theorem subst_eq_self [IsEmpty α] (t : Term S α) (σ : α → Term S α) : t.subst σ = t := by
  induction t with
  | var x => exact (IsEmpty.false x).elim
  | app f ts ih => exact congrArg _ (funext fun i => ih i)

/-- Renaming along a bijection of the variables. -/
def rename (e : α ≃ α) (t : Term S α) : Term S α :=
  t.subst fun x => .var (e x)

end Term

/-- `s` is a proper subterm of `t` (`st(t) \ {t}` in the thesis). -/
inductive IsProperSubterm {S : Signature} {α : Type} : Term S α → Term S α → Prop
  | /-- An argument is a proper subterm. -/
    direct {f : S.Op} (ts : Fin (S.arity f) → Term S α) (i : Fin (S.arity f)) :
      IsProperSubterm (ts i) (.app f ts)
  | /-- A proper subterm of an argument is a proper subterm. -/
    nested {f : S.Op} (ts : Fin (S.arity f) → Term S α) (i : Fin (S.arity f))
      {s : Term S α} : IsProperSubterm s (ts i) → IsProperSubterm s (.app f ts)

end Preliminaires
