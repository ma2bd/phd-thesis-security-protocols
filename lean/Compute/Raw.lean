import Preliminaires.Terms

/-!
# An untyped mirror of a term

The first brick of the executable procedure (`PLAN-TOOL.md`, layer 0). `Term S α τ` carries its
arguments as a *function* `Fin (S.arity f) → Term S α (S.argSort f i)`, so no `DecidableEq`
instance derives — and the rules' side conditions test term equality everywhere.

Rather than decide equality against the dependent type directly, which means carrying the
`argSort` casts through the recursion, a term is mirrored into an untyped tree whose arguments are
a `List`. The mirror is injective at a fixed sort, so equality transports; and it is the type the
tool will parse into and print from, which is the second reason to have it.
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **A term with its sorts forgotten and its arguments listed.** -/
inductive Raw (S : Signature) (α : S.Srt → Type) where
  | var : Sigma α → Raw S α
  | app : S.Op → List (Raw S α) → Raw S α

instance [DecidableEq S.Op] [DecidableEq (Sigma α)] : DecidableEq (Raw S α) := by
  intro a b
  induction a generalizing b with
  | var p =>
    cases b with
    | var q => exact decidable_of_iff (p = q) (by simp)
    | app g us => exact isFalse (by simp)
  | app f ts ih =>
    cases b with
    | var q => exact isFalse (by simp)
    | app g us =>
      refine decidable_of_iff (f = g ∧ ts = us) (by simp)
      haveI : Decidable (ts = us) := by
        clear ih
        induction ts generalizing us with
        | nil => cases us with
          | nil => exact isTrue rfl
          | cons u us' => exact isFalse (by simp)
        | cons t ts' ih' => cases us with
          | nil => exact isFalse (by simp)
          | cons u us' =>
            haveI := ih' us'
            exact decidable_of_iff (t = u ∧ ts' = us') (by simp)
      exact instDecidableAnd

/-- **The mirror.** -/
def toRaw : ∀ {τ : S.Srt}, Term S α τ → Raw S α
  | τ, .var x => .var ⟨τ, x⟩
  | _, .app f _ ts => .app f (List.ofFn fun i => toRaw (ts i))

@[simp] theorem toRaw_var {τ : S.Srt} (x : α τ) :
    toRaw (Term.var x : Term S α τ) = .var ⟨τ, x⟩ := rfl

@[simp] theorem toRaw_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    toRaw (Term.app f hf ts) = .app f (List.ofFn fun i => toRaw (ts i)) := rfl

end Compute
