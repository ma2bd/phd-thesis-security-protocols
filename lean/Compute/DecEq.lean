import Preliminaires.Terms

/-!
# Deciding term equality

The first brick of the executable procedure (`PLAN-TOOL.md`, layer 0). `Term S α τ` carries its
arguments as a *function* `Fin (S.arity f) → Term S α (S.argSort f i)`, so no `DecidableEq`
instance derives and none can be: the arguments are not a constructor's fields but a map out of a
`Fin`. What saves it is that `Fin n` is a `Fintype`, so equality of two argument families is
decidable as soon as equality of their values is — and that is the recursion.

Everything the rules' side conditions test comes down to this: the system's own equality tests, the
`Finset` readings of the variables, and the decidable membership the computable `updT`/`updSubst`
need.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **Equality of terms is decidable**, by recursion through the argument families. -/
def Term.decEqAux [DecidableEq S.Op] [DecidableEq (Sigma α)] :
    ∀ {τ : S.Srt} (t u : Term S α τ), Decidable (t = u)
  | τ, .var x, u => by
    cases u with
    | var y => exact decidable_of_iff ((⟨τ, x⟩ : Sigma α) = ⟨τ, y⟩) (by simp)
    | app g hg us => exact isFalse (by simp)
  | _, .app f hf ts, u => by
    cases u with
    | var y => exact isFalse (by simp)
    | app g hg us =>
      by_cases hfg : f = g
      · subst hfg
        obtain rfl : hf = hg := proof_irrel hf hg
        haveI : ∀ i, Decidable (ts i = us i) := fun i => Term.decEqAux (ts i) (us i)
        refine decidable_of_iff (∀ i, ts i = us i) ?_
        constructor
        · intro h
          exact congrArg _ (funext h)
        · intro h i
          injection h with h₁ h₂ h₃
          exact congrFun h₃ i
      · exact isFalse fun h => hfg (by injection h)

instance Term.instDecidableEq [DecidableEq S.Op] [DecidableEq (Sigma α)] {τ : S.Srt} :
    DecidableEq (Term S α τ) := fun t u => Term.decEqAux t u

end Preliminaires
