import Compute.Deduce

/-!
# Which values a recipe computes

`Compute/Deduce.lean` searches the deduction relation the way `Discard` needs it: given a value,
which recipes compute it. `prop:syst_resolus`(2)'s witness needs the search the **other way round**
— given a recipe, which values it computes — and that is a different question, because a recipe may
compute more than one value: the frame may offer a rule for one of the recipe's subterms, and taking
that rule instead of evaluating the subterm gives a different answer.

The recursion is the same as `deduce`'s, `XDed`'s `app` rule reading the recipe's head and the
value's together, so the enumeration is finite for the same reason.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type}
  [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- The values a fact offers for a given recipe. -/
def factValues (F : List (XFact S α)) {τ : S.Srt} (M : Term S α τ) : List (Term S α τ) :=
  F.filterMap fun G =>
    if h : (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ) = ⟨τ, M⟩ then
      some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) G.2.2)
    else none

/-- **The converse of `xDed_of_mem_factValues`**: a fact of the list offers its own value. -/
theorem mem_factValues_of_mem {F : List (XFact S α)} {τ : S.Srt}
    {M t : Term S α τ} (h : (⟨τ, M, t⟩ : XFact S α) ∈ F) :
    t ∈ factValues F M := by
  rw [factValues, List.mem_filterMap]
  exact ⟨⟨τ, M, t⟩, h, by simp⟩

variable [Kinds S]

theorem xDed_of_mem_factValues {F : List (XFact S α)} {τ : S.Srt}
    {M t : Term S α τ} (h : t ∈ factValues F M) : XDed {G | G ∈ F} M t := by
  rw [factValues, List.mem_filterMap] at h
  obtain ⟨G, hG, ht⟩ := h
  split at ht
  case isFalse => exact absurd ht (by simp)
  case isTrue hq =>
    obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hq
    cases eq_of_heq hz
    rw [Option.some.injEq] at ht
    subst ht
    exact XDed.fact hG

variable [DecidablePred (Kinds.Pub (S := S))]

/-- **Every value a given recipe computes out of the facts.** -/
def values (F : List (XFact S α)) : ∀ {τ : S.Srt}, Term S α τ → List (Term S α τ)
  | _, .var X => factValues F (Term.var X)
  | _, .app f hf Ms =>
    factValues F (Term.app f hf Ms) ++
      (if Kinds.Pub f then
        (piList fun i => values F (Ms i)).map fun ts => Term.app f hf ts
      else [])

/-- **Soundness**: every value it offers is one the recipe computes. -/
theorem values_sound {F : List (XFact S α)} :
    ∀ {τ : S.Srt} {M t : Term S α τ}, t ∈ values F M → XDed {G | G ∈ F} M t
  | _, .var X, t, h => xDed_of_mem_factValues h
  | _, .app f hf Ms, t, h => by
    rw [values, List.mem_append] at h
    rcases h with h | h
    · exact xDed_of_mem_factValues h
    · split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        obtain ⟨ts, hts, rfl⟩ := List.mem_map.mp h
        exact XDed.app hf hpub Ms ts fun i => values_sound ((mem_piList _ ts).mp hts i)

/-- **So the search is complete**: every value the recipe computes is one it offers. -/
theorem values_complete {F : List (XFact S α)} :
    ∀ {τ : S.Srt} {M u : Term S α τ}, XDed {G | G ∈ F} M u → u ∈ values F M := by
  intro τ M u h
  induction h with
  | @fact υ N v hk =>
    cases N with
    | var z => exact mem_factValues_of_mem hk
    | app g hg args => exact List.mem_append.mpr (Or.inl (mem_factValues_of_mem hk))
  | @app υ f hf hpub Ms ts _ ih =>
    refine List.mem_append.mpr (Or.inr ?_)
    split
    case isFalse hc => exact absurd hpub hc
    case isTrue => exact List.mem_map.mpr ⟨ts, (mem_piList _ _).mpr ih, rfl⟩

end Compute
