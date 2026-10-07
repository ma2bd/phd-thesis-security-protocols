import Compute.Splits
import Procedure.Standard

/-!
# The enumerators

Layer 3 of `PLAN-TOOL.md`, one rule at a time. Each rule of Tables 4.1–4.3 is a relation that
*guesses*: a decomposition of the system, and then whatever the rule's own side conditions name. An
enumerator turns the guess into a list, and two statements tie it to the relation:

* **soundness**, `Δ ∈ step Γ → XStep Γ (some Δ)` — what the executable's answers rest on;
* **completeness**, every step the relation allows being in the list — what the search's
  completeness rests on.

The decomposition is shared: `Compute.splits` with its two directions. What is not shared is the
dependent matching, because an item carries its sort: two `ded` items can be coalesced only when
their sorts *and* their values agree, and identifying them is a transport. The idiom is the same
everywhere — test the equality of the sigma `⟨τ, t⟩`, and build the step inside the branch where it
holds — and the per-branch equations are derived once per rule, as in `Compute/Match.lean`.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}
  [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-! ## Coalesce

The first rule, and the one with nothing to guess but the two positions: two constraints on the same
term, of which the later — the one of greater arity — is resolved to the earlier.
-/

/-- **The step itself**, at two constraints already known to be on the same term: the later
variable is resolved to the earlier one, unless they are the same variable. Keeping this
transport-free is what gives it usable equations. -/
def coalesceOne (Γ₁ : XSystem S α ι) {τ : S.Srt} (X₁ : α τ) (t : Val S α ι τ)
    (Γ₂ : XSystem S α ι) (X₂ : α τ) (Γ₃ : XSystem S α ι) : Option (XSystem S α ι) :=
  if (⟨τ, X₁⟩ : Sigma α) = ⟨τ, X₂⟩ then none
  else some (xSubstSo (oneSubst X₂ (Term.var X₁))
    (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))

/-- **`Coalesce` at a given pair of positions**, if the rule applies there. The two items must be
constraints, and on the same term — sort included, which is the transport. -/
def coalesceAt (Γ₁ : XSystem S α ι) (it₁ : XItem S α ι) (Γ₂ : XSystem S α ι)
    (it₂ : XItem S α ι) (Γ₃ : XSystem S α ι) : Option (XSystem S α ι) := by
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      exact if h : (⟨_, t₂⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨_, t₁⟩ then
          coalesceOne Γ₁ X₁ t₁ Γ₂ (cast (congrArg α (congrArg Sigma.fst h)) X₂) Γ₃
        else none
    | _ => exact none
  | _ => exact none

/-- Its equation at two constraints on the same term. -/
theorem coalesceAt_ded {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} (X₁ X₂ : α τ) (t : Val S α ι τ) :
    coalesceAt Γ₁ (XItem.ded X₁ t) Γ₂ (XItem.ded X₂ t) Γ₃ = coalesceOne Γ₁ X₁ t Γ₂ X₂ Γ₃ := by
  simp [coalesceAt]

/-- And at two constraints on different terms. -/
theorem coalesceAt_ded_of_ne {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ₁ τ₂ : S.Srt} (X₁ : α τ₁)
    (t₁ : Val S α ι τ₁) (X₂ : α τ₂) (t₂ : Val S α ι τ₂)
    (h : (⟨τ₂, t₂⟩ : (τ : S.Srt) × Val S α ι τ) ≠ ⟨τ₁, t₁⟩) :
    coalesceAt Γ₁ (XItem.ded X₁ t₁) Γ₂ (XItem.ded X₂ t₂) Γ₃ = none := by
  simp only [coalesceAt]
  split
  · next hc => exact absurd hc h
  · rfl

/-- **The enumerator**: every pair of positions. -/
def stepCoalesce (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  (splits Γ).flatMap fun s₁ =>
    (splits s₁.2.2).flatMap fun s₂ =>
      (coalesceAt s₁.1 s₁.2.1 s₂.1 s₂.2.1 s₂.2.2).toList

/-- **Soundness.** -/
theorem stepCoalesce_sound [Kinds S] {Γ Δ : XSystem S α ι} (h : Δ ∈ stepCoalesce Γ) :
    XStep Γ (some Δ) := by
  rw [stepCoalesce, List.mem_flatMap] at h
  obtain ⟨s₁, hs₁, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨s₂, hs₂, h⟩ := h
  rw [Option.mem_toList] at h
  have hΓ : Γ = s₁.1 ++ s₁.2.1 :: s₁.2.2 := eq_of_mem_splits hs₁
  have hrest : s₁.2.2 = s₂.1 ++ s₂.2.1 :: s₂.2.2 := eq_of_mem_splits hs₂
  rw [hΓ, hrest]
  obtain ⟨Γ₁, it₁, rest⟩ := s₁
  obtain ⟨Γ₂, it₂, Γ₃⟩ := s₂
  clear hΓ hrest hs₁ hs₂
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      by_cases hv : (⟨_, t₂⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨_, t₁⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hv
        cases eq_of_heq hz
        rw [coalesceAt_ded, coalesceOne] at h
        split at h
        · exact absurd h (by simp)
        · next hne =>
          obtain rfl : xSubstSo (oneSubst X₂ (Term.var X₁))
              (Γ₁ ++ XItem.ded X₁ t₂ :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) = Δ := by
            injection h
          exact XStep.coalesce hne
      · rw [coalesceAt_ded_of_ne _ _ _ _ hv] at h
        exact absurd h (by simp)
    | _ => exact absurd h (by simp [coalesceAt])
  | _ => exact absurd h (by simp [coalesceAt])

/-- **Completeness**: every `Coalesce` step is in the list. It asks nothing of the signature's
kinds, being a statement about the list rather than about the relation — the relation's own
hypothesis `hne` is all that the rule has to guess, so the two directions meet at it. -/
theorem stepCoalesce_complete {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
      ∈ stepCoalesce (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [stepCoalesce, List.mem_flatMap]
  refine ⟨(Γ₁, XItem.ded X₁ t, Γ₂ ++ XItem.ded X₂ t :: Γ₃),
    mem_splits_of_eq _ _ _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(Γ₂, XItem.ded X₂ t, Γ₃), mem_splits_of_eq _ _ _, ?_⟩
  simp only [Option.mem_toList]
  rw [coalesceAt_ded, coalesceOne]
  simp [hne]

end Compute
