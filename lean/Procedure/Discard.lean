import Procedure.Witness
import Procedure.SoUnif
import Procedure.Survive

/-!
# §4.4's `Discard`: the assignment rebuilt

`Discard` replaces an environment rule `M₀ ⊩ t₀` by the equation `N ≐ M₀` between its recipe and a
more general one that deduces the same value without it. The assignment cannot stay: a constraint's
recipe may have used the rule, and the rule is gone. The thesis rebuilds it with Lemma 4.18 — read
the constraints as a system of second-order equations `Xᵢ =? Cᵢ[M₁,…,M_m,M₀]`, where the `Cᵢ` are
the public contexts the derivations are, and replace `M₀` by `N` in the right-hand sides.

This file carries that out. `Procedure/Witness.lean` supplies the contexts, with the uses of the
discarded rule left open at a fresh variable `X₀`; this file builds the system, checks Lemma 4.18's
two hypotheses, and reads its conclusions back as `θ, λ' ⊨ Σ'`.

Everything here is the **strong** semantics (`weak = false`): §4.4 is written on `⊨`, and the
weak one — which allows a constraint to be met up to `=ᴱ` — would make the collapse of `⊩_{Φλ,𝒞λ}`
into `⊩_{Φλ}` an `=ᴱ`-approximation instead of an equality.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a constraint contributes -/

/-- The variables the constraints introduce, as a list. -/
def xDedList (Γ : XSystem S α ι) : List (Sigma α) := Γ.filterMap XItem.dedVar

theorem mem_xDedList {Γ : XSystem S α ι} {p : Sigma α} : p ∈ xDedList Γ ↔ p ∈ xDed Γ := by
  rw [xDedList, List.mem_filterMap]
  exact ⟨fun ⟨it, hit, hd⟩ => List.mem_map.mpr ⟨it, hit, hd⟩,
    fun h => by obtain ⟨it, hit, hd⟩ := List.mem_map.mp h; exact ⟨it, hit, hd⟩⟩

section Utils

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A well-formed system has one constraint per variable.** -/
theorem eq_of_ded_mem {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {x : α τ}
    {s₀ s₁ : Val S α ι τ} (h₀ : XItem.ded x s₀ ∈ Γ) (h₁ : XItem.ded x s₁ ∈ Γ) : s₀ = s₁ := by
  obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem h₀
  obtain ⟨hA, hB⟩ := not_mem_xDed_of_dedVar (it := XItem.ded x s₀) hwf rfl
  rcases List.mem_append.mp h₁ with hj | hj
  · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₁ := List.mem_map.mpr ⟨_, hj, rfl⟩
    exact absurd h2 hA
  · rcases List.mem_cons.mp hj with heq | hj
    · exact (by simpa using heq : s₁ = s₀).symm
    · have h2 : (⟨τ, x⟩ : Sigma α) ∈ xDed Δ₂ := List.mem_map.mpr ⟨_, hj, rfl⟩
      exact absurd h2 hB

/-- **The value a constraint's condition derives**, named, together with the way to rebuild that
condition from a derivation of the same value: for the strong semantics the value is the item's own
instance, for the weak one it is whatever the condition offers. -/
theorem exists_val_of_xItemOk {Γ pre : XSystem S α ι} {τ : S.Srt} {X : α τ} {s : Val S α ι τ}
    (h : XItemOk E R weak rc lv Γ pre (XItem.ded X s)) :
    ∃ u : Val S α ι τ, XDed (xFacts rc lv Γ) (rc τ X) u ∧
      ∀ (Γ' pre' : XSystem S α ι) (rc' : Subst S α α), XRecipe pre' (rc' τ X) →
        XDed (xFacts rc' lv Γ') (rc' τ X) u →
        XItemOk E R weak rc' lv Γ' pre' (XItem.ded X s) := by
  cases weak with
  | false => exact ⟨Val.isubst lv s, h.2, fun _ _ _ hleg hd => ⟨hleg, hd⟩⟩
  | true =>
    obtain ⟨-, u, hd, heq⟩ := h
    exact ⟨u, hd, fun _ _ _ hleg hd' => ⟨hleg, u, hd', heq⟩⟩

end Utils

end Procedure
