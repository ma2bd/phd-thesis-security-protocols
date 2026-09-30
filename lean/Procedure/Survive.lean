import Procedure.MarkInv
import Procedure.Reduce

/-!
# §4.4's other conclusion: the assignment survives a step

Each of §4.4's ten lemmas concludes, besides the measure comparison, that `θ, λ' ⊨ Σ'` — the
assignment the step produces satisfies the system it produces. `Procedure/Main.lean` has the tools
for the part where the assignment does not move (`XSatBy.insert_one`, `XSatBy.of_replace`,
`XSatBy.erase_middle`), which is how §4.2 read the rules in the *other* direction.

What those tools do not cover is a rule that opens a **fresh second-order variable** — `Relate`,
`Imitate`, the `Context` rules — because the assignment of recipes then changes. This file says that
satisfaction does not notice: it reads the recipes only at the variables the system mentions, so
extending `λ` at a variable fresh for `var(Σ)` leaves every item's condition as it was.
-/

namespace Procedure

open Preliminaires Specification

section Survive

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]
  {E R : Rules S α} {weak : Bool} {rc rc' : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The facts a system offers read the recipes only at the variables it mentions.** -/
theorem xFacts_congr_rc {Γ : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2) :
    xFacts rc' lv Γ = xFacts rc lv Γ := by
  have hitem : ∀ it ∈ Γ, XItem.fact rc' lv it = XItem.fact rc lv it := by
    intro it hit
    cases it with
    | know M t =>
      have hM : M.subst rc' = M.subst rc :=
        Term.subst_congr fun p hp =>
          h p (mem_xVars_of_mem_recipeVars hit (Finset.mem_coe.mpr hp))
      rw [XItem.fact, XItem.fact, hM]
    | _ => rfl
  ext F
  constructor
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit) ▸ hfact⟩
  · intro hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    exact List.mem_map.mpr ⟨it, hit, (hitem it hit).symm ▸ hfact⟩

variable [Kinds S]

/-- **And so does an item's condition.** -/
theorem XItemOk.congr_rc {Γ pre : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    {it : XItem S α ι} (hit : it ∈ Γ) (hok : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc' lv Γ pre it := by
  have hfacts : xFacts rc' lv Γ = xFacts rc lv Γ := xFacts_congr_rc h
  cases it with
  | ded X t =>
    have hX : rc' _ X = rc _ X := h _ (mem_xVars_of_dedVar hit rfl)
    simp only [XItemOk] at hok ⊢
    rw [hX, hfacts]
    exact hok
  | solSo X M =>
    have hX : rc' _ X = rc _ X := h _
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (List.mem_map.mpr ⟨_, hit, rfl⟩)))
    have hM : M.subst rc' = M.subst rc :=
      Term.subst_congr fun p hp =>
        h p (mem_xVars_of_mem_recipeVars hit (Finset.mem_coe.mpr hp))
    simp only [XItemOk] at hok ⊢
    rw [hX, hM]
    exact hok
  | pub w t => exact trivial
  | know M t => exact trivial
  | eqn Zs M N => exact trivial
  | eq u v => exact hok
  | neq u v => exact hok
  | norm t => exact hok
  | solFo x t => exact hok

/-- **So satisfaction reads the recipes only there**: an assignment that agrees with a satisfying
one at the variables the system mentions satisfies it too. -/
theorem XSatBy.congr_rc {Γ : XSystem S α ι} (h : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hsat : XSatBy E R weak rc lv Γ) : XSatBy E R weak rc' lv Γ := by
  have key : ∀ (Δ pre : XSystem S α ι), (∀ it ∈ Δ, it ∈ Γ) →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc' lv Γ pre Δ := by
    intro Δ
    induction Δ with
    | nil => intro _ _ _; exact trivial
    | cons it rest ih =>
      intro pre hmem hrun
      exact ⟨XItemOk.congr_rc h (hmem it (List.mem_cons_self ..)) hrun.1,
        ih _ (fun jt hjt => hmem jt (List.mem_cons_of_mem _ hjt)) hrun.2⟩
  exact key Γ [] (fun _ hit => hit) hsat

/-! ## Relate

The rule that opens a fresh second-order variable and records what it is equal to. Its three items
hold for the assignment extended at that variable: the constraint by the deduction the step was
guessed from, the equation freely — `Ψ` carries no condition on the assignment, the thesis' relation
between `θ` and `λ` being a separate clause — and the normalisation condition because the value's
instance is `R`-reduced.
-/

/-- **The assignment survives a `Relate` step.** -/
theorem XSatBy.relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2)
    (hrecipe : XRecipe Γ (rc' τ X₀))
    (hded : XDed (xFacts rc' lv Γ) (rc' τ X₀) (Val.isubst lv t₀))
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv t₀ i)) (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak rc' lv
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  -- the old items do not notice the new variable
  have h0 : XSatBy E R weak rc' lv Γ := hsat.congr_rc hagree
  -- the constraint the step opens, read in any system that contains the old one
  have hok₁ : ∀ Δ : XSystem S α ι, Γ ⊆ Δ →
      XItemOk E R weak rc' lv Δ Γ (XItem.ded X₀ t₀ : XItem S α ι) := by
    intro Δ hsub
    have hmono : XDed (xFacts rc' lv Δ) (rc' τ X₀) (Val.isubst lv t₀) :=
      hded.mono (xFacts_mono rc' lv hsub)
    cases weak with
    | true => exact ⟨hrecipe, Val.isubst lv t₀, hmono, Val.Eqv.refl _⟩
    | false => exact ⟨hrecipe, hmono⟩
  -- and the three items go in one at a time
  have h1 : XSatBy E R weak rc' lv (Γ ++ [XItem.ded X₀ t₀]) := by
    have := XSatBy.insert_one (Γ₁ := Γ) (Γ₂ := []) (it := XItem.ded X₀ t₀)
      (hok₁ _ (by simp)) (by simpa using h0)
    simpa using this
  have h2 : XSatBy E R weak rc' lv
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀]) := by
    have := XSatBy.insert_one (Γ₁ := Γ ++ [XItem.ded X₀ t₀]) (Γ₂ := [])
      (it := (XItem.eqn [] (Term.var X₀) M₀ : XItem S α ι)) trivial (by simpa using h1)
    simpa using this
  have := XSatBy.insert_one
    (Γ₁ := Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀]) (Γ₂ := [])
    (it := (XItem.norm t₀ : XItem S α ι)) ?_ (by simpa using h2)
  · simpa using this
  · cases weak with
    | true => exact trivial
    | false => exact hnorm

end Survive

end Procedure
