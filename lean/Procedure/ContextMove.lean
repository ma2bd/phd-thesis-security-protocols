import Procedure.ContextStep

/-!
# Moving a `Context` block to the end of its arity zone, with everything the construction carries

`lem:comp_prio`'s third case inserts the block of a `Context` step immediately before the constraint
it works at; §4.5's measure reads the step with the block at the **end of the constraint's arity
zone** (`hzone`), where no constraint of the same arity follows it — otherwise the pre-resolution
run that follows can keep the block's constraint over the system's own in a `Coalesce`, and the
list-exact order the stopping condition reads is lost. The search's enumerators take their cuts at
zone ends only, so the construction's step has to be moved there, and moved *with* what the
construction proves of its target: the levels, the solution, the measure, the stratification bundle.
The two systems differ by the position of a `pub`-free block relative to a `pub`-free stretch, and
every one of those readings is invariant under that move — the levels by `parLevel_move_block` and
`dedLevel_move_block`, the solution by `xSatBy_move_block`, the rest because they are read through
those or through membership.

The step is moved at the level of its **premise bundle** (`XContext₂Prem.move`,
`XContext₁Prem.move`): the enumerator's covering is proved from the bundle, with the unifier and
the decomposition the enumerator's own, so the bundle is what has to arrive at the zone end.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section PremMove

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A `Context-2` step's premises hold at the end of its arity zone**: the cut is pushed to the
right over the `pub`-free stretch that follows it, and every premise either speaks of the system —
unchanged — or of the prefix, where it is monotone. The target of the step at the new cut is the old
one with the block moved past that stretch. -/
theorem XContext₂Prem.move {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    {d : Decomp l} {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)} (hwf : XSysWF (Γ₁ ++ Γ₂))
    (h : XContext₂Prem R Γ₁ Γ₂ (r := r) d ctx' rcp tv Ys μ xs) :
    ∃ C B : XSystem S α ι, Γ₂ = C ++ B ∧ (∀ it ∈ C, XItem.par it = none) ∧
      (∀ p ∈ xDed B, nPars (Γ₁ ++ C) < dedLevel (Γ₁ ++ C ++ B) p) ∧
      XContext₂Prem R (Γ₁ ++ C) B (r := r) d ctx' rcp tv Ys μ xs := by
  obtain ⟨C, B, hCB, hCpar, -, hzone⟩ := exists_zone_end (Γ₁ := Γ₁) (Γ₂ := Γ₂) hwf
  subst hCB
  have hsrc : Γ₁ ++ (C ++ B) = Γ₁ ++ C ++ B := by simp
  obtain ⟨hR, hproper, hpub', hinst', hvars', hrules, hfresh, hunif, hμ, hsupp, hxs, hleg,
    hcovls, hYnew, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh, hμvars, hmgu, hμfix⟩ := h
  rw [hsrc] at hrules hYnew hxsfresh hμimg hqfo hqfresh hμfix
  have hmvperm : (Γ₁ ++ d.block₂ Ys rcp ctx' ++ (C ++ B)).Perm
      (Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B) := by
    have h1 : Γ₁ ++ d.block₂ Ys rcp ctx' ++ (C ++ B)
        = Γ₁ ++ (d.block₂ Ys rcp ctx' ++ C ++ B) := by simp
    have h2 : Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B
        = Γ₁ ++ (C ++ d.block₂ Ys rcp ctx' ++ B) := by simp
    rw [h1, h2]
    exact (((List.perm_append_comm (l₁ := d.block₂ Ys rcp ctx') (l₂ := C)).append_right
      B)).append_left Γ₁
  refine ⟨C, B, rfl, hCpar, hzone, ⟨hR, hproper, hpub', hinst', hvars', hrules, hfresh, hunif,
    ?_, hsupp, hxs, ?_, ?_, hYnew, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh, hμvars, hmgu,
    hμfix⟩⟩
  · intro p hp
    exact hμ p (by rw [xSolved_perm hmvperm]; exact hp)
  · refine fun q hq => RecipeIn.mono ?_ (hleg q hq)
    intro p hp
    rw [xPars_append, xDed_append]
    rcases hp with hp | hp
    exacts [Or.inl (Or.inl hp), Or.inr (Or.inl hp)]
  · refine fun q hq => (hcovls q hq).trans ?_
    rw [xCovered_append]
    exact Set.subset_union_left

/-- **And a `Context-1` step's.** -/
theorem XContext₁Prem.move {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)} (hwf : XSysWF (Γ₁ ++ Γ₂))
    (h : XContext₁Prem R Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs) :
    ∃ C B : XSystem S α ι, Γ₂ = C ++ B ∧ (∀ it ∈ C, XItem.par it = none) ∧
      (∀ p ∈ xDed B, nPars (Γ₁ ++ C) < dedLevel (Γ₁ ++ C ++ B) p) ∧
      XContext₁Prem R (Γ₁ ++ C) B (r := r) d rcp rcp' zc tv Ys μ xs := by
  obtain ⟨C, B, hCB, hCpar, -, hzone⟩ := exists_zone_end (Γ₁ := Γ₁) (Γ₂ := Γ₂) hwf
  subst hCB
  have hsrc : Γ₁ ++ (C ++ B) = Γ₁ ++ C ++ B := by simp
  obtain ⟨hR, hproper, hr, hrules, hfresh, hsame, hzpub, hzc, hzfix, hunif, hμ, hsupp, hxs,
    hleg, hcovls, hYnew, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh, hμvars, hmgu, hμfix⟩ := h
  rw [hsrc] at hrules hYnew hxsfresh hμimg hqfo hqfresh hμfix
  have hmvperm : (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ (C ++ B)).Perm
      (Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B) := by
    have h1 : Γ₁ ++ d.block₁ Ys rcp rcp' r ++ (C ++ B)
        = Γ₁ ++ (d.block₁ Ys rcp rcp' r ++ C ++ B) := by simp
    have h2 : Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B
        = Γ₁ ++ (C ++ d.block₁ Ys rcp rcp' r ++ B) := by simp
    rw [h1, h2]
    exact (((List.perm_append_comm (l₁ := d.block₁ Ys rcp rcp' r) (l₂ := C)).append_right
      B)).append_left Γ₁
  refine ⟨C, B, rfl, hCpar, hzone, ⟨hR, hproper, hr, hrules, hfresh, hsame, hzpub, hzc, hzfix,
    hunif, ?_, hsupp, hxs, ?_, ?_, hYnew, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh, hμvars,
    hmgu, hμfix⟩⟩
  · intro p hp
    exact hμ p (by rw [xSolved_perm hmvperm]; exact hp)
  · refine fun q hq => RecipeIn.mono ?_ (hleg q hq)
    intro p hp
    rw [xPars_append, xDed_append]
    rcases hp with hp | hp
    exacts [Or.inl (Or.inl hp), Or.inr (Or.inl hp)]
  · refine fun q hq => (hcovls q hq).trans ?_
    rw [xCovered_append]
    exact Set.subset_union_left

end PremMove

/-! ## What moves with the block

The readings the construction proves of its target, each invariant under moving a `pub`-free block
past a `pub`-free stretch. The two systems are written `A ++ Δ ++ C ++ B` and `A ++ C ++ Δ ++ B`,
as `parLevel_move_block` and `dedLevel_move_block` write them. -/

/-- The permutation the move is. -/
theorem perm_move_block (A C B Δ : XSystem S α ι) : (A ++ Δ ++ C ++ B).Perm (A ++ C ++ Δ ++ B) := by
  have h1 : A ++ Δ ++ C ++ B = A ++ (Δ ++ C ++ B) := by simp
  have h2 : A ++ C ++ Δ ++ B = A ++ (C ++ Δ ++ B) := by simp
  rw [h1, h2]
  exact ((List.perm_append_comm (l₁ := Δ) (l₂ := C)).append_right B).append_left A

section MoveLevels

variable [DecidableEq (Sigma α)] {A C B Δ : XSystem S α ι}
  (hΔ : ∀ it ∈ Δ, XItem.par it = none) (hC : ∀ it ∈ C, XItem.par it = none)

include hΔ hC

theorem maxpar_move_block {τ : S.Srt} (M : Term S α τ) :
    maxpar (A ++ C ++ Δ ++ B) M = maxpar (A ++ Δ ++ C ++ B) M :=
  Finset.sup_congr rfl fun q _ => parLevel_move_block hΔ hC q

theorem maxar_move_block {τ : S.Srt} (M : Term S α τ) :
    maxar (A ++ C ++ Δ ++ B) M = maxar (A ++ Δ ++ C ++ B) M :=
  Finset.sup_congr rfl fun q _ => dedLevel_move_block hΔ hC q

/-- **The stratified facts** are read through membership and total stratification, and the latter
through the levels. -/
theorem xFactsStrat_move_block :
    xFactsStrat (A ++ C ++ Δ ++ B) = xFactsStrat (A ++ Δ ++ C ++ B) := by
  ext q
  simp only [xFactsStrat, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨it, hit, hok, hf⟩
    refine ⟨it, (perm_move_block A C B Δ).mem_iff.mpr hit, ?_, hf⟩
    cases it with
    | know M t =>
      exact (xTotStrat_congr_of_levels (parLevel_move_block hΔ hC)
        (dedLevel_move_block hΔ hC) M).mp hok
    | _ => trivial
  · rintro ⟨it, hit, hok, hf⟩
    refine ⟨it, (perm_move_block A C B Δ).mem_iff.mp hit, ?_, hf⟩
    cases it with
    | know M t =>
      exact (xTotStrat_congr_of_levels (parLevel_move_block hΔ hC)
        (dedLevel_move_block hΔ hC) M).mpr hok
    | _ => trivial

theorem xFactsAway_move_block (k : ℕ) (e : Option ((τ : S.Srt) × Term S α τ)) :
    xFactsAway (A ++ C ++ Δ ++ B) k e = xFactsAway (A ++ Δ ++ C ++ B) k e := by
  ext q
  simp only [xFactsAway, Set.mem_ofPred_eq, xFactsStrat_move_block hΔ hC, maxpar_move_block hΔ hC]

theorem xFactsBelow_move_block (k : ℕ) :
    xFactsBelow (A ++ C ++ Δ ++ B) k = xFactsBelow (A ++ Δ ++ C ++ B) k :=
  xFactsAway_move_block hΔ hC k none

end MoveLevels

section MoveReadings

variable [Kinds S] [DecidableEq (Sigma α)] {A C B Δ : XSystem S α ι}
  (hΔ : ∀ it ∈ Δ, XItem.par it = none) (hC : ∀ it ∈ C, XItem.par it = none)

include hΔ hC

/-- **The quadruples the equations owe**, read through the levels only. -/
theorem rStar_move_block {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {F : Set (XFact S α ι)} {Ψ : XSystem S α ι} {τ : S.Srt} {t : Val S α ι τ} :
    rStar (A ++ C ++ Δ ++ B) rc lv F Ψ t = rStar (A ++ Δ ++ C ++ B) rc lv F Ψ t :=
  rStar_congr_levels (xLevelsOk_move_block hΔ hC)

end MoveReadings

section MoveMulti

variable [Fintype ι] {R : Rules S α}

/-- **The multiset of the values' terms** sees the items, not their order. -/
theorem tMulti_perm {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ Δ : XSystem S α ι} (h : Γ.Perm Δ) :
    tMulti R lv Γ = tMulti R lv Δ := by
  unfold tMulti valTerms
  rw [Multiset.coe_eq_coe.mpr (h.flatMap_right XItem.measVals)]

end MoveMulti

end Procedure
