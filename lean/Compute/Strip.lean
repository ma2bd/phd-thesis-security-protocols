import Compute.Leaf

/-!
# The leaf with its equations stripped

The system the verdict tests (`Compute/Leaf.lean`) appends α-variants of the pending equations to
the leaf, their binders fresh for everything in play. The leaf's **own** equations have binders the
search chose, fresh for the system they were created in and nothing else, and the backward half
(`sol_csRead_of_test`) asks every binder of the system it reads to be unbound in the *other* system
and absent from its frame. Rather than trace those binders through the search, the tool treats the
leaf's equations exactly as it treats the pending ones: it strips them off the leaf (`xCore`) and
hands them to the α-renaming with the rest (`xEqns`). This file has what the strip costs: nothing.
The parameters, constraints, records, values and facts of the system are those of its non-equation
items, so the stripped leaf is still satisfied by the same assignment, still resolved and well
formed, and has the same record substitution; and the carried solution transfers (`CarryAt.strip`),
the leaf's equations becoming pending equations whose variants are themselves.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The strip -/

section Core

/-- The items of a system that are not equations of `Ψ`. -/
def xCore (Γ : XSystem S α ι) : XSystem S α ι := Γ.filter fun it => !XItem.isEqn it

/-- Its equations. -/
def xEqns (Γ : XSystem S α ι) : XSystem S α ι := Γ.filter XItem.isEqn

theorem XItem.isEqn_iff {it : XItem S α ι} : XItem.isEqn it = true ↔ XItem.IsEqn it := by
  cases it <;> simp [XItem.isEqn, XItem.IsEqn]

theorem mem_xCore {Γ : XSystem S α ι} {it : XItem S α ι} :
    it ∈ xCore Γ ↔ it ∈ Γ ∧ ¬ XItem.IsEqn it := by
  rw [xCore, List.mem_filter]
  refine and_congr_right fun _ => ?_
  cases it <;> simp [XItem.isEqn, XItem.IsEqn]

theorem mem_xEqns {Γ : XSystem S α ι} {it : XItem S α ι} :
    it ∈ xEqns Γ ↔ it ∈ Γ ∧ XItem.IsEqn it := by
  rw [xEqns, List.mem_filter, XItem.isEqn_iff]

theorem isEqn_of_mem_xEqns {Γ : XSystem S α ι} {it : XItem S α ι} (h : it ∈ xEqns Γ) :
    XItem.IsEqn it := (mem_xEqns.mp h).2

/-- **The two parts are the system**, membership-wise. -/
theorem mem_xCore_or_xEqns {Γ : XSystem S α ι} {it : XItem S α ι} :
    it ∈ Γ ↔ it ∈ xCore Γ ∨ it ∈ xEqns Γ := by
  rw [mem_xCore, mem_xEqns]
  constructor
  · intro h
    by_cases he : XItem.IsEqn it
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl ⟨h, he⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h

@[simp] theorem xCore_nil : xCore ([] : XSystem S α ι) = [] := rfl

@[simp] theorem xEqns_nil : xEqns ([] : XSystem S α ι) = [] := rfl

theorem xCore_append (Γ Δ : XSystem S α ι) : xCore (Γ ++ Δ) = xCore Γ ++ xCore Δ :=
  List.filter_append ..

theorem xCore_cons_of_eqn {it : XItem S α ι} (h : XItem.IsEqn it) (Γ : XSystem S α ι) :
    xCore (it :: Γ) = xCore Γ := by
  rw [xCore, List.filter_cons]
  have hb : XItem.isEqn it = true := XItem.isEqn_iff.mpr h
  simp [hb, xCore]

theorem xCore_cons_of_not_eqn {it : XItem S α ι} (h : ¬ XItem.IsEqn it) (Γ : XSystem S α ι) :
    xCore (it :: Γ) = it :: xCore Γ := by
  rw [xCore, List.filter_cons]
  have hb : XItem.isEqn it = false := by
    rw [Bool.eq_false_iff]
    exact fun hc => h (XItem.isEqn_iff.mp hc)
  simp [hb, xCore]

theorem xCore_singleton_of_eqn {it : XItem S α ι} (h : XItem.IsEqn it) :
    xCore [it] = [] := xCore_cons_of_eqn h []

theorem xCore_singleton_of_not_eqn {it : XItem S α ι} (h : ¬ XItem.IsEqn it) :
    xCore [it] = [it] := xCore_cons_of_not_eqn h []

/-- **A selector that ignores equations reads the same on the strip.** -/
theorem mem_map_xCore {β : Type} {f : XItem S α ι → Option β}
    (hf : ∀ e : XItem S α ι, XItem.IsEqn e → f e = none) {Γ : XSystem S α ι} {b : β} :
    some b ∈ (xCore Γ).map f ↔ some b ∈ Γ.map f := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨it, hit, h⟩
    exact ⟨it, (mem_xCore.mp hit).1, h⟩
  · rintro ⟨it, hit, h⟩
    refine ⟨it, mem_xCore.mpr ⟨hit, fun he => ?_⟩, h⟩
    rw [hf it he] at h
    cases h

theorem xPars_xCore (Γ : XSystem S α ι) : xPars (xCore Γ) = xPars Γ :=
  Set.ext fun _ => mem_map_xCore fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl

theorem xDed_xCore (Γ : XSystem S α ι) : xDed (xCore Γ) = xDed Γ :=
  Set.ext fun _ => mem_map_xCore fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl

theorem xSolvedSo_xCore (Γ : XSystem S α ι) : xSolvedSo (xCore Γ) = xSolvedSo Γ :=
  Set.ext fun _ => mem_map_xCore fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl

theorem xBound_xCore (Γ : XSystem S α ι) : xBound (xCore Γ) = xBound Γ :=
  Set.ext fun _ => mem_map_xCore fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl

theorem xKeep_xCore (Γ : XSystem S α ι) : xKeep (xCore Γ) = xKeep Γ := by
  rw [xKeep, xKeep, xSoDom, xSoDom, xPars_xCore, xDed_xCore, xSolvedSo_xCore]

theorem xFacts_xCore (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : xFacts rc lv (xCore Γ) = xFacts rc lv Γ :=
  Set.ext fun _ => mem_map_xCore fun e he => by
    obtain ⟨_, _, _, _, rfl⟩ := he.exists
    rfl

theorem xIntro_xCore_subset (Γ : XSystem S α ι) : xIntro (xCore Γ) ⊆ xIntro Γ := by
  intro p hp
  obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
  exact Set.mem_iUnion₂.mpr ⟨it, (mem_xCore.mp hit).1, hp⟩

/-- **A union over the items that is empty at an equation reads the same on the strip.** -/
theorem iUnion_xCore {g : XItem S α ι → Set (Sigma α)}
    (hg : ∀ e : XItem S α ι, XItem.IsEqn e → g e = ∅) (Γ : XSystem S α ι) :
    (⋃ it ∈ xCore Γ, g it) = ⋃ it ∈ Γ, g it := by
  ext p
  simp only [Set.mem_iUnion₂]
  constructor
  · rintro ⟨it, hit, hp⟩
    exact ⟨it, (mem_xCore.mp hit).1, hp⟩
  · rintro ⟨it, hit, hp⟩
    refine ⟨it, mem_xCore.mpr ⟨hit, fun he => ?_⟩, hp⟩
    rw [hg it he] at hp
    exact hp

theorem rcOk_xCore {rc : Subst S α α} {Γ : XSystem S α ι} (h : RcOk rc Γ) :
    RcOk rc (xCore Γ) := by
  rw [RcOk, xPars_xCore]
  exact h

variable [DecidableEq (Sigma α)]

theorem xValVars_xCore (Γ : XSystem S α ι) : xValVars (xCore Γ) = xValVars Γ :=
  iUnion_xCore (fun e he => by obtain ⟨_, _, _, _, rfl⟩ := he.exists; rfl) Γ

theorem xCovered_xCore (Γ : XSystem S α ι) : xCovered (xCore Γ) = xCovered Γ :=
  iUnion_xCore (fun e he => by obtain ⟨_, _, _, _, rfl⟩ := he.exists; rfl) Γ

theorem xVars_xCore_subset (Γ : XSystem S α ι) : xVars (xCore Γ) ⊆ xVars Γ := by
  rintro p ((hp | hp) | hp)
  · exact Or.inl (Or.inl (by rwa [xValVars_xCore] at hp))
  · obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨it, (mem_xCore.mp hit).1, hp⟩))
  · exact Or.inr (xIntro_xCore_subset Γ hp)

/-- **The separation of the kinds survives the strip.** -/
theorem sep_xCore {Γ : XSystem S α ι} (h : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    ∀ p ∈ xValVars (xCore Γ), p ∉ xIntro (xCore Γ) := fun p hp hc =>
  h p (by rwa [xValVars_xCore] at hp) (xIntro_xCore_subset Γ hc)

end Core

/-! ## What the strip keeps -/

section Keeps₀

variable [DecidableEq (Sigma α)]

theorem xPreResolved_xCore {Γ : XSystem S α ι} (h : XPreResolved Γ) :
    XPreResolved (xCore Γ) := by
  rw [xPreResolved_iff_pairwise] at h ⊢
  exact ⟨fun it hit => h.1 it (mem_xCore.mp hit).1, h.2.sublist List.filter_sublist⟩

/-- **The canonical fold does not see the equations.** -/
theorem canonFrom_xCore (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ Γ : XSystem S α ι, canonFrom rc lv (xCore Γ) = canonFrom rc lv Γ
  | [] => rfl
  | it :: Γ => by
    by_cases he : XItem.IsEqn it
    · rw [xCore_cons_of_eqn he, canonFrom, canonFrom, List.foldl_cons]
      obtain ⟨_, _, _, _, rfl⟩ := he.exists
      exact canonFrom_xCore rc lv Γ
    · rw [xCore_cons_of_not_eqn he, canonFrom, canonFrom, List.foldl_cons, List.foldl_cons]
      exact canonFrom_xCore _ _ Γ

theorem recSubst_xCore (Γ : XSystem S α ι) : recSubst (xCore Γ) = recSubst Γ :=
  congrArg Prod.fst (canonFrom_xCore _ _ Γ)

/-- **A binder-avoiding assignment avoids the equation**, `SoAvoids` being `SoAvoidsOn` at every
variable. -/
theorem avoidsEqn_of_soAvoids {rc : Subst S α α} {Zs : List (Sigma α)} {υ : S.Srt}
    {A B : Term S α υ} (h : SoAvoids rc Zs) : AvoidsEqn rc (XItem.eqn Zs A B : XItem S α ι) := by
  intro Zs' hZs'
  simp only [XItem.binderList, Option.some.injEq] at hZs'
  subst hZs'
  exact ⟨h.1, fun p _ hp q hq => h.2 p.1 p.2 hp q hq⟩

/-- **The strip of a resolved system is resolved.** -/
theorem xResolved_xCore {Γ : XSystem S α ι} (h : XResolved E R Γ) : XResolved E R (xCore Γ) :=
  ⟨xPreResolved_xCore h.pre, fun it hit => h.noEq it (mem_xCore.mp hit).1,
    fun hmem => h.neq (mem_xCore.mp hmem).1, fun hmem i => h.norm (mem_xCore.mp hmem).1 i⟩

end Keeps₀

section Keeps

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **An item's clause reads the same against the strip**: it reads the prefix's parameters and the
system's facts, neither of which an equation contributes to. -/
theorem xItemOk_xCore {Γ pre : XSystem S α ι} {it : XItem S α ι}
    (h : XItemOk E R weak rc lv Γ pre it) : XItemOk E R weak rc lv (xCore Γ) (xCore pre) it := by
  cases it with
  | ded X t =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨by rw [XRecipe, xPars_xCore]; exact h1, ?_⟩
    rw [xFacts_xCore]
    exact h2
  | _ => exact h

theorem xRunsFrom_xCore {Γ : XSystem S α ι} :
    ∀ {pre rest : XSystem S α ι}, XRunsFrom E R weak rc lv Γ pre rest →
      XRunsFrom E R weak rc lv (xCore Γ) (xCore pre) (xCore rest)
  | _, [], _ => trivial
  | pre, it :: rest, h => by
    obtain ⟨hit, hrest⟩ := h
    have ih := xRunsFrom_xCore hrest
    rw [xCore_append] at ih
    by_cases he : XItem.IsEqn it
    · rw [xCore_cons_of_eqn he]
      rw [xCore_singleton_of_eqn he, List.append_nil] at ih
      exact ih
    · rw [xCore_cons_of_not_eqn he, XRunsFrom]
      rw [xCore_singleton_of_not_eqn he] at ih
      exact ⟨xItemOk_xCore hit, ih⟩

/-- **The strip is satisfied by the same assignment.** -/
theorem xSatBy_xCore {Γ : XSystem S α ι} (h : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak rc lv (xCore Γ) :=
  xRunsFrom_xCore (pre := []) h

theorem recipesOk_xCore {Γ : XSystem S α ι} {it : XItem S α ι} (hne : ¬ XItem.IsEqn it)
    (h : XItem.RecipesOk Γ it) : XItem.RecipesOk (xCore Γ) it := by
  cases it with
  | know M t =>
    change RecipeIn (xPars (xCore Γ) ∪ xDed (xCore Γ)) M
    rw [xPars_xCore, xDed_xCore]
    exact h
  | solSo X M =>
    change RecipeIn (xPars (xCore Γ) ∪ xDed (xCore Γ)) M
    rw [xPars_xCore, xDed_xCore]
    exact h
  | eqn Zs M N => exact absurd trivial hne
  | _ => trivial

/-- **The strip of a well-formed system is well formed**: each item's conditions read the prefix's
introduced variables, which only shrink, and its covered variables, parameters and constraints,
which do not change. -/
theorem xSysWF_xCore {Γ : XSystem S α ι} (h : XSysWF Γ) : XSysWF (xCore Γ) := by
  induction h with
  | nil => exact .nil
  | @snoc Δ it _ hb hv hr ih =>
    rw [xCore_append]
    by_cases he : XItem.IsEqn it
    · rw [xCore_singleton_of_eqn he, List.append_nil]
      exact ih
    · rw [xCore_singleton_of_not_eqn he]
      refine XSysWF.snoc ih (fun p hp hc => hb p hp (xIntro_xCore_subset Δ hc)) ?_
        (recipesOk_xCore he hr)
      rw [xCovered_xCore]
      exact hv

/-- **The leaf's own equations are pending-legal at its strip**, their recipes being legal at their
own position in the leaf (`pendOk_of_mem_wf`). -/
theorem pendOk_xCore_of_mem_xEqns {Γ : XSystem S α ι} (hwf : XSysWF Γ) {e : XItem S α ι}
    (he : e ∈ xEqns Γ) : PendOk (xCore Γ) e := by
  obtain ⟨hmem, heqn⟩ := mem_xEqns.mp he
  refine pendOk_of_mem_wf hwf ?_ ?_ hmem heqn
  · rw [xKeep_xCore]
    exact fun p hp => Or.inl hp
  · rw [xKeep_xCore]
    exact fun p hp => Or.inr (Or.inl hp)

end Keeps

/-! ## The carried solution, at the strip -/

section Transfer

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {V : Set (Sigma α)}
  {θ : Subst S α α}

/-- **The carried solution at the strip**: the leaf's equations join the pending ones, their
variants being themselves, and the assignment avoids them as it did. -/
theorem CarryAt.strip {Λ P : XSystem S α ι} (h : CarryAt E R V θ Λ P) :
    CarryAt E R V θ (xCore Λ) (xEqns Λ ++ P) := by
  obtain ⟨rc, lv, P', hsat, hrc, havoid, halpha, havoidP, hlink⟩ := h
  refine ⟨rc, lv, xEqns Λ ++ P', xSatBy_xCore hsat, rcOk_xCore hrc, fun Zs υ A B hit => ?_,
    forall₂_append (List.forall₂_same.mpr fun e he => AlphaEqn.refl (isEqn_of_mem_xEqns he))
      halpha, fun e he => ?_, fun p hp => ?_⟩
  · exact absurd (mem_xCore.mp hit).2 (fun hc => hc trivial)
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨hmem, heqn⟩ := mem_xEqns.mp he
      obtain ⟨Zs, υ, A, B, rfl⟩ := heqn.exists
      exact avoidsEqn_of_soAvoids (havoid Zs υ A B hmem)
    · exact havoidP e he
  · refine XEqv.mono (fun it hit => ?_) (hlink p hp)
    rw [xSubstSo, List.mem_map] at hit ⊢
    obtain ⟨jt, hjt, rfl⟩ := hit
    refine ⟨jt, ?_, rfl⟩
    rcases List.mem_append.mp hjt with hjt | hjt
    · rcases mem_xCore_or_xEqns.mp hjt with hjt | hjt
      · exact List.mem_append_left _ hjt
      · exact List.mem_append_right _ (List.mem_append_left _ hjt)
    · exact List.mem_append_right _ (List.mem_append_right _ hjt)

end Transfer

end Compute
