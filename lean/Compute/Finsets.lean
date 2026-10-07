import Compute.DecEq
import Procedure.Fresh

/-!
# The readings as finite sets

Layer 0 of `PLAN-TOOL.md`, second brick. The rules' side conditions test membership in
`xPars`, `xDed`, `xBound`, `xSolved`, `xSolvedFo`, `xSolvedSo`, `xIntro`, `xCovered` — all of them
`Set`s, so none of them decidable. Each has a finite twin here, with the one bridge lemma that
makes a proof about the `Set` a decision about the `Finset`.

Six of the eight are **selector-shaped**: `{p | some p ∈ Γ.map sel}` for an item-level
`sel : XItem S α ι → Option (Sigma α)`. One construction and one lemma serve all six. The other
two are unions over the items — `xIntro` because an equation introduces a *list* of binders,
`xCovered` because a constraint covers a value's variables — and take the shape `xVarFinset`
already has.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-! ## The selector-shaped readings -/

section Selector

/-- **What an item-level selector names, as a finite set.** -/
def xSelFinset (sel : XItem S α ι → Option (Sigma α)) (Γ : XSystem S α ι) : Finset (Sigma α) :=
  (Γ.filterMap sel).toFinset

@[simp] theorem mem_xSelFinset {sel : XItem S α ι → Option (Sigma α)} {Γ : XSystem S α ι}
    {p : Sigma α} : p ∈ xSelFinset sel Γ ↔ some p ∈ Γ.map sel := by
  simp only [xSelFinset, List.mem_toFinset, List.mem_filterMap, List.mem_map]

/-- `xPars` as a finite set. -/
def xParsFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.par Γ

@[simp] theorem mem_xParsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xParsFinset Γ ↔ p ∈ xPars Γ := mem_xSelFinset

/-- `xDed` as a finite set. -/
def xDedFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.dedVar Γ

@[simp] theorem mem_xDedFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xDedFinset Γ ↔ p ∈ xDed Γ := mem_xSelFinset

/-- `xBound` as a finite set. -/
def xBoundFinset' (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.bound Γ

@[simp] theorem mem_xBoundFinset' {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xBoundFinset' Γ ↔ p ∈ xBound Γ := mem_xSelFinset

/-- `xSolved` as a finite set. -/
def xSolvedFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedVar Γ

@[simp] theorem mem_xSolvedFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedFinset Γ ↔ p ∈ xSolved Γ := mem_xSelFinset

/-- `xSolvedFo` as a finite set. -/
def xSolvedFoFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedFo Γ

@[simp] theorem mem_xSolvedFoFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedFoFinset Γ ↔ p ∈ xSolvedFo Γ := mem_xSelFinset

/-- `xSolvedSo` as a finite set. -/
def xSolvedSoFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedSo Γ

@[simp] theorem mem_xSolvedSoFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedSoFinset Γ ↔ p ∈ xSolvedSo Γ := mem_xSelFinset

end Selector

/-! ## The two unions over the items -/

section Union

/-- What an item introduces, as a finite set. -/
def XItem.introFinset : XItem S α ι → Finset (Sigma α)
  | .eqn Zs _ _ => Zs.toFinset
  | it => (XItem.bound it).toFinset

@[simp] theorem mem_XItem_introFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.introFinset it ↔ p ∈ XItem.intro it := by
  cases it <;> simp [XItem.introFinset, XItem.intro, XItem.bound, eq_comm]

/-- `xIntro` as a finite set. -/
def xIntroFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.introFinset it ∪ acc) ∅

@[simp] theorem mem_xIntroFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xIntroFinset Γ ↔ p ∈ xIntro Γ := by
  induction Γ with
  | nil => simp [xIntroFinset, xIntro]
  | cons it rest ih =>
    rw [xIntroFinset, List.foldr_cons, Finset.mem_union, ← xIntroFinset, ih]
    constructor
    · rintro (h | h)
      · exact Set.mem_biUnion (List.mem_cons_self ..) (mem_XItem_introFinset.mp h)
      · obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_biUnion (List.mem_cons_of_mem _ hjt) hj
    · intro h
      obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
      rcases List.mem_cons.mp hjt with rfl | hc
      · exact Or.inl (mem_XItem_introFinset.mpr hj)
      · exact Or.inr (Set.mem_biUnion hc hj)

variable [Fintype ι]

/-- What a constraint covers, as a finite set. -/
def XItem.coveredFinset : XItem S α ι → Finset (Sigma α)
  | .ded _ t => Val.varsFinset t
  | _ => ∅

@[simp] theorem mem_XItem_coveredFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.coveredFinset it ↔ p ∈ XItem.covered it := by
  cases it with
  | ded X t =>
    exact ⟨fun h => Val.mem_vars_of_mem_varsFinset h, fun h => Val.mem_varsFinset h⟩
  | _ => simp [XItem.coveredFinset, XItem.covered]

/-- `xCovered` as a finite set. -/
def xCoveredFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.coveredFinset it ∪ acc) ∅

@[simp] theorem mem_xCoveredFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xCoveredFinset Γ ↔ p ∈ xCovered Γ := by
  induction Γ with
  | nil => simp [xCoveredFinset, xCovered]
  | cons it rest ih =>
    rw [xCoveredFinset, List.foldr_cons, Finset.mem_union, ← xCoveredFinset, ih]
    constructor
    · rintro (h | h)
      · exact Set.mem_biUnion (List.mem_cons_self ..) (mem_XItem_coveredFinset.mp h)
      · obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_biUnion (List.mem_cons_of_mem _ hjt) hj
    · intro h
      obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
      rcases List.mem_cons.mp hjt with rfl | hc
      · exact Or.inl (mem_XItem_coveredFinset.mpr hj)
      · exact Or.inr (Set.mem_biUnion hc hj)

end Union

/-! ## And so every membership the rules test is decidable

One practical note. These are genuine, computing instances — `@decide _ (decidableMemXPars …)`
evaluates — but Lean does **not** find them by resolution: a `Decidable (p ∈ s)` whose `s` is a
`Set` is not indexed usefully in the discrimination tree, `Set` membership being a function
application. So the executable should compute with the `Finset` twins above and keep the `Set`
statements for the proofs, with the `mem_…` bridges between them; the instances below are for
supplying explicitly at a concrete site, not for `decide` to pick up. -/

section Decidable

variable {Γ : XSystem S α ι} {p : Sigma α}

instance decidableMemXPars : Decidable (p ∈ xPars Γ) := decidable_of_iff _ mem_xParsFinset
instance decidableMemXDed : Decidable (p ∈ xDed Γ) := decidable_of_iff _ mem_xDedFinset
instance decidableMemXBound : Decidable (p ∈ xBound Γ) := decidable_of_iff _ mem_xBoundFinset'
instance decidableMemXSolved : Decidable (p ∈ xSolved Γ) := decidable_of_iff _ mem_xSolvedFinset
instance decidableMemXSolvedFo : Decidable (p ∈ xSolvedFo Γ) :=
  decidable_of_iff _ mem_xSolvedFoFinset
instance decidableMemXSolvedSo : Decidable (p ∈ xSolvedSo Γ) :=
  decidable_of_iff _ mem_xSolvedSoFinset
instance decidableMemXIntro [Fintype ι] : Decidable (p ∈ xIntro Γ) :=
  decidable_of_iff _ mem_xIntroFinset
instance decidableMemXCovered [Fintype ι] : Decidable (p ∈ xCovered Γ) :=
  decidable_of_iff _ mem_xCoveredFinset

end Decidable

end Compute
