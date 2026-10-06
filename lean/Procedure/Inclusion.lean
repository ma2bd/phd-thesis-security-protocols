import Procedure.Criterion

/-!
# Standard systems and the inclusion criterion (`prop:syst_resolus`(2))

§4.6's second half — `prop:resume`'s clause 2, the S-equivalence one — rests entirely on
`prop:syst_resolus`(2) (procedure.tex:628–829): for `Σ` **resolved and standard** and `Σ'`
**initial, standard and positive**, the solutions of `Σ` fail to be included in those of `Σ'`
exactly when the canonical solution `prop:syst_resolus`(1) builds from `Σ` either misses `Σ'`
outright or makes one of `Σ`'s own equations fail in `Σ'`'s frame.

This file starts with what "standard" is, because it is not a side condition but a **shape**
(Definition 4.7, procedure.tex:536–557): the system carries a distinguished pair `X*, Y*` of
second-order variables of maximal arity, and the test `x =? y` between the values they deduce, in
one of three forms — (a) as it is written, (b) after `Constrain` has unified the two values, (c)
after `Coalesce` has merged the two constraints as well. The three are the shapes a derivation from
form (a) can reach, which is why the definition lists them.

Form (a) is **chapter 3's own `sTest`**: `sTest x y = [ded x, ded y, eq x y]`
(`Specification/Constraints.lean`), the triple `SEquivAt` appends to both sides of an
S-equivalence question. So "initial, standard and positive" is `Γ ++ sTest x y` with `Γ` positive
and the two variables fresh, and the encoding carries it over (`xStdA_ofCSystemW`).

The three forms are read **membership-wise**, with a clause saying nothing else in the system
mentions the four names. That is the thesis' reading — its systems are sets — and it is the right
one here too: the items the forms name do not keep a fixed position along a derivation, `Relate`
appending its own constraint of maximal arity *after* them and `Constrain` appending its record at
the end.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Standard

variable [DecidableEq (Sigma α)]

/-- **Every variable an item mentions**: in a value, in a recipe, or as one it introduces. This is
`xVars` read at one item. -/
def XItem.allVars (it : XItem S α ι) : Set (Sigma α) :=
  XItem.valVars it ∪ XItem.recipeVars it ∪ XItem.intro it

theorem mem_xVars_of_mem_allVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {p : Sigma α} (hp : p ∈ XItem.allVars it) : p ∈ xVars Γ := by
  rcases hp with (hp | hp) | hp
  · exact Or.inl (Or.inl (Set.mem_biUnion hit hp))
  · exact Or.inl (Or.inr (Set.mem_biUnion hit hp))
  · exact Or.inr (Set.mem_biUnion hit hp)

theorem allVars_subset_of_mem {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) :
    XItem.allVars it ⊆ xVars Γ := fun _ hp => mem_xVars_of_mem_allVars hit hp

variable {τ : S.Srt}

/-- **The four names the test pair uses**: the two recipes' variables and the two values'. -/
def xTestVars (X Y x y : α τ) : Set (Sigma α) :=
  {(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩, ⟨τ, x⟩, ⟨τ, y⟩}

/-- **Nothing but the listed items mentions the four names.** -/
def XTestOnly (X Y x y : α τ) (Γ : XSystem S α ι) (L : List (XItem S α ι)) : Prop :=
  ∀ it ∈ Γ, it ∉ L → ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars it

/-- **Definition 4.7, form (a)**: the test is still written as it was — two constraints and the
equality between what they deduce. This is `sTest`, encoded. -/
def XStdA (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.ded Y (fun _ : ι => Term.var y) ∈ Γ ∧
    XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var y),
        XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]

/-- **Form (b)**: `Constrain` has solved the test, so the two constraints ask for the same value
and `σ` records `y ↦ x`. -/
def XStdB (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.ded Y (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solFo y (fun _ : ι => Term.var x) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var x),
        XItem.solFo y (fun _ : ι => Term.var x)]

/-- **Form (c)**: `Coalesce` has merged the two constraints as well, so one constraint is left and
`σ` records both `y ↦ x` and `Y* ↦ X*`. This is the form `prop:syst_resolus`(2) reads at its
resolved system. -/
def XStdC (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XItem.ded X (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solFo y (fun _ : ι => Term.var x) ∈ Γ ∧
    XItem.solSo Y (Term.var X) ∈ Γ ∧
    XTestOnly X Y x y Γ
      [XItem.ded X (fun _ : ι => Term.var x), XItem.solFo y (fun _ : ι => Term.var x),
        XItem.solSo Y (Term.var X)]

/-- **Definition 4.7's `standard`**: one of the three forms, with the roles of `X*` and `Y*`
interchangeable at the last — "quitte à inverser les rôles de `X*` et de `Y*`". -/
def XStandard (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  XStdA X Y x y Γ ∨ XStdB X Y x y Γ ∨ XStdC X Y x y Γ ∨ XStdC Y X y x Γ

/-! ### Form (a) is chapter 3's `sTest`, encoded

`SEquivAt` asks whether appending `sTest x y` to the two systems leaves them with the same
solutions; the test's three items are exactly Definition 4.7's form (a). So the S-equivalence
question chapter 3 poses is already a question about *standard* systems, and the encoding carries
that over with no work beyond the freshness the test's two variables are chosen with. -/

section OfCSystem

variable {W : ∀ υ : S.Srt, α υ → α υ}

/-- **The encoding of a system with the test appended is in form (a).** -/
theorem xStdA_ofCSystemW {Γ : CSystem S α ι} {x y : α τ}
    (hWx : (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hWy : (⟨τ, W τ y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hx : (⟨τ, x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ))
    (hy : (⟨τ, y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ)) :
    XStdA (W τ x) (W τ y) x y (ofCSystemW W (Γ ++ sTest x y)) := by
  have hdec : ofCSystemW W (Γ ++ sTest x y)
      = ofCSystemW W Γ ++ [XItem.ded (W τ x) (fun _ : ι => Term.var x),
          XItem.ded (W τ y) (fun _ : ι => Term.var y),
          XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] := by
    rw [ofCSystemW_append]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · rw [hdec]; exact List.mem_append_right _ (by simp)
  · intro it hit hnot p hp
    rw [hdec] at hit
    rcases List.mem_append.mp hit with hc | hc
    · intro hmem
      have hvar : p ∈ xVars (ofCSystemW W Γ) := mem_xVars_of_mem_allVars hc hmem
      rcases hp with hp | hp | hp | hp
      · exact absurd (hp ▸ hvar) hWx
      · exact absurd (hp ▸ hvar) hWy
      · exact absurd (hp ▸ hvar) hx
      · exact absurd (hp ▸ hvar) hy
    · exact absurd hc hnot

end OfCSystem

end Standard

end Procedure
