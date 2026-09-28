import Specification.Constraints

/-!
# Value lemmas chapter 4 needs and chapter 3 did not

`=ᴱ` and `≠ᴱ` on values (§3.1.4) are used by chapter 3 only through their symmetry; chapter 4
rewrites with them, and so needs them to be an equivalence and `≠ᴱ` to be a congruence for `=ᴱ`.
-/

namespace Specification.Val

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {E : Rules S α}

/-- `=ᴱ` is reflexive. -/
theorem Eqv.refl {τ : S.Srt} (u : Val S α ι τ) : Eqv E u u := fun _ => Relation.EqvGen.refl _

/-- `=ᴱ` is transitive, since `=_E` is. -/
theorem Eqv.trans {τ : S.Srt} {u v w : Val S α ι τ} (h : Eqv E u v) (h' : Eqv E v w) :
    Eqv E u w := fun i => Relation.EqvGen.trans _ _ _ (h i) (h' i)

/-- `≠ᴱ` only depends on its arguments up to `=ᴱ`. -/
theorem Neqv.congr {τ : S.Srt} {u u' v v' : Val S α ι τ} (hu : Eqv E u u') (hv : Eqv E v v')
    (h : Neqv E u' v') : Neqv E u v := fun i hi =>
  h i (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hu i))
    (Relation.EqvGen.trans _ _ _ hi (hv i)))

end Specification.Val
