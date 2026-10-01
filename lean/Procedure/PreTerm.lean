import Procedure.Standard

/-!
# §4.1.3's termination of the priority rules

The pre-resolution rules of Table 4.1 terminate, and the thesis says why in three lines:
**`Coalesce` and `Imitate` decrease the total size of the right-hand sides of the constraints**
without creating first-order variables, and **`Project` decreases the number of unresolved
first-order variables** when its unifier moves anything and that same size otherwise. So the
measure is the pair, read lexicographically.

This file is the first half of that: the size of the constraints' right-hand sides, and the drop
`Coalesce` and `Imitate` make. A second-order substitution does not touch a constraint — it rewrites
recipes, and a constraint carries none — so the two rules' drop is read off the items they replace:
`Coalesce` turns a constraint into a record, and `Imitate` turns one into its arguments', paying the
head symbol at every index.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section DedSize

variable [Fintype ι]

/-- The size of the right-hand side an item asks a recipe for. -/
def XItem.dedSize : XItem S α ι → ℕ
  | .ded _ t => ∑ i, (t i).size
  | _ => 0

/-- `Σ`'s constraints, measured by the terms they ask for: the thesis' "taille totale des membres
droits de contraintes". -/
def xDedSize (Γ : XSystem S α ι) : ℕ := (Γ.map XItem.dedSize).sum

@[simp] theorem xDedSize_nil : xDedSize ([] : XSystem S α ι) = 0 := rfl

@[simp] theorem xDedSize_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xDedSize (it :: Γ) = XItem.dedSize it + xDedSize Γ := rfl

@[simp] theorem xDedSize_append (Γ Δ : XSystem S α ι) :
    xDedSize (Γ ++ Δ) = xDedSize Γ + xDedSize Δ := by
  simp [xDedSize, List.sum_append]

/-- **A second-order substitution leaves the constraints alone**, so it leaves the measure where it
was: what a rule records in `σ` rewrites recipes, and a constraint carries none. -/
@[simp] theorem xDedSize_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xDedSize (xSubstSo ρ Γ) = xDedSize Γ := by
  induction Γ with
  | nil => rfl
  | cons it Γ ih =>
    rw [xSubstSo, List.map_cons, ← xSubstSo, xDedSize_cons, xDedSize_cons, ih]
    cases it <;> rfl

end DedSize

/-! ## The drop `Coalesce` and `Imitate` make -/

section Drop

variable [Fintype ι] [Nonempty ι]

/-- **`Coalesce` drops the measure**: one of the two constraints becomes a record of `σ`, and the
second-order substitution the rule applies leaves the others' right-hand sides alone. -/
theorem xDedSize_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (ρ : Subst S α α) :
    xDedSize (xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      < xDedSize (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  have hpos : 0 < ∑ i : ι, (t i).size :=
    Finset.sum_pos (fun i _ => Term.size_pos (t i)) Finset.univ_nonempty
  have hone : XItem.dedSize (XItem.ded X₁ t : XItem S α ι) = ∑ i : ι, (t i).size := rfl
  have htwo : XItem.dedSize (XItem.ded X₂ t : XItem S α ι) = ∑ i : ι, (t i).size := rfl
  have hsol : XItem.dedSize (XItem.solSo X₂ (Term.var X₁) : XItem S α ι) = 0 := rfl
  simp only [xDedSize_substSo, xDedSize_append, xDedSize_cons, hone, htwo, hsol]
  omega

/-- **And so does `Imitate`**: the constraint is replaced by one per argument, and the head symbol
it drops is paid at every index. -/
theorem xDedSize_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} (ρ : Subst S α α) :
    xDedSize (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      < xDedSize (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hargs : xDedSize (List.ofFn fun i => (XItem.ded (Xs i) (ts i) : XItem S α ι))
      = ∑ i, ∑ j : ι, (ts i j).size := by
    rw [xDedSize, List.map_ofFn]
    simp [XItem.dedSize, List.sum_ofFn]
  have hhead : XItem.dedSize (XItem.ded X (fun j => Term.app f hf fun i => ts i j) :
        XItem S α ι)
      = Fintype.card ι + ∑ i, ∑ j : ι, (ts i j).size := by
    rw [XItem.dedSize]
    simp only [Term.size_app]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [Finset.card_univ]
  have hsol : XItem.dedSize
      (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) : XItem S α ι) = 0 := rfl
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  simp only [xDedSize_substSo, xDedSize_append, xDedSize_cons, hargs, hhead, hsol]
  omega

end Drop

end Procedure
