import Procedure.RStar

/-!
# §4.4's reduction lemmas: what each rule does to the measure

`lem:comp_project` and its nine companions each conclude four things: the rule's side conditions
hold, the step applies, the assignment survives it, and the measure does not grow — strictly for the
four rules that are not priority ones. This file has the fourth conclusion, rule by rule.

Three of the four components are read off the shared layer of `Procedure/Measure.lean` and
`Procedure/RStar.lean`: the equality constraints are invariant under both substitutions, the rules
that are not totally stratified are counted by Proposition 4.28, and the missing equations are
`lem:rfun`'s business (`rFun_le_of_step`). What is left, and what this file is about, is the first
component — the terms of `Σλ` that are still reducible:

* `Coalesce`, `Project`, `Discard` and `Constrain` drop a value and substitute; a unifier the
  assignment absorbs changes no term of `Σλ`, so the multiset only loses elements;
* `Imitate` inserts the arguments of the value it resolves, which `prop:inv_calN` says are already
  `R`-reduced, so the multiset does not change at all;
* `Narrowing` replaces every term by a reduct, which is the strict decrease the rule is there for.
-/

namespace Procedure

open Preliminaires Specification

section Replace

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Two systems that differ at one item, the rest untouched — for a reflexive relation, which is
what the comparison of the terms is. -/
theorem forall₂_replace_of_refl {P : XItem S α ι → XItem S α ι → Prop} (hP : ∀ it, P it it)
    {jt it : XItem S α ι} (h : P jt it) :
    ∀ (Γ₁ Γ₂ : XSystem S α ι), List.Forall₂ P (Γ₁ ++ jt :: Γ₂) (Γ₁ ++ it :: Γ₂)
  | [], _ => List.Forall₂.cons h (List.forall₂_same.mpr fun x _ => hP x)
  | a :: Γ₁, Γ₂ => List.Forall₂.cons (hP a) (forall₂_replace_of_refl hP h Γ₁ Γ₂)

end Replace

section Reduce

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Fintype ι] {R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

open Classical in
/-- Removing an item can only remove terms. -/
theorem tMulti_le_remove (Γ₁ Γ₂ : XSystem S α ι) (it : XItem S α ι) :
    tMulti R lv (Γ₁ ++ Γ₂) ≤ tMulti R lv (Γ₁ ++ it :: Γ₂) := by
  rw [tMulti_append, tMulti_append, tMulti_cons]
  have h : tMulti R lv Γ₂
      ≤ Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it) + tMulti R lv Γ₂ :=
    Multiset.le_add_left _ _
  exact add_le_add le_rfl h

/-! ## The rules that drop a value -/

/-- **Discard loses the value of the rule it drops**: the equation it records has none. -/
theorem tMulti_le_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    tMulti R lv (Γ₁ ++ XItem.eqn [] N M :: Γ₂) ≤ tMulti R lv (Γ₁ ++ XItem.know M t :: Γ₂) := by
  refine tMulti_le_forall₂ (forall₂_replace_of_refl
    (P := fun jt it => itemTerms lv jt ≤ itemTerms lv it) (fun _ => le_rfl) ?_ Γ₁ Γ₂)
  simp [itemTerms, XItem.measVals]

/-- **Constrain loses both sides of the equation it solves**: what it records in their place is a
normalisation condition, which the measure does not read. -/
theorem tMulti_le_constrain (hlv : compFo μ lv = lv) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {xs : List (Sigma α)} :
    tMulti R lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      ≤ tMulti R lv (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv, tMulti_append]
  have hnorm : tMulti R lv ([XItem.norm u] : XSystem S α ι) = 0 := by
    classical
    rw [tMulti, valTerms]
    simp [XItem.measVals]
  rw [hnorm, add_zero]
  exact tMulti_le_remove Γ₁ Γ₂ (XItem.eq u v)

variable [DecidableEq (Sigma α)]

/-- **Coalesce loses the value of the constraint it resolves** and touches nothing else the measure
reads: the record it applies substitutes recipes only. -/
theorem tMulti_le_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} :
    tMulti R lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      ≤ tMulti R lv (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [tMulti_xSubstSo]
  have hsplit : ∀ jt : XItem S α ι, Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ jt :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ jt :: Γ₃ := by
    intro jt
    simp
  rw [hsplit, hsplit]
  refine tMulti_le_forall₂ (forall₂_replace_of_refl
    (P := fun jt it => itemTerms lv jt ≤ itemTerms lv it) (fun _ => le_rfl) ?_ _ Γ₃)
  simp [itemTerms, XItem.measVals]

/-- **Project loses the value of the constraint it resolves** as well: its record substitutes the
recipes, and its unifier the values, which the assignment absorbs. -/
theorem tMulti_le_project (hlv : compFo μ lv = lv) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {xs : List (Sigma α)} :
    tMulti R lv (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      ≤ tMulti R lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv, tMulti_xSubstSo]
  refine tMulti_le_forall₂ (forall₂_replace_of_refl
    (P := fun jt it => itemTerms lv jt ≤ itemTerms lv it) (fun _ => le_rfl) ?_ Γ₁ Γ₂)
  simp [itemTerms, XItem.measVals]

/-- **Imitate changes no term at all**: the values it inserts are the arguments of the value it
resolves, and that value's instance is `R`-reduced — `prop:inv_calN` — so neither it nor its
arguments are read by the measure. -/
theorem tMulti_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hnorm : ∀ j : ι,
      Normal R ((Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j)) :
    tMulti R lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      = tMulti R lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  classical
  -- the arguments' instances are subterms of the value's, hence `R`-reduced too
  have harg : ∀ (i : Fin (S.arity f)) (j : ι), Normal R ((Val.isubst lv (ts i)) j) := by
    intro i j
    refine (hnorm j).of_isProperSubterm ?_
    have hval : (Val.isubst lv (fun j => Term.app f hf fun i => ts i j : Val S α ι τ)) j
        = Term.app f hf fun i => (ts i j).subst fun υ y => lv υ y j := rfl
    rw [hval]
    exact IsProperSubterm.direct hf (fun k => (ts k j).subst fun υ y => lv υ y j) i
  -- so neither the constraint the rule resolves nor the ones it inserts carry a term
  have hzero : ∀ (υ : S.Srt) (Y : α υ) (w : Val S α ι υ),
      (∀ j : ι, Normal R ((Val.isubst lv w) j)) →
      tMulti R lv ([XItem.ded Y w] : XSystem S α ι) = 0 := by
    intro υ Y w hw
    rw [tMulti, valTerms]
    refine Multiset.filter_eq_nil.mpr ?_
    intro p hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, XItem.measVals,
      Multiset.mem_bind, Multiset.mem_map] at hp
    obtain ⟨q, hq, j, -, rfl⟩ := hp
    obtain rfl : q = ⟨υ, w⟩ := by simpa using hq
    exact not_not_intro (hw j)
  rw [tMulti_xSubstSo, tMulti_append, tMulti_append, tMulti_cons, tMulti_append, tMulti_cons]
  have hsol : Multiset.filter (fun p => ¬ Normal R p.2)
      (itemTerms lv (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) : XItem S α ι))
      = 0 := by
    simp [itemTerms, XItem.measVals]
  have hX : Multiset.filter (fun p => ¬ Normal R p.2)
      (itemTerms lv (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)) = 0 := by
    have h := hzero τ X (fun j => Term.app f hf fun i => ts i j) hnorm
    rw [tMulti, valTerms] at h
    simpa [itemTerms] using h
  have hnew : tMulti R lv ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) : XSystem S α ι) = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun p hp => ?_
    rw [tMulti, valTerms, Multiset.mem_filter] at hp
    obtain ⟨hmem, hnot⟩ := hp
    rw [Multiset.mem_bind] at hmem
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hq)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    obtain rfl : q = ⟨S.argSort f i, ts i⟩ := by simpa [XItem.measVals] using hqit
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hpq
    exact hnot (harg i j)
  rw [hsol, hX, hnew]
  simp

end Reduce

end Procedure
