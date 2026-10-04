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

/-! ## The terms of a system, and a minimal one whose instance is reducible

`lem:comp_prio`'s third case takes a term `t₀ ∈ st(Σ)` whose instance `t₀λ` is **not** `R`-reduced,
minimal for the subterm order, and dispatches on where that term sits: a variable no constraint
deduces (`Norm-free-vars`), a variable some constraint deduces (the `Context` rules), or a
non-variable term of an environment rule or an equality constraint (`Narrowing`). Minimality is
what the rule's lemma asks for: it makes the *other* terms of the system whose instances sit below
`t₀λ` reduced, so the reduction `t₀λ` admits is at its root.

`st(Σ)` is read at one index, as finding 48 reads everything: a term of the system is a subterm of
one of the components of the values the system carries — the very values the measure's first
component reads. -/

section St

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **The thesis' `st(Σ)`, at the index the values are read at.** -/
def xSt (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  ⋃ q ∈ Γ.flatMap XItem.measVals, Term.subterms (q.2 i)

/-- A value of the system is one of its terms. -/
theorem mem_xSt_of_mem_measVals {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it) (i : ι) :
    (⟨q.1, q.2 i⟩ : STerm S α) ∈ xSt Γ i :=
  Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) (Term.self_mem_subterms _)

/-- And so is each of its subterms. -/
theorem mem_xSt_of_mem_subterms {Γ : XSystem S α ι} {i : ι} {q w : STerm S α} (hq : q ∈ xSt Γ i)
    (hw : w ∈ q.2.subterms) : w ∈ xSt Γ i := by
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion hp (Term.subterms_subset hqp hw)

/-- The values the measure reads are the item's values. -/
theorem vars_subset_valVars_of_mem_measVals [DecidableEq (Sigma α)] {it : XItem S α ι}
    {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it) :
    Val.vars q.2 ⊆ XItem.valVars it := by
  cases it with
  | pub w => exact absurd hq (by simp [XItem.measVals])
  | ded X t => obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.measVals] using hq
               exact subset_rfl
  | know M t => obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.measVals] using hq
                exact subset_rfl
  | eq u v =>
    rcases (by simpa [XItem.measVals] using hq : q = ⟨_, u⟩ ∨ q = ⟨_, v⟩) with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | neq u v =>
    rcases (by simpa [XItem.measVals] using hq : q = ⟨_, u⟩ ∨ q = ⟨_, v⟩) with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | _ => exact absurd hq (by simp [XItem.measVals])

/-- **So a term of the system has only the system's own value variables.** -/
theorem vars_subset_phiVars_of_mem_measVals [DecidableEq (Sigma α)] {it : XItem S α ι}
    {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it) :
    Val.vars q.2 ⊆ XItem.phiVars it := by
  cases it with
  | pub w => exact absurd hq (by simp [XItem.measVals])
  | ded X t => obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.measVals] using hq
               exact subset_rfl
  | know M t => obtain rfl : q = ⟨_, t⟩ := by simpa [XItem.measVals] using hq
                exact subset_rfl
  | eq u v =>
    rcases (by simpa [XItem.measVals] using hq : q = ⟨_, u⟩ ∨ q = ⟨_, v⟩) with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | neq u v =>
    rcases (by simpa [XItem.measVals] using hq : q = ⟨_, u⟩ ∨ q = ⟨_, v⟩) with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | eqn Zs M N => exact absurd hq (by simp [XItem.measVals])
  | norm t => exact absurd hq (by simp [XItem.measVals])
  | solFo x t => exact absurd hq (by simp [XItem.measVals])
  | solSo X M => exact absurd hq (by simp [XItem.measVals])

/-- **A variable of one of the system's terms is a variable of `Φ, 𝒞`** — the reading
`Narrowing`'s side condition on its redex asks for, and the one a normality condition cannot
satisfy. -/
theorem mem_xPhiVars_of_mem_varFinset_xSt [DecidableEq (Sigma α)] {Γ : XSystem S α ι}
    {i : ι} {q : STerm S α} (hq : q ∈ xSt Γ i) {p : Sigma α} (hp : p ∈ q.2.varFinset) :
    p ∈ xPhiVars Γ := by
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  refine Set.mem_biUnion hit (vars_subset_phiVars_of_mem_measVals hwit ?_)
  exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hqw hp)⟩

theorem mem_xValVars_of_mem_varFinset_xSt [DecidableEq (Sigma α)] {Γ : XSystem S α ι}
    {i : ι} {q : STerm S α} (hq : q ∈ xSt Γ i) {p : Sigma α} (hp : p ∈ q.2.varFinset) :
    p ∈ xValVars Γ := by
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  refine Set.mem_biUnion hit (vars_subset_valVars_of_mem_measVals hwit ?_)
  exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hqw hp)⟩

/-- And so only the system's variables. -/
theorem mem_xVars_of_mem_varFinset_xSt [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι}
    {i : ι} {q : STerm S α} (hq : q ∈ xSt Γ i) {p : Sigma α} (hp : p ∈ q.2.varFinset) :
    p ∈ xVars Γ :=
  mem_xVars_of_mem_xValVars (mem_xValVars_of_mem_varFinset_xSt hq hp)

end St

section Minimal

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Fintype ι] {R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A system whose measure carries a term has one whose instance is reducible.** This is the
negation of `tMulti_eq_zero_of_normal`, read at the one index. -/
theorem exists_mem_xSt_not_normal [Subsingleton ι] {Γ : XSystem S α ι} (i₀ : ι)
    (h : tMulti R lv Γ ≠ 0) :
    ∃ q ∈ xSt Γ i₀, ¬ Normal R (q.2.subst fun υ y => lv υ y i₀) := by
  classical
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  rw [tMulti, Multiset.mem_filter, valTerms, Multiset.mem_bind] at hp
  obtain ⟨⟨q, hq, hpq⟩, hnot⟩ := hp
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hq)
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hpq
  refine ⟨⟨q.1, q.2 i₀⟩, mem_xSt_of_mem_measVals hit hqit i₀, ?_⟩
  rwa [Subsingleton.elim i₀ i]

/-- **So it has a minimal one**: no term of the system whose instance is a *proper* subterm of this
one's is reducible. The size of the instance drops along the subterm order, which is what makes the
minimum exist. -/
theorem exists_mem_xSt_not_normal_min [Subsingleton ι] {Γ : XSystem S α ι} (i₀ : ι)
    (h : tMulti R lv Γ ≠ 0) :
    ∃ q ∈ xSt Γ i₀, ¬ Normal R (q.2.subst fun υ y => lv υ y i₀) ∧
      ∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀)
          (q.2.subst fun υ y => lv υ y i₀) →
        Normal R (w.2.subst fun υ y => lv υ y i₀) := by
  classical
  have hex : ∃ n : ℕ, ∃ q ∈ xSt Γ i₀, ¬ Normal R (q.2.subst fun υ y => lv υ y i₀) ∧
      (q.2.subst fun υ y => lv υ y i₀).size = n := by
    obtain ⟨q, hq, hnot⟩ := exists_mem_xSt_not_normal i₀ h
    exact ⟨_, q, hq, hnot, rfl⟩
  obtain ⟨q, hq, hnot, hsize⟩ := Nat.find_spec hex
  refine ⟨q, hq, hnot, fun w hw hlt => ?_⟩
  by_contra hc
  refine Nat.find_min hex (m := (w.2.subst fun υ y => lv υ y i₀).size) ?_ ⟨w, hw, hc, rfl⟩
  have h1 := Term.size_lt_of_isProperSubterm hlt
  omega

/-- **And the minimum can be chosen by *shape*.** `lem:comp_prio`'s third case dispatches on
whether the minimal term is a variable, and the two branches ask for different things: at an
application `Narrowing` needs every term below the redex to be reduced, and at a variable the
`Context` rules need that *and* that no non-variable term of the system computes the same value —
otherwise the public context the constraint's derivation gives could be a bare hole, which has no
internal position for the step to fire at. Minimising the instance's size over all the system's
terms and then asking whether a non-variable term attains the minimum settles both at once. -/
theorem exists_mem_xSt_min_cases [Subsingleton ι] {Γ : XSystem S α ι} (i₀ : ι)
    (h : tMulti R lv Γ ≠ 0) :
    (∃ (f : S.Op) (ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
        (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ i₀ ∧
        ¬ Normal R ((Term.app f rfl ws).subst fun υ y => lv υ y i₀) ∧
        ∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀)
            ((Term.app f rfl ws).subst fun υ y => lv υ y i₀) →
          Normal R (w.2.subst fun υ y => lv υ y i₀)) ∨
      ∃ (τ₀ : S.Srt) (x₀ : α τ₀), (⟨τ₀, Term.var x₀⟩ : STerm S α) ∈ xSt Γ i₀ ∧
        ¬ Normal R (lv τ₀ x₀ i₀) ∧
        (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
          Normal R (w.2.subst fun υ y => lv υ y i₀)) ∧
        ∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
          (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
          Normal R (w.2.subst fun υ y => lv υ y i₀) := by
  classical
  have hex : ∃ n : ℕ, ∃ q ∈ xSt Γ i₀, ¬ Normal R (q.2.subst fun υ y => lv υ y i₀) ∧
      (q.2.subst fun υ y => lv υ y i₀).size = n := by
    obtain ⟨q, hq, hnot⟩ := exists_mem_xSt_not_normal i₀ h
    exact ⟨_, q, hq, hnot, rfl⟩
  obtain ⟨q, hq, hnot, hsize⟩ := Nat.find_spec hex
  -- nothing with a reducible instance is smaller than the minimum
  have hmin : ∀ w ∈ xSt Γ i₀, (w.2.subst fun υ y => lv υ y i₀).size < Nat.find hex →
      Normal R (w.2.subst fun υ y => lv υ y i₀) := by
    intro w hw hlt
    by_contra hc
    exact Nat.find_min hex hlt ⟨w, hw, hc, rfl⟩
  by_cases hca : ∃ q' ∈ xSt Γ i₀, (¬ ∃ y : α q'.1, q'.2 = Term.var y) ∧
      ¬ Normal R (q'.2.subst fun υ y => lv υ y i₀) ∧
      (q'.2.subst fun υ y => lv υ y i₀).size = Nat.find hex
  · -- a non-variable term attains the minimum: the redex is at its root
    obtain ⟨⟨υ, t⟩, hq', hnv, hnot', hsz'⟩ := hca
    cases t with
    | var y => exact absurd ⟨y, rfl⟩ hnv
    | app f hf ws =>
      subst hf
      have hsz : ((Term.app f rfl ws).subst fun υ' y => lv υ' y i₀).size = Nat.find hex := hsz'
      refine Or.inl ⟨f, ws, hq', hnot', fun w hw hlt => ?_⟩
      refine hmin w hw ?_
      have h1 := Term.size_lt_of_isProperSubterm hlt
      omega
  · -- every term attaining the minimum is a variable, and `q` is one
    obtain ⟨τ₀, t⟩ := q
    have hvar : ∃ y : α τ₀, t = Term.var y := by
      by_contra hc
      exact hca ⟨⟨τ₀, t⟩, hq, hc, hnot, hsize⟩
    obtain ⟨x₀, rfl⟩ := hvar
    have hsz : (lv τ₀ x₀ i₀).size = Nat.find hex := hsize
    refine Or.inr ⟨τ₀, x₀, hq, hnot, fun w hw hlt => ?_, fun w hw hnv heq => ?_⟩
    · refine hmin w hw ?_
      have h1 := Term.size_lt_of_isProperSubterm hlt
      omega
    · by_contra hc
      refine hca ⟨w, hw, fun hcc => ?_, hc, ?_⟩
      · obtain ⟨y, hy⟩ := hcc
        exact hnv y hy
      · have h1 : (w.2.subst fun υ y => lv υ y i₀).size = (lv τ₀ x₀ i₀).size :=
          congrArg (fun r : STerm S α => r.2.size) heq
        omega

end Minimal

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

/-- **A system whose terms are all `R`-reduced carries none the measure reads.** -/
theorem tMulti_eq_zero_of_normal {Δ : XSystem S α ι}
    (h : ∀ it ∈ Δ, ∀ q ∈ XItem.measVals it, ∀ i : ι, Normal R (Val.isubst lv q.2 i)) :
    tMulti R lv Δ = 0 := by
  classical
  rw [tMulti]
  refine Multiset.filter_eq_nil.mpr fun p hp => ?_
  rw [valTerms, Multiset.mem_bind] at hp
  obtain ⟨q, hq, hpq⟩ := hp
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hq)
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hpq
  exact not_not_intro (h it hit q hqit i)

open Classical in
/-- **And conversely**: the thesis' `t(λ,Σ) = ∅` says every term of the system is `R`-reduced under
the assignment, which is how the progression lemma reads the first component. -/
theorem normal_of_tMulti_eq_zero {Δ : XSystem S α ι} (h : tMulti R lv Δ = 0) {it : XItem S α ι}
    (hit : it ∈ Δ) {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it) (i : ι) :
    Normal R (Val.isubst lv q.2 i) := by
  by_contra hc
  have hmem : (⟨q.1, Val.isubst lv q.2 i⟩ : STerm S α) ∈ tMulti R lv Δ := by
    rw [tMulti, Multiset.mem_filter, valTerms, Multiset.mem_bind]
    exact ⟨⟨q, Multiset.mem_coe.mpr (List.mem_flatMap.mpr ⟨it, hit, hq⟩),
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩⟩, hc⟩
  rw [h] at hmem
  exact absurd hmem (Multiset.notMem_zero _)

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

/-- The two terms an equality constraint puts at the top. -/
theorem itemTerms_eq {υ : S.Srt} (u v : Val S α ι υ) :
    itemTerms lv (XItem.eq u v : XItem S α ι)
      = (Finset.univ.val : Multiset ι).map (fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))
        + (Finset.univ.val : Multiset ι).map (fun i => (⟨υ, Val.isubst lv v i⟩ : STerm S α)) := by
  simp [itemTerms, XItem.measVals, Multiset.bind, Multiset.join]

theorem itemTerms_neq {υ : S.Srt} (u v : Val S α ι υ) :
    itemTerms lv (XItem.neq u v : XItem S α ι)
      = (Finset.univ.val : Multiset ι).map (fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))
        + (Finset.univ.val : Multiset ι).map (fun i => (⟨υ, Val.isubst lv v i⟩ : STerm S α)) := by
  simp [itemTerms, XItem.measVals, Multiset.bind, Multiset.join]

open Classical in
/-- **Relate changes no term the measure reads.** The value of the constraint it opens is one the
system already knows and its instance is `R`-reduced — which is the thesis' own hypothesis on the
rule, `tλ` being in normal form — so the filter drops it, and the equation and the normalisation
condition it records carry no term at all. -/
theorem tMulti_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hnorm : ∀ i : ι, Normal R (Val.isubst lv t₀ i)) :
    tMulti R lv (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      = tMulti R lv Γ := by
  rw [tMulti_append]
  have hded : Multiset.filter (fun p => ¬ Normal R p.2)
      (itemTerms lv (XItem.ded X₀ t₀ : XItem S α ι)) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun p hp => ?_
    simp only [itemTerms, XItem.measVals, Multiset.coe_singleton, Multiset.singleton_bind,
      Multiset.mem_map] at hp
    obtain ⟨i, -, rfl⟩ := hp
    exact not_not_intro (hnorm i)
  have htail : tMulti R lv
      ([XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] : XSystem S α ι) = 0 := by
    rw [tMulti_cons, hded, Multiset.zero_add, tMulti_cons, tMulti_cons]
    simp [itemTerms, XItem.measVals, tMulti, valTerms]
  rw [htail, add_zero]

/-! ## A reduced assignment

The `Context` rules are the ones whose `λ'` is not `λ`: the values themselves reduce. What that does
to the first component is uniform — every term of `Σλ'` is a reduct of the corresponding term of
`Σλ`, so the component does not grow, whatever the system.
-/

section Assignment

variable {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}

open Classical in
/-- **The terms the measure reads depend on the assignment only at the variables the values
mention**, which is what a rule that *extends* the assignment at fresh variables needs: the
extension leaves the component where it was. -/
theorem tMulti_congr_lv {Γ : XSystem S α ι}
    (h : ∀ q ∈ Γ.flatMap XItem.measVals, Val.isubst lv' q.2 = Val.isubst lv q.2) :
    tMulti R lv' Γ = tMulti R lv Γ := by
  rw [tMulti, tMulti, valTerms, valTerms]
  refine congrArg _ (Multiset.bind_congr fun q hq => ?_)
  exact Multiset.map_congr rfl fun i _ => by rw [h q (by simpa using hq)]

open Classical in
/-- **A reduced assignment does not add a term the measure reads**, item by item. -/
theorem multiLe_itemTerms_of_lv
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    (it : XItem S α ι) :
    MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' it))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it)) := by
  rw [itemTerms, itemTerms]
  refine multiLe_bind_filter fun q _ => ?_
  refine multiLe_map_filter fun i _ => ?_
  refine ⟨Val.isubst lv' q.2 i, ?_, Term.self_mem_subterms _⟩
  exact Step.reflTransGen_subst_pointwise (fun υ y => hred υ y i) (q.2 i)

/-- **So it does not add one to the system either.** -/
theorem multiLe_tMulti_of_lv
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i)) :
    ∀ Γ : XSystem S α ι, MultiLe R (tMulti R lv' Γ) (tMulti R lv Γ)
  | [] => MultiLe.refl
  | it :: Γ => by
    classical
    rw [tMulti_cons, tMulti_cons]
    exact MultiLe.add (multiLe_itemTerms_of_lv hred it) (multiLe_tMulti_of_lv hred Γ)

open Classical in
/-- **The strict decrease at one value of one item the assignment reduces**: the value is one the
measure reads, and at one index its instance both moves and was reducible. -/
theorem multiLt_itemTerms_of_lv
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {it : XItem S α ι} {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it)
    (hwit : ∃ i : ι, Val.isubst lv' q.2 i ≠ Val.isubst lv q.2 i ∧
      ¬ Normal R (Val.isubst lv q.2 i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' it))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it)) := by
  obtain ⟨i₀, hne, hn⟩ := hwit
  have hbelow : ∀ (p : (τ : S.Srt) × Val S α ι τ) (i : ι),
      Below R (⟨p.1, Val.isubst lv' p.2 i⟩ : STerm S α) ⟨p.1, Val.isubst lv p.2 i⟩ :=
    fun p i => ⟨Val.isubst lv' p.2 i,
      Step.reflTransGen_subst_pointwise (fun υ y => hred υ y i) (p.2 i),
      Term.self_mem_subterms _⟩
  rw [itemTerms, itemTerms]
  refine multiLt_bind_filter (fun p _ => multiLe_map_filter fun i _ => hbelow p i)
    ⟨q, Multiset.mem_coe.mpr hq, multiLt_map_filter (fun i _ => hbelow q i) ?_⟩
  exact ⟨i₀, Finset.mem_val.mpr (Finset.mem_univ i₀), by simpa using hne, hn⟩

open Classical in
/-- **In particular at a constraint**, which is where a `Context` step is guessed. -/
theorem multiLt_itemTerms_ded_of_lv
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {X : α υ} {u : Val S α ι υ}
    (hwit : ∃ i : ι, Val.isubst lv' u i ≠ Val.isubst lv u i ∧ ¬ Normal R (Val.isubst lv u i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv' (XItem.ded X u : XItem S α ι)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv (XItem.ded X u : XItem S α ι))) :=
  multiLt_itemTerms_of_lv hred (q := ⟨υ, u⟩)
    (by rw [XItem.measVals]; exact List.mem_singleton.mpr rfl) hwit

open Classical in
/-- **So the system's terms strictly decrease** when one of its items' do. -/
theorem multiLt_tMulti_of_lv
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    (hstrict : MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' it))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it))) :
    MultiLt R (tMulti R lv' (Γ₁ ++ it :: Γ₂)) (tMulti R lv (Γ₁ ++ it :: Γ₂)) := by
  rw [tMulti_append, tMulti_append, tMulti_cons, tMulti_cons]
  exact multiLt_add_of_le_of_lt (multiLe_tMulti_of_lv hred Γ₁)
    (multiLt_add_of_lt_of_le hstrict (multiLe_tMulti_of_lv hred Γ₂))

open Classical in
/-- **The strict drop a `Context` step spends.** The assignment reduces everywhere, and at the
constraint the step was guessed from it moves a value that was reducible — which is what the step is
guessed from. -/
theorem multiLt_tMulti_context {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X₀ x₀ : α τ₀}
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    (hwit : ∃ i : ι, lv' τ₀ x₀ i ≠ lv τ₀ x₀ i ∧ ¬ Normal R (lv τ₀ x₀ i)) :
    MultiLt R (tMulti R lv' (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂))
      (tMulti R lv (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) :=
  multiLt_tMulti_of_lv hred (multiLt_itemTerms_ded_of_lv hred (by simpa using hwit))

end Assignment

/-! ## Narrowing

The one rule among those that record no equation whose first component *decreases*. Every term of
the system becomes a reduct of itself — that is `reflTransGen_of_replaces`, given that the redex
reduces to the rule's right-hand side under the assignment — and at the place the step was guessed
from, a proper reduct.

The step moves the assignment as well (`Procedure/Narrow.lean` builds the new one), so the two
movements are read together: a term of the new system under the new assignment is a reduct of the
corresponding term of the old system under the old one, the replacement and the assignment each
contributing a reduction. Taking the two assignments equal gives the statements back for a step
that leaves the assignment alone.
-/

section Narrowing

variable {ρ₀ : ElemRepl S α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}

open Classical in
/-- **A narrowed value's reducible terms are no more than the value's**, component by component:
what the replacement puts there is a reduct. -/
theorem multiLe_one_value
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} (u u' : Val S α ι υ) (hrep : ∀ i, SynReplaces ρ₀ (u i) (u' i)) :
    MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2)
        ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv' u' i⟩ : STerm S α)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))) := by
  refine multiLe_map_filter fun i _ => ?_
  exact ⟨Val.isubst lv' u' i, reflTransGen_of_replaces hkey hred hrep i,
    Term.self_mem_subterms _⟩

open Classical in
/-- **A narrowed item's reducible terms are no more than the item's**, term by term. -/
theorem multiLe_itemTerms_narrows
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {it jt : XItem S α ι} (h : XItem.Narrows ρ₀ it jt) :
    MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' jt))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it)) := by
  have hval : ∀ {υ : S.Srt} (u u' : Val S α ι υ), (∀ i, SynReplaces ρ₀ (u i) (u' i)) →
      MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2)
          ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv' u' i⟩ : STerm S α)))
        (Multiset.filter (fun p => ¬ Normal R p.2)
          ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))) :=
    fun u u' hrep => multiLe_one_value hkey hred u u' hrep
  cases h with
  | pub w => simp [itemTerms, XItem.measVals, MultiLe]
  | ded X hrep => simpa [itemTerms, XItem.measVals] using hval _ _ hrep
  | know M hrep => simpa [itemTerms, XItem.measVals] using hval _ _ hrep
  | eq hu hv =>
    rw [itemTerms_eq, itemTerms_eq, Multiset.filter_add, Multiset.filter_add]
    exact MultiLe.add (hval _ _ hu) (hval _ _ hv)
  | neq hu hv =>
    rw [itemTerms_neq, itemTerms_neq, Multiset.filter_add, Multiset.filter_add]
    exact MultiLe.add (hval _ _ hu) (hval _ _ hv)
  | eqn Zs M N => exact multiLe_itemTerms_of_lv hred _
  | norm u => exact multiLe_itemTerms_of_lv hred _
  | solFo x u => exact multiLe_itemTerms_of_lv hred _
  | solSo X M => exact multiLe_itemTerms_of_lv hred _

/-- **So the narrowed system's are no more than the system's.** -/
theorem multiLe_tMulti_narrows
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {Γ Γ'' : XSystem S α ι} (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') :
    MultiLe R (tMulti R lv' Γ'') (tMulti R lv Γ) := by
  induction hnar with
  | nil => exact multiLe_tMulti_of_lv hred []
  | cons hit _ ih =>
    rw [tMulti_cons, tMulti_cons]
    exact MultiLe.add (multiLe_itemTerms_narrows hkey hred hit) ih

/-- The normalisation conditions a `Narrowing` step records carry no term the measure reads. -/
@[simp] theorem tMulti_xNorms : tMulti R lv (xNorms (ι := ι) ρ₀) = 0 := by
  classical
  rw [tMulti, valTerms]
  have h : (xNorms (ι := ι) ρ₀).flatMap XItem.measVals = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨it, hit, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    exact absurd hq' (by simp [XItem.measVals])
  rw [h]
  simp

/-- **Narrowing does not add a term the measure reads.** -/
theorem tMulti_le_narrowing (hlv : compFo μ lv' = lv')
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {Γ Γ'' : XSystem S α ι} (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    {xs : List (Sigma α)} :
    MultiLe R (tMulti R lv' (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
      (tMulti R lv Γ) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv, tMulti_append,
    tMulti_xNorms, add_zero]
  exact multiLe_tMulti_narrows hkey hred hnar

open Classical in
/-- **The strict decrease at one value**: the replacement makes its instance a proper reduct at some
component, and that instance was reducible. -/
theorem multiLt_one_value
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {u u' : Val S α ι υ} (hrep : ∀ i, SynReplaces ρ₀ (u i) (u' i))
    (hwit : ∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧ ¬ Normal R (Val.isubst lv u i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv' u' i⟩ : STerm S α)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        ((Finset.univ.val : Multiset ι).map fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))) := by
  obtain ⟨i₀, hne, hn⟩ := hwit
  refine multiLt_map_filter (f := fun i => (⟨υ, Val.isubst lv u i⟩ : STerm S α))
    (g := fun i => (⟨υ, Val.isubst lv' u' i⟩ : STerm S α)) (fun i _ => ?_) ?_
  · exact ⟨Val.isubst lv' u' i, reflTransGen_of_replaces hkey hred hrep i,
      Term.self_mem_subterms _⟩
  · refine ⟨i₀, Finset.mem_val.mpr (Finset.mem_univ i₀), ?_, hn⟩
    simpa using hne

open Classical in
/-- The same for a constraint, which is where a `Narrowing` step is usually guessed. -/
theorem multiLt_itemTerms_ded
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {X : α υ} {u u' : Val S α ι υ} (hrep : ∀ i, SynReplaces ρ₀ (u i) (u' i))
    (hwit : ∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧ ¬ Normal R (Val.isubst lv u i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv' (XItem.ded X u' : XItem S α ι)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv (XItem.ded X u : XItem S α ι))) := by
  simpa [itemTerms, XItem.measVals] using multiLt_one_value hkey hred hrep hwit

open Classical in
/-- And for an environment rule. -/
theorem multiLt_itemTerms_know
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {M : Term S α υ} {u u' : Val S α ι υ} (hrep : ∀ i, SynReplaces ρ₀ (u i) (u' i))
    (hwit : ∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧ ¬ Normal R (Val.isubst lv u i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv' (XItem.know M u' : XItem S α ι)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv (XItem.know M u : XItem S α ι))) := by
  simpa [itemTerms, XItem.measVals] using multiLt_one_value hkey hred hrep hwit

open Classical in
/-- And for an equality constraint, whose *other* side only reduces. -/
theorem multiLt_itemTerms_eq
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {u u' v v' : Val S α ι υ} (hu : ∀ i, SynReplaces ρ₀ (u i) (u' i))
    (hv : ∀ i, SynReplaces ρ₀ (v i) (v' i))
    (hwit : (∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧
        ¬ Normal R (Val.isubst lv u i)) ∨
      ∃ i : ι, Val.isubst lv' v' i ≠ Val.isubst lv v i ∧ ¬ Normal R (Val.isubst lv v i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv' (XItem.eq u' v' : XItem S α ι)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv (XItem.eq u v : XItem S α ι))) := by
  rw [itemTerms_eq, itemTerms_eq, Multiset.filter_add, Multiset.filter_add]
  rcases hwit with hwit | hwit
  · exact multiLt_add_of_lt_of_le (multiLt_one_value hkey hred hu hwit)
      (multiLe_one_value hkey hred v v' hv)
  · exact multiLt_add_of_le_of_lt (multiLe_one_value hkey hred u u' hu)
      (multiLt_one_value hkey hred hv hwit)

open Classical in
/-- And for a disequality constraint. -/
theorem multiLt_itemTerms_neq
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {u u' v v' : Val S α ι υ} (hu : ∀ i, SynReplaces ρ₀ (u i) (u' i))
    (hv : ∀ i, SynReplaces ρ₀ (v i) (v' i))
    (hwit : (∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧
        ¬ Normal R (Val.isubst lv u i)) ∨
      ∃ i : ι, Val.isubst lv' v' i ≠ Val.isubst lv v i ∧ ¬ Normal R (Val.isubst lv v i)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv' (XItem.neq u' v' : XItem S α ι)))
      (Multiset.filter (fun p => ¬ Normal R p.2)
        (itemTerms lv (XItem.neq u v : XItem S α ι))) := by
  rw [itemTerms_neq, itemTerms_neq, Multiset.filter_add, Multiset.filter_add]
  rcases hwit with hwit | hwit
  · exact multiLt_add_of_lt_of_le (multiLt_one_value hkey hred hu hwit)
      (multiLe_one_value hkey hred v v' hv)
  · exact multiLt_add_of_le_of_lt (multiLe_one_value hkey hred u u' hu)
      (multiLt_one_value hkey hred hv hwit)

open Classical in
/-- **Narrowing decreases the first component**, the system split at the item the step was guessed
from: everything else is no greater, and there the terms strictly decrease. -/
theorem tMulti_lt_narrowing (hlv : compFo μ lv' = lv')
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {Γ₁ Γ₂ Γ₁'' Γ₂'' : XSystem S α ι} {it jt : XItem S α ι}
    (hnar₁ : List.Forall₂ (XItem.Narrows ρ₀) Γ₁ Γ₁'')
    (hnar₂ : List.Forall₂ (XItem.Narrows ρ₀) Γ₂ Γ₂'')
    (hstrict : MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' jt))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it)))
    {xs : List (Sigma α)} :
    MultiLt R (tMulti R lv' (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ₀) ++ xRecordsFo xs μ))
      (tMulti R lv (Γ₁ ++ it :: Γ₂)) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv, tMulti_append,
    tMulti_xNorms, add_zero, tMulti_append, tMulti_append, tMulti_cons, tMulti_cons]
  exact multiLt_add_of_le_of_lt (multiLe_tMulti_narrows hkey hred hnar₁)
    (multiLt_add_of_lt_of_le hstrict (multiLe_tMulti_narrows hkey hred hnar₂))

end Narrowing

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



/-- **And it does not raise the component when that value still reduces**: the terms `Imitate`
inserts are the arguments of the one it loses, so each is a *proper subterm* of it — strictly below
it for the thesis' order, and reducible only if it is. So the comparison needs no normality
hypothesis, which is what the thesis' own statement of the lemma says, its
"`f(t₁,…,tₙ)λ` est `𝓡`-réduit" being struck out. -/
theorem tMulti_le_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    MultiLe R (tMulti R lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
      (tMulti R lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) := by
  classical
  by_cases hnorm : ∀ j : ι,
      Normal R ((Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j)
  · exact Or.inl (tMulti_imitate hnorm)
  -- the arguments' instances are proper subterms of the value's
  have hsub : ∀ (i : Fin (S.arity f)) (j : ι),
      IsProperSubterm ((Val.isubst lv (ts i)) j)
        ((Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j) := by
    intro i j
    have hval : (Val.isubst lv (fun j => Term.app f hf fun i => ts i j : Val S α ι τ)) j
        = Term.app f hf fun i => (ts i j).subst fun υ y => lv υ y j := rfl
    rw [hval]
    exact IsProperSubterm.direct hf (fun k => (ts k j).subst fun υ y => lv υ y j) i
  have hsol : Multiset.filter (fun p => ¬ Normal R p.2)
      (itemTerms lv (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) : XItem S α ι))
      = 0 := by
    simp [itemTerms, XItem.measVals]
  have hLHS : tMulti R lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      = tMulti R lv Γ₁ + tMulti R lv Γ₂
        + tMulti R lv ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) : XSystem S α ι) := by
    rw [tMulti_xSubstSo, tMulti_append, tMulti_append, tMulti_cons, hsol, zero_add]
    exact add_right_comm _ _ _
  have hRHS : tMulti R lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      = tMulti R lv Γ₁ + tMulti R lv Γ₂
        + Multiset.filter (fun p => ¬ Normal R p.2)
          (itemTerms lv (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)) := by
    rw [tMulti_append, tMulti_cons, ← add_assoc]
    exact add_right_comm _ _ _
  -- the value's own reducible instances, which are what the step loses
  have hmemold : ∀ j : ι,
      ¬ Normal R ((Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j) →
      (⟨τ, (Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j⟩ : STerm S α)
        ∈ Multiset.filter (fun p => ¬ Normal R p.2)
          (itemTerms lv (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)) := by
    intro j hj
    simp [itemTerms, XItem.measVals, Multiset.mem_filter, hj]
  obtain ⟨j₀, hj₀⟩ := not_forall.mp hnorm
  refine Or.inr ⟨tMulti R lv Γ₁ + tMulti R lv Γ₂,
    tMulti R lv ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) : XSystem S α ι),
    Multiset.filter (fun p => ¬ Normal R p.2)
      (itemTerms lv (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)),
    fun hc => ?_, hLHS, hRHS, fun y hy => ?_⟩
  · exact absurd (hc ▸ hmemold j₀ hj₀) (Multiset.notMem_zero _)
  -- and each term it inserts is strictly below the one it lost, at the same index
  rw [tMulti, valTerms, Multiset.mem_filter, Multiset.mem_bind] at hy
  obtain ⟨⟨q, hq, hyq⟩, hynot⟩ := hy
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (Multiset.mem_coe.mp hq)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  obtain rfl : q = ⟨S.argSort f i, ts i⟩ := by simpa [XItem.measVals] using hqit
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hyq
  refine ⟨_, hmemold j fun hc => hynot ?_, Or.inr (hsub i j)⟩
  exact hc.of_isProperSubterm (hsub i j)

/-! ## The Context rules

They insert a block and leave the rest of the system alone, up to the unifier and the assignment.
The block carries only terms whose instances are `R`-reduced: the variables of the matched `lᵢ`,
which the step records as normalisation conditions, and — for `Context-1` — the rewrite rule's
right-hand side, which the subterm property puts inside one of them. So the first component does not
grow, the rest of the system being read under an assignment that only reduces.
-/

section Context

variable [Kinds S] {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ₀ : S.Srt} {l : Term S α τ₀}
  {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}

/-- The block `Context-1` inserts carries no term the measure reads. -/
theorem tMulti_block₁_eq_zero (d : Decomp l) {r : Term S α τ₀}
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv υ y i))
    (hr : ∀ i : ι, Normal R (r.subst fun υ y => lv υ y i)) :
    tMulti R lv (d.block₁ (ι := ι) Ys rcp rcp' r) = 0 := by
  refine tMulti_eq_zero_of_normal fun it hit q hq i => ?_
  rw [Decomp.block₁] at hit
  rcases List.mem_append.mp hit with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · rw [Decomp.constraints] at hj
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hj
      obtain rfl : q = ⟨q'.1, fun _ => q'.2⟩ := by simpa [XItem.measVals] using hq
      exact hys q' hq' i
    · rw [Decomp.norms] at hj
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp hj
      exact absurd hq (by simp [XItem.measVals])
  rcases List.mem_cons.mp hj with rfl | hj
  · obtain rfl : q = ⟨τ₀, fun _ => r⟩ := by simpa [XItem.measVals] using hq
    exact hr i
  · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
      simpa using hj
    exact absurd hq (by simp [XItem.measVals])

/-- And so does the block `Context-2` inserts, which derives no rule. -/
theorem tMulti_block₂_eq_zero (d : Decomp l) {ctx' : Term S (Hole S α) τ₀}
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv υ y i)) :
    tMulti R lv (d.block₂ (ι := ι) Ys rcp ctx') = 0 := by
  refine tMulti_eq_zero_of_normal fun it hit q hq i => ?_
  rw [Decomp.block₂] at hit
  rcases List.mem_append.mp hit with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · rw [Decomp.constraints] at hj
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hj
      obtain rfl : q = ⟨q'.1, fun _ => q'.2⟩ := by simpa [XItem.measVals] using hq
      exact hys q' hq' i
    · rw [Decomp.norms] at hj
      obtain ⟨q', -, rfl⟩ := List.mem_map.mp hj
      exact absurd hq (by simp [XItem.measVals])
  · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
      simpa using hj
    exact absurd hq (by simp [XItem.measVals])

/-- **Context-1 does not add a term the measure reads.** -/
theorem tMulti_le_context₁ (d : Decomp l) {r : Term S α τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i))
    (hr : ∀ i : ι, Normal R (r.subst fun υ y => lv' υ y i)) :
    MultiLe R (tMulti R lv' (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
      (tMulti R lv (Γ₁ ++ Γ₂)) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv', tMulti_append,
    tMulti_append, tMulti_block₁_eq_zero d hys hr, add_zero, tMulti_append]
  exact MultiLe.add (multiLe_tMulti_of_lv hred Γ₁) (multiLe_tMulti_of_lv hred Γ₂)

/-- **And neither does Context-2.** -/
theorem tMulti_le_context₂ (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i)) :
    MultiLe R (tMulti R lv' (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
      (tMulti R lv (Γ₁ ++ Γ₂)) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv', tMulti_append,
    tMulti_append, tMulti_block₂_eq_zero d hys, add_zero, tMulti_append]
  exact MultiLe.add (multiLe_tMulti_of_lv hred Γ₁) (multiLe_tMulti_of_lv hred Γ₂)

open Classical in
/-- **Context-1 lowers the first component** as soon as the assignment strictly reduces the system's
terms — which is what the step is guessed from, a redex inside the values disappearing. -/
theorem tMulti_lt_context₁ (d : Decomp l) {r : Term S α τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i))
    (hr : ∀ i : ι, Normal R (r.subst fun υ y => lv' υ y i))
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    MultiLt R (tMulti R lv' (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ)) (tMulti R lv (Γ₁ ++ Γ₂)) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv', tMulti_append,
    tMulti_append, tMulti_block₁_eq_zero d hys hr, add_zero, ← tMulti_append]
  exact hstrict

open Classical in
/-- **And so does Context-2.** -/
theorem tMulti_lt_context₂ (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i))
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    MultiLt R (tMulti R lv' (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ)) (tMulti R lv (Γ₁ ++ Γ₂)) := by
  rw [tMulti_append, tMulti_xRecordsFo, add_zero, tMulti_xSubstFo _ hlv', tMulti_append,
    tMulti_append, tMulti_block₂_eq_zero d hys, add_zero, ← tMulti_append]
  exact hstrict

end Context

end Reduce

/-! ## `Φ^S` along a step -/

section Image

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **And what a substituted item offers is the image of what it offered**: the recipes take `ρ` and
the values take `μ`, which is what `xFactsSubst₂` does to a fact. A parameter's recipe is untouched,
`ρ` fixing the parameters. -/
theorem fact_substFo_substSo {Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (_hpars : ∀ p ∈ xPars Δ, ρ p.1 p.2 = Term.var p.2) {it : XItem S α ι} (hit : it ∈ Δ)
    {q : XFact S α ι}
    (hq : XItem.fact Term.idSubst (dsubstVars S α ι)
      (XItem.substFo μ (XItem.substSo ρ it)) = some q) :
    ∃ p : XFact S α ι, XItem.fact Term.idSubst (dsubstVars S α ι) it = some p ∧
      q = ⟨p.1, (p.2.1).subst ρ, Val.isubst (diag μ) p.2.2⟩ := by
  cases it with
  | @know τ M t =>
    refine ⟨⟨τ, M, t⟩, by simp [XItem.fact], ?_⟩
    simpa [XItem.substSo, XItem.substFo, XItem.fact] using hq.symm
  | _ => exact absurd hq (by simp [XItem.substSo, XItem.substFo, XItem.fact])

/-- **And the equations it keeps**: an equation of the old system, read under the substitution of
the recipes, is one of the new system's as soon as the item it comes from is still there. -/
theorem eqn_mem_substs {Γ Δ E : XSystem S α ι} {ρ μ : Subst S α α}
    (h : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → (XItem.eqn Zs A B : XItem S α ι) ∈ Δ)
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo ρ Γ) :
    (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ (xSubstSo ρ Δ) ++ E := by
  obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
  exact List.mem_append_left _ (List.mem_map.mpr
    ⟨XItem.substSo ρ (XItem.eqn Zs A₁ B₁),
      List.mem_map.mpr ⟨_, h Zs υ A₁ B₁ hmem₁, rfl⟩, rfl⟩)

/-- **The identity substitutes nothing**, in either direction. -/
@[simp] theorem xSubstSo_id (Γ : XSystem S α ι) : xSubstSo Term.idSubst Γ = Γ := by
  rw [xSubstSo]
  refine List.map_congr_left (fun it _ => ?_) |>.trans (List.map_id _)
  cases it <;> simp [XItem.substSo, Term.subst_id]

section SubstFoFix

variable [DecidableEq (Sigma α)]

/-- **A substitution that fixes a value's variables fixes the value.** -/
theorem Val.isubst_diag_eq_self {μ : Subst S α α} {τ : S.Srt} {t : Val S α ι τ}
    (hfix : ∀ p ∈ Val.vars t, μ p.1 p.2 = Term.var p.2) :
    Val.isubst (diag μ) t = t := by
  funext i
  rw [isubst_diag_apply]
  exact Term.subst_eq_self_of_eq_var fun p hp =>
    hfix p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩)


/-- **And one that fixes an item's values fixes the item**: `substFo` reads the item nowhere
else. -/
theorem XItem.substFo_eq_self {μ : Subst S α α} {it : XItem S α ι}
    (hfix : ∀ p ∈ XItem.valVars it, μ p.1 p.2 = Term.var p.2) :
    XItem.substFo μ it = it := by
  cases it with
  | pub w => rfl
  | eqn Zs M N => rfl
  | solSo X M => rfl
  | ded X t => rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p hp)]
  | know M t => rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p hp)]
  | norm t => rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p hp)]
  | solFo x t => rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p hp)]
  | eq u v =>
    rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p (Or.inl hp)),
      Val.isubst_diag_eq_self (fun p hp => hfix p (Or.inr hp))]
  | neq u v =>
    rw [XItem.substFo, Val.isubst_diag_eq_self (fun p hp => hfix p (Or.inl hp)),
      Val.isubst_diag_eq_self (fun p hp => hfix p (Or.inr hp))]

/-- **And a unifier that fixes a system's values fixes the system** — which is the branch of
`lem:term_princ` the endgame runs in: a step whose unifier moves nothing the system has is a pure
insertion, so what it leaves is what it was given, item for item. -/
theorem xSubstFo_eq_self_of_fix {μ : Subst S α α} {Γ : XSystem S α ι}
    (hfix : ∀ p ∈ xValVars Γ, μ p.1 p.2 = Term.var p.2) : xSubstFo μ Γ = Γ := by
  rw [xSubstFo]
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  exact XItem.substFo_eq_self fun p hp => hfix p (Set.mem_biUnion hit hp)


/-- **And a whole system's.** This is what says a step whose unifier the system's variables
escape is a pure *insertion* — the reading `lem:term_princ`'s endgame needs of a `Context` step in
the branch where the fifth component has not dropped (finding 106). -/
theorem xSubstFo_eq_self {μ : Subst S α α} {Γ : XSystem S α ι}
    (hfix : ∀ p ∈ xValVars Γ, μ p.1 p.2 = Term.var p.2) : xSubstFo μ Γ = Γ := by
  rw [xSubstFo]
  refine (List.map_congr_left fun it hit => ?_).trans (List.map_id _)
  exact XItem.substFo_eq_self fun p hp => hfix p (Set.mem_biUnion hit hp)

end SubstFoFix

@[simp] theorem xSubstFo_id (Γ : XSystem S α ι) : xSubstFo Term.idSubst Γ = Γ := by
  rw [xSubstFo]
  exact List.map_congr_left (fun it _ => XItem.substFo_id it) |>.trans (List.map_id _)

/-- Membership survives replacing one item by another, for an item distinct from the one
replaced. -/
theorem mem_replace_of_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt kt : XItem S α ι}
    (h : kt ∈ Γ₁ ++ it :: Γ₂) (hne : kt ≠ it) : kt ∈ Γ₁ ++ jt :: Γ₂ := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append_left _ h'
  · exact List.mem_append_right _
      (List.mem_cons_of_mem _ ((List.mem_cons.mp h').resolve_left hne))

/-- And it survives dropping one, for an item distinct from it. -/
theorem mem_drop_of_ne {Γ₁ Γ₂ : XSystem S α ι} {it kt : XItem S α ι}
    (h : kt ∈ Γ₁ ++ it :: Γ₂) (hne : kt ≠ it) : kt ∈ Γ₁ ++ Γ₂ := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append_left _ h'
  · exact List.mem_append_right _ ((List.mem_cons.mp h').resolve_left hne)

/-- **`Coalesce` keeps the equations**, the constraint it resolves not being one. -/
theorem eqn_mem_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {ρ : Subst S α α} {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) := by
  have hsplit : ∀ jt : XItem S α ι, Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ jt :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ jt :: Γ₃ := by
    intro jt
    simp
  rw [hsplit, ← List.append_nil (xSubstSo ρ ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++
    XItem.solSo X₂ (Term.var X₁) :: Γ₃)), ← xSubstFo_id (xSubstSo ρ _)]
  rw [hsplit] at hmem
  exact eqn_mem_substs (fun _ _ _ _ h => mem_replace_of_ne h (by simp)) hmem

/-- **`Imitate` too**, the constraints it opens and the record it keeps not being equations. -/
theorem eqn_mem_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {M : Term S α τ} {ρ : Subst S α α}
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo ρ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X M :: Γ₂) := by
  rw [← List.append_nil (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
    XItem.solSo X M :: Γ₂)), ← xSubstFo_id (xSubstSo ρ _)]
  refine eqn_mem_substs (fun _ _ _ _ h => ?_) hmem
  refine List.mem_append.mpr ?_
  rcases List.mem_append.mp (mem_drop_of_ne h (by simp)) with h' | h'
  · exact Or.inl (List.mem_append_left _ h')
  · exact Or.inr (List.mem_cons_of_mem _ h')

/-- **`Project` too**, the constraint it resolves not being one. -/
theorem eqn_mem_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {M : Term S α τ} {ρ μ : Subst S α α} {xs : List (Sigma α)}
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo ρ (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstFo μ (xSubstSo ρ (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ :=
  eqn_mem_substs (fun _ _ _ _ h => mem_replace_of_ne h (by simp)) hmem

/-- **And `Constrain`**, the equality it solves not being an equation of `Ψ`. -/
theorem eqn_mem_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hmem : (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstSo Term.idSubst (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    (XItem.eqn Zs A B : XItem S α ι)
      ∈ xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ := by
  rw [show (Γ₁ ++ Γ₂ ++ [XItem.norm u] : XSystem S α ι)
      = xSubstSo Term.idSubst (Γ₁ ++ Γ₂ ++ [XItem.norm u]) from (xSubstSo_id _).symm]
  refine eqn_mem_substs (fun _ _ _ _ h => ?_) hmem
  exact List.mem_append_left _ (mem_drop_of_ne h (by simp))

end Image

section FactsStrat

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-- **So when the old system's rules are all totally stratified, `Φ^S` is `Φ`** and the inclusion
`lem:rfun` asks for says only that every rule of the new system is the image of one of the old.
That is the setting of Proposition 4.28 — along a standard derivation the second component of the
measure is zero — and it is what makes the third component's comparison per rule a membership
chase instead of a stratification argument. -/
theorem xFactsStrat_subset_of_totStratSys {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}
    (hstrat : XTotStratSys Γ)
    (himg : ∀ jt ∈ Γ', ∀ q : XFact S α ι,
      XItem.fact Term.idSubst (dsubstVars S α ι) jt = some q →
      ∃ it ∈ Γ, ∃ p : XFact S α ι,
        XItem.fact Term.idSubst (dsubstVars S α ι) it = some p ∧
          q = ⟨p.1, (p.2.1).subst ρ, Val.isubst (diag μ) p.2.2⟩) :
    xFactsStrat Γ' ⊆ xFactsSubst₂ ρ μ (xFactsStrat Γ) := by
  rintro q ⟨jt, hjt, -, hq⟩
  obtain ⟨it, hit, p, hp, rfl⟩ := himg jt hjt q hq
  exact ⟨p, ⟨it, hit, hstrat it hit, hp⟩, rfl⟩

/-- **The inclusion `lem:rfun` asks for, for a rule that substitutes and inserts.** The new system
is the old one's items — some of them replaced by items that offer no environment rule — read under
the two substitutions, followed by a block that offers none either. -/
theorem xFactsStrat_subset_substs {Γ Δ E : XSystem S α ι} {ρ μ : Subst S α α}
    (hstrat : XTotStratSys Γ) (hpars : ∀ p ∈ xPars Δ, ρ p.1 p.2 = Term.var p.2)
    (hΔ : ∀ it ∈ Δ, (∃ q : XFact S α ι,
      XItem.fact Term.idSubst (dsubstVars S α ι) it = some q) → it ∈ Γ)
    (hE : ∀ jt ∈ E, XItem.fact Term.idSubst (dsubstVars S α ι) jt = none) :
    xFactsStrat (xSubstFo μ (xSubstSo ρ Δ) ++ E) ⊆ xFactsSubst₂ ρ μ (xFactsStrat Γ) := by
  refine xFactsStrat_subset_of_totStratSys hstrat fun jt hjt q hq => ?_
  rcases List.mem_append.mp hjt with hjt' | hjt'
  · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hjt'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit₀
    obtain ⟨p, hp, hqp⟩ := fact_substFo_substSo hpars hit hq
    exact ⟨it, hΔ it hit ⟨p, hp⟩, p, hp, hqp⟩
  · rw [hE jt hjt'] at hq
    exact absurd hq (by simp)

/-- **And the same for the restricted frame**: a rule of the new system whose recipe needs at most
`k` parameters is the image of one whose own recipe needs at most `k`, because a record that leaves
the parameters alone can only *raise* what a recipe needs. -/
theorem xFactsBelow_subset_substs {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α} {k : ℕ}
    (hlev : XLevelsOk Γ Γ') (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hfacts : xFactsStrat Γ' ⊆ xFactsSubst₂ ρ μ (xFactsStrat Γ)) :
    xFactsBelow Γ' k ⊆ xFactsSubst₂ ρ μ (xFactsBelow Γ k) := by
  rintro q ⟨hq, hqk, -⟩
  obtain ⟨p, hp, rfl⟩ := hfacts hq
  refine ⟨p, ⟨hp, ?_, by simp⟩, rfl⟩
  refine le_trans (le_trans (maxpar_le_maxpar_subst hpars p.2.1) ?_) hqk
  exact le_of_eq (Finset.sup_congr rfl fun r _ => (hlev.1 r).symm)

/-- **The inclusion with the excused recipe kept inside the frame** (finding 76). `Φ^S` is by
definition the *totally stratified* rules, so a rule Proposition 4.28 excuses is not in the old
system's frame at all; and because this development **reconstructs** the frame from the system
where the thesis takes the image of a fixed subset of `Φ`, the rule the new system offers in its
place has to be kept out — not out of the *cut* by an arity side condition, but out of the
**frame**. Then the inclusion is immediate: a fact of the new system below the cut and away from
the image of the excused recipe has a preimage below the cut and away from the excused recipe
itself, and that preimage `XTotStratBut Γ e` stratifies. At `e = none` nothing is excused and this
is the plain inclusion. -/
theorem xFactsAway_subset_of_totStratBut [Kinds S] {Γ Γ' : XSystem S α ι}
    {ρ μ : Subst S α α} {k : ℕ} {e : Option ((τ : S.Srt) × Term S α τ)}
    (_hwf : XSysWF Γ) (hstrat : XTotStratBut Γ e)
    (hlev : XLevelsOk Γ Γ') (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (himg : ∀ jt ∈ Γ', ∀ q : XFact S α ι,
      XItem.fact Term.idSubst (dsubstVars S α ι) jt = some q →
      ∃ it ∈ Γ, ∃ p : XFact S α ι,
        XItem.fact Term.idSubst (dsubstVars S α ι) it = some p ∧
          q = ⟨p.1, (p.2.1).subst ρ, Val.isubst (diag μ) p.2.2⟩) :
    xFactsAway Γ' k (eSubst ρ e) ⊆ xFactsSubst₂ ρ μ (xFactsAway Γ k e) := by
  rintro q ⟨⟨jt, hjt, -, hfact⟩, hqk, hqe⟩
  obtain ⟨it, hit, p, hp, rfl⟩ := himg jt hjt q hfact
  have hpk : maxpar Γ p.2.1 ≤ k := by
    refine le_trans (le_trans (maxpar_le_maxpar_subst hpars p.2.1) ?_) hqk
    exact le_of_eq (Finset.sup_congr rfl fun r _ => (hlev.1 r).symm)
  have hpe : some (⟨p.1, p.2.1⟩ : (τ : S.Srt) × Term S α τ) ≠ e := by
    intro hc
    exact hqe (by simp [eSubst, ← hc])
  refine ⟨p, ⟨⟨it, hit, ?_, hp⟩, hpk, hpe⟩, rfl⟩
  cases it with
  | pub w => trivial
  | know M t =>
    refine hstrat _ hit fun hc => hpe ?_
    have hpeq : p = (⟨_, M, t⟩ : XFact S α ι) := by
      simpa [XItem.fact] using hp.symm
    rw [hpeq]
    exact hc
  | _ => exact absurd hp (by simp [XItem.fact])

/-- **And the inclusion a step that *publishes* a recipe needs** (findings 66 and 76). There the
old system has nothing excused — a `Context-1` step fires on a pre-resolved system, where
Proposition 4.28 holds in full — and it is the **new** frame that keeps one recipe out: the one the
step just published, which has no preimage. So `himg` is asked only of the items the new frame
still reads, and the rule the step added is exactly the one it is not asked of. -/
theorem xFactsAway_subset_of_totStratSys [Kinds S] {Γ Γ' : XSystem S α ι}
    {ρ μ : Subst S α α} {k : ℕ} {e : Option ((τ : S.Srt) × Term S α τ)}
    (hstrat : XTotStratSys Γ)
    (hlev : XLevelsOk Γ Γ') (hpars : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (himg : ∀ jt ∈ Γ', ∀ q : XFact S α ι,
      XItem.fact Term.idSubst (dsubstVars S α ι) jt = some q →
      some (⟨q.1, q.2.1⟩ : (τ : S.Srt) × Term S α τ) ≠ e →
      ∃ it ∈ Γ, ∃ p : XFact S α ι,
        XItem.fact Term.idSubst (dsubstVars S α ι) it = some p ∧
          q = ⟨p.1, (p.2.1).subst ρ, Val.isubst (diag μ) p.2.2⟩) :
    xFactsAway Γ' k e ⊆ xFactsSubst₂ ρ μ (xFactsBelow Γ k) := by
  rintro q ⟨⟨jt, hjt, -, hfact⟩, hqk, hqe⟩
  obtain ⟨it, hit, p, hp, rfl⟩ := himg jt hjt q hfact hqe
  have hpk : maxpar Γ p.2.1 ≤ k := by
    refine le_trans (le_trans (maxpar_le_maxpar_subst hpars p.2.1) ?_) hqk
    exact le_of_eq (Finset.sup_congr rfl fun r _ => (hlev.1 r).symm)
  exact ⟨p, ⟨⟨it, hit, hstrat it hit, hp⟩, hpk, by simp⟩, rfl⟩

/-- **`Coalesce`'s inclusion**: the constraint it resolves offers no environment rule, so the rules
of the new system are the old ones with the record applied to their recipes. -/
theorem xFactsStrat_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {ρ : Subst S α α}
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hpars : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)),
      ρ p.1 p.2 = Term.var p.2) :
    xFactsStrat (xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      ⊆ xFactsSubst₂ ρ Term.idSubst
        (xFactsStrat (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) := by
  have hbridge : ∀ Δ : XSystem S α ι,
      xSubstSo ρ Δ = xSubstFo Term.idSubst (xSubstSo ρ Δ) ++ ([] : XSystem S α ι) := by
    intro Δ
    rw [xSubstFo_id, List.append_nil]
  rw [hbridge]
  refine xFactsStrat_subset_substs hstrat hpars (fun it hit hfact => ?_) (by simp)
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_append_right _ (List.mem_cons_self ..)
  refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append_left _ h'
  rcases List.mem_cons.mp h' with rfl | h'
  · exact absurd hfact (by simp [XItem.fact])
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')

/-- **`Imitate`'s**: the constraints it opens and the record it keeps offer none either. -/
theorem xFactsStrat_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {M : Term S α τ} {ρ : Subst S α α}
    (hstrat : XTotStratSys
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hpars : ∀ p ∈ xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X M :: Γ₂), ρ p.1 p.2 = Term.var p.2) :
    xFactsStrat (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X M :: Γ₂))
      ⊆ xFactsSubst₂ ρ Term.idSubst
        (xFactsStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) := by
  have hbridge : ∀ Δ : XSystem S α ι,
      xSubstSo ρ Δ = xSubstFo Term.idSubst (xSubstSo ρ Δ) ++ ([] : XSystem S α ι) := by
    intro Δ
    rw [xSubstFo_id, List.append_nil]
  rw [hbridge]
  refine xFactsStrat_subset_substs hstrat hpars (fun it hit hfact => ?_) (by simp)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ h'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h'
      exact absurd hfact (by simp [XItem.fact])
  rcases List.mem_cons.mp h with rfl | h
  · exact absurd hfact (by simp [XItem.fact])
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **`Project`'s**: the constraint it resolves goes away and the records offer nothing. -/
theorem xFactsStrat_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {M : Term S α τ} {ρ μ : Subst S α α} {xs : List (Sigma α)}
    (hstrat : XTotStratSys
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hpars : ∀ p ∈ xPars (Γ₁ ++ XItem.solSo X M :: Γ₂), ρ p.1 p.2 = Term.var p.2) :
    xFactsStrat (xSubstFo μ (xSubstSo ρ (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ ρ μ
        (xFactsStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) := by
  refine xFactsStrat_subset_substs hstrat hpars (fun it hit hfact => ?_) (fun jt hjt => ?_)
  · rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ h
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd hfact (by simp [XItem.fact])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    simp [XItem.fact]

/-- **The same for a rule that substitutes and inserts**, on the cut and with one rule excused:
this is `xFactsStrat_subset_substs` read through `xFactsAway_subset_of_totStratBut`. -/
theorem xFactsAway_subset_substs_but [Kinds S] {Γ Δ E : XSystem S α ι} {ρ μ : Subst S α α}
    {k : ℕ} {e : Option ((τ : S.Srt) × Term S α τ)} (hwf : XSysWF Γ)
    (hstrat : XTotStratBut Γ e) (hlev : XLevelsOk Γ (xSubstFo μ (xSubstSo ρ Δ) ++ E))
    (hparsΓ : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hpars : ∀ p ∈ xPars Δ, ρ p.1 p.2 = Term.var p.2)
    (hΔ : ∀ it ∈ Δ, (∃ q : XFact S α ι,
      XItem.fact Term.idSubst (dsubstVars S α ι) it = some q) → it ∈ Γ)
    (hE : ∀ jt ∈ E, XItem.fact Term.idSubst (dsubstVars S α ι) jt = none) :
    xFactsAway (xSubstFo μ (xSubstSo ρ Δ) ++ E) k (eSubst ρ e)
      ⊆ xFactsSubst₂ ρ μ (xFactsAway Γ k e) := by
  refine xFactsAway_subset_of_totStratBut hwf hstrat hlev hparsΓ fun jt hjt q hq => ?_
  rcases List.mem_append.mp hjt with hjt' | hjt'
  · obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hjt'
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hit₀
    obtain ⟨p, hp, hqp⟩ := fact_substFo_substSo hpars hit hq
    exact ⟨it, hΔ it hit ⟨p, hp⟩, p, hp, hqp⟩
  · rw [hE jt hjt'] at hq
    exact absurd hq (by simp)

/-- **`Coalesce`'s inclusion on the cut**, with one rule excused. -/
theorem xFactsAway_coalesce_but [Kinds S] {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {ρ : Subst S α α} {k : ℕ} {e : Option ((υ : S.Srt) × Term S α υ)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hstrat : XTotStratBut (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) e)
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)),
      ρ p.1 p.2 = Term.var p.2)
    (hpars : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)),
      ρ p.1 p.2 = Term.var p.2) :
    xFactsAway
        (xSubstSo ρ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) k
        (eSubst ρ e)
      ⊆ xFactsSubst₂ ρ Term.idSubst
        (xFactsAway (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) k e) := by
  have hbridge : ∀ Δ : XSystem S α ι,
      xSubstSo ρ Δ = xSubstFo Term.idSubst (xSubstSo ρ Δ) ++ ([] : XSystem S α ι) := by
    intro Δ
    rw [xSubstFo_id, List.append_nil]
  rw [hbridge] at hlev ⊢
  refine xFactsAway_subset_substs_but hwf hstrat hlev hparsΓ hpars
    (fun it hit hfact => ?_) (by simp)
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ h
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_append_right _ (List.mem_cons_self ..)
  refine List.mem_append_right _ (List.mem_cons_of_mem _ ?_)
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append_left _ h'
  rcases List.mem_cons.mp h' with rfl | h'
  · exact absurd hfact (by simp [XItem.fact])
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')

/-- **`Imitate`'s**, the same way. -/
theorem xFactsAway_imitate_but [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {M : Term S α τ}
    {ρ : Subst S α α} {k : ℕ} {e : Option ((υ : S.Srt) × Term S α υ)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat : XTotStratBut
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e)
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X M :: Γ₂)))
    (hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      ρ p.1 p.2 = Term.var p.2)
    (hpars : ∀ p ∈ xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X M :: Γ₂), ρ p.1 p.2 = Term.var p.2) :
    xFactsAway (xSubstSo ρ (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X M :: Γ₂)) k (eSubst ρ e)
      ⊆ xFactsSubst₂ ρ Term.idSubst
        (xFactsAway (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) k e) := by
  have hbridge : ∀ Δ : XSystem S α ι,
      xSubstSo ρ Δ = xSubstFo Term.idSubst (xSubstSo ρ Δ) ++ ([] : XSystem S α ι) := by
    intro Δ
    rw [xSubstFo_id, List.append_nil]
  rw [hbridge] at hlev ⊢
  refine xFactsAway_subset_substs_but hwf hstrat hlev hparsΓ hpars
    (fun it hit hfact => ?_) (by simp)
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ h'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h'
      exact absurd hfact (by simp [XItem.fact])
  rcases List.mem_cons.mp h with rfl | h
  · exact absurd hfact (by simp [XItem.fact])
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **And `Project`'s**, where the unifier is applied as well. -/
theorem xFactsAway_project_but [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {M : Term S α τ} {ρ μ : Subst S α α} {xs : List (Sigma α)} {k : ℕ}
    {e : Option ((υ : S.Srt) × Term S α υ)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat : XTotStratBut
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) e)
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo ρ (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    (hparsΓ : ∀ p ∈ xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      ρ p.1 p.2 = Term.var p.2)
    (hpars : ∀ p ∈ xPars (Γ₁ ++ XItem.solSo X M :: Γ₂), ρ p.1 p.2 = Term.var p.2) :
    xFactsAway (xSubstFo μ (xSubstSo ρ (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) k
        (eSubst ρ e)
      ⊆ xFactsSubst₂ ρ μ
        (xFactsAway (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) k e) := by
  refine xFactsAway_subset_substs_but hwf hstrat hlev hparsΓ hpars
    (fun it hit hfact => ?_) (fun jt hjt => ?_)
  · rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ h
    rcases List.mem_cons.mp h with rfl | h
    · exact absurd hfact (by simp [XItem.fact])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    simp [XItem.fact]

/-- **And `Constrain`'s**: the equality it solves offers none, and neither does the normalisation
condition it records. -/
theorem xFactsStrat_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hstrat : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    xFactsStrat (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsStrat (Γ₁ ++ XItem.eq u v :: Γ₂)) := by
  rw [show (Γ₁ ++ Γ₂ ++ [XItem.norm u] : XSystem S α ι)
      = xSubstSo Term.idSubst (Γ₁ ++ Γ₂ ++ [XItem.norm u]) from (xSubstSo_id _).symm]
  refine xFactsStrat_subset_substs hstrat (by simp) (fun it hit hfact => ?_) (fun jt hjt => ?_)
  · rcases List.mem_append.mp hit with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_left _ h'
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')
    · rw [List.mem_singleton.mp h] at hfact
      exact absurd hfact (by simp [XItem.fact])
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    simp [XItem.fact]

/-- **And `Narrowing`'s**, on the restricted frame. The replacement rewrites the values, so a rule
whose value holds the redex is *not* the image of the rule it came from — the thesis' `Φ₀`, which
its `Φ₁` takes out by hand. Here the cut at `k` does it: a rule of `Φ₀` is totally stratified, so
it needs more parameters than Corollary 4.27 allows what the step leaves unresolved, and the
hypothesis `hk` is exactly that reading. Below the cut nothing is replaced, and the inclusion is
the one `lem:rfun` asks for. -/
theorem xFactsBelow_subset_narrowing {Γ Γ'' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {μ : Subst S α α} {xs : List (Sigma α)} {k : ℕ}
    (hstrat : XTotStratSys Γ) (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hk : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t →
      (∃ i : ι, (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ :
        (υ : S.Srt) × Term S α υ) ∈ (t i).subterms) → k < maxpar Γ M) :
    xFactsBelow (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) k
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsBelow Γ k) := by
  rintro q ⟨⟨jt, hjt, -, hfact⟩, hqk, -⟩
  rw [maxpar_congr_levels (xLevelsOk_narrowing hnar)] at hqk
  rcases List.mem_append.mp hjt with hjt' | hjt'
  · obtain ⟨it'', hit'', rfl⟩ := List.mem_map.mp hjt'
    rcases List.mem_append.mp hit'' with h | h
    · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar h
      -- below the cut the replacement found nothing, so the value is the one it was
      have key : ∀ {τ : S.Srt} (M : Term S α τ) (t t' : Val S α ι τ), XRule Γ M t →
          (∀ i, SynReplaces ρ₀ (t i) (t' i)) → maxpar Γ M ≤ k → t' = t := by
        intro τ M t t' hrule hr hle
        refine funext fun i => eq_of_synReplaces (hr i) fun hc => ?_
        have hlt := hk τ M t hrule ⟨i, hc⟩
        omega
      cases hnarrow with
      | @pub τ w =>
        exact absurd hfact (by simp [XItem.substFo, XItem.fact])
      | @know τ M t t' hr =>
        have hqe : q = ⟨τ, M, Val.isubst (diag μ) t'⟩ := by
          simpa [XItem.substFo, XItem.fact] using hfact.symm
        have hmax : maxpar Γ M ≤ k := by
          rw [hqe] at hqk
          simpa using hqk
        have ht : t' = t := key M t t' hit hr hmax
        refine ⟨⟨τ, M, t⟩, ⟨⟨_, hit, hstrat _ hit, by simp [XItem.fact]⟩, hmax, by simp⟩, ?_⟩
        rw [hqe, ht]
        simp
      | _ => exact absurd hfact (by simp [XItem.substFo, XItem.fact])
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
      exact absurd hfact (by simp [XItem.substFo, XItem.fact])
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hjt'
    exact absurd hfact (by simp [XItem.fact])

/-- **`Context-2`'s inclusion**: the block it inserts offers no environment rule — constraints,
normalisation conditions and the equation between the two readings of the decomposition — so the
rules of the new system are the old ones with the unifier applied to their values. `Context-1`'s is
the one that needs the excused form, its block carrying the rule the step derives (finding 76). -/
theorem xFactsStrat_context₂ [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hstrat : XTotStratSys (Γ₁ ++ Γ₂)) :
    xFactsStrat (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsStrat (Γ₁ ++ Γ₂)) := by
  rw [show (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂ : XSystem S α ι)
      = xSubstSo Term.idSubst (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) from (xSubstSo_id _).symm]
  refine xFactsStrat_subset_substs hstrat (by simp) (fun it hit hfact => ?_) (fun jt hjt => ?_)
  · rcases List.mem_append.mp hit with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      · -- no item of the block offers a rule
        rw [Decomp.block₂] at h
        rcases List.mem_append.mp h with hj | hj
        · rcases List.mem_append.mp hj with hj | hj
          · rw [Decomp.constraints] at hj
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
            exact absurd hfact (by simp [XItem.fact])
          · rw [Decomp.norms] at hj
            obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
            exact absurd hfact (by simp [XItem.fact])
        · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
            simpa using hj
          exact absurd hfact (by simp [XItem.fact])
    · exact List.mem_append_right _ h
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
    simp [XItem.fact]

/-- **`Context-1`'s inclusion, with the recipe it publishes kept out of the new frame** (finding
76): every *other* rule of the system it builds is an old one with the unifier applied to its
value. The published rule is the only item of the block that offers a rule at all, and `xFactsAway`
is precisely the frame that leaves it out — which is why the old system can be read with nothing
excused, as a pre-resolved system must be. -/
theorem xFactsAway_context₁ [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) {rcp rcp' : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)} {k : ℕ}
    (hstrat : XTotStratSys (Γ₁ ++ Γ₂))
    (hlev : XLevelsOk (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)) :
    xFactsAway (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) k
        (some (⟨τ₀, d.ctx.subst rcp'⟩ : (ν : S.Srt) × Term S α ν))
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsBelow (Γ₁ ++ Γ₂) k) := by
  refine xFactsAway_subset_of_totStratSys hstrat hlev (by simp) (fun jt hjt q hq hqe => ?_)
  rcases List.mem_append.mp hjt with hj | hj
  · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hj
    -- the preimage's own fact, the record being the identity on recipes
    have hq' : XItem.fact Term.idSubst (dsubstVars S α ι)
        (XItem.substFo μ (XItem.substSo Term.idSubst it)) = some q := by
      rwa [XItem.substSo_id]
    obtain ⟨p, hp, hqp⟩ := fact_substFo_substSo (ρ := Term.idSubst) (by simp) hit hq'
    refine ⟨it, ?_, p, hp, hqp⟩
    rcases List.mem_append.mp hit with h | h
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ h
      -- the block: only the rule it publishes offers a fact, and that one is excluded
      exfalso
      rw [Decomp.block₁] at h
      rcases List.mem_append.mp h with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · rw [Decomp.constraints] at hk
          obtain ⟨q', -, rfl⟩ := List.mem_map.mp hk
          exact absurd hp (by simp [XItem.fact])
        · rw [Decomp.norms] at hk
          obtain ⟨q', -, rfl⟩ := List.mem_map.mp hk
          exact absurd hp (by simp [XItem.fact])
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl
        · refine hqe ?_
          obtain rfl : p = (⟨τ₀, d.ctx.subst rcp',
              dsubst (dsubstVars S α ι) r⟩ : XFact S α ι) := by
            simpa [XItem.fact] using hp.symm
          rw [hqp]
          simp
        · exact absurd hp (by simp [XItem.fact])
    · exact List.mem_append_right _ h
  · obtain ⟨q', -, rfl⟩ := List.mem_map.mp hj
    exact absurd hq (by simp [XItem.fact])

end FactsStrat

/-! ## The witness a `Narrowing` step gives -/

section Witness

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {R : Rules S α}
  {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {ρ₀ : ElemRepl S α}

/-- **The witness of the strict decrease**: at the component where the redex occurs, what the step
leaves is a *different* term — a strict reduction cannot come back — and what it replaces was
reducible, there being a step out of it. So the hypothesis the strict comparisons ask for is read
off the one fact that `Narrowing` is guessed from: the redex occurs in the value. -/
theorem exists_wit_of_hasMatch (hsub : SubtermProperty R)
    (hkey : ∀ i : ι, Relation.TransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {υ : S.Srt} {u u' : Val S α ι υ} (hrep : ∀ i, SynReplaces ρ₀ (u i) (u' i)) {i₀ : ι}
    (hm : HasMatch (∅ : Rules S α) ρ₀ (u i₀)) :
    ∃ i : ι, Val.isubst lv' u' i ≠ Val.isubst lv u i ∧ ¬ Normal R (Val.isubst lv u i) := by
  have h1 : Relation.TransGen (Step R) (Val.isubst lv u i₀) (Val.isubst lv' u' i₀) :=
    transGen_of_replaces hkey hred hrep hm
  refine ⟨i₀, ne_of_transGen hsub h1, fun hn => ?_⟩
  obtain ⟨c, hstep, -⟩ := Relation.TransGen.head'_iff.mp h1
  exact absurd hstep (hn c)

/-- **The redex occurs in the value, read off a subterm.** `Narrowing` is guessed from a term of
the system whose instance reduces, and what the strict decrease asks for is that the step's
replacement fire in the value — which it does as soon as the term the replacement names is one of
the value's subterms. -/
theorem hasMatch_of_mem_subterms {E : Rules S α} {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms →
      ρ.Matches E q.2 → HasMatch E ρ t
  | _, .var x, q, hq, hm => by
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    obtain ⟨hτ, ts, heq, -⟩ := hm
    exact absurd heq (by simp)
  | _, .app f hf ts, q, hq, hm => by
    rw [Term.subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · obtain ⟨hτ, ws, heq, hconv⟩ := hm
      have heq' : (Term.app f hf ts : Term S α _) = Term.app ρ.head hτ ws := heq
      rw [heq']
      exact HasMatch.here hτ ws hconv
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      exact .inArg hf ts i (hasMatch_of_mem_subterms hi hm)

/-- **A replacement with something to replace puts its target's variables into the result.** The
descent stops at the first match on each branch, and there the target is what stands — so the
variables the replacement *introduces* are visibly there, which is how a step that marks a position
with a fresh variable knows the mark occurs. -/
theorem Replaces.subset_varFinset_of_hasMatch [DecidableEq (Sigma α)] {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} {C D : Term S α τ}, Replaces E ρ C D → HasMatch E ρ C →
      ρ.target.varFinset ⊆ D.varFinset := by
  intro τ C D h
  induction h with
  | var x => exact fun hm => absurd hm HasMatch.var_inv
  | @hit τ' t hτ hm =>
    intro _
    subst hτ
    exact subset_rfl
  | @miss τ' f hf ts us hnm hall ih =>
    intro hm
    rcases hm.app_inv with hc | ⟨i, hi⟩
    · exact absurd hc hnm
    · refine (ih i hi).trans ?_
      rw [Term.varFinset_app]
      exact Finset.subset_biUnion_of_mem (fun j => (us j).varFinset) (Finset.mem_univ i)

/-- And the replacement a term names matches that term. -/
theorem matches_self {E : Rules S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {r : Term S α (S.resSort f)} :
    (ElemRepl.mk f ws r).Matches E (Term.app f hf ws) :=
  ⟨hf, ws, rfl, fun _ => Relation.EqvGen.refl _⟩

open Classical in
/-- **The strict decrease at the item the step was guessed from, whatever kind of item it is.**
`Narrowing` is guessed from a term of the system, and §4.4 reads the decrease wherever that term
sits: in an environment rule, a constraint, an equality or a disequality. The witness is the
occurrence of the redex in the value (`HasMatch`), and the other values of the same item only
reduce. -/
theorem multiLt_itemTerms_narrows_mem [Fintype ι] (hsub : SubtermProperty R)
    (hkeyt : ∀ i : ι, Relation.TransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    {it jt : XItem S α ι} (hnar : XItem.Narrows ρ₀ it jt) {υ : S.Srt} {w : Val S α ι υ}
    (hq : (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) ∈ XItem.measVals it) {i₀ : ι}
    (hm : HasMatch (∅ : Rules S α) ρ₀ (w i₀)) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' jt))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it)) := by
  have hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ' y => lv' υ' y i)
      (ρ₀.target.subst fun υ' y => lv' υ' y i) := fun i => (hkeyt i).to_reflTransGen
  -- in each case the value the redex sits in is one of the item's, and `w` is it
  have hval : ∀ {ν : S.Srt} (u : Val S α ι ν),
      (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨ν, u⟩ → ∃ h : υ = ν, h ▸ w = u := by
    intro ν u heq
    obtain ⟨rfl, hh⟩ := Sigma.mk.injEq .. ▸ heq
    exact ⟨rfl, eq_of_heq hh⟩
  cases hnar with
  | pub x => exact absurd hq (by simp [XItem.measVals])
  | ded X hrep =>
    obtain ⟨rfl, rfl⟩ := hval _ (by simpa [XItem.measVals] using hq)
    exact multiLt_itemTerms_ded hkey hred hrep (exists_wit_of_hasMatch hsub hkeyt hred hrep hm)
  | know M hrep =>
    obtain ⟨rfl, rfl⟩ := hval _ (by simpa [XItem.measVals] using hq)
    exact multiLt_itemTerms_know hkey hred hrep (exists_wit_of_hasMatch hsub hkeyt hred hrep hm)
  | @eq ν u u' v v' hu hv =>
    rcases (by simpa [XItem.measVals] using hq :
        (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨ν, u⟩ ∨
          (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨ν, v⟩) with hc | hc
    · obtain ⟨rfl, rfl⟩ := hval _ hc
      exact multiLt_itemTerms_eq hkey hred hu hv
        (Or.inl (exists_wit_of_hasMatch hsub hkeyt hred hu hm))
    · obtain ⟨rfl, rfl⟩ := hval _ hc
      exact multiLt_itemTerms_eq hkey hred hu hv
        (Or.inr (exists_wit_of_hasMatch hsub hkeyt hred hv hm))
  | @neq ν u u' v v' hu hv =>
    rcases (by simpa [XItem.measVals] using hq :
        (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨ν, u⟩ ∨
          (⟨υ, w⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨ν, v⟩) with hc | hc
    · obtain ⟨rfl, rfl⟩ := hval _ hc
      exact multiLt_itemTerms_neq hkey hred hu hv
        (Or.inl (exists_wit_of_hasMatch hsub hkeyt hred hu hm))
    · obtain ⟨rfl, rfl⟩ := hval _ hc
      exact multiLt_itemTerms_neq hkey hred hu hv
        (Or.inr (exists_wit_of_hasMatch hsub hkeyt hred hv hm))
  | eqn Zs M N => exact absurd hq (by simp [XItem.measVals])
  | norm t => exact absurd hq (by simp [XItem.measVals])
  | solFo x t => exact absurd hq (by simp [XItem.measVals])
  | solSo X M => exact absurd hq (by simp [XItem.measVals])

end Witness

/-! ## The measure comparison, rule by rule

With the first component in hand and the other three read off the shared layer, a rule's comparison
is its own bookkeeping: that the levels agree, so that the same rules count as totally stratified on
both sides, that the equality constraints are as many, and that `lem:rfun` applies. These are the
pieces that reading does not depend on the rule.
-/

section Comparison

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- The identity substitution is absorbed by any assignment of recipes … -/
@[simp] theorem compSo_id (rc : Subst S α α) : compSo Term.idSubst rc = rc := rfl

/-- … and by any assignment of values. -/
@[simp] theorem compFo_id (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    compFo Term.idSubst lv = lv := rfl

/-! ### The rules that substitute and drop -/

/-- The fourth component is blind to what a `Narrowing` step does to the values. -/
theorem cCount_forall₂_narrows {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') : cCount Γ'' = cCount Γ := by
  induction hnar with
  | nil => rfl
  | @cons it jt Δ Δ'' hit _ ih =>
    rw [cCount, cCount, List.countP_cons, List.countP_cons]
    have h : XItem.isEq jt = XItem.isEq it := by cases hit <;> rfl
    rw [h]
    exact congrArg (fun n => n + _) ih

/-- The normalisation conditions a step records are not equality constraints. -/
@[simp] theorem cCount_xNorms {ρ₀ : ElemRepl S α} : cCount (xNorms (ι := ι) ρ₀) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  simp [XItem.isEq]

/-- The identity substitution changes no set of rules … -/
@[simp] theorem xFactsSubst₂_id (F : Set (XFact S α ι)) :
    xFactsSubst₂ Term.idSubst Term.idSubst F = F := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [Term.subst_id] using hp
  · intro hq
    exact ⟨q, hq, by simp [Term.subst_id]⟩

variable [DecidableEq (Sigma α)]

/-- Total stratification reads only the levels, so two systems with the same levels count the same
rules. -/
theorem xItem_totStratOk_congr {Γ Γ' : XSystem S α ι}
    (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hded : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q) (it : XItem S α ι) :
    XItem.TotStratOk Γ' it ↔ XItem.TotStratOk Γ it := by
  have hmaxpar : ∀ {τ : S.Srt} (M : Term S α τ), maxpar Γ' M = maxpar Γ M :=
    fun M => Finset.sup_congr rfl fun q _ => hpar q
  have hmaxar : ∀ {τ : S.Srt} (M : Term S α τ), maxar Γ' M = maxar Γ M :=
    fun M => Finset.sup_congr rfl fun q _ => hded q
  cases it with
  | know M t =>
    change XTotStrat Γ' M ↔ XTotStrat Γ M
    rw [XTotStrat, XTotStrat, hmaxpar, hmaxar]
  | _ => exact Iff.rfl

open Classical in
/-- So the second component is read on either system. -/
theorem sCount_congr {Γ Γ' : XSystem S α ι}
    (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hded : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q) :
    sCount Γ' = Γ'.countP fun it => !decide (XItem.TotStratOk Γ it) := by
  rw [sCount]
  refine List.countP_congr fun it _ => ?_
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
  exact not_congr (xItem_totStratOk_congr hpar hded it)

open Classical in
/-- **Replacing an item by one that is totally stratified does not raise the second component**, the
levels being the same on both sides. -/
theorem sCount_replace_le {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (hpar : ∀ q : Sigma α, parLevel (Γ₁ ++ jt :: Γ₂) q = parLevel (Γ₁ ++ it :: Γ₂) q)
    (hded : ∀ q : Sigma α, dedLevel (Γ₁ ++ jt :: Γ₂) q = dedLevel (Γ₁ ++ it :: Γ₂) q)
    (hjt : XItem.TotStratOk (Γ₁ ++ it :: Γ₂) jt) :
    sCount (Γ₁ ++ jt :: Γ₂) ≤ sCount (Γ₁ ++ it :: Γ₂) := by
  rw [sCount_congr hpar hded, sCount, List.countP_append, List.countP_append, List.countP_cons,
    List.countP_cons]
  have h0 : (if (!decide (XItem.TotStratOk (Γ₁ ++ it :: Γ₂) jt)) = true then 1 else 0) = 0 := by
    simp [hjt]
  omega

open Classical in
/-- **The second component does not grow** when the new system is the old one's items, a sublist of
them mapped by something that keeps the recipes, together with items whose stratification is free —
which is what every rule but `Context-1` does to the environment rules. -/
theorem sCount_le_append_map {Γ Δ E : XSystem S α ι} {f : XItem S α ι → XItem S α ι}
    (hsub : Δ.Sublist Γ)
    (hstrat : ∀ it ∈ Δ, XItem.TotStratOk Γ it → XItem.TotStratOk (Δ.map f ++ E) (f it))
    (hE : ∀ it ∈ E, XItem.TotStratOk (Δ.map f ++ E) it) :
    sCount (Δ.map f ++ E) ≤ sCount Γ := by
  rw [sCount, List.countP_append]
  have hE0 : E.countP (fun it => !decide (XItem.TotStratOk (Δ.map f ++ E) it)) = 0 := by
    refine List.countP_eq_zero.mpr fun it hit => ?_
    simp [hE it hit]
  rw [hE0, Nat.add_zero, List.countP_map]
  refine le_trans (List.countP_mono_left fun it hit hne => ?_) hsub.countP_le
  simp only [Function.comp_apply, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not] at hne ⊢
  exact fun hc => hne (hstrat it hit hc)

/-- On a system all of whose environment rules are totally stratified, every rule is in `Φ^S`. -/
theorem mem_xFactsStrat_of_totStratSys {Γ : XSystem S α ι} (h : XTotStratSys Γ)
    {it : XItem S α ι} (hit : it ∈ Γ) {q : XFact S α ι}
    (hq : XItem.fact Term.idSubst (dsubstVars S α ι) it = some q) : q ∈ xFactsStrat Γ :=
  ⟨it, hit, h it hit, hq⟩

variable [Kinds S] {R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} [Fintype ι]

/-- **Discard does not raise the measure**: it drops the value of the rule it removes, records an
equation in its place, and moves nothing else — not the levels, so the same rules count as totally
stratified, not the equality constraints, and not the quadruples, by `lem:rfun` with an identity
record. -/
theorem measLe_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (hfin : RFinite (Γ₁ ++ XItem.know M t :: Γ₂) rc lv)
    (hfin' : RFinite (Γ₁ ++ XItem.eqn [] N M :: Γ₂) rc lv) :
    MeasLe R (measOf R rc lv (Γ₁ ++ XItem.eqn [] N M :: Γ₂))
      (measOf R rc lv (Γ₁ ++ XItem.know M t :: Γ₂)) := by
  classical
  set Γ := Γ₁ ++ XItem.know M t :: Γ₂ with hΓ
  set Γ' := Γ₁ ++ (XItem.eqn [] N M : XItem S α ι) :: Γ₂ with hΓ'
  -- the two systems bind the same variables at the same places
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
    (it' := (XItem.eqn [] N M : XItem S α ι)) rfl rfl
  have hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q :=
    fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ h => h.1) hf) q
  have hded : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q := fun q => dedLevel_forall₂ hf q
  refine measLe_of_components ?_ ?_ ?_ ?_
  · exact MultiLe.of_le tMulti_le_discard
  · -- the rules that are not totally stratified: one fewer rule, the same levels
    exact sCount_replace_le hpar hded trivial
  · -- the quadruples, by `lem:rfun` with the identity record
    refine rFun_le_of_step (ρ := Term.idSubst) (μ := Term.idSubst) ?_ hfin hfin' rfl rfl ?_ ?_
    · exact xLevelsOk_discard
    · rw [xFactsSubst₂_id]
      rintro q ⟨it, hit, hstrat, hfact⟩
      refine ⟨it, ?_, (xItem_totStratOk_congr hpar hded it).mp hstrat, hfact⟩
      rcases List.mem_append.mp hit with hj | hj
      · exact List.mem_append_left _ hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd hfact (by simp [XItem.fact])
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    · intro Zs υ A B hmem
      rw [xSubstSo_id, hΓ] at hmem
      rcases List.mem_append.mp hmem with hj | hj
      · exact List.mem_append_left _ hj
      rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  · -- and the equality constraints are as many
    exact le_of_eq (cCount_replace rfl)

/-- **Constrain lowers the measure**: it solves an equality constraint, so the fourth component
drops, while the first three do not grow — the unifier being absorbed by the assignment, and both
systems having all their environment rules totally stratified. -/
theorem measLt_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} (hlv : compFo μ lv = lv)
    (hfin : RFinite (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hstrat' : XTotStratSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hfacts : xFactsStrat (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsStrat (Γ₁ ++ XItem.eq u v :: Γ₂)))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo Term.idSubst (Γ₁ ++ XItem.eq u v :: Γ₂) →
      (XItem.eqn Zs A B : XItem S α ι)
        ∈ xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) :
    MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
      (measOf R rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) := by
  refine measLt_of_le_of_lt_c (MultiLe.of_le (tMulti_le_constrain hlv)) ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_le_of_step xLevelsOk_constrain hfin hfin' rfl hlv hfacts heqns
  · -- one equality constraint fewer
    rw [measOf, measOf]
    change cCount (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      < cCount (Γ₁ ++ (XItem.eq u v : XItem S α ι) :: Γ₂)
    have h1 : cCount ([XItem.norm u] : XSystem S α ι) = 0 := by simp [cCount, XItem.isEq]
    have h2 : cCount (Γ₁ ++ (XItem.eq u v : XItem S α ι) :: Γ₂)
        = cCount Γ₁ + (1 + cCount Γ₂) := by
      simp only [cCount, List.countP_append, List.countP_cons, XItem.isEq, ite_true]
      omega
    rw [cCount_append, cCount_xRecordsFo, Nat.add_zero, cCount_xSubstFo, cCount_append,
      cCount_append, h1, h2]
    omega

/-- **Coalesce does not raise the measure**: it loses the value of the constraint it resolves and
substitutes recipes, which no component but the first reads. -/
theorem measLe_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hfin : RFinite (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) rc lv)
    (hfin' : RFinite (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hstrat' : XTotStratSys (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hrc : compSo (oneSubst X₂ (Term.var X₁)) rc = rc)
    (hfacts : xFactsStrat (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      ⊆ xFactsSubst₂ (oneSubst X₂ (Term.var X₁)) Term.idSubst
        (xFactsStrat (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) →
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) :
    MeasLe R (measOf R rc lv (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
      (measOf R rc lv (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) := by
  have hsplit : ∀ jt : XItem S α ι, Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ jt :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ jt :: Γ₃ := by
    intro jt
    simp
  refine measLe_of_components (MultiLe.of_le tMulti_le_coalesce) ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_le_of_step hlev hfin hfin' hrc rfl hfacts heqns
  · rw [measOf, measOf]
    change cCount (xSubstSo (oneSubst X₂ (Term.var X₁)) _) ≤ cCount _
    rw [cCount_xSubstSo, hsplit, hsplit]
    exact le_of_eq (cCount_replace rfl)

/-- **Imitate does not raise it either**: it changes no term when the value it resolves is
`R`-reduced, and loses that value for its arguments when it is not. -/
theorem measLe_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat' : XTotStratSys (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hrc : compSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) rc = rc)
    (hfacts : xFactsStrat (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      ⊆ xFactsSubst₂ (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Term.idSubst
        (xFactsStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι)
          ∈ xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) →
      (XItem.eqn Zs A B : XItem S α ι)
        ∈ xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) :
    MeasLe R (measOf R rc lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
      (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) := by
  refine measLe_of_components tMulti_le_imitate ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_le_of_step hlev hfin hfin' hrc rfl hfacts heqns
  · rw [measOf, measOf]
    change cCount (xSubstSo _ _)
      ≤ cCount (Γ₁ ++ (XItem.ded X fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    have hofFn : cCount ((List.ofFn fun i => XItem.ded (Xs i) (ts i)) : XSystem S α ι) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      simp [XItem.isEq]
    rw [cCount_xSubstSo, cCount_append, cCount_append, hofFn,
      cCount_cons_of_not_isEq
        (it := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) (by simp [XItem.isEq]),
      cCount_append, cCount_cons_of_not_isEq
        (it := XItem.ded X fun j => Term.app f hf fun i => ts i j) (by simp [XItem.isEq])]
    omega

/-- **Project does not raise the measure**: it loses the value of the constraint it resolves,
records a recipe for it, and unifies — and the assignment absorbs the unifier. -/
theorem measLe_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)} (hlv : compFo μ lv = lv)
    (hrc : compSo (oneSubst X M) rc = rc)
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat' : XTotStratSys (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    (hfacts : xFactsStrat (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ (oneSubst X M) μ
        (xFactsStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo (oneSubst X M)
          (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) →
      (XItem.eqn Zs A B : XItem S α ι)
        ∈ xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ) :
    MeasLe R (measOf R rc lv (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ))
      (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) := by
  refine measLe_of_components (MultiLe.of_le (tMulti_le_project hlv)) ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_le_of_step hlev hfin hfin' hrc hlv hfacts heqns
  · rw [measOf, measOf]
    change cCount (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ)
      ≤ cCount (Γ₁ ++ (XItem.ded X fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    rw [cCount_append, cCount_xRecordsFo, Nat.add_zero, cCount_xSubstFo, cCount_xSubstSo,
      cCount_append, cCount_cons_of_not_isEq (it := XItem.solSo X M) (by simp [XItem.isEq]),
      cCount_append, cCount_cons_of_not_isEq
        (it := XItem.ded X fun j => Term.app f hf fun i => ts i j) (by simp [XItem.isEq])]

/-- **Narrowing does not raise the measure** … -/
theorem measLe_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} (hlv : compFo μ lv = lv)
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv υ y i)
      (ρ₀.target.subst fun υ y => lv υ y i))
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hfin : RFinite Γ rc lv)
    (hfin' : RFinite (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys Γ)
    (hstrat' : XTotStratSys (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (hfacts : xFactsStrat (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ)
      ⊆ xFactsSubst₂ Term.idSubst μ (xFactsStrat Γ))
    (heqns : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstSo Term.idSubst Γ →
      (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) :
    MeasLe R (measOf R rc lv (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
      (measOf R rc lv Γ) := by
  refine measLe_of_components (tMulti_le_narrowing hlv hkey (fun _ _ _ => .refl) hnar) ?_ ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_le_of_step (xLevelsOk_narrowing hnar) hfin hfin' rfl hlv hfacts heqns
  · rw [measOf, measOf]
    change cCount (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) ≤ cCount Γ
    rw [cCount_append, cCount_xRecordsFo, Nat.add_zero, cCount_xSubstFo, cCount_append,
      cCount_xNorms, Nat.add_zero, cCount_forall₂_narrows hnar]

open Classical in
/-- **And it lowers it** where the step was guessed from, the first component deciding — which is
why the moved assignment costs nothing here: the other three components never have to be compared,
and the first one reads the two movements together. -/
theorem measLt_narrowing {ρ₀ : ElemRepl S α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Γ₁ Γ₂ Γ₁'' Γ₂'' : XSystem S α ι}
    {it jt : XItem S α ι} {μ : Subst S α α} {xs : List (Sigma α)} (hlv : compFo μ lv' = lv')
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ₀.head rfl ρ₀.args).subst fun υ y => lv' υ y i)
      (ρ₀.target.subst fun υ y => lv' υ y i))
    (hred : ∀ (υ : S.Srt) (y : α υ) (i : ι),
      Relation.ReflTransGen (Step R) (lv υ y i) (lv' υ y i))
    (hnar₁ : List.Forall₂ (XItem.Narrows ρ₀) Γ₁ Γ₁'')
    (hnar₂ : List.Forall₂ (XItem.Narrows ρ₀) Γ₂ Γ₂'')
    (hstrict : MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv' jt))
      (Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it))) :
    MeasLt R (measOf R rc lv'
        (xSubstFo μ ((Γ₁'' ++ jt :: Γ₂'') ++ xNorms ρ₀) ++ xRecordsFo xs μ))
      (measOf R rc lv (Γ₁ ++ it :: Γ₂)) :=
  measLt_of_t (tMulti_lt_narrowing hlv hkey hred hnar₁ hnar₂ hstrict)

/-! ### The rules that record an equation -/

open Classical in
/-- **Relate lowers the measure**: it retires one of the quadruples the equations owed, and changes
nothing the first, second or fourth component reads — the value of the constraint it opens having an
`R`-reduced instance. -/
theorem measLt_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} {rc' : Subst S α α}
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv t₀ i))
    (hfin : RFinite Γ rc lv)
    (hfin' : RFinite (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv)
    (hstrat : XTotStratSys Γ)
    (hstrat' : XTotStratSys (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]))
    (hle : ∀ q : SVal S α ι,
      rSet (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv q.2
        ⊆ rSet Γ rc lv q.2)
    (q₀ : SVal S α ι)
    (hlt : (rSet (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
        rc' lv q₀.2).ncard < (rSet Γ rc lv q₀.2).ncard) :
    MeasLt R (measOf R rc' lv
        (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
      (measOf R rc lv Γ) := by
  refine measLt_of_le_of_lt_r (Or.inl (tMulti_relate hnorm)) ?_ ?_
  · rw [measOf, measOf, sCount_eq_zero_of_totStratSys hstrat,
      sCount_eq_zero_of_totStratSys hstrat']
  · exact rFun_lt_of_subset_of_lt hfin hfin' hle q₀ hlt

/-- **Context-1 lowers the measure**, the first component deciding. -/
theorem measLt_context₁ {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {rc' μ : Subst S α α} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {r : Term S α τ₀}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {Γ₁ Γ₂ : XSystem S α ι} {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i))
    (hr : ∀ i : ι, Normal R (r.subst fun υ y => lv' υ y i))
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    MeasLt R (measOf R rc' lv' (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ)) (measOf R rc lv (Γ₁ ++ Γ₂)) :=
  measLt_of_t (tMulti_lt_context₁ d hlv' hys hr hstrict)

/-- **And so does Context-2.** -/
theorem measLt_context₂ {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {rc' μ : Subst S α α} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {ctx' : Term S (Hole S α) τ₀}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {Γ₁ Γ₂ : XSystem S α ι} {xs : List (Sigma α)} (hlv' : compFo μ lv' = lv')
    (hys : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun υ y => lv' υ y i))
    (hstrict : MultiLt R (tMulti R lv' (Γ₁ ++ Γ₂)) (tMulti R lv (Γ₁ ++ Γ₂))) :
    MeasLt R (measOf R rc' lv' (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ)) (measOf R rc lv (Γ₁ ++ Γ₂)) :=
  measLt_of_t (tMulti_lt_context₂ d hlv' hys hstrict)

end Comparison


end Procedure
