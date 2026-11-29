import Preliminaires.Size
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# The dag of a term

The thesis measures a configuration by "le nombre de sous-termes distincts dans l'ensemble des
expressions de la configuration (codage des termes avec partage)": terms are shared, so the size
counts *distinct* subterms, the nodes of a dag. That reading is used in three places far apart —
§3.5's resource bounds, §4.5's first and fourth components, and §2.2's unification algorithm, whose
most general unifier puts at a variable a term every node of which is an *instance* of a node of the
problem — so the notion sits here, upstream of all three, rather than with the first of them.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- A finite union of finite sets is no larger than the sum of their sizes. -/
theorem ncard_biUnion_le {ι : Type*} {β : Type*} (F : Finset ι) (g : ι → Set β)
    (_hg : ∀ i, (g i).Finite) :
    (⋃ i ∈ (F : Set ι), g i).ncard ≤ ∑ i ∈ F, (g i).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

namespace Term

/-- The subterms of a term, sort included: the nodes of its dag. -/
def subterms : ∀ {τ : S.Srt}, Term S α τ → Set ((υ : S.Srt) × Term S α υ)
  | τ, .var x => {⟨τ, .var x⟩}
  | τ, .app f hf ts => insert ⟨τ, .app f hf ts⟩ (⋃ i, (ts i).subterms)

@[simp] theorem subterms_var {τ : S.Srt} (x : α τ) :
    (Term.var x : Term S α τ).subterms = {⟨τ, Term.var x⟩} := rfl

@[simp] theorem subterms_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    (Term.app f hf ts).subterms = insert ⟨τ, Term.app f hf ts⟩ (⋃ i, (ts i).subterms) := rfl

/-- **A symbol of a subterm is a symbol of the term.** -/
theorem occurs_of_mem_subterms {g : S.Op} : ∀ {τ : S.Srt} {t : Term S α τ} {υ : S.Srt}
    {u : Term S α υ}, (⟨υ, u⟩ : (ν : S.Srt) × Term S α ν) ∈ t.subterms → Occurs g u →
    Occurs g t
  | _, .var x, _, u, hu, hg => by
    rw [Term.subterms_var, Set.mem_singleton_iff] at hu
    obtain ⟨rfl, hx⟩ := Sigma.mk.injEq .. ▸ hu
    cases eq_of_heq hx
    exact hg
  | _, .app f hf ts, _, u, hu, hg => by
    rw [Term.subterms_app, Set.mem_insert_iff] at hu
    rcases hu with hu | hu
    · obtain ⟨rfl, hx⟩ := Sigma.mk.injEq .. ▸ hu
      cases eq_of_heq hx
      exact hg
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
      exact Occurs.arg ts i (occurs_of_mem_subterms hi hg)

theorem self_mem_subterms {τ : S.Srt} (t : Term S α τ) :
    (⟨τ, t⟩ : (υ : S.Srt) × Term S α υ) ∈ t.subterms := by
  cases t with
  | var x => rfl
  | app f hf ts => exact Set.mem_insert _ _

theorem subterms_finite {τ : S.Srt} (t : Term S α τ) : t.subterms.Finite := by
  induction t with
  | var x => exact Set.finite_singleton _
  | app f hf ts ih => exact (Set.finite_iUnion fun i => ih i).insert _

/-- The dag of a node of a dag is part of it. -/
theorem subterms_subset {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ t.subterms) : q.2.subterms ⊆ t.subterms := by
  induction t with
  | var x =>
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact subset_rfl
  | app f hf ts ih =>
    rcases hq with rfl | hq
    · exact subset_rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      intro r hr
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi hr⟩)

/-- Substituting maps the dag of a term into the dag of the term with every node substituted,
together with the dags of the values put at its variables. -/
theorem subterms_subst [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α α) :
    (t.subst σ).subterms ⊆
      (fun p : (υ : S.Srt) × Term S α υ => (⟨p.1, p.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)) ''
          t.subterms ∪ ⋃ p ∈ (t.varFinset : Set (Sigma α)), (σ p.1 p.2).subterms := by
  induction t with
  | var x =>
    intro q hq
    refine Or.inr ?_
    rw [Set.mem_iUnion₂]
    exact ⟨⟨_, x⟩, by simp, hq⟩
  | app f hf ts ih =>
    intro q hq
    rw [Term.subst_app, subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · exact Or.inl ⟨⟨_, Term.app f hf ts⟩, self_mem_subterms _, by simp [Term.subst_app]⟩
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      rcases ih i hi with hc | hc
      · obtain ⟨p, hp, rfl⟩ := hc
        exact Or.inl ⟨p, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hp⟩), rfl⟩
      · rw [Set.mem_iUnion₂] at hc
        obtain ⟨p, hp, hq⟩ := hc
        refine Or.inr (Set.mem_biUnion ?_ hq)
        simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        exact ⟨i, by simpa using hp⟩

/-- **A node's instance is a node of the instance**: this is the thesis' `st(t)σ ⊆ st(tσ)`. -/
theorem mem_subterms_subst (σ : Subst S α α) :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms →
      (⟨q.1, q.2.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∈ (t.subst σ).subterms
  | _, .var x, q, hq => by
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact self_mem_subterms _
  | _, .app f hf ts, q, hq => by
    rcases hq with rfl | hq
    · rw [Term.subst_app]
      exact self_mem_subterms _
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      rw [Term.subst_app, subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, mem_subterms_subst σ hi⟩)

/-- **The dag of a substituted term** is no larger than the dag of the term plus the dags of
the values substituted into it: with sharing, substitution does not multiply. -/
theorem ncard_subterms_subst [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α α) :
    (t.subst σ).subterms.ncard ≤
      t.subterms.ncard + ∑ p ∈ t.varFinset, (σ p.1 p.2).subterms.ncard := by
  classical
  have hfin₁ : ((fun p : (υ : S.Srt) × Term S α υ =>
      (⟨p.1, p.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)) '' t.subterms).Finite :=
    (subterms_finite t).image _
  have hfin₂ : (⋃ p ∈ (t.varFinset : Set (Sigma α)), (σ p.1 p.2).subterms).Finite :=
    t.varFinset.finite_toSet.biUnion fun p _ => subterms_finite _
  refine le_trans (Set.ncard_le_ncard (subterms_subst t σ) (hfin₁.union hfin₂)) ?_
  refine le_trans (Set.ncard_union_le _ _) (Nat.add_le_add ?_ ?_)
  · exact Set.ncard_image_le (subterms_finite t)
  · exact ncard_biUnion_le _ _ fun p => subterms_finite _

/-! ### Size and the dag -/

/-- A subterm is no larger than the term. -/
theorem size_le_of_mem_subterms :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ},
      q ∈ t.subterms → q.2.size ≤ t.size
  | _, .var x, q, hq => by
    rw [Term.subterms_var, Set.mem_singleton_iff] at hq
    rw [hq]
  | _, .app f hf ts, q, hq => by
    rw [Term.subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · exact le_rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      have h1 : q.2.size ≤ (ts i).size := Term.size_le_of_mem_subterms hi
      have h2 : (ts i).size ≤ ∑ j, (ts j).size :=
        Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [Term.size_app]
      omega

/-! ### The dag and the variables -/

section Vars

variable [DecidableEq (Sigma α)]

theorem varFinset_subset_of_mem_subterms {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ t.subterms) : q.2.varFinset ⊆ t.varFinset := by
  induction t with
  | var x =>
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact subset_rfl
  | app f hf ts ih =>
    rcases hq with rfl | hq
    · exact subset_rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      refine (ih i hi).trans ?_
      rw [Term.varFinset_app]
      exact Finset.subset_biUnion_of_mem (fun j => (ts j).varFinset) (Finset.mem_univ i)

theorem var_mem_subterms {τ υ : S.Srt} {t : Term S α τ} {y : α υ}
    (hy : (⟨υ, y⟩ : Sigma α) ∈ t.varFinset) :
    (⟨υ, Term.var y⟩ : (ν : S.Srt) × Term S α ν) ∈ t.subterms := by
  induction t with
  | var x =>
    rw [Term.varFinset_var, Finset.mem_singleton] at hy
    obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hy
    obtain rfl := eq_of_heq hq
    exact rfl
  | app f hf ts ih =>
    rw [Term.varFinset_app, Finset.mem_biUnion] at hy
    obtain ⟨i, -, hi⟩ := hy
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi⟩)

end Vars

end Term

end Preliminaires
