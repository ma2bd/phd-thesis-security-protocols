import Procedure.Fresh

/-!
# The readings an enumerator iterates over

`Finset.toList` is noncomputable — it picks a representative of a quotient — so a finite reading is
something an enumerator can *test* against but not *iterate* over. Where a rule iterates, the
reading has to be a list from the start, and that is what this file provides: the variables of a
term, its subterms, and the nodes of a system.

`Narrowing` needs both: its redex is taken from the nodes of the system, and the rule it reads is a
copy of a rule of `R` with one fresh variable per variable of its left side.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Whether a term is an application, which is the guard the pre-resolution rules share. -/
def isApp {τ : S.Srt} : Term S α τ → Bool
  | .var _ => false
  | .app .. => true

@[simp] theorem isApp_var {τ : S.Srt} (x : α τ) : isApp (Term.var x) = false := rfl

@[simp] theorem isApp_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    isApp (Term.app f hf ts) = true := rfl

theorem ne_var_of_isApp {τ : S.Srt} {t : Term S α τ} (h : isApp t = true) (σ : Subst S α α)
    (y : α τ) : t.subst σ ≠ Term.var y := by
  cases t with
  | var x => simp at h
  | app f hf ts => rw [Term.subst_app]; simp

theorem varFinset_subst_mono [DecidableEq (Sigma α)] {τ : S.Srt} {t u : Term S α τ}
    (h : t.varFinset ⊆ u.varFinset) (σ : Subst S α α) :
    (t.subst σ).varFinset ⊆ (u.subst σ).varFinset := by
  rw [Term.varFinset_subst, Term.varFinset_subst]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- The variables of a term, as a list. -/
def Term.varList : ∀ {τ : S.Srt}, Term S α τ → List (Sigma α)
  | τ, .var x => [⟨τ, x⟩]
  | _, .app f _ ts => (List.finRange (S.arity f)).flatMap fun i => Term.varList (ts i)

@[simp] theorem Term.mem_varList [DecidableEq (Sigma α)] :
    ∀ {τ : S.Srt} {t : Term S α τ} {p : Sigma α}, p ∈ Term.varList t ↔ p ∈ t.varFinset
  | _, .var x, p => by simp [Term.varList]
  | _, .app f hf ts, p => by
    rw [Term.varList, List.mem_flatMap, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨fun ⟨i, _, hi⟩ => ⟨i, Finset.mem_univ i, Term.mem_varList.mp hi⟩,
      fun ⟨i, _, hi⟩ => ⟨i, List.mem_finRange i, Term.mem_varList.mpr hi⟩⟩

/-- **Renaming the variables renames the list of them**, in place: the recursion that builds the
list reads the term's shape, which a renaming does not touch. -/
theorem Term.varList_ren (g : ∀ τ : S.Srt, α τ → α τ) :
    ∀ {τ : S.Srt} (t : Term S α τ),
      Term.varList (t.subst fun υ y => Term.var (g υ y))
        = (Term.varList t).map fun q => (⟨q.1, g q.1 q.2⟩ : Sigma α)
  | _, .var x => rfl
  | _, .app f hf ts => by
    rw [Term.subst_app, Term.varList, Term.varList, List.map_flatMap]
    exact List.flatMap_congr fun i _ => Term.varList_ren g (ts i)

/-- The subterms of a term, as a list. -/
def Term.subtermsList : ∀ {τ : S.Srt}, Term S α τ → List (STerm S α)
  | τ, .var x => [⟨τ, Term.var x⟩]
  | τ, .app f hf ts =>
    ⟨τ, Term.app f hf ts⟩ :: (List.finRange (S.arity f)).flatMap fun i => Term.subtermsList (ts i)

@[simp] theorem Term.mem_subtermsList :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : STerm S α}, q ∈ Term.subtermsList t ↔ q ∈ t.subterms
  | _, .var x, q => by simp [Term.subtermsList]
  | _, .app f hf ts, q => by
    rw [Term.subtermsList, List.mem_cons, Term.subterms_app, Set.mem_insert_iff, List.mem_flatMap]
    simp only [Set.mem_iUnion]
    exact or_congr Iff.rfl ⟨fun ⟨i, _, hi⟩ => ⟨i, Term.mem_subtermsList.mp hi⟩,
      fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, Term.mem_subtermsList.mpr hi⟩⟩

/-- **`st¹(Φ, 𝒞)` as a list**, which is where `Narrowing`'s redex is taken from. -/
def xStList (Γ : XSystem S α ι) (i : ι) : List (STerm S α) :=
  (Γ.flatMap XItem.measVals).flatMap fun r => Term.subtermsList (r.2 i)

theorem mem_xStList {Γ : XSystem S α ι} {i : ι} {q : STerm S α} (h : q ∈ xStList Γ i) :
    q ∈ xSt Γ i := by
  rw [xStList, List.mem_flatMap] at h
  obtain ⟨r, hr, hq⟩ := h
  exact Set.mem_biUnion hr (Term.mem_subtermsList.mp hq)

/-- **And it is all of them**, which is what the enumeration of `Narrowing`'s redex needs: the rule
asks the redex to be a node of the system, and the list is where the enumerator looks. -/
theorem mem_xStList_of_mem_xSt {Γ : XSystem S α ι} {i : ι} {q : STerm S α} (h : q ∈ xSt Γ i) :
    q ∈ xStList Γ i := by
  rw [xSt, Set.mem_iUnion₂] at h
  obtain ⟨r, hr, hq⟩ := h
  exact List.mem_flatMap.mpr ⟨r, hr, Term.mem_subtermsList.mpr hq⟩

end Compute
