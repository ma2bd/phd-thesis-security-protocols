import Preliminaires.Rewriting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# Size, variables, and the measure behind the corrected Proposition 2.6

The corrected proof of Proposition 2.6 needs strict encompassment to be well founded.
Instead of developing that order abstractly, we exhibit the standard measure directly:

  `measure t = size t ^ 2 + (size t - numVars t)`

which orders terms by size first and, at equal size, by *decreasing* number of distinct
variables (a more general term is smaller). Encoding the two components in a single
natural number avoids a lexicographic order whose second component would be `>` on `ℕ`,
which is not well founded on its own.

The key result is `measure_lt_of_encompasses`: if `l` encompasses `l'` and they are not
variants, then `l'` has the smaller measure.
-/

namespace Preliminaires

namespace Term

variable {S : Signature} {α : Type}

/-- The number of nodes of a term. -/
def size : Term S α → Nat
  | .var _ => 1
  | .app _ ts => 1 + ∑ i, (ts i).size

@[simp] theorem size_var (x : α) : (Term.var x : Term S α).size = 1 := rfl

@[simp] theorem size_app (f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    (Term.app f ts).size = 1 + ∑ i, (ts i).size := rfl

theorem size_pos (t : Term S α) : 0 < t.size := by
  cases t with
  | var x => simp
  | app f ts => simp only [size_app]; omega

theorem size_le_subst (t : Term S α) (σ : α → Term S α) : t.size ≤ (t.subst σ).size := by
  induction t with
  | var x => exact size_pos (σ x)
  | app f ts ih =>
    simp only [Term.subst_app, size_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) 1

theorem size_lt_of_isProperSubterm {u s : Term S α} (h : IsProperSubterm u s) :
    u.size < s.size := by
  induction h with
  | direct ts i =>
    have : (ts i).size ≤ ∑ j, (ts j).size :=
      Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [size_app]; omega
  | nested ts i _ ih =>
    have : (ts i).size ≤ ∑ j, (ts j).size :=
      Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [size_app]; omega

section Vars

variable [DecidableEq α]

/-- The set of variables of a term. -/
def varFinset : Term S α → Finset α
  | .var x => {x}
  | .app _ ts => Finset.univ.biUnion fun i => (ts i).varFinset

@[simp] theorem varFinset_var (x : α) : (Term.var x : Term S α).varFinset = {x} := rfl

@[simp] theorem varFinset_app (f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    (Term.app f ts).varFinset = Finset.univ.biUnion fun i => (ts i).varFinset := rfl

/-- The number of distinct variables of a term. -/
def numVars (t : Term S α) : Nat := t.varFinset.card

theorem numVars_le_size (t : Term S α) : t.numVars ≤ t.size := by
  induction t with
  | var x => simp [numVars]
  | app f ts ih =>
    have h1 : (Finset.univ.biUnion fun i => (ts i).varFinset).card
        ≤ ∑ i, ((ts i).varFinset).card := Finset.card_biUnion_le
    have h2 : ∑ i, ((ts i).varFinset).card ≤ ∑ i, (ts i).size :=
      Finset.sum_le_sum fun i _ => ih i
    simp only [numVars, varFinset_app, size_app] at *
    omega

/-- Substituting redistributes the variables. -/
theorem varFinset_subst (t : Term S α) (σ : α → Term S α) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun x => (σ x).varFinset := by
  induction t with
  | var x => simp
  | app f ts ih =>
    ext y
    simp only [Term.subst_app, varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and, ih]
    tauto

/-- If a term is unchanged in size by a substitution, that substitution maps each of its
variables to a term of size one. -/
theorem size_eq_one_of_size_subst_eq {t : Term S α} {σ : α → Term S α}
    (h : (t.subst σ).size = t.size) : ∀ x ∈ t.varFinset, (σ x).size = 1 := by
  induction t with
  | var x =>
    intro y hy
    simp only [varFinset_var, Finset.mem_singleton] at hy
    subst hy
    simpa using h
  | app f ts ih =>
    intro y hy
    simp only [varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and] at hy
    obtain ⟨i, hi⟩ := hy
    have hle : ∀ j, (ts j).size ≤ ((ts j).subst σ).size := fun j => size_le_subst _ _
    have hsum : ∑ j, ((ts j).subst σ).size = ∑ j, (ts j).size := by
      simp only [Term.subst_app, size_app] at h; omega
    have hi' : ((ts i).subst σ).size = (ts i).size := by
      by_contra hne
      have hlt : (ts i).size < ((ts i).subst σ).size :=
        lt_of_le_of_ne (hle i) fun hcontra => hne hcontra.symm
      have := Finset.sum_lt_sum (f := fun j => (ts j).size)
        (g := fun j => ((ts j).subst σ).size) (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      omega
    exact ih i hi' y hi

/-- A term of size one has at most one variable. -/
theorem card_varFinset_le_one {t : Term S α} (h : t.size = 1) : t.varFinset.card ≤ 1 := by
  cases t with
  | var x => simp
  | app f ts =>
    have hempty : IsEmpty (Fin (S.arity f)) := by
      constructor
      intro i
      have h1 : (ts i).size ≤ ∑ j, (ts j).size :=
        Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 := size_pos (ts i)
      simp only [size_app] at h
      omega
    simp [varFinset_app, Finset.univ_eq_empty]

/-- A term of size one with a variable *is* a variable. -/
theorem exists_var_of_size_eq_one {t : Term S α} (h : t.size = 1)
    (hne : t.varFinset.Nonempty) : ∃ y, t = .var y := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app f ts =>
    exfalso
    have hempty : IsEmpty (Fin (S.arity f)) := by
      constructor
      intro i
      have h1 : (ts i).size ≤ ∑ j, (ts j).size :=
        Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 := size_pos (ts i)
      simp only [size_app] at h
      omega
    obtain ⟨y, hy⟩ := hne
    simp [varFinset_app, Finset.univ_eq_empty] at hy

/-- A substitution that is the identity on the variables of a term leaves it unchanged. -/
theorem subst_eq_self_of_eq_var {t : Term S α} {ρ : α → Term S α}
    (h : ∀ x ∈ t.varFinset, ρ x = .var x) : t.subst ρ = t := by
  induction t with
  | var x => exact h x (by simp)
  | app f ts ih =>
    simp only [Term.subst_app]
    exact congrArg _ (funext fun i => ih i fun x hx => h x (by
      simp only [varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩))

/-- If a substitution preserves both size and number of variables, it is invertible on the
term: the term and its instance are variants. -/
theorem numVars_subst_le_of_size_eq {t : Term S α} {σ : α → Term S α}
    (hsize : (t.subst σ).size = t.size) : (t.subst σ).numVars ≤ t.numVars := by
  have h1 : ∀ x ∈ t.varFinset, (σ x).size = 1 := size_eq_one_of_size_subst_eq hsize
  calc (t.subst σ).numVars
      = (t.varFinset.biUnion fun x => (σ x).varFinset).card := by
        rw [numVars, varFinset_subst]
    _ ≤ ∑ x ∈ t.varFinset, ((σ x).varFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ t.varFinset, 1 := Finset.sum_le_sum fun x hx => card_varFinset_le_one (h1 x hx)
    _ = t.numVars := by simp [numVars]

/-- The equality case: a size- and variable-preserving instance is a variant. -/
theorem exists_inverse_of_size_eq_of_numVars_eq {t : Term S α} {σ : α → Term S α}
    (hsize : (t.subst σ).size = t.size) (hvars : (t.subst σ).numVars = t.numVars) :
    ∃ τ : α → Term S α, t = (t.subst σ).subst τ := by
  classical
  have h1 : ∀ x ∈ t.varFinset, (σ x).size = 1 := size_eq_one_of_size_subst_eq hsize
  have hle1 : ∀ x ∈ t.varFinset, ((σ x).varFinset).card ≤ 1 :=
    fun x hx => card_varFinset_le_one (h1 x hx)
  -- all the cardinalities are forced to be exactly one
  have hbi : (t.varFinset.biUnion fun x => (σ x).varFinset).card = t.varFinset.card := by
    rw [← varFinset_subst]; exact hvars
  have hb : (t.varFinset.biUnion fun x => (σ x).varFinset).card
      ≤ ∑ x ∈ t.varFinset, ((σ x).varFinset).card := Finset.card_biUnion_le
  have hs : ∑ x ∈ t.varFinset, ((σ x).varFinset).card ≤ ∑ _x ∈ t.varFinset, 1 :=
    Finset.sum_le_sum hle1
  have hone : ∑ _x ∈ t.varFinset, (1 : Nat) = t.varFinset.card := by simp
  have heach : ∀ x ∈ t.varFinset, ((σ x).varFinset).card = 1 := by
    intro x hx
    by_contra hne
    have hlt : ((σ x).varFinset).card < 1 := lt_of_le_of_ne (hle1 x hx) hne
    have := Finset.sum_lt_sum (f := fun x => ((σ x).varFinset).card) (g := fun _ => (1 : Nat))
      (fun y hy => hle1 y hy) ⟨x, hx, hlt⟩
    omega
  -- so every variable of `t` is sent to a variable
  have hvar : ∀ x ∈ t.varFinset, ∃ z, σ x = .var z := by
    intro x hx
    refine exists_var_of_size_eq_one (h1 x hx) ?_
    simp only [Finset.card_eq_one] at heach
    obtain ⟨z, hz⟩ := heach x hx
    exact ⟨z, by rw [hz]; simp⟩
  choose! y hy using hvar
  -- and the assignment is injective
  have himg : (t.varFinset.biUnion fun x => (σ x).varFinset) = t.varFinset.image y := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [hy x hx] at hz
      simp only [varFinset_var, Finset.mem_singleton] at hz
      exact ⟨x, hx, hz.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hy x hx]; simp⟩
  have hinj : Set.InjOn y ↑t.varFinset := by
    rw [← Finset.card_image_iff]
    rw [← himg]
    exact hbi
  -- build the inverse substitution
  refine ⟨fun z => if h : ∃ x, x ∈ t.varFinset ∧ y x = z then .var h.choose else .var z, ?_⟩
  rw [Term.subst_subst]
  refine (subst_eq_self_of_eq_var ?_).symm
  intro x hx
  rw [hy x hx]
  simp only [Term.subst_var]
  have hex : ∃ x', x' ∈ t.varFinset ∧ y x' = y x := ⟨x, hx, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  exact hinj hex.choose_spec.1 hx hex.choose_spec.2

end Vars

/-- The measure: size first, then *more* variables counts as smaller. -/
def measure [DecidableEq α] (t : Term S α) : Nat := t.size * t.size + (t.size - t.numVars)

variable [DecidableEq α]

theorem measure_lt_of_size_lt {l l' : Term S α} (h : l'.size < l.size) :
    l'.measure < l.measure := by
  have h1 : l'.size * (l'.size + 1) ≤ l'.size * l.size := Nat.mul_le_mul_left _ h
  have h2 : l'.size * l.size < l.size * l.size :=
    Nat.mul_lt_mul_of_lt_of_le h (le_refl _) (size_pos l)
  have h3 : l'.size * (l'.size + 1) = l'.size * l'.size + l'.size := Nat.mul_succ _ _
  have h4 : l'.numVars ≤ l'.size := numVars_le_size l'
  simp only [measure]
  omega

theorem measure_lt_of_numVars_lt {l l' : Term S α} (hs : l'.size = l.size)
    (h : l.numVars < l'.numVars) : l'.measure < l.measure := by
  have h1 : l'.numVars ≤ l'.size := numVars_le_size l'
  simp only [measure, hs]
  omega

/-- **The key lemma.** If `l` encompasses `l'` without being a variant of it, then `l'` is
strictly smaller for the measure. This replaces the well-founded induction that the thesis
performs on `→_R`, which does not go through. -/
theorem measure_lt_of_encompasses {l l' : Term S α} (h : Encompasses l l')
    (hv : ¬ IsVariant l l') : l'.measure < l.measure := by
  obtain ⟨u, hu, σ, rfl⟩ := h
  rcases hu with rfl | hsub
  · -- `l` is an instance of `l'` at the root
    by_cases hsize : (l'.subst σ).size = l'.size
    · by_cases hvars : (l'.subst σ).numVars = l'.numVars
      · exact absurd ⟨⟨σ, rfl⟩, exists_inverse_of_size_eq_of_numVars_eq hsize hvars⟩ hv
      · exact measure_lt_of_numVars_lt hsize.symm
          (lt_of_le_of_ne (numVars_subst_le_of_size_eq hsize) hvars)
    · exact measure_lt_of_size_lt
        (lt_of_le_of_ne (size_le_subst l' σ) fun hcontra => hsize hcontra.symm)
  · -- the instance sits in a proper subterm
    exact measure_lt_of_size_lt
      (lt_of_le_of_lt (size_le_subst l' σ) (size_lt_of_isProperSubterm hsub))

end Term

end Preliminaires
