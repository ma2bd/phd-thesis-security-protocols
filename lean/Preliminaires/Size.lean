import Preliminaires.Rewriting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-!
# Size, variables, and the measure behind the corrected `prop:syst_canoniques`

The corrected proof of `prop:syst_canoniques` needs strict encompassment to be well founded. Instead
of developing that order abstractly, we exhibit the standard measure directly:

  `measure t = size t * size t + (size t - numVars t)`

which orders terms by size first and, at equal size, by *decreasing* number of distinct
variables (a more general term is smaller). Encoding the two components in a single natural
number avoids a lexicographic order whose second component would be `>` on `ℕ`, which is
not well founded on its own.

With sorts, a variable is a pair of a sort and a variable of that sort, so the set of
variables of a term is a `Finset (Sigma α)`.
-/

namespace Preliminaires

namespace Term

variable {S : Signature} {α β : S.Srt → Type}

/-- The number of nodes of a term. -/
def size : ∀ {τ : S.Srt}, Term S α τ → Nat
  | _, .var _ => 1
  | _, .app _ _ ts => 1 + ∑ i, (ts i).size

@[simp] theorem size_var {τ : S.Srt} (x : α τ) : (Term.var x).size = 1 := rfl

@[simp] theorem size_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    (Term.app f hf ts).size = 1 + ∑ i, (ts i).size := rfl

theorem size_pos {τ : S.Srt} (t : Term S α τ) : 0 < t.size := by
  cases t with
  | var x => simp
  | app f hf ts => simp only [size_app]; omega

theorem size_le_subst {τ : S.Srt} (t : Term S α τ) (σ : Subst S α β) :
    t.size ≤ (t.subst σ).size := by
  induction t with
  | var x => exact size_pos (σ _ x)
  | app f hf ts ih =>
    simp only [Term.subst_app, size_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) 1

theorem size_lt_of_isProperSubterm {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (h : IsProperSubterm u s) : u.size < s.size := by
  induction h with
  | @direct τ' f hf ts i =>
    have : (ts i).size ≤ ∑ j, (ts j).size :=
      Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [size_app]; omega
  | @nested τ' f hf ts i υ s _ ih =>
    have : (ts i).size ≤ ∑ j, (ts j).size :=
      Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [size_app]; omega

section Vars

variable [DecidableEq (Sigma α)]

/-- The variables of a term, as sort/variable pairs. -/
def varFinset : ∀ {τ : S.Srt}, Term S α τ → Finset (Sigma α)
  | _, .var x => {⟨_, x⟩}
  | _, .app _ _ ts => Finset.univ.biUnion fun i => (ts i).varFinset

@[simp] theorem varFinset_var {τ : S.Srt} (x : α τ) :
    (Term.var x).varFinset = {(⟨τ, x⟩ : Sigma α)} := rfl

@[simp] theorem varFinset_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    (Term.app f hf ts).varFinset = Finset.univ.biUnion fun i => (ts i).varFinset := rfl

/-- The number of distinct variables of a term. -/
def numVars {τ : S.Srt} (t : Term S α τ) : Nat := t.varFinset.card

theorem numVars_le_size {τ : S.Srt} (t : Term S α τ) : t.numVars ≤ t.size := by
  induction t with
  | var x => simp [numVars]
  | app f hf ts ih =>
    have h1 : (Finset.univ.biUnion fun i => (ts i).varFinset).card
        ≤ ∑ i, ((ts i).varFinset).card := Finset.card_biUnion_le
    have h2 : ∑ i, ((ts i).varFinset).card ≤ ∑ i, (ts i).size :=
      Finset.sum_le_sum fun i _ => ih i
    simp only [numVars, varFinset_app, size_app] at *
    omega

/-- Substituting redistributes the variables. -/
theorem varFinset_subst [DecidableEq (Sigma β)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α β) :
    (t.subst σ).varFinset = t.varFinset.biUnion fun x => (σ x.1 x.2).varFinset := by
  induction t with
  | var x => simp
  | app f hf ts ih =>
    ext y
    simp only [Term.subst_app, varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ih]
    tauto

/-- If a term is unchanged in size by a substitution, that substitution maps each of its
variables to a term of size one. -/
theorem size_eq_one_of_size_subst_eq {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (h : (t.subst σ).size = t.size) : ∀ x ∈ t.varFinset, (σ x.1 x.2).size = 1 := by
  induction t with
  | var x =>
    intro y hy
    simp only [varFinset_var, Finset.mem_singleton] at hy
    subst hy
    simpa using h
  | app f hf ts ih =>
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
theorem card_varFinset_le_one {τ : S.Srt} {t : Term S α τ} (h : t.size = 1) :
    t.varFinset.card ≤ 1 := by
  cases t with
  | var x => simp
  | app f hf ts =>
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
theorem exists_var_of_size_eq_one {τ : S.Srt} {t : Term S α τ} (h : t.size = 1)
    (hne : t.varFinset.Nonempty) : ∃ y : α τ, t = .var y := by
  cases t with
  | var x => exact ⟨x, rfl⟩
  | app f hf ts =>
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

/-- **What a one-point substitution's images mention**: the term it puts there, or the variable
itself. -/
theorem varFinset_substVar {υ₀ υ : S.Srt} (x : α υ₀) (t : Term S α υ₀)
    (w : α υ) {r : Sigma α} (hr : r ∈ (substVar x t υ w).varFinset) :
    r ∈ t.varFinset ∨ r = (⟨υ, w⟩ : Sigma α) := by
  by_cases h : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · refine Or.inl ?_
    obtain ⟨rfl, h2⟩ := Sigma.mk.injEq .. ▸ h
    obtain rfl : w = x := eq_of_heq h2
    rwa [substVar_self] at hr
  · refine Or.inr ?_
    rw [substVar_of_ne x t w h, varFinset_var, Finset.mem_singleton] at hr
    exact hr

/-- A substitution that is the identity on the variables of a term leaves it unchanged. -/
theorem subst_eq_self_of_eq_var {τ : S.Srt} {t : Term S α τ} {ρ : Subst S α α}
    (h : ∀ x ∈ t.varFinset, ρ x.1 x.2 = .var x.2) : t.subst ρ = t := by
  induction t with
  | var x => exact h ⟨_, x⟩ (by simp)
  | app f hf ts ih =>
    simp only [Term.subst_app]
    exact congrArg _ (funext fun i => ih i fun x hx => h x (by
      simp only [varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨i, hx⟩))

theorem numVars_subst_le_of_size_eq {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (hsize : (t.subst σ).size = t.size) : (t.subst σ).numVars ≤ t.numVars := by
  have h1 : ∀ x ∈ t.varFinset, (σ x.1 x.2).size = 1 := size_eq_one_of_size_subst_eq hsize
  calc (t.subst σ).numVars
      = (t.varFinset.biUnion fun x => (σ x.1 x.2).varFinset).card := by
        rw [numVars, varFinset_subst]
    _ ≤ ∑ x ∈ t.varFinset, ((σ x.1 x.2).varFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ t.varFinset, 1 := Finset.sum_le_sum fun x hx => card_varFinset_le_one (h1 x hx)
    _ = t.numVars := by simp [numVars]

/-- The equality case: a size- and variable-preserving instance is a variant. -/
theorem exists_inverse_of_size_eq_of_numVars_eq {τ : S.Srt} {t : Term S α τ}
    {σ : Subst S α α} (hsize : (t.subst σ).size = t.size)
    (hvars : (t.subst σ).numVars = t.numVars) :
    ∃ θ : Subst S α α, t = (t.subst σ).subst θ := by
  classical
  have h1 : ∀ x ∈ t.varFinset, (σ x.1 x.2).size = 1 := size_eq_one_of_size_subst_eq hsize
  have hle1 : ∀ x ∈ t.varFinset, ((σ x.1 x.2).varFinset).card ≤ 1 :=
    fun x hx => card_varFinset_le_one (h1 x hx)
  have hbi : (t.varFinset.biUnion fun x => (σ x.1 x.2).varFinset).card = t.varFinset.card := by
    rw [← varFinset_subst]; exact hvars
  have hb : (t.varFinset.biUnion fun x => (σ x.1 x.2).varFinset).card
      ≤ ∑ x ∈ t.varFinset, ((σ x.1 x.2).varFinset).card := Finset.card_biUnion_le
  have hs : ∑ x ∈ t.varFinset, ((σ x.1 x.2).varFinset).card ≤ ∑ _x ∈ t.varFinset, 1 :=
    Finset.sum_le_sum hle1
  have hone : ∑ _x ∈ t.varFinset, (1 : Nat) = t.varFinset.card := by simp
  have heach : ∀ x ∈ t.varFinset, ((σ x.1 x.2).varFinset).card = 1 := by
    intro x hx
    by_contra hne
    have hlt : ((σ x.1 x.2).varFinset).card < 1 := lt_of_le_of_ne (hle1 x hx) hne
    have := Finset.sum_lt_sum (f := fun x => ((σ x.1 x.2).varFinset).card)
      (g := fun _ => (1 : Nat)) (fun y hy => hle1 y hy) ⟨x, hx, hlt⟩
    omega
  -- every variable of `t` is sent to a variable, of the same sort
  have hvar : ∀ x ∈ t.varFinset, ∃ z : α x.1, σ x.1 x.2 = .var z := by
    intro x hx
    refine exists_var_of_size_eq_one (h1 x hx) ?_
    simp only [Finset.card_eq_one] at heach
    obtain ⟨z, hz⟩ := heach x hx
    exact ⟨z, by rw [hz]; simp⟩
  choose y hy using hvar
  -- the assignment `x ↦ y x` is injective on the variables of `t`
  have himg : (t.varFinset.biUnion fun x => (σ x.1 x.2).varFinset)
      = t.varFinset.attach.image (fun x => (⟨x.1.1, y x.1 x.2⟩ : Sigma α)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [hy x hx] at hz
      simp only [varFinset_var, Finset.mem_singleton] at hz
      exact ⟨x, hx, hz.symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [hy x hx]; simp⟩
  have hinj : Set.InjOn (fun x : {x // x ∈ t.varFinset} => (⟨x.1.1, y x.1 x.2⟩ : Sigma α))
      ↑t.varFinset.attach := by
    rw [← Finset.card_image_iff, ← himg, hbi, Finset.card_attach]
  -- build the inverse substitution, sort by sort
  refine ⟨fun υ w => if h : ∃ x : α υ, ∃ hx : (⟨υ, x⟩ : Sigma α) ∈ t.varFinset,
    y ⟨υ, x⟩ hx = w then .var h.choose else .var w, ?_⟩
  rw [Term.subst_subst]
  refine (subst_eq_self_of_eq_var ?_).symm
  intro x hx
  rw [hy x hx]
  simp only [Term.subst_var]
  have hex : ∃ x' : α x.1, ∃ hx' : (⟨x.1, x'⟩ : Sigma α) ∈ t.varFinset,
      y ⟨x.1, x'⟩ hx' = y x hx := ⟨x.2, by simpa using hx, by simp⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨hmem, hyeq⟩ := hex.choose_spec
  have hpair : (⟨x.1, hex.choose⟩ : Sigma α) = x := by
    have := hinj (x₁ := ⟨⟨x.1, hex.choose⟩, hmem⟩) (x₂ := ⟨x, hx⟩) (by simp) (by simp)
      (congrArg (fun z : α x.1 => (⟨x.1, z⟩ : Sigma α)) hyeq)
    simpa using this
  rw [Sigma.ext_iff] at hpair
  exact congrArg Term.var (eq_of_heq hpair.2)

/-- A variable's image is no bigger than the image of a term it occurs in. -/
theorem size_subst_le_of_mem {υ : S.Srt} {x : α υ}
    (σ : Subst S α α) : ∀ {τ : S.Srt} {t : Term S α τ}, (⟨υ, x⟩ : Sigma α) ∈ t.varFinset →
      (σ υ x).size ≤ (t.subst σ).size
  | _, .var y, h => by
    rw [Term.varFinset_var, Finset.mem_singleton] at h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases eq_of_heq h2
    exact le_rfl
  | _, .app f hf ts, h => by
    rw [Term.varFinset_app] at h
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
    have h1 : (σ υ x).size ≤ ((ts i).subst σ).size := size_subst_le_of_mem σ hi
    have h2 : ((ts i).subst σ).size ≤ ∑ j, ((ts j).subst σ).size :=
      Finset.single_le_sum (f := fun j => ((ts j).subst σ).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [Term.subst_app, Term.size_app]
    omega

/-- Instantiating a term that is *not* a variable is strictly larger than what any one of its
variables became. -/
theorem size_subst_lt_of_mem {σ : Subst S α α} {υ : S.Srt} {x : α υ}
    {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : (⟨υ, x⟩ : Sigma α) ∈ (Term.app f hf ts).varFinset) :
    (σ υ x).size < ((Term.app f hf ts).subst σ).size := by
  rw [Term.varFinset_app] at h
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
  have h1 : (σ υ x).size ≤ ((ts i).subst σ).size := size_subst_le_of_mem σ hi
  have h2 : ((ts i).subst σ).size ≤ ∑ j, ((ts j).subst σ).size :=
    Finset.single_le_sum (f := fun j => ((ts j).subst σ).size) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  rw [Term.subst_app, Term.size_app]
  omega

end Vars

variable [DecidableEq (Sigma α)]

/-- The measure: size first, then *more* variables counts as smaller. -/
def measure {τ : S.Srt} (t : Term S α τ) : Nat :=
  t.size * t.size + (t.size - t.numVars)

theorem measure_lt_of_size_lt {τ τ' : S.Srt} {l : Term S α τ} {l' : Term S α τ'}
    (h : l'.size < l.size) : l'.measure < l.measure := by
  have h1 : l'.size * (l'.size + 1) ≤ l'.size * l.size := Nat.mul_le_mul_left _ h
  have h2 : l'.size * l.size < l.size * l.size :=
    Nat.mul_lt_mul_of_lt_of_le h (le_refl _) (size_pos l)
  have h3 : l'.size * (l'.size + 1) = l'.size * l'.size + l'.size := Nat.mul_succ _ _
  have h4 : l'.numVars ≤ l'.size := numVars_le_size l'
  simp only [measure]
  omega

theorem measure_lt_of_numVars_lt {τ τ' : S.Srt} {l : Term S α τ} {l' : Term S α τ'}
    (hs : l'.size = l.size) (h : l.numVars < l'.numVars) : l'.measure < l.measure := by
  have h1 : l'.numVars ≤ l'.size := numVars_le_size l'
  simp only [measure, hs]
  omega

/-- **The key lemma.** If `l` encompasses `l'` without being a variant of it, then `l'` is
strictly smaller for the measure. -/
theorem measure_lt_of_encompasses {τ τ' : S.Srt} {l : Term S α τ} {l' : Term S α τ'}
    (h : Encompasses l l') (hv : ¬ IsVariant l l') : l'.measure < l.measure := by
  obtain ⟨u, hu, σ, rfl⟩ := h
  cases hu with
  | refl _ =>
    -- `l` is an instance of `l'` at the root
    by_cases hsize : (l'.subst σ).size = l'.size
    · by_cases hvars : (l'.subst σ).numVars = l'.numVars
      · obtain ⟨θ, hθ⟩ := exists_inverse_of_size_eq_of_numVars_eq hsize hvars
        exact absurd ⟨⟨σ, HEq.rfl⟩, ⟨θ, heq_of_eq hθ⟩⟩ hv
      · exact measure_lt_of_numVars_lt hsize.symm
          (lt_of_le_of_ne (numVars_subst_le_of_size_eq hsize) hvars)
    · exact measure_lt_of_size_lt
        (lt_of_le_of_ne (size_le_subst l' σ) fun hcontra => hsize hcontra.symm)
  | proper hsub =>
    -- the instance sits in a proper subterm
    exact measure_lt_of_size_lt
      (lt_of_le_of_lt (size_le_subst l' σ) (size_lt_of_isProperSubterm hsub))

end Term

end Preliminaires
