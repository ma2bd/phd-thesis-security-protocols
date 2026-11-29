import Preliminaires.Size
import Preliminaires.Subterms
import Mathlib.Algebra.BigOperators.Fin

/-!
# First-order unification (§2.2)

§2.2 introduces unification in one paragraph and fixes the notation `mgu(t,l)`; chapters 2 and 3
never use it, so the development skipped it. Chapter 4 does: `Project`, `Narrowing`, `Constrain`
and `Context-{1,2}` unify. Their *soundness* needs only a unifier — and the records `σ` keeps of one
need only its support to be finite, which comes free by restriction
(`exists_unifier_suppIn`) — but their completeness needs the unifier to be **most general**, and
the standard systems of §4.3 need it **idempotent**.

This file proves what the chapter asks:

* composition, support and restriction of substitutions;
* the two reasons a unification fails: a clash of head symbols, and the occurs check;
* **the existence of an idempotent most general unifier** (`exists_mgu`). The classical algorithm
  is run as an induction rather than as a function — lexicographically on the number of variables
  and the size of the problem — since the development is noncomputable throughout and `mgu` is
  then a choice of one of these.

An *equation* is a `Rule S α`: a pair of terms of one sort, which is the type the development
already has for that.

One of the thesis' substitution lemmas is here: `lem:comp_idempot`, that a composition of
idempotent substitutions with disjoint supports is idempotent. The development also proves the
`var(μ)` statement the thesis once carried as `lem:var_idempot`, which is **commented out** of
procedure.tex --- an "ancienne version « générale »" --- so there is no numbered result to cite
for it.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-! ## Composition, support, restriction -/

/-- `σθ`: `σ` followed by `θ`. The three variable families may differ, which is what a context whose
holes are terms needs. -/
def Subst.comp {β γ : S.Srt → Type} (σ : Subst S α β) (θ : Subst S β γ) : Subst S α γ :=
  fun τ x => (σ τ x).subst θ

theorem Term.subst_comp {β γ : S.Srt → Type} {τ : S.Srt} (t : Term S α τ) (σ : Subst S α β)
    (θ : Subst S β γ) : t.subst (σ.comp θ) = (t.subst σ).subst θ := (Term.subst_subst t σ θ).symm

/-- Substitution reads a term only at its variables. -/
theorem Term.subst_congr [DecidableEq (Sigma α)] {β : S.Srt → Type} {σ θ : Subst S α β} :
    ∀ {τ : S.Srt} {t : Term S α τ}, (∀ p ∈ t.varFinset, σ p.1 p.2 = θ p.1 p.2) →
      t.subst σ = t.subst θ
  | _, .var x, h => h ⟨_, x⟩ (by simp)
  | _, .app f hf ts, h => by
    rw [Term.subst_app, Term.subst_app]
    exact congrArg _ (funext fun i => Term.subst_congr fun p hp =>
      h p (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩))

/-- **And it reads them faithfully**: two substitutions giving a term the same instance agree at
every variable of it. This is the converse of `Term.subst_congr`, and what makes a *matcher* a most
general unifier (`mgu_of_matcher`). -/
theorem Term.eq_of_subst_eq [DecidableEq (Sigma α)] {β : S.Srt → Type} {σ θ : Subst S α β} :
    ∀ {τ : S.Srt} {t : Term S α τ}, t.subst σ = t.subst θ →
      ∀ p ∈ t.varFinset, σ p.1 p.2 = θ p.1 p.2
  | _, .var x, h, p, hp => by
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact h
  | _, .app f hf ts, h, p, hp => by
    rw [Term.varFinset_app] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    have h' : (fun j => (ts j).subst σ) = fun j => (ts j).subst θ := by
      have h'' : Term.app f hf (fun j => (ts j).subst σ)
          = Term.app f hf fun j => (ts j).subst θ := by
        simpa only [Term.subst_app] using h
      simp only [Term.app.injEq, heq_eq_eq, true_and] at h''
      exact h''
    exact Term.eq_of_subst_eq (congrFun h' i) p hi

/-- So a term without variables is unchanged by any substitution. -/
theorem Term.subst_eq_self_of_eq_var_empty [DecidableEq (Sigma α)] {τ : S.Srt}
    {t : Term S α τ} (h : t.varFinset = ∅) (σ : Subst S α α) : t.subst σ = t := by
  have heq : t.subst σ = t.subst Term.idSubst :=
    Term.subst_congr fun p hp => absurd hp (by rw [h]; simp)
  rw [heq, Term.subst_id]

/-- The variables a substitution moves lie in `V`. -/
def Subst.SuppIn (σ : Subst S α α) (V : Finset (Sigma α)) : Prop :=
  ∀ p : Sigma α, p ∉ V → σ p.1 p.2 = .var p.2

theorem Subst.SuppIn.mono {σ : Subst S α α} {V W : Finset (Sigma α)} (hsub : V ⊆ W)
    (h : σ.SuppIn V) : σ.SuppIn W := fun p hp => h p fun hc => hp (hsub hc)

/-- **The images stay inside `V`**: what the substitution puts at a variable of `V` mentions only
variables of `V`. This is the other half of §4.1's convention that the unification algorithm "ne
crée jamais de variables" — the half that is a property of the algorithm rather than a theorem about
most general unifiers. -/
def Subst.ImgIn [DecidableEq (Sigma α)] (σ : Subst S α α) (V : Finset (Sigma α)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ V

/-- `σ` restricted to `V`. -/
noncomputable def Subst.restrict [DecidableEq (Sigma α)] (σ : Subst S α α)
    (V : Finset (Sigma α)) : Subst S α α :=
  fun τ x => if (⟨τ, x⟩ : Sigma α) ∈ V then σ τ x else .var x

theorem Subst.suppIn_restrict [DecidableEq (Sigma α)] (σ : Subst S α α) (V : Finset (Sigma α)) :
    (σ.restrict V).SuppIn V := fun p hp => by simp [Subst.restrict, hp]

theorem Subst.subst_restrict [DecidableEq (Sigma α)] {σ : Subst S α α} {V : Finset (Sigma α)}
    {τ : S.Srt} {t : Term S α τ} (h : t.varFinset ⊆ V) :
    t.subst (σ.restrict V) = t.subst σ :=
  Term.subst_congr fun p hp => by simp [Subst.restrict, h hp]

/-! ## Unifiers -/

/-- `σ` unifies the equation `e`. -/
def Unifies (σ : Subst S α α) (e : Rule S α) : Prop := e.lhs.subst σ = e.rhs.subst σ

/-- `σ` unifies every equation of `eqs`. -/
def UnifiesAll (σ : Subst S α α) (eqs : List (Rule S α)) : Prop := ∀ e ∈ eqs, Unifies σ e

/-- A *most general* unifier: it unifies, and every unifier is one of its instances. -/
structure Mgu (σ : Subst S α α) (eqs : List (Rule S α)) : Prop where
  /-- It unifies. -/
  unifies : UnifiesAll σ eqs
  /-- And every unifier factors through it. -/
  general : ∀ θ : Subst S α α, UnifiesAll θ eqs → ∀ (τ : S.Srt) (x : α τ),
    θ τ x = (σ τ x).subst θ

/-- **An mgu is idempotent**: take the unifier to be itself. -/
theorem Mgu.idempotent {σ : Subst S α α} {eqs : List (Rule S α)} (h : Mgu σ eqs) (τ : S.Srt)
    (x : α τ) : (σ τ x).subst σ = σ τ x := (h.general σ h.unifies τ x).symm

/-- Equation systems with the same unifiers have the same most general unifiers. This is what all
the steps of the algorithm but variable elimination amount to. -/
theorem Mgu.congr {σ : Subst S α α} {eqs eqs' : List (Rule S α)}
    (h : ∀ θ : Subst S α α, UnifiesAll θ eqs ↔ UnifiesAll θ eqs') (hm : Mgu σ eqs) :
    Mgu σ eqs' := ⟨(h σ).mp hm.unifies, fun θ hθ => hm.general θ ((h θ).mpr hθ)⟩

/-- **A system read the other way round has the same solutions.** -/
theorem unifiesAll_swap {σ : Subst S α α} {eqs : List (Rule S α)} :
    UnifiesAll σ (eqs.map fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α)) ↔ UnifiesAll σ eqs := by
  constructor
  · intro h e he
    exact (h ⟨e.1, e.2.2, e.2.1⟩ (List.mem_map_of_mem he)).symm
  · intro h e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (h e' he').symm

/-- **So an mgu of a system is an mgu of the system read the other way round.** §2.2's algorithm is
*not* indifferent to the orientation — `varSide` prefers the **left** side's variable, which is what
decides which of the two variables of a variable-variable equation the answer moves — but `Mgu` is,
and that is what lets a rule's premise be read at either orientation. -/
theorem Mgu.swap {σ : Subst S α α} {eqs : List (Rule S α)} (h : Mgu σ eqs) :
    Mgu σ (eqs.map fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α)) :=
  h.congr fun _ => unifiesAll_swap.symm

/-- The identity is a most general unifier of a list of identities. -/
theorem mgu_id {eqs : List (Rule S α)} (h : ∀ e ∈ eqs, e.lhs = e.rhs) :
    Mgu (Term.idSubst : Subst S α α) eqs :=
  ⟨fun e he => by rw [Unifies, Term.subst_id, Term.subst_id, h e he], fun _ _ _ _ => rfl⟩

/-! ## The variables and the size of a problem -/

/-- The variables the equations mention. -/
def eqnVars [DecidableEq (Sigma α)] (eqs : List (Rule S α)) : Finset (Sigma α) :=
  eqs.foldr (fun e V => e.lhs.varFinset ∪ e.rhs.varFinset ∪ V) ∅

@[simp] theorem eqnVars_nil [DecidableEq (Sigma α)] :
    eqnVars ([] : List (Rule S α)) = ∅ := rfl

@[simp] theorem eqnVars_cons [DecidableEq (Sigma α)] (e : Rule S α) (eqs : List (Rule S α)) :
    eqnVars (e :: eqs) = e.lhs.varFinset ∪ e.rhs.varFinset ∪ eqnVars eqs := rfl

theorem eqnVars_append [DecidableEq (Sigma α)] (eqs eqs' : List (Rule S α)) :
    eqnVars (eqs ++ eqs') = eqnVars eqs ∪ eqnVars eqs' := by
  induction eqs with
  | nil => simp
  | cons e eqs ih =>
    rw [List.cons_append, eqnVars_cons, eqnVars_cons, ih]
    simp [Finset.union_assoc]

/-- The variables of the **left** sides alone, which is the side §2.2's orientation convention
substitutes away from: a problem's images stay over these (`exists_mgu_imgIn`). -/
def eqnLhsVars [DecidableEq (Sigma α)] (eqs : List (Rule S α)) : Finset (Sigma α) :=
  eqs.foldr (fun e V => e.lhs.varFinset ∪ V) ∅

@[simp] theorem eqnLhsVars_nil [DecidableEq (Sigma α)] :
    eqnLhsVars ([] : List (Rule S α)) = ∅ := rfl

@[simp] theorem eqnLhsVars_cons [DecidableEq (Sigma α)] (e : Rule S α) (eqs : List (Rule S α)) :
    eqnLhsVars (e :: eqs) = e.lhs.varFinset ∪ eqnLhsVars eqs := rfl

theorem mem_eqnLhsVars_iff [DecidableEq (Sigma α)] {eqs : List (Rule S α)} {p : Sigma α} :
    p ∈ eqnLhsVars eqs ↔ ∃ e ∈ eqs, p ∈ e.lhs.varFinset := by
  induction eqs with
  | nil => simp
  | cons e eqs ih =>
    rw [eqnLhsVars_cons, Finset.mem_union, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨e', he', hp⟩)
      · exact ⟨e, Or.inl rfl, h⟩
      · exact ⟨e', Or.inr he', hp⟩
    · rintro ⟨e', (rfl | he'), hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨e', he', hp⟩

theorem lhs_varFinset_subset_eqnLhsVars [DecidableEq (Sigma α)] {eqs : List (Rule S α)}
    {e : Rule S α} (he : e ∈ eqs) : ↑e.lhs.varFinset ⊆ (eqnLhsVars eqs : Set (Sigma α)) :=
  fun _ hp => Finset.mem_coe.mpr (mem_eqnLhsVars_iff.mpr ⟨e, he, Finset.mem_coe.mp hp⟩)

/-- The total size of the equations. -/
def eqnSize (eqs : List (Rule S α)) : Nat := (eqs.map fun e => e.lhs.size + e.rhs.size).sum

@[simp] theorem eqnSize_nil : eqnSize ([] : List (Rule S α)) = 0 := rfl

@[simp] theorem eqnSize_cons (e : Rule S α) (eqs : List (Rule S α)) :
    eqnSize (e :: eqs) = e.lhs.size + e.rhs.size + eqnSize eqs := by
  rw [eqnSize, eqnSize, List.map_cons, List.sum_cons]

theorem eqnSize_append (eqs eqs' : List (Rule S α)) :
    eqnSize (eqs ++ eqs') = eqnSize eqs + eqnSize eqs' := by
  rw [eqnSize, eqnSize, eqnSize, List.map_append, List.sum_append]

theorem eqnSize_ofFn {n : Nat} (g : Fin n → Rule S α) :
    eqnSize (List.ofFn g) = ∑ i, ((g i).lhs.size + (g i).rhs.size) := by
  rw [eqnSize, List.map_ofFn, List.sum_ofFn]
  rfl

/-- The variables of an equation are variables of the problem. -/
theorem varFinset_subset_eqnVars [DecidableEq (Sigma α)] :
    ∀ {eqs : List (Rule S α)} {e : Rule S α}, e ∈ eqs →
      e.lhs.varFinset ⊆ eqnVars eqs ∧ e.rhs.varFinset ⊆ eqnVars eqs
  | [], _, he => absurd he (by simp)
  | e' :: eqs, e, he => by
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨fun p hp => Finset.mem_union_left _ (Finset.mem_union_left _ hp),
        fun p hp => Finset.mem_union_left _ (Finset.mem_union_right _ hp)⟩
    · obtain ⟨h1, h2⟩ := varFinset_subset_eqnVars he'
      exact ⟨fun p hp => Finset.mem_union_right _ (h1 hp),
        fun p hp => Finset.mem_union_right _ (h2 hp)⟩

/-- **A unifier may be taken with its support inside the variables of the problem**: neither side
of an equation has variables outside them, so restricting a unifier leaves it one. -/
theorem exists_unifier_suppIn [DecidableEq (Sigma α)] {eqs : List (Rule S α)} {σ : Subst S α α}
    (h : UnifiesAll σ eqs) : ∃ σ', UnifiesAll σ' eqs ∧ σ'.SuppIn (eqnVars eqs) := by
  refine ⟨σ.restrict (eqnVars eqs), fun e he => ?_, σ.suppIn_restrict _⟩
  obtain ⟨hl, hr⟩ := varFinset_subset_eqnVars he
  rw [Unifies, Subst.subst_restrict hl, Subst.subst_restrict hr]
  exact h e he

/-- A variable of the problem belongs to one of its equations. -/
theorem mem_eqnVars_iff [DecidableEq (Sigma α)] {eqs : List (Rule S α)} {p : Sigma α} :
    p ∈ eqnVars eqs ↔ ∃ e ∈ eqs, p ∈ e.lhs.varFinset ∪ e.rhs.varFinset := by
  induction eqs with
  | nil => simp
  | cons e eqs ih =>
    rw [eqnVars_cons]
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with hp' | hp'
      · exact ⟨e, List.mem_cons_self .., hp'⟩
      · obtain ⟨e', he', hpe⟩ := ih.mp hp'
        exact ⟨e', List.mem_cons_of_mem _ he', hpe⟩
    · rintro ⟨e', he', hp⟩
      rcases List.mem_cons.mp he' with rfl | he''
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (ih.mpr ⟨e', he'', hp⟩)

/-! ## The two ways unification fails -/

/-- **Clash**: terms with different head symbols have no unifier. -/
theorem not_unifies_app_of_ne {τ : S.Srt} {f g : S.Op} {hf : S.resSort f = τ}
    {hg : S.resSort g = τ} {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {us : (i : Fin (S.arity g)) → Term S α (S.argSort g i)} (hne : f ≠ g) (σ : Subst S α α) :
    ¬ Unifies σ (⟨τ, .app f hf ts, .app g hg us⟩ : Rule S α) := by
  intro h
  have h' : Term.app f hf (fun i => (ts i).subst σ) = Term.app g hg (fun i => (us i).subst σ) := by
    simpa only [Unifies, Rule.lhs, Rule.rhs, Term.subst_app] using h
  simp only [Term.app.injEq] at h'
  exact hne h'.1

/-- **Occurs check**: a variable does not unify with a term that properly contains it. -/
theorem not_unifies_var_of_mem [DecidableEq (Sigma α)] {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ u.varFinset) (hne : u ≠ .var x) (σ : Subst S α α) :
    ¬ Unifies σ (⟨τ, .var x, u⟩ : Rule S α) := by
  rw [Unifies]
  intro h
  cases u with
  | var y =>
    rw [Term.varFinset_var, Finset.mem_singleton] at hx
    simp only [Sigma.mk.injEq] at hx
    obtain ⟨-, h2⟩ := hx
    exact hne (congrArg _ (eq_of_heq h2).symm)
  | app f hf ts =>
    rw [Term.varFinset_app] at hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    have h1 : (σ τ x).size ≤ ((ts i).subst σ).size := Term.size_subst_le_of_mem σ hi
    have h2 : ((ts i).subst σ).size ≤ ∑ j, ((ts j).subst σ).size :=
      Finset.single_le_sum (f := fun j => ((ts j).subst σ).size) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h4 : (σ τ x).size = ((Term.app f hf ts).subst σ).size := by
      rw [← h]
      rfl
    rw [Term.subst_app, Term.size_app] at h4
    omega

/-! ## Eliminating a variable -/

/-- A substitution applied to an equation. -/
def substEqn (ρ : Subst S α α) (e : Rule S α) : Rule S α :=
  ⟨e.sort, e.lhs.subst ρ, e.rhs.subst ρ⟩

@[simp] theorem lhs_substEqn (ρ : Subst S α α) (e : Rule S α) :
    (substEqn ρ e).lhs = e.lhs.subst ρ := rfl

@[simp] theorem rhs_substEqn (ρ : Subst S α α) (e : Rule S α) :
    (substEqn ρ e).rhs = e.rhs.subst ρ := rfl

theorem unifies_substEqn (ρ θ : Subst S α α) (e : Rule S α) :
    Unifies θ (substEqn ρ e) ↔ Unifies (ρ.comp θ) e := by
  rw [Unifies, Unifies, lhs_substEqn, rhs_substEqn, Term.subst_comp, Term.subst_comp]
  exact Iff.rfl

theorem unifiesAll_map_substEqn (ρ θ : Subst S α α) (eqs : List (Rule S α)) :
    UnifiesAll θ (eqs.map (substEqn ρ)) ↔ UnifiesAll (ρ.comp θ) eqs := by
  constructor
  · exact fun h e he => (unifies_substEqn ρ θ e).mp (h _ (List.mem_map.mpr ⟨e, he, rfl⟩))
  · intro h e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
    exact (unifies_substEqn ρ θ e).mpr (h e he)

/-- **Eliminating a variable**: `{x ↦ u}` followed by a most general unifier of the rest is a most
general unifier of the whole. This is the one step of the algorithm that is not a change of
equations with the same unifiers. -/
theorem Mgu.elim [DecidableEq (Sigma α)] {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) {rest : List (Rule S α)} {σ : Subst S α α}
    (hm : Mgu σ (rest.map (substEqn (Term.substVar x u)))) :
    Mgu ((Term.substVar x u).comp σ) ((⟨τ, .var x, u⟩ : Rule S α) :: rest) := by
  set ρ := Term.substVar x u with hρ
  have hρu : u.subst ρ = u :=
    Term.subst_eq_self_of_eq_var fun p hp => by
      rw [hρ]
      exact Term.substVar_of_ne _ _ _ fun hc => hx (hc ▸ hp)
  have hρx : ρ τ x = u := by rw [hρ, Term.substVar_self]
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · have hl : (Term.var x).subst (ρ.comp σ) = u.subst σ := by
        rw [Term.subst_var, Subst.comp, hρx]
      have hr : u.subst (ρ.comp σ) = u.subst σ := by rw [Term.subst_comp, hρu]
      exact hl.trans hr.symm
    · exact (unifies_substEqn ρ σ e).mp (hm.unifies _ (List.mem_map.mpr ⟨e, he', rfl⟩))
  · intro θ hθ υ y
    have hxθ : θ τ x = u.subst θ := hθ _ (List.mem_cons_self ..)
    have hρθ : ρ.comp θ = θ := by
      funext υ' y'
      by_cases hy : (⟨υ', y'⟩ : Sigma α) = ⟨τ, x⟩
      · simp only [Sigma.mk.injEq] at hy
        obtain ⟨rfl, h2⟩ := hy
        cases eq_of_heq h2
        rw [Subst.comp, hρx, ← hxθ]
      · rw [Subst.comp, hρ, Term.substVar_of_ne _ _ _ hy, Term.subst_var]
    have hσθ : σ.comp θ = θ := by
      funext υ' y'
      rw [Subst.comp]
      refine (hm.general θ ?_ υ' y').symm
      rw [unifiesAll_map_substEqn, hρθ]
      exact fun e he => hθ e (List.mem_cons_of_mem _ he)
    have hgoal : ((ρ.comp σ) υ y).subst θ = (ρ υ y).subst (σ.comp θ) := by
      rw [Subst.comp, Term.subst_comp]
    rw [hgoal, hσθ]
    exact (congrFun (congrFun hρθ υ) y).symm

/-! ## The measure the algorithm decreases -/

section Measure

variable [DecidableEq (Sigma α)]

/-- Eliminating a variable removes it and introduces none. -/
theorem eqnVars_map_substEqn_subset {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) (rest : List (Rule S α)) :
    eqnVars (rest.map (substEqn (Term.substVar x u)))
      ⊆ (eqnVars ((⟨τ, .var x, u⟩ : Rule S α) :: rest)).erase ⟨τ, x⟩ := by
  intro p hp
  obtain ⟨e', he', hp'⟩ := mem_eqnVars_iff.mp hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  -- `p` is a variable of one side of `e`, substituted
  have hside : ∃ q ∈ e.lhs.varFinset ∪ e.rhs.varFinset,
      p ∈ (Term.substVar x u q.1 q.2).varFinset := by
    have hp'' : p ∈ (e.lhs.subst (Term.substVar x u)).varFinset ∪
        (e.rhs.subst (Term.substVar x u)).varFinset := hp'
    rw [Term.varFinset_subst, Term.varFinset_subst] at hp''
    rcases Finset.mem_union.mp hp'' with h | h
    · obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp h
      exact ⟨q, Finset.mem_union_left _ hq, hpq⟩
    · obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp h
      exact ⟨q, Finset.mem_union_right _ hq, hpq⟩
  obtain ⟨q, hq, hpq⟩ := hside
  by_cases hqx : q = (⟨τ, x⟩ : Sigma α)
  · subst hqx
    rw [Term.substVar_self] at hpq
    exact Finset.mem_erase.mpr ⟨fun hc => hx (hc ▸ hpq),
      Finset.mem_union_left _ (Finset.mem_union_right _ hpq)⟩
  · rw [Term.substVar_of_ne _ _ _ hqx, Term.varFinset_var, Finset.mem_singleton] at hpq
    subst hpq
    exact Finset.mem_erase.mpr ⟨hqx,
      Finset.mem_union_right _ (mem_eqnVars_iff.mpr ⟨e, he, hq⟩)⟩

/-- So the number of variables strictly decreases. -/
theorem card_eqnVars_lt_of_elim {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) (rest : List (Rule S α)) :
    (eqnVars (rest.map (substEqn (Term.substVar x u)))).card
      < (eqnVars ((⟨τ, .var x, u⟩ : Rule S α) :: rest)).card := by
  have hmem : (⟨τ, x⟩ : Sigma α) ∈ eqnVars ((⟨τ, .var x, u⟩ : Rule S α) :: rest) := by
    rw [eqnVars_cons]
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    change (⟨τ, x⟩ : Sigma α) ∈ (Term.var x : Term S α τ).varFinset
    simp
  exact lt_of_le_of_lt (Finset.card_le_card (eqnVars_map_substEqn_subset hx rest))
    (Finset.card_erase_lt_of_mem hmem)

/-- Decomposing two applications keeps the variables and decreases the size. -/
theorem eqnVars_decompose_subset {τ : S.Srt} {f : S.Op} {hf hg : S.resSort f = τ}
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} (rest : List (Rule S α)) :
    eqnVars ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest)
      ⊆ eqnVars ((⟨τ, .app f hf ts, .app f hg us⟩ : Rule S α) :: rest) := by
  intro p hp
  rw [eqnVars_append] at hp
  rcases Finset.mem_union.mp hp with h | h
  · obtain ⟨e, he, hpe⟩ := mem_eqnVars_iff.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    rw [eqnVars_cons]
    refine Finset.mem_union_left _ ?_
    rcases Finset.mem_union.mp hpe with h' | h'
    · exact Finset.mem_union_left _ (by
        rw [Rule.lhs, Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h'⟩)
    · exact Finset.mem_union_right _ (by
        rw [Rule.rhs, Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h'⟩)
  · rw [eqnVars_cons]
    exact Finset.mem_union_right _ h

end Measure

theorem eqnSize_decompose_lt {τ : S.Srt} {f : S.Op} {hf hg : S.resSort f = τ}
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} (rest : List (Rule S α)) :
    eqnSize ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest)
      < eqnSize ((⟨τ, .app f hf ts, .app f hg us⟩ : Rule S α) :: rest) := by
  rw [eqnSize_append, eqnSize_ofFn, eqnSize_cons]
  have h1 : (∑ i, ((Rule.lhs (⟨S.argSort f i, ts i, us i⟩ : Rule S α)).size
        + (Rule.rhs (⟨S.argSort f i, ts i, us i⟩ : Rule S α)).size))
      = ∑ i, (ts i).size + ∑ i, (us i).size := by
    rw [← Finset.sum_add_distrib]
  rw [h1]
  have h2 : (Rule.lhs (⟨τ, Term.app f hf ts, Term.app f hg us⟩ : Rule S α)).size
      = 1 + ∑ i, (ts i).size := rfl
  have h3 : (Rule.rhs (⟨τ, Term.app f hf ts, Term.app f hg us⟩ : Rule S α)).size
      = 1 + ∑ i, (us i).size := rfl
  rw [h2, h3]
  omega

/-! ## The steps of the algorithm

Every step but variable elimination replaces the problem by one with the same unifiers. -/

section Steps

/-- Swapping the sides of an equation changes nothing. -/
theorem unifiesAll_swap_head {τ : S.Srt} {t u : Term S α τ} {rest : List (Rule S α)}
    (θ : Subst S α α) :
    UnifiesAll θ ((⟨τ, t, u⟩ : Rule S α) :: rest) ↔
      UnifiesAll θ ((⟨τ, u, t⟩ : Rule S α) :: rest) := by
  constructor <;> intro h e he <;> rcases List.mem_cons.mp he with rfl | he'
  · exact (h _ (List.mem_cons_self ..)).symm
  · exact h e (List.mem_cons_of_mem _ he')
  · exact (h _ (List.mem_cons_self ..)).symm
  · exact h e (List.mem_cons_of_mem _ he')

/-- Dropping a trivial equation changes nothing. -/
theorem unifiesAll_drop_head {τ : S.Srt} {t : Term S α τ} {rest : List (Rule S α)}
    (θ : Subst S α α) :
    UnifiesAll θ ((⟨τ, t, t⟩ : Rule S α) :: rest) ↔ UnifiesAll θ rest := by
  constructor
  · exact fun h e he => h e (List.mem_cons_of_mem _ he)
  · intro h e he
    rcases List.mem_cons.mp he with rfl | he'
    · rfl
    · exact h e he'

/-- Decomposing two applications of one symbol changes nothing. -/
theorem unifiesAll_decompose {τ : S.Srt} {f : S.Op} {hf hg : S.resSort f = τ}
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {rest : List (Rule S α)}
    (θ : Subst S α α) :
    UnifiesAll θ ((⟨τ, .app f hf ts, .app f hg us⟩ : Rule S α) :: rest) ↔
      UnifiesAll θ ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest) := by
  have hhead : Unifies θ (⟨τ, .app f hf ts, .app f hg us⟩ : Rule S α) ↔
      ∀ i, Unifies θ (⟨S.argSort f i, ts i, us i⟩ : Rule S α) := by
    constructor
    · intro h i
      have h' : Term.app f hf (fun j => (ts j).subst θ)
          = Term.app f hg (fun j => (us j).subst θ) := by
        simpa only [Unifies, Rule.lhs, Rule.rhs, Term.subst_app] using h
      simp only [Term.app.injEq, heq_eq_eq, true_and] at h'
      exact congrFun h' i
    · intro h
      have h' : (fun j => (ts j).subst θ) = (fun j => (us j).subst θ) := funext h
      rw [Unifies, Term.subst_app, Term.subst_app, h']
  constructor
  · intro h e he
    rcases List.mem_append.mp he with he' | he'
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he'
      exact (hhead.mp (h _ (List.mem_cons_self ..))) i
    · exact h e (List.mem_cons_of_mem _ he')
  · intro h e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hhead.mpr fun i =>
        h _ (List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨i, rfl⟩)))
    · exact h e (List.mem_append.mpr (Or.inr he'))

variable [DecidableEq (Sigma α)]

/-- Eliminating a variable, the equation being the other way round. -/
theorem Mgu.elim' {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) {rest : List (Rule S α)} {σ : Subst S α α}
    (hm : Mgu σ (rest.map (substEqn (Term.substVar x u)))) :
    Mgu ((Term.substVar x u).comp σ) ((⟨τ, u, .var x⟩ : Rule S α) :: rest) :=
  (Mgu.elim hx hm).congr fun θ => unifiesAll_swap_head θ

/-- An mgu may be taken with its support inside the variables of the problem. -/
theorem Mgu.restrict {σ : Subst S α α} {eqs : List (Rule S α)} (hm : Mgu σ eqs) :
    Mgu (σ.restrict (eqnVars eqs)) eqs := by
  constructor
  · intro e he
    obtain ⟨hl, hr⟩ := varFinset_subset_eqnVars he
    rw [Unifies, Subst.subst_restrict hl, Subst.subst_restrict hr]
    exact hm.unifies e he
  · intro θ hθ υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) ∈ eqnVars eqs
    · have hr : σ.restrict (eqnVars eqs) υ y = σ υ y := by simp [Subst.restrict, hy]
      rw [hr]
      exact hm.general θ hθ υ y
    · have hr : σ.restrict (eqnVars eqs) υ y = Term.var y := by simp [Subst.restrict, hy]
      rw [hr, Term.subst_var]

end Steps

/-! ## Composing idempotent substitutions (`lem:comp_idempot`) -/

section Idem

variable {σ μ μ' : Subst S α α}

/-- The variables a substitution moves. -/
def Subst.supp (σ : Subst S α α) : Set (Sigma α) := {p | σ p.1 p.2 ≠ .var p.2}

/-- An idempotent substitution. -/
def Subst.Idem (σ : Subst S α α) : Prop := ∀ (τ : S.Srt) (x : α τ), (σ τ x).subst σ = σ τ x

theorem Mgu.idem {eqs : List (Rule S α)} (h : Mgu σ eqs) : σ.Idem := h.idempotent

/-- And the support of the composite is contained in the union of the supports. -/
theorem Subst.supp_comp_subset (μ μ' : Subst S α α) :
    (μ.comp μ').supp ⊆ μ.supp ∪ μ'.supp := by
  intro p hp
  by_cases hμ : p ∈ μ.supp
  · exact Or.inl hμ
  · refine Or.inr ?_
    have hfix : μ p.1 p.2 = .var p.2 := by
      by_contra hc
      exact hμ hc
    intro hc
    rw [Subst.supp, Set.mem_ofPred_eq, Subst.comp, hfix, Term.subst_var] at hp
    exact hp hc

variable [DecidableEq (Sigma α)]

/-- A substitution fixing a term fixes its variables — the images being variables, by size. -/
theorem Term.eq_var_of_subst_eq_self {σ : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, t.subst σ = t → ∀ p ∈ t.varFinset, σ p.1 p.2 = .var p.2
  | _, .var x, h, p, hp => by
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact h
  | _, .app f hf ts, h, p, hp => by
    rw [Term.varFinset_app] at hp
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hp
    have h' : (fun j => (ts j).subst σ) = ts := by
      have h'' : Term.app f hf (fun j => (ts j).subst σ) = Term.app f hf ts := by
        simpa only [Term.subst_app] using h
      simp only [Term.app.injEq, heq_eq_eq, true_and] at h''
      exact h''
    exact Term.eq_var_of_subst_eq_self (congrFun h' i) p hi

/-- **An idempotent substitution fixes the variables of its own image.** -/
theorem Subst.Idem.fixes_image (h : σ.Idem) {υ : S.Srt} {y : α υ} {p : Sigma α}
    (hp : p ∈ (σ υ y).varFinset) : σ p.1 p.2 = .var p.2 :=
  Term.eq_var_of_subst_eq_self (h υ y) p hp

/-- **`lem:comp_idempot`**: idempotence is preserved by composition, as soon as the image of the
second substitution avoids the support of the first. -/
theorem Subst.Idem.comp (hμ : μ.Idem) (hμ' : μ'.Idem)
    (hdisj : ∀ p ∈ μ'.supp, ∀ q ∈ (μ' p.1 p.2).varFinset, q ∉ μ.supp) :
    (μ.comp μ').Idem := by
  intro τ x
  -- it is enough that the composite fixes every variable of `(μ x)μ'`
  refine Term.subst_eq_self_of_eq_var fun q hq => ?_
  rw [Subst.comp, Term.varFinset_subst] at hq
  obtain ⟨W, hW, hqW⟩ := Finset.mem_biUnion.mp hq
  by_cases hWsupp : W ∈ μ'.supp
  · -- `q` is a variable of the image of `μ'`, so `μ` fixes it and `μ'` fixes it
    have hqμ : μ q.1 q.2 = .var q.2 := by
      by_contra hc
      exact hdisj W hWsupp q hqW hc
    rw [Subst.comp, hqμ, Term.subst_var]
    exact hμ'.fixes_image hqW
  · -- `μ'` fixes `W`, so `q = W` is a variable of the image of `μ`, which `μ` fixes
    have hW' : μ' W.1 W.2 = .var W.2 := by
      by_contra hc
      exact hWsupp hc
    rw [hW', Term.varFinset_var, Finset.mem_singleton] at hqW
    have hqW' : q = W := by
      simpa using hqW
    subst hqW'
    rw [Subst.comp, hμ.fixes_image hW, Term.subst_var, hW']

end Idem

/-! ## The nodes of a problem, and what the algorithm's images are made of

The thesis says the bound `|Σμ|¹_st ≤ |Σ|¹_st` "découle de la définition de l'unificateur principal
`μ`" and marks the step with a query of its own. The reading that first suggests itself — *the
images of a most general unifier are subterms of the two terms unified* — is false: unifying
`f(x,y)` with `f(g(y),h(z))` gives `{x ↦ g(h(z)), y ↦ h(z)}`, and `g(h(z))` is a subterm of neither
side. What is true, and what the algorithm gives, is that every node of an image is an **instance**
of a node of the problem: `g(h(z)) = (g(y))μ`.

That is `MguClosed` below, and it is conditional on the support exactly as the system-level reading
is: unconditionally it fails at the identity, a problem with no variables having no variable among
its nodes.
-/

section Closed

/-- **A term whose instance is a variable is a variable**, substitution preserving the head. -/
theorem Term.exists_var_of_subst_eq_var {σ : Subst S α α} {τ : S.Srt} {t : Term S α τ}
    {x : α τ} (h : t.subst σ = Term.var x) : ∃ y : α τ, t = Term.var y := by
  cases t with
  | var y => exact ⟨y, rfl⟩
  | app f hf ts =>
    rw [Term.subst_app] at h
    exact absurd h (by simp)

/-- **The nodes of a problem**: the subterms of its equations' two sides. -/
def eqnSubterms (eqs : List (Rule S α)) : Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ e ∈ eqs, (Term.subterms e.lhs ∪ Term.subterms e.rhs)

theorem subterms_subset_eqnSubterms {eqs : List (Rule S α)} {e : Rule S α} (he : e ∈ eqs) :
    Term.subterms e.lhs ∪ Term.subterms e.rhs ⊆ eqnSubterms eqs :=
  fun _ hq => Set.mem_biUnion he hq

theorem eqnSubterms_mono {eqs eqs' : List (Rule S α)} (h : ∀ e ∈ eqs, e ∈ eqs') :
    eqnSubterms eqs ⊆ eqnSubterms eqs' := by
  intro q hq
  obtain ⟨e, he, hq'⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion (h e he) hq'

/-- **What the algorithm's images are made of**: every node of an image of the unifier is an
**instance** of a node of the problem. -/
def MguClosed (σ : Subst S α α) (eqs : List (Rule S α)) : Prop :=
  ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (σ p.1 p.2).subterms,
    ∃ w ∈ eqnSubterms eqs, q = (⟨w.1, w.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)

theorem MguClosed.mono {σ : Subst S α α} {eqs eqs' : List (Rule S α)}
    (h : MguClosed σ eqs) (hsub : eqnSubterms eqs ⊆ eqnSubterms eqs') : MguClosed σ eqs' :=
  fun p hp q hq => (h p hp q hq).imp fun _ hw => ⟨hsub hw.1, hw.2⟩

/-- **The identity is closed vacuously**, nothing being in its support. -/
theorem mguClosed_id {eqs : List (Rule S α)} : MguClosed (Term.idSubst : Subst S α α) eqs :=
  fun _ hp _ _ => absurd rfl hp

/-- **The nodes do not care which way round an equation is written**, which is what lets the
elimination step be stated once and used at both orientations. -/
theorem eqnSubterms_swap_head {τ : S.Srt} {t u : Term S α τ} {rest : List (Rule S α)} :
    eqnSubterms ((⟨τ, t, u⟩ : Rule S α) :: rest)
      = eqnSubterms ((⟨τ, u, t⟩ : Rule S α) :: rest) := by
  ext q
  simp only [eqnSubterms, Set.mem_iUnion₂, List.mem_cons]
  constructor
  · rintro ⟨e, (rfl | he), hq⟩
    · exact ⟨⟨τ, u, t⟩, Or.inl rfl, hq.symm⟩
    · exact ⟨e, Or.inr he, hq⟩
  · rintro ⟨e, (rfl | he), hq⟩
    · exact ⟨⟨τ, t, u⟩, Or.inl rfl, hq.symm⟩
    · exact ⟨e, Or.inr he, hq⟩

/-- **Decomposing keeps the nodes**: the arguments of a clash-free pair are nodes of it. -/
theorem eqnSubterms_decompose_subset {τ : S.Srt} {f : S.Op} {hf hg : S.resSort f = τ}
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} (rest : List (Rule S α)) :
    eqnSubterms ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest)
      ⊆ eqnSubterms ((⟨τ, .app f hf ts, .app f hg us⟩ : Rule S α) :: rest) := by
  intro q hq
  obtain ⟨e, he, hq'⟩ := Set.mem_iUnion₂.mp hq
  rcases List.mem_append.mp he with he | he
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    refine Set.mem_biUnion (List.mem_cons_self ..) ?_
    rcases hq' with h | h
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, h⟩))
    · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, h⟩))
  · exact Set.mem_biUnion (List.mem_cons_of_mem _ he) hq'

end Closed

section ClosedDec

variable [DecidableEq (Sigma α)]

/-- **A variable of a problem is one of its nodes.** -/
theorem var_mem_eqnSubterms {eqs : List (Rule S α)} {z : Sigma α} (hz : z ∈ eqnVars eqs) :
    (⟨z.1, Term.var z.2⟩ : (υ : S.Srt) × Term S α υ) ∈ eqnSubterms eqs := by
  obtain ⟨e, he, hz'⟩ := mem_eqnVars_iff.mp hz
  refine Set.mem_biUnion he ?_
  rcases Finset.mem_union.mp hz' with h | h
  · exact Or.inl (Term.var_mem_subterms h)
  · exact Or.inr (Term.var_mem_subterms h)

/-- **A node of a problem mentions only the problem's variables.** -/
theorem varFinset_subset_eqnVars_of_mem_eqnSubterms {eqs : List (Rule S α)}
    {w : (υ : S.Srt) × Term S α υ} (hw : w ∈ eqnSubterms eqs) :
    w.2.varFinset ⊆ eqnVars eqs := by
  obtain ⟨e, he, hw'⟩ := Set.mem_iUnion₂.mp hw
  rcases hw' with h | h
  · exact (Term.varFinset_subset_of_mem_subterms h).trans (varFinset_subset_eqnVars he).1
  · exact (Term.varFinset_subset_of_mem_subterms h).trans (varFinset_subset_eqnVars he).2

/-- **And eliminating a variable moves them by the elimination**: a node of the eliminated problem
is either a node of the problem substituted, or a node of what was put at the variable. -/
theorem eqnSubterms_map_substEqn {ρ : Subst S α α} {eqs : List (Rule S α)}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ eqnSubterms (eqs.map (substEqn ρ))) :
    (∃ w ∈ eqnSubterms eqs, q = (⟨w.1, w.2.subst ρ⟩ : (υ : S.Srt) × Term S α υ)) ∨
      ∃ z ∈ eqnVars eqs, q ∈ (ρ z.1 z.2).subterms := by
  obtain ⟨e', he', hq'⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rcases hq' with h | h
  · rw [lhs_substEqn] at h
    rcases Term.subterms_subst e.lhs ρ h with hc | hc
    · obtain ⟨w, hw, rfl⟩ := hc
      exact Or.inl ⟨w, Set.mem_biUnion he (Or.inl hw), rfl⟩
    · obtain ⟨z, hz, hqz⟩ := Set.mem_iUnion₂.mp hc
      exact Or.inr ⟨z, (varFinset_subset_eqnVars he).1 (Finset.mem_coe.mp hz), hqz⟩
  · rw [rhs_substEqn] at h
    rcases Term.subterms_subst e.rhs ρ h with hc | hc
    · obtain ⟨w, hw, rfl⟩ := hc
      exact Or.inl ⟨w, Set.mem_biUnion he (Or.inr hw), rfl⟩
    · obtain ⟨z, hz, hqz⟩ := Set.mem_iUnion₂.mp hc
      exact Or.inr ⟨z, (varFinset_subset_eqnVars he).2 (Finset.mem_coe.mp hz), hqz⟩

/-- **The elimination step's transfer.** The occurs check `x ∉ var(u)` is what makes a node of `u`
immune to the elimination, so that reading it through the recursive unifier and through the
composite agree; everything else is the two inclusions above. -/
theorem mguClosed_elim {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∉ u.varFinset) {rest : List (Rule S α)} {σ : Subst S α α}
    (h : MguClosed σ (rest.map (substEqn (Term.substVar x u)))) :
    MguClosed ((Term.substVar x u).comp σ) ((⟨τ, Term.var x, u⟩ : Rule S α) :: rest) := by
  have hu : Term.subterms u
      ⊆ eqnSubterms ((⟨τ, Term.var x, u⟩ : Rule S α) :: rest) :=
    fun w hw => Set.mem_biUnion (List.mem_cons_self ..) (Or.inr hw)
  have hrestE : eqnSubterms rest
      ⊆ eqnSubterms ((⟨τ, Term.var x, u⟩ : Rule S α) :: rest) :=
    eqnSubterms_mono fun e he => List.mem_cons_of_mem _ he
  have hρne : ∀ z : Sigma α, z ≠ (⟨τ, x⟩ : Sigma α) →
      Term.substVar x u z.1 z.2 = Term.var z.2 :=
    fun z hz => Term.substVar_of_ne x u z.2 hz
  have hcomp : ∀ w ∈ Term.subterms u,
      w.2.subst ((Term.substVar x u).comp σ) = w.2.subst σ := by
    intro w hw
    rw [Term.subst_comp]
    congr 1
    refine Term.subst_eq_self_of_eq_var fun z hz => hρne z fun hc => hx ?_
    exact hc ▸ Term.varFinset_subset_of_mem_subterms hw hz
  -- a node of the eliminated problem, read through the recursive unifier, is one of the problem's
  have key : ∀ w ∈ eqnSubterms (rest.map (substEqn (Term.substVar x u))),
      ∃ w' ∈ eqnSubterms ((⟨τ, Term.var x, u⟩ : Rule S α) :: rest),
        (⟨w.1, w.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)
          = ⟨w'.1, w'.2.subst ((Term.substVar x u).comp σ)⟩ := by
    intro w hw
    rcases eqnSubterms_map_substEqn hw with ⟨w₀, hw₀, hweq⟩ | ⟨z, hz, hzq⟩
    · subst hweq
      exact ⟨w₀, hrestE hw₀, by rw [Term.subst_comp]⟩
    · by_cases hzx : z = (⟨τ, x⟩ : Sigma α)
      · subst hzx
        change w ∈ (Term.substVar x u τ x).subterms at hzq
        rw [Term.substVar_self] at hzq
        exact ⟨w, hu hzq, by rw [hcomp w hzq]⟩
      · rw [hρne z hzx, Term.subterms_var, Set.mem_singleton_iff] at hzq
        subst hzq
        refine ⟨⟨z.1, Term.var z.2⟩, hrestE (var_mem_eqnSubterms hz), ?_⟩
        change (⟨z.1, σ z.1 z.2⟩ : (υ : S.Srt) × Term S α υ)
          = ⟨z.1, (Term.substVar x u z.1 z.2).subst σ⟩
        rw [hρne z hzx, Term.subst_var]
  intro p hp q hq
  by_cases hpx : p = (⟨τ, x⟩ : Sigma α)
  · subst hpx
    change q ∈ ((Term.substVar x u τ x).subst σ).subterms at hq
    rw [Term.substVar_self] at hq
    rcases Term.subterms_subst u σ hq with hc | hc
    · obtain ⟨w, hw, rfl⟩ := hc
      exact ⟨w, hu hw, by rw [hcomp w hw]⟩
    · obtain ⟨z, hz, hzq⟩ := Set.mem_iUnion₂.mp hc
      have hzx : z ≠ (⟨τ, x⟩ : Sigma α) := fun hc' => hx (hc' ▸ Finset.mem_coe.mp hz)
      by_cases hσz : σ z.1 z.2 = Term.var z.2
      · rw [hσz, Term.subterms_var, Set.mem_singleton_iff] at hzq
        subst hzq
        refine ⟨⟨z.1, Term.var z.2⟩, hu (Term.var_mem_subterms (Finset.mem_coe.mp hz)), ?_⟩
        change (⟨z.1, Term.var z.2⟩ : (υ : S.Srt) × Term S α υ)
          = ⟨z.1, (Term.substVar x u z.1 z.2).subst σ⟩
        rw [hρne z hzx, Term.subst_var, hσz]
      · obtain ⟨w, hw, heq⟩ := h z hσz q hzq
        obtain ⟨w', hw', heq'⟩ := key w hw
        exact ⟨w', hw', heq.trans heq'⟩
  · have hval : ((Term.substVar x u).comp σ) p.1 p.2 = σ p.1 p.2 := by
      change (Term.substVar x u p.1 p.2).subst σ = σ p.1 p.2
      rw [hρne p hpx, Term.subst_var]
    rw [hval] at hp hq
    obtain ⟨w, hw, heq⟩ := h p hp q hq
    obtain ⟨w', hw', heq'⟩ := key w hw
    exact ⟨w', hw', heq.trans heq'⟩

end ClosedDec

/-! ## The symbols of a problem, and of its unifier

§4.6's small-witness property asks what symbols the solution it exhibits may use, and the answer
comes from here: the algorithm's images are built from the problem's own terms, so a symbol of an
image is a symbol of the problem. The statement is carried through the construction beside
`MguClosed`, and `Mgu.eqnOccursOp_of_occurs` then lifts it to **every** most general unifier whose
support and images meet §4.1's conventions, by the renaming between two most general unifiers that
the universal property itself produces.
-/

/-- **A symbol of a unification problem**: one occurring in a side of one of its equations. -/
def EqnOccursOp (f : S.Op) (eqs : List (Rule S α)) : Prop :=
  ∃ e ∈ eqs, Occurs f e.lhs ∨ Occurs f e.rhs

theorem EqnOccursOp.mono {f : S.Op} {eqs eqs' : List (Rule S α)} (h : EqnOccursOp f eqs)
    (hsub : ∀ e ∈ eqs, e ∈ eqs') : EqnOccursOp f eqs' := by
  obtain ⟨e, he, hf⟩ := h
  exact ⟨e, hsub e he, hf⟩

/-- **Substituting into a problem adds only the substitution's own symbols.** -/
theorem eqnOccursOp_map_substEqn {f : S.Op} {eqs : List (Rule S α)} {ρ : Subst S α α}
    (h : EqnOccursOp f (eqs.map (substEqn ρ))) :
    EqnOccursOp f eqs ∨ ∃ (υ : S.Srt) (y : α υ), Occurs f (ρ υ y) := by
  obtain ⟨e, he, hf⟩ := h
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  rcases hf with hf | hf
  · rw [lhs_substEqn] at hf
    exact (occurs_subst hf).imp (fun h' => ⟨e₀, he₀, Or.inl h'⟩) id
  · rw [rhs_substEqn] at hf
    exact (occurs_subst hf).imp (fun h' => ⟨e₀, he₀, Or.inr h'⟩) id

/-- **A symbol of a substituted term comes from the term or from one of the variables it has.**
The sharper reading of `occurs_subst`: the variable the symbol comes through is one of the term's
own, which is what lets the mgus' renaming be read at it. -/
theorem occurs_subst_mem [DecidableEq (Sigma α)] {f : S.Op} {τ : S.Srt} {t : Term S α τ}
    {σ : Subst S α α} (h : Occurs f (t.subst σ)) :
    Occurs f t ∨ ∃ z ∈ t.varFinset, Occurs f (σ z.1 z.2) := by
  induction t with
  | var x => exact Or.inr ⟨⟨_, x⟩, by simp, h⟩
  | app g hg ts ih =>
    rw [Term.subst_app] at h
    cases h with
    | head _ _ => exact Or.inl (Occurs.head hg ts)
    | arg _ i hi =>
      rcases ih i hi with h' | ⟨z, hz, h'⟩
      · exact Or.inl (Occurs.arg ts i h')
      · refine Or.inr ⟨z, ?_, h'⟩
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩

/-- **And decomposing one adds nothing**: the arguments' symbols are the application's. -/
theorem eqnOccursOp_decompose {f g : S.Op} {υ : S.Srt} {hf hg : S.resSort g = υ}
    {ts us : (i : Fin (S.arity g)) → Term S α (S.argSort g i)} {rest : List (Rule S α)}
    (h : EqnOccursOp f ((List.ofFn fun i => (⟨S.argSort g i, ts i, us i⟩ : Rule S α)) ++ rest)) :
    EqnOccursOp f ((⟨υ, Term.app g hf ts, Term.app g hg us⟩ : Rule S α) :: rest) := by
  obtain ⟨e, he, hocc⟩ := h
  rcases List.mem_append.mp he with he' | he'
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he'
    refine ⟨⟨υ, Term.app g hf ts, Term.app g hg us⟩, List.mem_cons_self .., ?_⟩
    exact hocc.imp (fun h' => Occurs.arg ts i h') fun h' => Occurs.arg us i h'
  · exact ⟨e, List.mem_cons_of_mem _ he', hocc⟩

/-! ## The existence of an idempotent most general unifier -/

section Existence

variable [DecidableEq (Sigma α)]

/-- The algorithm, as an induction on the number of variables and then on the size. -/
theorem exists_mgu_aux : ∀ (n : Nat) (eqs : List (Rule S α)), (eqnVars eqs).card ≤ n →
    (∃ θ : Subst S α α, UnifiesAll θ eqs) → ∃ σ : Subst S α α, Mgu σ eqs ∧
      (∀ p q : Sigma α, q ∈ (σ p.1 p.2).varFinset → q = p ∨ q ∈ eqnVars eqs) ∧
      MguClosed σ eqs ∧
      ∀ (p : Sigma α) (f : S.Op), Occurs f (σ p.1 p.2) → EqnOccursOp f eqs := by
  intro n
  induction n with
  | zero =>
    -- no variables: a unifier exists only if the equations are identities, and then so is one
    intro eqs hcard hu
    obtain ⟨θ, hθ⟩ := hu
    have hempty : eqnVars eqs = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨Term.idSubst, mgu_id fun e he => ?_, fun p q hq => Or.inl (by simpa using hq),
      mguClosed_id, fun _ _ hf => absurd hf Occurs.var_inv⟩
    obtain ⟨hl, hr⟩ := varFinset_subset_eqnVars he
    have hl' : e.lhs.varFinset = ∅ := Finset.subset_empty.mp (hempty ▸ hl)
    have hr' : e.rhs.varFinset = ∅ := Finset.subset_empty.mp (hempty ▸ hr)
    have h3 : e.lhs.subst θ = e.rhs.subst θ := hθ e he
    rw [Term.subst_eq_self_of_eq_var_empty hl' θ,
      Term.subst_eq_self_of_eq_var_empty hr' θ] at h3
    exact h3
  | succ n ihn =>
    have inner : ∀ (m : Nat) (eqs : List (Rule S α)), (eqnVars eqs).card ≤ n + 1 →
        eqnSize eqs ≤ m → (∃ θ : Subst S α α, UnifiesAll θ eqs) →
        ∃ σ : Subst S α α, Mgu σ eqs ∧
          (∀ p q : Sigma α, q ∈ (σ p.1 p.2).varFinset → q = p ∨ q ∈ eqnVars eqs) ∧
          MguClosed σ eqs ∧
          ∀ (p : Sigma α) (f : S.Op), Occurs f (σ p.1 p.2) → EqnOccursOp f eqs := by
      intro m
      induction m with
      | zero =>
        intro eqs _ hsize _
        cases eqs with
        | nil =>
          exact ⟨Term.idSubst, mgu_id (by simp), fun p q hq => Or.inl (by simpa using hq),
            mguClosed_id, fun _ _ hf => absurd hf Occurs.var_inv⟩
        | cons e rest =>
          rw [eqnSize_cons] at hsize
          have h1 := Term.size_pos e.lhs
          have h2 := Term.size_pos e.rhs
          omega
      | succ m ihm =>
        intro eqs hcard hsize hu
        cases eqs with
        | nil =>
          exact ⟨Term.idSubst, mgu_id (by simp), fun p q hq => Or.inl (by simpa using hq),
            mguClosed_id, fun _ _ hf => absurd hf Occurs.var_inv⟩
        | cons e rest =>
          obtain ⟨θ, hθ⟩ := hu
          obtain ⟨υ, t, u⟩ := e
          have hcardR : (eqnVars rest).card ≤ n + 1 :=
            le_trans (Finset.card_le_card (by
              rw [eqnVars_cons]
              exact Finset.subset_union_right)) hcard
          have hsizeR : eqnSize rest ≤ m := by
            rw [eqnSize_cons] at hsize
            have h1 := Term.size_pos (Rule.lhs (⟨υ, t, u⟩ : Rule S α))
            have h2 := Term.size_pos (Rule.rhs (⟨υ, t, u⟩ : Rule S α))
            omega
          by_cases htu : t = u
          · -- a trivial equation: drop it
            subst htu
            obtain ⟨σ, hm, himg, hcl, hops⟩ := ihm rest hcardR hsizeR
              ⟨θ, fun e he => hθ e (List.mem_cons_of_mem _ he)⟩
            refine ⟨σ, hm.congr fun θ' => (unifiesAll_drop_head θ').symm, fun p q hq => ?_,
              hcl.mono (eqnSubterms_mono fun e he => List.mem_cons_of_mem _ he),
              fun p f hf => (hops p f hf).mono fun e he => List.mem_cons_of_mem _ he⟩
            exact (himg p q hq).imp id fun h => Finset.mem_union_right _ h
          · cases t with
            | var x =>
              by_cases hx : (⟨υ, x⟩ : Sigma α) ∈ u.varFinset
              · -- the occurs check fails, so there was no unifier
                exact absurd (hθ _ (List.mem_cons_self ..))
                  (not_unifies_var_of_mem hx (fun hc => htu hc.symm) θ)
              · -- eliminate `x`
                have hθx : θ υ x = u.subst θ := hθ _ (List.mem_cons_self ..)
                have hρθ : (Term.substVar x u).comp θ = θ := by
                  funext υ' y'
                  by_cases hy : (⟨υ', y'⟩ : Sigma α) = ⟨υ, x⟩
                  · simp only [Sigma.mk.injEq] at hy
                    obtain ⟨rfl, h2⟩ := hy
                    cases eq_of_heq h2
                    rw [Subst.comp, Term.substVar_self, ← hθx]
                  · rw [Subst.comp, Term.substVar_of_ne _ _ _ hy, Term.subst_var]
                obtain ⟨σ, hm, himg, hcl, hops⟩ := ihn (rest.map (substEqn (Term.substVar x u)))
                  (Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_eqnVars_lt_of_elim hx rest) hcard))
                  ⟨θ, by
                    rw [unifiesAll_map_substEqn, hρθ]
                    exact fun e he => hθ e (List.mem_cons_of_mem _ he)⟩
                refine ⟨_, Mgu.elim hx hm, fun p q hq => ?_, mguClosed_elim hx hcl,
                  fun p f' hf' => ?_⟩
                · -- what the elimination puts there is the equation's other side
                  rw [Subst.comp, Term.varFinset_subst, Finset.mem_biUnion] at hq
                  obtain ⟨r, hr, hq⟩ := hq
                  rcases himg r q hq with heq | hmem
                  · rcases Term.varFinset_substVar x u p.2 hr with hru | hrp
                    · exact Or.inr (heq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hru))
                    · exact Or.inl (heq.trans hrp)
                  · exact Or.inr (Finset.mem_of_mem_erase
                      (eqnVars_map_substEqn_subset hx rest hmem))
                · -- and its symbols are the problem's, that side being one of its terms
                  rw [Subst.comp] at hf'
                  rcases occurs_subst hf' with hf'' | ⟨υ', z, hf''⟩
                  · exact ⟨⟨υ, Term.var x, u⟩, List.mem_cons_self .., Or.inr
                      (occurs_substVar hf'')⟩
                  · rcases eqnOccursOp_map_substEqn (hops ⟨υ', z⟩ f' hf'') with h' | ⟨υ'', z', h'⟩
                    · exact h'.mono fun e he => List.mem_cons_of_mem _ he
                    · exact ⟨⟨υ, Term.var x, u⟩, List.mem_cons_self .., Or.inr
                        (occurs_substVar h')⟩
            | app f hf ts =>
              cases u with
              | var y =>
                by_cases hy : (⟨υ, y⟩ : Sigma α) ∈ (Term.app f hf ts).varFinset
                · exact absurd ((hθ _ (List.mem_cons_self ..)).symm)
                    (not_unifies_var_of_mem hy (fun hc => htu hc) θ)
                · -- eliminate `y`, the equation being the other way round
                  have hθy : θ υ y = (Term.app f hf ts).subst θ :=
                    (hθ _ (List.mem_cons_self ..)).symm
                  have hρθ : (Term.substVar y (Term.app f hf ts)).comp θ = θ := by
                    funext υ' y'
                    by_cases hy' : (⟨υ', y'⟩ : Sigma α) = ⟨υ, y⟩
                    · simp only [Sigma.mk.injEq] at hy'
                      obtain ⟨rfl, h2⟩ := hy'
                      cases eq_of_heq h2
                      rw [Subst.comp, Term.substVar_self, ← hθy]
                    · rw [Subst.comp, Term.substVar_of_ne _ _ _ hy', Term.subst_var]
                  have hsame : eqnVars ((⟨υ, Term.var y, Term.app f hf ts⟩ : Rule S α) :: rest)
                      = eqnVars ((⟨υ, Term.app f hf ts, Term.var y⟩ : Rule S α) :: rest) := by
                    rw [eqnVars_cons, eqnVars_cons]
                    change (Term.var y).varFinset ∪ (Term.app f hf ts).varFinset ∪ _
                      = (Term.app f hf ts).varFinset ∪ (Term.var y).varFinset ∪ _
                    rw [Finset.union_comm (Term.var y).varFinset]
                  have hcard' : (eqnVars (rest.map
                      (substEqn (Term.substVar y (Term.app f hf ts))))).card ≤ n := by
                    have hlt : (eqnVars (rest.map
                        (substEqn (Term.substVar y (Term.app f hf ts))))).card
                        < (eqnVars ((⟨υ, Term.var y, Term.app f hf ts⟩ : Rule S α) :: rest)).card :=
                      card_eqnVars_lt_of_elim hy rest
                    rw [hsame] at hlt
                    omega
                  obtain ⟨σ, hm, himg, hcl, hops⟩ :=
                    ihn (rest.map (substEqn (Term.substVar y (Term.app f hf ts))))
                    hcard'
                    ⟨θ, by
                      rw [unifiesAll_map_substEqn, hρθ]
                      exact fun e he => hθ e (List.mem_cons_of_mem _ he)⟩
                  refine ⟨_, Mgu.elim' hy hm, fun p q hq => ?_,
                    (mguClosed_elim hy hcl).mono (le_of_eq eqnSubterms_swap_head),
                    fun p g₀ hg₀ => ?_⟩
                  · rw [Subst.comp, Term.varFinset_subst, Finset.mem_biUnion] at hq
                    obtain ⟨r, hr, hq⟩ := hq
                    rcases himg r q hq with heq | hmem
                    · rcases Term.varFinset_substVar y (Term.app f hf ts) p.2 hr with hru | hrp
                      · exact Or.inr (heq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hru))
                      · exact Or.inl (heq.trans hrp)
                    · refine Or.inr ?_
                      have h1 := Finset.mem_of_mem_erase
                        (eqnVars_map_substEqn_subset hy rest hmem)
                      rwa [hsame] at h1
                  · -- and its symbols are the problem's, the term put in being the other side
                    rw [Subst.comp] at hg₀
                    rcases occurs_subst hg₀ with hg₁ | ⟨υ', z, hg₁⟩
                    · exact ⟨⟨υ, Term.app f hf ts, Term.var y⟩, List.mem_cons_self ..,
                        Or.inl (occurs_substVar hg₁)⟩
                    · rcases eqnOccursOp_map_substEqn (hops ⟨υ', z⟩ g₀ hg₁) with h' | ⟨υ'', z', h'⟩
                      · exact h'.mono fun e he => List.mem_cons_of_mem _ he
                      · exact ⟨⟨υ, Term.app f hf ts, Term.var y⟩, List.mem_cons_self ..,
                          Or.inl (occurs_substVar h')⟩
              | app g hg us =>
                by_cases hfg : f = g
                · -- decompose
                  subst hfg
                  obtain ⟨σ, hm, himg, hcl, hops⟩ := ihm
                    ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest)
                    (le_trans (Finset.card_le_card (eqnVars_decompose_subset rest)) hcard)
                    (Nat.lt_succ_iff.mp (lt_of_lt_of_le (eqnSize_decompose_lt rest) hsize))
                    ⟨θ, (unifiesAll_decompose θ).mp hθ⟩
                  exact ⟨σ, hm.congr fun θ' => (unifiesAll_decompose θ').symm,
                    (fun p q hq => (himg p q hq).imp id fun h =>
                      eqnVars_decompose_subset rest h),
                    hcl.mono (eqnSubterms_decompose_subset rest),
                    fun p g₀ hg₀ => eqnOccursOp_decompose (hops p g₀ hg₀)⟩
                · -- the head symbols clash, so there was no unifier
                  exact absurd (hθ _ (List.mem_cons_self ..)) (not_unifies_app_of_ne hfg θ)
    intro eqs hcard hu
    exact inner (eqnSize eqs) eqs hcard le_rfl hu

/-- **A unifiable problem has an idempotent most general unifier**, whose support lies inside the
variables of the problem. This is the `mgu` of §2.2 — except that §4.1 fixes *which* most general
unifier it means, by an orientation convention ("this algorithm substitutes the variables of its
second argument by preference", `procedure.tex:1235`): a proof that needs that convention will have
to add it, since a most general unifier is unique only up to a renaming. -/
theorem exists_mgu {eqs : List (Rule S α)} (h : ∃ θ : Subst S α α, UnifiesAll θ eqs) :
    ∃ σ : Subst S α α, Mgu σ eqs ∧ σ.SuppIn (eqnVars eqs) ∧ σ.ImgIn (eqnVars eqs) ∧
      MguClosed σ eqs ∧
      ∀ (p : Sigma α) (f : S.Op), Occurs f (σ p.1 p.2) → EqnOccursOp f eqs := by
  obtain ⟨σ, hm, himg, hcl, hops⟩ := exists_mgu_aux (eqnVars eqs).card eqs le_rfl h
  have hsupp : ∀ p : Sigma α, (σ.restrict (eqnVars eqs)) p.1 p.2 ≠ Term.var p.2 →
      p ∈ eqnVars eqs := by
    intro p hp
    by_contra hc
    exact hp (by simp [Subst.restrict, hc])
  have hres : ∀ p ∈ eqnVars eqs, (σ.restrict (eqnVars eqs)) p.1 p.2 = σ p.1 p.2 := by
    intro p hp
    simp [Subst.restrict, hp]
  -- the restriction agrees with `σ` on every node of the problem, those being over its variables
  have hnode : ∀ w ∈ eqnSubterms eqs,
      w.2.subst (σ.restrict (eqnVars eqs)) = w.2.subst σ :=
    fun w hw => Term.subst_congr fun z hz =>
      hres z (varFinset_subset_eqnVars_of_mem_eqnSubterms hw hz)
  refine ⟨σ.restrict (eqnVars eqs), hm.restrict, σ.suppIn_restrict _,
    fun p hp q hq => ?_, fun p hp q hq => ?_, fun p f hf => ?_⟩
  · rw [hres p hp] at hq
    exact (himg p q hq).elim (fun h1 => h1 ▸ hp) id
  · rw [hres p (hsupp p hp)] at hq
    obtain ⟨w, hw, rfl⟩ := hcl p (by rwa [← hres p (hsupp p hp)]) q hq
    exact ⟨w, hw, by rw [hnode w hw]⟩
  · by_cases hp : p ∈ eqnVars eqs
    · rw [hres p hp] at hf
      exact hops p f hf
    · rw [show (σ.restrict (eqnVars eqs)) p.1 p.2 = Term.var p.2 by
        simp [Subst.restrict, hp]] at hf
      exact absurd hf Occurs.var_inv

end Existence

/-! ## `MguClosed` is a property of every most general unifier

The algorithm's own invariant is what proves it (`exists_mgu`), but it is not special to the
algorithm: **any** most general unifier has it. The reason is that the two mgus factor through each
other, and the factorisation is forced to be a *renaming* exactly where it matters. Let `σ` be the
algorithm's and `μ` any other; then `μ = σμ` and `σ = μσ` (`Mgu.general`, read both ways), and:

* `μ` moves no variable the problem does not have — if `p ∉ var(eqs)` then `σ p = p`, so
  `(μ p)σ = p`, so `μ p` is a variable whose `σ`-image is `p`, and `σ`'s images staying inside
  `var(eqs)` forces that variable to be `p` itself;
* at a variable `z` of one of `σ`'s images, `σ z = z` (idempotence), so `(μ z)σ = z` and `μ z` is a
  **variable**.

Reading `μ p = (σ p)μ` through `subterms_subst`, a node of `μ p` is then either a node of `σ p`
substituted — and those are instances of nodes of the problem, by the algorithm's invariant and
`σμ = μ` — or a node of `μ z` for `z` a variable of `σ p`, and there `μ z` is a single variable,
which is `(var z)μ` with `var z` a node of the problem.

So that reading is not a property of *that* algorithm, as `SuppIn` and `ImgIn` are: it is a theorem
about most general unifiers.
-/

section ClosedMgu

/-- **Every most general unifier is closed**: every node of every image is an instance of a node of
the problem. -/
theorem MguClosed.of_mgu {μ : Subst S α α} {eqs : List (Rule S α)} (h : Mgu μ eqs) :
    MguClosed μ eqs := by
  classical
  obtain ⟨σ, hm, hsupp, himg, hcl, -⟩ := exists_mgu ⟨μ, h.unifies⟩
  -- the two mgus factor through each other
  have hσμ : ∀ p : Sigma α, μ p.1 p.2 = (σ p.1 p.2).subst μ :=
    fun p => hm.general μ h.unifies p.1 p.2
  have hμσ : ∀ p : Sigma α, σ p.1 p.2 = (μ p.1 p.2).subst σ :=
    fun p => h.general σ hm.unifies p.1 p.2
  -- so `μ` moves no variable the problem does not have
  have hμsupp : ∀ p : Sigma α, p ∉ eqnVars eqs → μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    have h1 : (μ p.1 p.2).subst σ = Term.var p.2 := by rw [← hμσ p, hsupp p hp]
    obtain ⟨y, hy⟩ := Term.exists_var_of_subst_eq_var h1
    rw [hy] at h1 ⊢
    rw [Term.subst_var] at h1
    by_cases hy' : (⟨p.1, y⟩ : Sigma α) ∈ eqnVars eqs
    · exact absurd (himg ⟨p.1, y⟩ hy' p (by rw [h1]; simp)) hp
    · rw [hsupp ⟨p.1, y⟩ hy'] at h1
      exact h1
  -- every node of one of `σ`'s images is an instance of a node of the problem, the variable it
  -- fixes included
  have hnodes : ∀ p : Sigma α, p ∈ eqnVars eqs → ∀ q ∈ (σ p.1 p.2).subterms,
      ∃ w ∈ eqnSubterms eqs, q = (⟨w.1, w.2.subst σ⟩ : (υ : S.Srt) × Term S α υ) := by
    intro p hp q hq
    by_cases hfix : σ p.1 p.2 = Term.var p.2
    · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hq
      exact ⟨⟨p.1, Term.var p.2⟩, var_mem_eqnSubterms hp, by rw [hq, Term.subst_var, hfix]⟩
    · exact hcl p hfix q hq
  intro p hp q hq
  have hpV : p ∈ eqnVars eqs := by
    by_contra hc
    exact hp (hμsupp p hc)
  rw [hσμ p] at hq
  rcases Term.subterms_subst (σ p.1 p.2) μ hq with hc | hc
  · obtain ⟨w, hw, rfl⟩ := hc
    obtain ⟨w₀, hw₀, rfl⟩ := hnodes p hpV w hw
    refine ⟨w₀, hw₀, ?_⟩
    change (⟨w₀.1, (w₀.2.subst σ).subst μ⟩ : (υ : S.Srt) × Term S α υ)
      = ⟨w₀.1, w₀.2.subst μ⟩
    rw [← Term.subst_comp]
    congr 1
    exact Term.subst_congr fun z _ => (hσμ z).symm
  · obtain ⟨z, hz, hzq⟩ := Set.mem_iUnion₂.mp hc
    have hzV : z ∈ eqnVars eqs := himg p hpV z (Finset.mem_coe.mp hz)
    have hzfix : σ z.1 z.2 = Term.var z.2 :=
      Term.eq_var_of_subst_eq_self (hm.idempotent p.1 p.2) z (Finset.mem_coe.mp hz)
    obtain ⟨y, hy⟩ := Term.exists_var_of_subst_eq_var
      (show (μ z.1 z.2).subst σ = Term.var z.2 by rw [← hμσ z, hzfix])
    rw [hy, Term.subterms_var, Set.mem_singleton_iff] at hzq
    exact ⟨⟨z.1, Term.var z.2⟩, var_mem_eqnSubterms hzV, by rw [hzq, Term.subst_var, hy]⟩

end ClosedMgu

/-! ## Two most general unifiers differ by a renaming

§2.2 says an mgu is unique "à un renommage près" and leaves it there; `prop:terminaison`'s first
clause needs it, because that is what makes a system's successors finitely many **modulo renaming**.
The proof is the factorisation read both ways. `Mgu.general` gives `μ = σμ` and `σ = μσ`, so at a
variable `p` that `σ` fixes, `(μ p)σ = p`: a term whose instance is a variable is a variable, so `μ
p` is some `y`, and reading the same equation back gives `σ y = p` while idempotence gives `μ y =
y`. So `μ` and `σ` restrict to mutually inverse maps between the variables each of them fixes, and
the substitution one composes with to get the other is that renaming.
-/

section Unique

variable {μ σ : Subst S α α} {eqs : List (Rule S α)}

/-- **At a variable one of them fixes, the other puts a variable.** -/
theorem Mgu.exists_var_of_fixed (hμ : Mgu μ eqs) (hσ : Mgu σ eqs) {p : Sigma α}
    (hp : σ p.1 p.2 = Term.var p.2) : ∃ y : α p.1, μ p.1 p.2 = Term.var y := by
  refine Term.exists_var_of_subst_eq_var (σ := σ) (x := p.2) ?_
  rw [← hμ.general σ hσ.unifies p.1 p.2, hp]

/-- **And the two are mutually inverse there**: the variable `μ` puts at `p` is one `μ` fixes, and
`σ` sends it back to `p`. -/
theorem Mgu.inverse_of_fixed (hμ : Mgu μ eqs) (hσ : Mgu σ eqs) {p : Sigma α}
    (hp : σ p.1 p.2 = Term.var p.2) {y : α p.1} (hy : μ p.1 p.2 = Term.var y) :
    μ p.1 y = Term.var y ∧ σ p.1 y = Term.var p.2 := by
  constructor
  · have h := hμ.idempotent p.1 p.2
    rw [hy, Term.subst_var] at h
    exact h
  · have h := hμ.general σ hσ.unifies p.1 p.2
    rw [hy, Term.subst_var, hp] at h
    exact h.symm

/-- **An mgu is determined by its support** — not merely up to renaming. If two most general
unifiers of the same problem move only the variables of one list `xs`, and one of them keeps the
*images*' variables out of `xs`, then they are **equal**: at a variable of `xs` the factorisation
`μ' p = (μ p)μ'` reads the second unifier inside the first's image, where it is the identity.

Read at the rules that unify, this is what makes `prop:terminaison`'s branching clause finite with
no renaming at all on the unifier's part: both conditions are premises of the rules — the support is
`xs` and the images avoid it (§4.1's convention) — so the unifier a step applies is a function of
the problem and of `xs`, and only the variables a rule *invents* have to be absorbed by a
renaming. -/
theorem Mgu.eq_of_suppIn [DecidableEq (Sigma α)] {eqs : List (Rule S α)} {μ μ' : Subst S α α}
    {xs : List (Sigma α)}
    (hμ : Mgu μ eqs) (hμ' : Mgu μ' eqs)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hsupp' : ∀ p : Sigma α, p ∉ xs → μ' p.1 p.2 = Term.var p.2)
    (himg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) :
    ∀ p : Sigma α, μ p.1 p.2 = μ' p.1 p.2 := by
  intro p
  by_cases hp : p ∈ xs
  · have h := hμ.general μ' hμ'.unifies p.1 p.2
    rw [h, Term.subst_eq_self_of_eq_var fun q hq => hsupp' q (himg p hp q hq)]
  · rw [hsupp p hp, hsupp' p hp]

/-- **Uniqueness up to renaming**, packaged: at every variable `σ` fixes, `μ` puts a variable that
it fixes itself and that `σ` sends back. With `μ = σμ` (`Mgu.general`) that says the substitution
turning one mgu into the other is a renaming on the variables that matter. -/
theorem Mgu.renaming_of_fixed (hμ : Mgu μ eqs) (hσ : Mgu σ eqs) (p : Sigma α)
    (hp : σ p.1 p.2 = Term.var p.2) :
    ∃ y : α p.1, μ p.1 p.2 = Term.var y ∧ μ p.1 y = Term.var y ∧
      σ p.1 y = Term.var p.2 := by
  obtain ⟨y, hy⟩ := hμ.exists_var_of_fixed hσ hp
  obtain ⟨h1, h2⟩ := hμ.inverse_of_fixed hσ hp hy
  exact ⟨y, hy, h1, h2⟩

/-- **And the renaming is injective where it acts**: two variables `σ` fixes that `μ` sends to the
same variable are equal, `σ` being the inverse. -/
theorem Mgu.injective_on_fixed (hμ : Mgu μ eqs) (hσ : Mgu σ eqs) {τ : S.Srt} {x y : α τ}
    (hx : σ τ x = Term.var x) (hy : σ τ y = Term.var y) (hxy : μ τ x = μ τ y) : x = y := by
  obtain ⟨z, hz, -, hinv⟩ := hμ.renaming_of_fixed hσ ⟨τ, x⟩ hx
  obtain ⟨z', hz', -, hinv'⟩ := hμ.renaming_of_fixed hσ ⟨τ, y⟩ hy
  change μ τ x = Term.var z at hz
  change μ τ y = Term.var z' at hz'
  change σ τ z = Term.var x at hinv
  change σ τ z' = Term.var y at hinv'
  rw [hz, hz'] at hxy
  obtain rfl : z = z' := Term.var.inj hxy
  exact Term.var.inj (hinv.symm.trans hinv')

/-- **So the terms the two produce are instances of each other**, by the factorisation alone:
reading `μ = σμ` at a term gives `(tσ)μ = tμ`. -/
theorem Mgu.subst_comp (hμ : Mgu μ eqs) (hσ : Mgu σ eqs) {τ : S.Srt} (t : Term S α τ) :
    (t.subst σ).subst μ = t.subst μ := by
  rw [Term.subst_subst]
  exact congrArg (fun θ : Subst S α α => t.subst θ)
    (funext fun υ => funext fun x => (hσ.general μ hμ.unifies υ x).symm)

/-- **And the substitution doing it is a renaming there**: every variable of `tσ` is one `σ` fixes,
by idempotence, so `μ` sends it to a variable — which is what makes `tμ` a *renaming* of `tσ` and
not merely an instance. -/
theorem Mgu.exists_var_of_mem_subst [DecidableEq (Sigma α)] (hμ : Mgu μ eqs) (hσ : Mgu σ eqs)
    {τ : S.Srt} {t : Term S α τ} {p : Sigma α} (hp : p ∈ (t.subst σ).varFinset) :
    ∃ y : α p.1, μ p.1 p.2 = Term.var y ∧ μ p.1 y = Term.var y ∧
      σ p.1 y = Term.var p.2 := by
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨z, -, hz⟩ := hp
  exact hμ.renaming_of_fixed hσ p (Subst.Idem.fixes_image hσ.idem hz)

end Unique

/-! ## §4.1's orientation convention, and what it gives at a simultaneous problem

`exists_mgu` fixes no orientation, and §4.1 does: "this algorithm substitutes the variables of its
second argument by preference", stated per equation (procedure.tex:1235–1243). §4.5 spends that
convention at a *simultaneous* problem, where its support form is false and its **image** form is
what the measure argument needs. This section proves the image form.
-/

section Orient

variable [DecidableEq (Sigma α)] {L : Finset (Sigma α)}

/-- **The shape §2.2's orientation convention needs**, read positionally: at every position where
the *left* side of an equation has a variable, the right side is a variable too or a term over `L`.

This is what makes the algorithm's variable step always substitute an `L`-term: the step eliminates
a variable against the equation's other side, and the only way it would put a non-`L` variable
anywhere is to meet a variable on the left and something more instantiated over fresh variables on
the right. The thesis' hypothesis — the left side is an *instance* of the right — implies it
(`orientOk_of_subst_eq`), and unlike that hypothesis it survives the algorithm's own
substitutions. -/
inductive OrientOk (L : Finset (Sigma α)) : ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Prop
  /-- The right side is a term over `L`: then so is every subterm of it. -/
  | ofR {τ : S.Srt} {a b : Term S α τ} (h : ↑b.varFinset ⊆ (L : Set (Sigma α))) : OrientOk L a b
  /-- The right side is a variable: the step eliminates *it*, against the left side. -/
  | varR {τ : S.Srt} {a : Term S α τ} {z : α τ} : OrientOk L a (Term.var z)
  /-- Two applications of the same symbol: the step decomposes. -/
  | app {τ : S.Srt} {f : S.Op} {hf hf' : S.resSort f = τ}
      {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
      (h : ∀ i, OrientOk L (ts i) (us i)) :
      OrientOk L (Term.app f hf ts) (Term.app f hf' us)
  /-- Two applications of different symbols: the problem has no unifier at all. -/
  | clash {τ : S.Srt} {f g : S.Op} (hne : f ≠ g) {hf : S.resSort f = τ} {hg : S.resSort g = τ}
      {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
      {us : (i : Fin (S.arity g)) → Term S α (S.argSort g i)} :
      OrientOk L (Term.app f hf ts) (Term.app g hg us)

/-- **The thesis' hypothesis implies it**: if the left side is an instance of the right, then at a
position where the left has a variable the right cannot be an application. -/
theorem orientOk_of_subst_eq {θ : Subst S α α} :
    ∀ {τ : S.Srt} {a b : Term S α τ}, b.subst θ = a → OrientOk L a b
  | _, _, .var _, _ => .varR
  | _, a, .app g hg us, h => by
    subst h
    rw [Term.subst_app]
    exact .app fun i => orientOk_of_subst_eq rfl

/-- **At a variable on the left**, the right side is a variable or a term over `L`. -/
theorem OrientOk.at_var {τ : S.Srt} {x : α τ} {b : Term S α τ} (h : OrientOk L (Term.var x) b) :
    ↑b.varFinset ⊆ (L : Set (Sigma α)) ∨ ∃ z : α τ, b = Term.var z := by
  cases h with
  | ofR hb => exact Or.inl hb
  | varR => exact Or.inr ⟨_, rfl⟩

/-- **And it decomposes.** -/
theorem OrientOk.at_app {τ : S.Srt} {f : S.Op} {hf hf' : S.resSort f = τ}
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : OrientOk L (Term.app f hf ts) (Term.app f hf' us)) (i : Fin (S.arity f)) :
    OrientOk L (ts i) (us i) := by
  cases h with
  | ofR hb =>
    refine .ofR fun p hp => hb ?_
    rw [Term.varFinset_app, Finset.coe_biUnion]
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hp
  | app h => exact h i
  | clash hne => exact absurd rfl hne

/-- **A substitution whose non-trivial images are terms over `L` keeps a term over `L` there.** -/
theorem varFinset_subst_subset {ν : Subst S α α}
    (hν : ∀ p : Sigma α, ν p.1 p.2 = Term.var p.2 ∨
      ↑(ν p.1 p.2).varFinset ⊆ (L : Set (Sigma α)))
    {τ : S.Srt} (c : Term S α τ) (hc : ↑c.varFinset ⊆ (L : Set (Sigma α))) :
    ↑(c.subst ν).varFinset ⊆ (L : Set (Sigma α)) := by
  intro p hp
  rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨r, hr, hp⟩ := hp
  rcases hν r with h1 | h1
  · rw [h1, Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact hc (Finset.mem_coe.mpr hr)
  · exact h1 (Finset.mem_coe.mpr hp)

/-- **And it survives a substitution whose non-trivial images are terms over `L`** — which is every
substitution the algorithm applies. -/
theorem OrientOk.subst {ν : Subst S α α}
    (hν : ∀ p : Sigma α, ν p.1 p.2 = Term.var p.2 ∨
      ↑(ν p.1 p.2).varFinset ⊆ (L : Set (Sigma α))) :
    ∀ {τ : S.Srt} {a b : Term S α τ}, OrientOk L a b →
      OrientOk L (a.subst ν) (b.subst ν) := by
  have hcl : ∀ {τ : S.Srt} (c : Term S α τ), ↑c.varFinset ⊆ (L : Set (Sigma α)) →
      ↑(c.subst ν).varFinset ⊆ (L : Set (Sigma α)) := fun c hc =>
    varFinset_subst_subset hν c hc
  intro τ a b h
  induction h with
  | ofR hb => exact .ofR (hcl _ hb)
  | @varR τ a z =>
    rcases hν ⟨τ, z⟩ with h1 | h1
    · rw [Term.subst_var]
      dsimp only at h1
      rw [h1]
      exact .varR
    · exact .ofR (by rw [Term.subst_var]; exact h1)
  | app _ ih => rw [Term.subst_app, Term.subst_app]; exact .app fun i => ih i
  | clash hne => rw [Term.subst_app, Term.subst_app]; exact .clash hne

/-- **A one-point substitution by an `L`-term moves nothing out of `L`.** -/
theorem substVar_imgIn {τ₀ : S.Srt} {x : α τ₀} {u : Term S α τ₀}
    (hu : ↑u.varFinset ⊆ (L : Set (Sigma α))) (p : Sigma α) :
    Term.substVar x u p.1 p.2 = Term.var p.2 ∨
      ↑(Term.substVar x u p.1 p.2).varFinset ⊆ (L : Set (Sigma α)) := by
  by_cases hp : (⟨p.1, p.2⟩ : Sigma α) = ⟨τ₀, x⟩
  · obtain ⟨rfl, h2⟩ := Sigma.mk.injEq .. ▸ hp
    obtain rfl : p.2 = x := eq_of_heq h2
    exact Or.inr (by rw [Term.substVar_self]; exact hu)
  · exact Or.inl (Term.substVar_of_ne x u p.2 hp)

/-- **So the two invariants survive an elimination**: the left sides stay terms over `L` and the
orientation is kept. -/
theorem lhs_and_orientOk_substEqn {τ₀ : S.Srt} {x : α τ₀} {u : Term S α τ₀}
    (hu : ↑u.varFinset ⊆ (L : Set (Sigma α))) {rest : List (Rule S α)}
    (hL : ∀ e ∈ rest, ↑e.lhs.varFinset ⊆ (L : Set (Sigma α)))
    (hor : ∀ e ∈ rest, OrientOk L e.lhs e.rhs) :
    (∀ e ∈ rest.map (substEqn (Term.substVar x u)),
        ↑e.lhs.varFinset ⊆ (L : Set (Sigma α))) ∧
      ∀ e ∈ rest.map (substEqn (Term.substVar x u)), OrientOk L e.lhs e.rhs := by
  constructor
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact varFinset_subst_subset (substVar_imgIn (L := L) hu) e₀.lhs (hL e₀ he₀)
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact (hor e₀ he₀).subst (substVar_imgIn (L := L) hu)

/-- **The algorithm with §2.2's orientation, as the induction that bounds the images.** The shape
of the recursion is `exists_mgu_aux`'s — the number of variables, then the size — and the one
difference is the variable case: where the unoriented algorithm eliminates whichever side is a
variable, this one eliminates the **right** side's whenever both are, which is §2.2's "substitue en
priorité les variables de son second argument" (procedure.tex:1069–1073). Everything the algorithm
substitutes is then a term over `L`, and so is every image of the unifier it returns. -/
theorem exists_mgu_oriented_aux : ∀ (n : Nat) (eqs : List (Rule S α)), (eqnVars eqs).card ≤ n →
    (∃ θ : Subst S α α, UnifiesAll θ eqs) →
    (∀ e ∈ eqs, ↑e.lhs.varFinset ⊆ (L : Set (Sigma α))) →
    (∀ e ∈ eqs, OrientOk L e.lhs e.rhs) →
    ∃ σ : Subst S α α, Mgu σ eqs ∧
      ∀ p q : Sigma α, q ∈ (σ p.1 p.2).varFinset → q = p ∨ q ∈ L := by
  intro n
  induction n with
  | zero =>
    intro eqs hcard hu _ _
    obtain ⟨θ, hθ⟩ := hu
    have hempty : eqnVars eqs = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    refine ⟨Term.idSubst, mgu_id fun e he => ?_, fun p q hq => Or.inl (by simpa using hq)⟩
    obtain ⟨hl, hr⟩ := varFinset_subset_eqnVars he
    have hl' : e.lhs.varFinset = ∅ := Finset.subset_empty.mp (hempty ▸ hl)
    have hr' : e.rhs.varFinset = ∅ := Finset.subset_empty.mp (hempty ▸ hr)
    have h3 : e.lhs.subst θ = e.rhs.subst θ := hθ e he
    rw [Term.subst_eq_self_of_eq_var_empty hl' θ,
      Term.subst_eq_self_of_eq_var_empty hr' θ] at h3
    exact h3
  | succ n ihn =>
    have inner : ∀ (m : Nat) (eqs : List (Rule S α)), (eqnVars eqs).card ≤ n + 1 →
        eqnSize eqs ≤ m → (∃ θ : Subst S α α, UnifiesAll θ eqs) →
        (∀ e ∈ eqs, ↑e.lhs.varFinset ⊆ (L : Set (Sigma α))) →
        (∀ e ∈ eqs, OrientOk L e.lhs e.rhs) →
        ∃ σ : Subst S α α, Mgu σ eqs ∧
          ∀ p q : Sigma α, q ∈ (σ p.1 p.2).varFinset → q = p ∨ q ∈ L := by
      intro m
      induction m with
      | zero =>
        intro eqs _ hsize _ _ _
        cases eqs with
        | nil =>
          exact ⟨Term.idSubst, mgu_id (by simp), fun p q hq => Or.inl (by simpa using hq)⟩
        | cons e rest =>
          rw [eqnSize_cons] at hsize
          have h1 := Term.size_pos e.lhs
          have h2 := Term.size_pos e.rhs
          omega
      | succ m ihm =>
        intro eqs hcard hsize hu hL hor
        cases eqs with
        | nil =>
          exact ⟨Term.idSubst, mgu_id (by simp), fun p q hq => Or.inl (by simpa using hq)⟩
        | cons e rest =>
          obtain ⟨θ, hθ⟩ := hu
          obtain ⟨υ, t, u⟩ := e
          have hLe : ↑t.varFinset ⊆ (L : Set (Sigma α)) := hL _ (List.mem_cons_self ..)
          have hore : OrientOk L t u := hor _ (List.mem_cons_self ..)
          have hLR : ∀ e ∈ rest, ↑e.lhs.varFinset ⊆ (L : Set (Sigma α)) :=
            fun e he => hL e (List.mem_cons_of_mem _ he)
          have horR : ∀ e ∈ rest, OrientOk L e.lhs e.rhs :=
            fun e he => hor e (List.mem_cons_of_mem _ he)
          have hcardR : (eqnVars rest).card ≤ n + 1 :=
            le_trans (Finset.card_le_card (by
              rw [eqnVars_cons]
              exact Finset.subset_union_right)) hcard
          have hsizeR : eqnSize rest ≤ m := by
            rw [eqnSize_cons] at hsize
            have h1 := Term.size_pos (Rule.lhs (⟨υ, t, u⟩ : Rule S α))
            have h2 := Term.size_pos (Rule.rhs (⟨υ, t, u⟩ : Rule S α))
            omega
          by_cases htu : t = u
          · subst htu
            obtain ⟨σ, hm, himg⟩ := ihm rest hcardR hsizeR
              ⟨θ, fun e he => hθ e (List.mem_cons_of_mem _ he)⟩ hLR horR
            exact ⟨σ, hm.congr fun θ' => (unifiesAll_drop_head θ').symm, himg⟩
          · cases t with
            | var x =>
              rcases hore.at_var with hu' | ⟨z, rfl⟩
              · -- the right side is a term over `L`: eliminate `x` against it
                by_cases hx : (⟨υ, x⟩ : Sigma α) ∈ u.varFinset
                · exact absurd (hθ _ (List.mem_cons_self ..))
                    (not_unifies_var_of_mem hx (fun hc => htu hc.symm) θ)
                · have hθx : θ υ x = u.subst θ := hθ _ (List.mem_cons_self ..)
                  have hρθ : (Term.substVar x u).comp θ = θ := by
                    funext υ' y'
                    by_cases hy : (⟨υ', y'⟩ : Sigma α) = ⟨υ, x⟩
                    · simp only [Sigma.mk.injEq] at hy
                      obtain ⟨rfl, h2⟩ := hy
                      cases eq_of_heq h2
                      rw [Subst.comp, Term.substVar_self, ← hθx]
                    · rw [Subst.comp, Term.substVar_of_ne _ _ _ hy, Term.subst_var]
                  obtain ⟨hL', hor'⟩ := lhs_and_orientOk_substEqn (L := L) hu' hLR horR
                  obtain ⟨σ, hm, himg⟩ := ihn (rest.map (substEqn (Term.substVar x u)))
                    (Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_eqnVars_lt_of_elim hx rest) hcard))
                    ⟨θ, by
                      rw [unifiesAll_map_substEqn, hρθ]
                      exact fun e he => hθ e (List.mem_cons_of_mem _ he)⟩ hL' hor'
                  refine ⟨_, Mgu.elim hx hm, fun p q hq => ?_⟩
                  rw [Subst.comp, Term.varFinset_subst, Finset.mem_biUnion] at hq
                  obtain ⟨r, hr, hq⟩ := hq
                  rcases himg r q hq with rfl | hmem
                  · rcases Term.varFinset_substVar x u p.2 hr with hru | hrp
                    · exact Or.inr (hu' (Finset.mem_coe.mpr hru))
                    · exact Or.inl hrp
                  · exact Or.inr hmem
              · -- both sides are variables: eliminate the **right** one, which is the orientation
                have hzx : (⟨υ, z⟩ : Sigma α) ∉ (Term.var x : Term S α υ).varFinset := by
                  rw [Term.varFinset_var, Finset.mem_singleton]
                  intro hc
                  obtain ⟨-, h2⟩ := Sigma.mk.injEq .. ▸ hc
                  exact htu (congrArg Term.var (eq_of_heq h2).symm)
                have hθz : θ υ z = (Term.var x : Term S α υ).subst θ :=
                  (hθ _ (List.mem_cons_self ..)).symm
                have hρθ : (Term.substVar z (Term.var x : Term S α υ)).comp θ = θ := by
                  funext υ' y'
                  by_cases hy : (⟨υ', y'⟩ : Sigma α) = ⟨υ, z⟩
                  · simp only [Sigma.mk.injEq] at hy
                    obtain ⟨rfl, h2⟩ := hy
                    cases eq_of_heq h2
                    rw [Subst.comp, Term.substVar_self, ← hθz]
                  · rw [Subst.comp, Term.substVar_of_ne _ _ _ hy, Term.subst_var]
                have hsame : eqnVars ((⟨υ, Term.var x, Term.var z⟩ : Rule S α) :: rest)
                    = eqnVars ((⟨υ, Term.var z, Term.var x⟩ : Rule S α) :: rest) := by
                  rw [eqnVars_cons, eqnVars_cons]
                  change (Term.var x).varFinset ∪ (Term.var z).varFinset ∪ _
                    = (Term.var z).varFinset ∪ (Term.var x).varFinset ∪ _
                  rw [Finset.union_comm (Term.var x).varFinset]
                have hcard' : (eqnVars (rest.map
                    (substEqn (Term.substVar z (Term.var x : Term S α υ))))).card ≤ n := by
                  have hlt := card_eqnVars_lt_of_elim hzx rest
                  rw [← hsame] at hlt
                  omega
                obtain ⟨hL', hor'⟩ := lhs_and_orientOk_substEqn (L := L)
                  (u := (Term.var x : Term S α υ)) hLe hLR horR
                obtain ⟨σ, hm, himg⟩ :=
                  ihn (rest.map (substEqn (Term.substVar z (Term.var x : Term S α υ)))) hcard'
                  ⟨θ, by
                    rw [unifiesAll_map_substEqn, hρθ]
                    exact fun e he => hθ e (List.mem_cons_of_mem _ he)⟩ hL' hor'
                refine ⟨_, Mgu.elim' hzx hm, fun p q hq => ?_⟩
                rw [Subst.comp, Term.varFinset_subst, Finset.mem_biUnion] at hq
                obtain ⟨r, hr, hq⟩ := hq
                rcases himg r q hq with rfl | hmem
                · rcases Term.varFinset_substVar z (Term.var x : Term S α υ) p.2 hr with hru | hrp
                  · exact Or.inr (hLe (Finset.mem_coe.mpr hru))
                  · exact Or.inl hrp
                · exact Or.inr hmem
            | app f hf ts =>
              cases u with
              | var y =>
                by_cases hy : (⟨υ, y⟩ : Sigma α) ∈ (Term.app f hf ts).varFinset
                · exact absurd ((hθ _ (List.mem_cons_self ..)).symm)
                    (not_unifies_var_of_mem hy (fun hc => htu hc) θ)
                · have hθy : θ υ y = (Term.app f hf ts).subst θ :=
                    (hθ _ (List.mem_cons_self ..)).symm
                  have hρθ : (Term.substVar y (Term.app f hf ts)).comp θ = θ := by
                    funext υ' y'
                    by_cases hy' : (⟨υ', y'⟩ : Sigma α) = ⟨υ, y⟩
                    · simp only [Sigma.mk.injEq] at hy'
                      obtain ⟨rfl, h2⟩ := hy'
                      cases eq_of_heq h2
                      rw [Subst.comp, Term.substVar_self, ← hθy]
                    · rw [Subst.comp, Term.substVar_of_ne _ _ _ hy', Term.subst_var]
                  have hsame : eqnVars ((⟨υ, Term.var y, Term.app f hf ts⟩ : Rule S α) :: rest)
                      = eqnVars ((⟨υ, Term.app f hf ts, Term.var y⟩ : Rule S α) :: rest) := by
                    rw [eqnVars_cons, eqnVars_cons]
                    change (Term.var y).varFinset ∪ (Term.app f hf ts).varFinset ∪ _
                      = (Term.app f hf ts).varFinset ∪ (Term.var y).varFinset ∪ _
                    rw [Finset.union_comm (Term.var y).varFinset]
                  have hcard' : (eqnVars (rest.map
                      (substEqn (Term.substVar y (Term.app f hf ts))))).card ≤ n := by
                    have hlt := card_eqnVars_lt_of_elim hy rest
                    rw [hsame] at hlt
                    omega
                  obtain ⟨hL', hor'⟩ := lhs_and_orientOk_substEqn (L := L) hLe hLR horR
                  obtain ⟨σ, hm, himg⟩ :=
                    ihn (rest.map (substEqn (Term.substVar y (Term.app f hf ts)))) hcard'
                    ⟨θ, by
                      rw [unifiesAll_map_substEqn, hρθ]
                      exact fun e he => hθ e (List.mem_cons_of_mem _ he)⟩ hL' hor'
                  refine ⟨_, Mgu.elim' hy hm, fun p q hq => ?_⟩
                  rw [Subst.comp, Term.varFinset_subst, Finset.mem_biUnion] at hq
                  obtain ⟨r, hr, hq⟩ := hq
                  rcases himg r q hq with rfl | hmem
                  · rcases Term.varFinset_substVar y (Term.app f hf ts) p.2 hr with hru | hrp
                    · exact Or.inr (hLe (Finset.mem_coe.mpr hru))
                    · exact Or.inl hrp
                  · exact Or.inr hmem
              | app g hg us =>
                by_cases hfg : f = g
                · subst hfg
                  have hLd : ∀ e : Rule S α, e ∈ (List.ofFn fun i =>
                      (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest →
                      ↑e.lhs.varFinset ⊆ (L : Set (Sigma α)) := by
                    intro e he
                    rcases List.mem_append.mp he with hc | hc
                    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
                      refine fun p hp => hLe ?_
                      rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
                      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hp⟩
                    · exact hLR e hc
                  have hord : ∀ e : Rule S α, e ∈ (List.ofFn fun i =>
                      (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest →
                      OrientOk L e.lhs e.rhs := by
                    intro e he
                    rcases List.mem_append.mp he with hc | hc
                    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
                      exact hore.at_app i
                    · exact horR e hc
                  obtain ⟨σ, hm, himg⟩ := ihm
                    ((List.ofFn fun i => (⟨S.argSort f i, ts i, us i⟩ : Rule S α)) ++ rest)
                    (le_trans (Finset.card_le_card (eqnVars_decompose_subset rest)) hcard)
                    (Nat.lt_succ_iff.mp (lt_of_lt_of_le (eqnSize_decompose_lt rest) hsize))
                    ⟨θ, (unifiesAll_decompose θ).mp hθ⟩ hLd hord
                  exact ⟨σ, hm.congr fun θ' => (unifiesAll_decompose θ').symm, himg⟩
                · exact absurd (hθ _ (List.mem_cons_self ..)) (not_unifies_app_of_ne hfg θ)
    intro eqs hcard hu hL hor
    exact inner (eqnSize eqs) eqs hcard le_rfl hu hL hor

/-- **§2.2's orientation convention, at a simultaneous problem and read at the images.** A unifiable
problem each of whose equations has its left side an *instance* of its right side, the left sides
being terms over `L`, has a most general unifier whose support lies in the problem's variables and
all of whose images are terms over `L`.

This is what §4.5 spends where it writes `supp(μ) ⊆ var(l₁,…,lₙ)`. The support claim itself is
**false** at a simultaneous problem whose right sides share variables — which a decomposition's `ȳ`
make them do — and this is the claim that is true and that the measure argument needs: read at a
`Context` step, it says the unifier carries no variable of the rewrite rule into the system, so
`Nres(Σμ) ⊆ Nres(Σ)`. -/
theorem exists_mgu_imgIn {eqs : List (Rule S α)}
    (hu : ∃ θ : Subst S α α, UnifiesAll θ eqs)
    (hL : ∀ e ∈ eqs, ↑e.lhs.varFinset ⊆ (L : Set (Sigma α)))
    (hinst : ∀ e ∈ eqs, ∃ θ : Subst S α α, e.rhs.subst θ = e.lhs) :
    ∃ σ : Subst S α α, Mgu σ eqs ∧ σ.SuppIn (eqnVars eqs) ∧
      ∀ p q : Sigma α, q ∈ (σ p.1 p.2).varFinset → q = p ∨ q ∈ L := by
  obtain ⟨σ, hm, himg⟩ := exists_mgu_oriented_aux (eqnVars eqs).card eqs le_rfl hu hL
    fun e he => let ⟨θ, hθ⟩ := hinst e he; orientOk_of_subst_eq hθ
  refine ⟨σ.restrict (eqnVars eqs), hm.restrict, σ.suppIn_restrict _, fun p q hq => ?_⟩
  by_cases hp : p ∈ eqnVars eqs
  · have hres : (σ.restrict (eqnVars eqs)) p.1 p.2 = σ p.1 p.2 := by
      simp [Subst.restrict, hp]
    rw [hres] at hq
    exact himg p q hq
  · have hres : (σ.restrict (eqnVars eqs)) p.1 p.2 = Term.var p.2 := by
      simp [Subst.restrict, hp]
    rw [hres, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inl (by simpa using hq)

end Orient

/-! ## An mgu's images, counted

§4.5's fifth component is a **count** of variables, and what the measure needs of a step's unifier
is that the count does not rise. The thesis asks for that through a convention on the unifier's
*support* which cannot be adopted; what is true is the orientation read at the **images**, and
`exists_mgu_imgIn` proves it — of *an* mgu of the problem, the one the algorithm produces with
§2.2's orientation.

The unifier a step applies need not be that one, and the two differ by a renaming (`Mgu.unique`'s
section). This is where that is spent: wherever the oriented mgu fixes a variable, any other mgu of
the same problem sends it to a **variable** (`Mgu.renaming_of_fixed`), and wherever the oriented one
moves it, the other's image is the oriented image's instance — whose variables are images of
variables the oriented one fixes. Either way every variable an arbitrary mgu puts into its images
is the image of a variable the oriented mgu fixes, and counting those is counting a subset of the
set the orientation gave. No injectivity is needed: the map goes the right way round.
-/

section Count

variable [DecidableEq (Sigma α)] {eqs : List (Rule S α)} {μ σ : Subst S α α}

/-- **An mgu does not put a variable inside its own image** — the occurs check, read off
idempotence. -/
theorem Mgu.notMem_varFinset_self (hσ : Mgu σ eqs) {p : Sigma α}
    (hp : σ p.1 p.2 ≠ Term.var p.2) : p ∉ (σ p.1 p.2).varFinset :=
  fun hmem => hp (Term.eq_var_of_subst_eq_self (hσ.idempotent p.1 p.2) p hmem)

/-- **The variables of an mgu's images are fixed by it** — the same reading of idempotence, and the
half of §4.5's `himg` that is free. -/
theorem Mgu.fix_of_mem_varFinset (hσ : Mgu σ eqs) {p q : Sigma α}
    (hq : q ∈ (σ p.1 p.2).varFinset) : σ q.1 q.2 = Term.var q.2 :=
  Term.eq_var_of_subst_eq_self (hσ.idempotent p.1 p.2) q hq

/-- **The orientation convention, read against a set of variables.** `exists_mgu_imgIn` puts the
images over the problem's left sides; this says the same against any set those variables lie in,
which is how the measure reads it: the set is `Nres(Σ)`, and the images carry no variable of the
rewrite rule into the system. The escape clause `q = p` of `exists_mgu_imgIn` is closed by the
occurs check. -/
theorem exists_mgu_imgIn_mem {eqs : List (Rule S α)} {N : Set (Sigma α)}
    (hu : ∃ θ : Subst S α α, UnifiesAll θ eqs)
    (hinst : ∀ e ∈ eqs, ∃ θ : Subst S α α, e.rhs.subst θ = e.lhs)
    (hlhs : ∀ e ∈ eqs, ∀ p ∈ e.lhs.varFinset, p ∈ N) :
    ∃ σ : Subst S α α, Mgu σ eqs ∧ σ.SuppIn (eqnVars eqs) ∧
      ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
        ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ N := by
  obtain ⟨σ, hm, hsupp, himg⟩ := exists_mgu_imgIn (L := eqnLhsVars eqs) hu
    (fun e he => lhs_varFinset_subset_eqnLhsVars he) hinst
  refine ⟨σ, hm, hsupp, fun p hp q hq => ?_⟩
  rcases himg p q hq with rfl | hqL
  · exact absurd hq (hm.notMem_varFinset_self hp)
  · obtain ⟨e, he, hqe⟩ := mem_eqnLhsVars_iff.mp hqL
    exact hlhs e he q hqe

/-- **An oriented mgu bounds every other mgu's images, by count.** `σ` is the oriented one: where
it moves a variable, the image's variables lie in `N` — and it fixes them, which is
`Mgu.fix_of_mem_varFinset`. `A` is the set of variables the count is read over: each of them is
either in `N` already or moved by `σ`. Then the variables `μ` puts into the images of `A` are no
more numerous than the variables of `N` that `σ` **fixes**, which is the sharp form: the count drops
by one for every variable of `N` the oriented unifier moves. -/
theorem ncard_varImg_le_fix_of_mgu_oriented {N A : Set (Sigma α)} (hμ : Mgu μ eqs)
    (hσ : Mgu σ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ N)
    (hA : ∀ p ∈ A, p ∈ N ∨ σ p.1 p.2 ≠ Term.var p.2) (hN : N.Finite) :
    (⋃ p ∈ A, ((μ p.1 p.2).varFinset : Set (Sigma α))).ncard
      ≤ (N ∩ {p : Sigma α | σ p.1 p.2 = Term.var p.2}).ncard := by
  classical
  set U := ⋃ p ∈ A, ((μ p.1 p.2).varFinset : Set (Sigma α)) with hU
  -- every variable of an image comes from a variable of `N` that the oriented mgu fixes
  have key : ∀ z : Sigma α, ∃ p : Sigma α, z ∈ U →
      p ∈ N ∧ σ p.1 p.2 = Term.var p.2 ∧ z ∈ ((μ p.1 p.2).varFinset : Set (Sigma α)) := by
    intro z
    by_cases hz : z ∈ U
    · rw [hU, Set.mem_iUnion₂] at hz
      obtain ⟨p, hp, hzp⟩ := hz
      by_cases hfix : σ p.1 p.2 = Term.var p.2
      · rcases hA p hp with hN' | hc
        · exact ⟨p, fun _ => ⟨hN', hfix, hzp⟩⟩
        · exact absurd hfix hc
      · -- the step's image is the oriented image's instance
        have hinst : μ p.1 p.2 = (σ p.1 p.2).subst μ := hσ.general μ hμ.unifies p.1 p.2
        rw [hinst, Finset.mem_coe, Term.varFinset_subst] at hzp
        obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hzp
        exact ⟨w, fun _ => ⟨himg p hfix w hw, hσ.fix_of_mem_varFinset hw, Finset.mem_coe.mpr hzw⟩⟩
    · exact ⟨z, fun h => absurd h hz⟩
  refine Set.ncard_le_ncard_of_injOn (fun z => (key z).choose)
    (fun z hz => ⟨((key z).choose_spec hz).1, ((key z).choose_spec hz).2.1⟩)
    (fun z hz z' hz' heq => ?_) (hN.subset Set.inter_subset_left)
  -- at a variable the oriented mgu fixes, the other puts a variable: one image, one preimage
  have heq' : (key z).choose = (key z').choose := heq
  obtain ⟨-, hfix, hzp⟩ := (key z).choose_spec hz
  obtain ⟨-, -, hzp'⟩ := (key z').choose_spec hz'
  obtain ⟨y, hy, -, -⟩ := hμ.renaming_of_fixed hσ ((key z).choose) hfix
  rw [← heq'] at hzp'
  rw [hy, Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hzp hzp'
  rw [hzp, hzp']

/-- **So the count does not rise.** -/
theorem ncard_varImg_le_of_mgu_oriented {N A : Set (Sigma α)} (hμ : Mgu μ eqs) (hσ : Mgu σ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ N)
    (hA : ∀ p ∈ A, p ∈ N ∨ σ p.1 p.2 ≠ Term.var p.2) (hN : N.Finite) :
    (⋃ p ∈ A, ((μ p.1 p.2).varFinset : Set (Sigma α))).ncard ≤ N.ncard :=
  le_trans (ncard_varImg_le_fix_of_mgu_oriented hμ hσ himg hA hN)
    (Set.ncard_le_ncard Set.inter_subset_left hN)

/-- **And it drops as soon as the oriented unifier moves a variable of `N`.** This is the other
branch of the repair §4.5's endgame needs: either the oriented most general unifier fixes the system
— and then it is a *matcher*, which is what §4.5's endgame reads — or it does not, and the fifth
component is strictly smaller. -/
theorem ncard_varImg_lt_of_mgu_oriented {N A : Set (Sigma α)} (hμ : Mgu μ eqs) (hσ : Mgu σ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ N)
    (hA : ∀ p ∈ A, p ∈ N ∨ σ p.1 p.2 ≠ Term.var p.2) (hN : N.Finite)
    {p₀ : Sigma α} (hp₀ : p₀ ∈ N) (hmv : σ p₀.1 p₀.2 ≠ Term.var p₀.2) :
    (⋃ p ∈ A, ((μ p.1 p.2).varFinset : Set (Sigma α))).ncard < N.ncard :=
  lt_of_le_of_lt (ncard_varImg_le_fix_of_mgu_oriented hμ hσ himg hA hN)
    (Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hc => hmv (hc hp₀).2⟩ hN)

/-- **A matcher is a most general unifier.** Let every equation's right side carry the left one as
an instance, by **one** substitution `ν` — a *common* matcher — whose support lies in the right
sides' variables and which fixes the left sides' (that is, the two sides' variables are disjoint,
which §4.1's "quitte à renommer" makes them). Then `ν` unifies, and it is most general: any unifier
`θ` satisfies `lᵢντ = lᵢτ`, so `ν` followed by `θ` is `θ` at every variable the right sides have,
and elsewhere `ν` is the identity. This is the branch where §4.5's convention on the support is
really true. -/
theorem mgu_of_matcher {eqs : List (Rule S α)} {ν : Subst S α α}
    (hmatch : ∀ e ∈ eqs, e.rhs.subst ν = e.lhs)
    (hsupp : ∀ p : Sigma α, (∀ e ∈ eqs, p ∉ e.rhs.varFinset) → ν p.1 p.2 = Term.var p.2)
    (hfix : ∀ e ∈ eqs, ∀ p ∈ e.lhs.varFinset, ν p.1 p.2 = Term.var p.2) : Mgu ν eqs := by
  refine ⟨fun e he => ?_, fun θ hθ τ x => ?_⟩
  · rw [Unifies, hmatch e he, Term.subst_eq_self_of_eq_var (hfix e he)]
  · by_cases hp : ∀ e ∈ eqs, (⟨τ, x⟩ : Sigma α) ∉ e.rhs.varFinset
    · rw [hsupp ⟨τ, x⟩ hp, Term.subst_var]
    · push Not at hp
      obtain ⟨e, he, hx⟩ := hp
      have h1 : e.rhs.subst (fun υ y => (ν υ y).subst θ) = e.rhs.subst θ := by
        rw [← Term.subst_subst, hmatch e he]
        exact hθ e he
      exact (Term.eq_of_subst_eq h1 ⟨τ, x⟩ hx).symm

/-- **An mgu whose images stay inside a set another mgu fixes fixes it too.** Read at a `Context`
step: the oriented unifier's images are the system's own variables, a common matcher fixes them, so
the oriented unifier fixes them as well. Were it to move one, `Mgu.renaming_of_fixed` would send
that variable to another *variable*, which the images' condition puts in the set and the matcher
therefore fixes — and the matcher sends it back, so the two are equal after all. -/
theorem Mgu.fix_of_imgIn_of_fix {eqs : List (Rule S α)} {V : Set (Sigma α)} (hσ : Mgu σ eqs)
    (hν : Mgu μ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ V)
    (hfix : ∀ p ∈ V, μ p.1 p.2 = Term.var p.2) {p : Sigma α} (hp : p ∈ V) :
    σ p.1 p.2 = Term.var p.2 := by
  by_contra hc
  obtain ⟨y, hy, -, hinv⟩ := hσ.renaming_of_fixed hν p (hfix p hp)
  have hyV : (⟨p.1, y⟩ : Sigma α) ∈ V := by
    refine himg p hc ⟨p.1, y⟩ ?_
    rw [hy, Term.varFinset_var, Finset.mem_singleton]
  have h1 : (Term.var y : Term S α p.1) = Term.var p.2 := by
    rw [← hfix ⟨p.1, y⟩ hyV]
    exact hinv
  rw [hy, h1] at hc
  exact hc rfl

end Count

/-- **A symbol of an image of *any* most general unifier is a symbol of the problem.** The
algorithm's images are built from the problem's own terms (`exists_mgu`), and the renaming between
two most general unifiers carries that to every one of them: reading `μ p = (σ p)μ` through
`occurs_subst_mem`, a symbol of `μ p` is one of `σ p` — hence the problem's — or one of `μ z` for
`z` a variable of `σ p`, and there `μ z` is a **variable** (`Mgu.exists_var_of_fixed`, at a
variable `σ` fixes, which by idempotence is where the images' variables are).

This is what §4.6's small-witness property needs of the unifiers the rules apply: they introduce no
symbol the system and the rewrite rules do not have already. -/
theorem Mgu.eqnOccursOp_of_occurs {eqs : List (Rule S α)} {μ : Subst S α α} (hμ : Mgu μ eqs)
    {p : Sigma α} {f : S.Op} (hf : Occurs f (μ p.1 p.2)) : EqnOccursOp f eqs := by
  classical
  obtain ⟨σ', hm, -, -, -, hops⟩ := exists_mgu ⟨μ, hμ.unifies⟩
  rw [hm.general μ hμ.unifies p.1 p.2] at hf
  rcases occurs_subst_mem hf with hf' | ⟨z, hz, hf'⟩
  · exact hops p f hf'
  · obtain ⟨y, hy⟩ := hμ.exists_var_of_fixed hm (hm.fix_of_mem_varFinset hz)
    rw [hy] at hf'
    exact absurd hf' Occurs.var_inv

end Preliminaires
