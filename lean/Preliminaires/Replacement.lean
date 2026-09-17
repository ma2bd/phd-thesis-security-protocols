import Preliminaires.Equational

/-!
# Replacement modulo `E` and free symbols

§2.5 of the thesis: elementary replacements `{h(U₁,…,Uₘ) ↦_E S'}`, applied outermost
first, with the head symbol matched syntactically and the arguments only modulo `E`.

The thesis defines the application of a replacement as a *function*, by case analysis on
"`∀ i, Tᵢ =_E Uᵢ`". That test is undecidable in general, so here it is an inductive
*relation* `Replaces`; the thesis' non-ambiguity condition becomes the lemma
`Replaces.unique`, and definedness becomes `Replaces.total`.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {E : Rules S α}

/-- An elementary replacement modulo `E`: `{head(args) ↦_E target}`. The source is not a
variable, by construction. -/
structure ElemRepl (S : Signature) (α : Type) where
  /-- The head symbol of the replaced term. -/
  head : S.Op
  /-- The arguments it must match, modulo `E`. -/
  args : Fin (S.arity head) → Term S α
  /-- What it is replaced by. -/
  target : Term S α

/-- The terms the replacement applies to: same head symbol, arguments `E`-equal. -/
def ElemRepl.Matches (E : Rules S α) (ρ : ElemRepl S α) (t : Term S α) : Prop :=
  ∃ ts : Fin (S.arity ρ.head) → Term S α, t = .app ρ.head ts ∧ ∀ i, Conv E (ts i) (ρ.args i)

theorem ElemRepl.matches_app {ρ : ElemRepl S α} {ts : Fin (S.arity ρ.head) → Term S α}
    (h : ∀ i, Conv E (ts i) (ρ.args i)) : ρ.Matches E (.app ρ.head ts) :=
  ⟨ts, rfl, h⟩

theorem ElemRepl.matches_app_inv {ρ : ElemRepl S α} {ts : Fin (S.arity ρ.head) → Term S α}
    (h : ρ.Matches E (.app ρ.head ts)) : ∀ i, Conv E (ts i) (ρ.args i) := by
  obtain ⟨us, hus, hall⟩ := h
  injection hus with _ h2
  subst h2
  exact hall

theorem ElemRepl.not_matches_var {ρ : ElemRepl S α} {x : α} : ¬ ρ.Matches E (.var x) := by
  rintro ⟨ts, hts, _⟩
  simp at hts

theorem ElemRepl.not_matches_of_head_ne {ρ : ElemRepl S α} {f : S.Op}
    {ts : Fin (S.arity f) → Term S α} (hf : f ≠ ρ.head) : ¬ ρ.Matches E (.app f ts) := by
  rintro ⟨us, hus, _⟩
  injection hus with h1 _
  exact hf h1

/-- Applying an elementary replacement modulo `E`, outermost first: a term matching the
replacement is replaced wholesale, and otherwise the replacement descends into the
arguments. -/
inductive Replaces (E : Rules S α) (ρ : ElemRepl S α) : Term S α → Term S α → Prop
  | /-- A variable is untouched. -/
    var (x : α) : Replaces E ρ (.var x) (.var x)
  | /-- A matching term is replaced. -/
    hit {t : Term S α} : ρ.Matches E t → Replaces E ρ t ρ.target
  | /-- Otherwise, descend into the arguments. -/
    miss {f : S.Op} {ts us : Fin (S.arity f) → Term S α} :
      ¬ ρ.Matches E (.app f ts) → (∀ i, Replaces E ρ (ts i) (us i)) →
      Replaces E ρ (.app f ts) (.app f us)

/-! ## Inversion, uniqueness, totality -/

theorem Replaces.var_inv {ρ : ElemRepl S α} {x : α} {u : Term S α}
    (h : Replaces E ρ (.var x) u) : u = .var x := by
  cases h with
  | var => rfl
  | hit hm => exact absurd hm ElemRepl.not_matches_var

theorem Replaces.app_inv {ρ : ElemRepl S α} {f : S.Op} {ts : Fin (S.arity f) → Term S α}
    {u : Term S α} (h : Replaces E ρ (.app f ts) u) :
    (ρ.Matches E (.app f ts) ∧ u = ρ.target) ∨
      (¬ ρ.Matches E (.app f ts) ∧
        ∃ us, u = .app f us ∧ ∀ i, Replaces E ρ (ts i) (us i)) := by
  cases h with
  | hit hm => exact Or.inl ⟨hm, rfl⟩
  | miss hnm hall => exact Or.inr ⟨hnm, _, rfl, hall⟩

/-- **Non-ambiguity** (the thesis' side condition on replacements): the result of applying
a replacement is unique. -/
theorem Replaces.unique {ρ : ElemRepl S α} {t u v : Term S α}
    (h₁ : Replaces E ρ t u) (h₂ : Replaces E ρ t v) : u = v := by
  induction t generalizing u v with
  | var x => rw [h₁.var_inv, h₂.var_inv]
  | app f ts ih =>
    rcases h₁.app_inv with ⟨_, rfl⟩ | ⟨hnm, us₁, rfl, hall₁⟩ <;>
      rcases h₂.app_inv with ⟨hm', rfl⟩ | ⟨hnm', us₂, rfl, hall₂⟩
    · rfl
    · exact absurd ‹ρ.Matches E (.app f ts)› hnm'
    · exact absurd hm' hnm
    · exact congrArg _ (funext fun i => ih i (hall₁ i) (hall₂ i))

/-- Every term has a replacement. -/
theorem Replaces.total (ρ : ElemRepl S α) (t : Term S α) : ∃ u, Replaces E ρ t u := by
  classical
  induction t with
  | var x => exact ⟨_, .var x⟩
  | app f ts ih =>
    by_cases hm : ρ.Matches E (.app f ts)
    · exact ⟨_, .hit hm⟩
    · exact ⟨_, .miss hm fun i => (ih i).choose_spec⟩

/-! ## Occurrences of a symbol -/

/-- `h` occurs in the term. -/
inductive Occurs (h : S.Op) : Term S α → Prop
  | /-- At the root. -/
    head {ts : Fin (S.arity h) → Term S α} : Occurs h (.app h ts)
  | /-- In an argument. -/
    arg {f : S.Op} {ts : Fin (S.arity f) → Term S α} (i : Fin (S.arity f)) :
      Occurs h (ts i) → Occurs h (.app f ts)

/-- A replacement passes through a term that does not contain its head symbol: it only
acts inside the substituted variables. This is the step the thesis writes
`(l σ) ρ = l (σ ρ)`, justified by "h n'apparaît pas dans l". -/
theorem Replaces.subst_of_not_occurs {ρ : ElemRepl S α} {l : Term S α}
    (hl : ¬ Occurs ρ.head l) {σ σ' : α → Term S α} (hσ : ∀ x, Replaces E ρ (σ x) (σ' x)) :
    Replaces E ρ (l.subst σ) (l.subst σ') := by
  induction l with
  | var x => exact hσ x
  | app f ts ih =>
    have hf : f ≠ ρ.head := by rintro rfl; exact hl Occurs.head
    exact Replaces.miss (ElemRepl.not_matches_of_head_ne hf)
      fun i => ih i fun hc => hl (Occurs.arg i hc)

/-- Matching modulo `E` only depends on the arguments up to `E`-equality. -/
theorem ElemRepl.matches_congr {ρ : ElemRepl S α} {f : S.Op} {ts us : Fin (S.arity f) → Term S α}
    (h : ∀ i, Conv E (ts i) (us i)) (hm : ρ.Matches E (.app f ts)) :
    ρ.Matches E (.app f us) := by
  obtain ⟨ws, hws, hall⟩ := hm
  injection hws with h1 h2
  subst h1
  have hts : ts = ws := eq_of_heq h2
  subst hts
  exact ElemRepl.matches_app fun i =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h i)) (hall i)

/-! ## Free symbols (Theorem-definition 2.2) -/

/-- Condition (1): `E` is generated by equations in which `h` does not occur.

The thesis says `E₀ ⊆ E` for a deductively closed `E`; since `E` here is a set of axioms,
the faithful reading is that `E₀` is *sound* for `E` and generates it. -/
def FreeSyn (E : Rules S α) (h : S.Op) : Prop :=
  ∃ E₀ : Rules S α, (∀ p ∈ E₀, Conv E p.1 p.2) ∧
    (∀ p ∈ E₀, ¬ Occurs h p.1 ∧ ¬ Occurs h p.2) ∧ ∀ s t, Conv E s t → Conv E₀ s t

/-- A sound set of axioms only proves `E`-equalities. -/
theorem conv_of_step_sound {E₀ : Rules S α} (hsound : ∀ p ∈ E₀, Conv E p.1 p.2)
    {a b : Term S α} (h : Step E₀ a b) : Conv E a b := by
  induction h with
  | rule σ hr => exact conv_subst (hsound _ hr) σ
  | @congr f ts us i _ hj ih =>
    refine conv_congr_single i ih fun j hji => hj j hji

/-- Condition (2): replacements headed by `h` preserve `E`-equality. The thesis states this
for a replacement by a variable; nothing in the proof needs that, so an arbitrary target is
allowed, which is the generalisation of Proposition 2.5 to a single symbol. -/
def FreeSem (E : Rules S α) (h : S.Op) : Prop :=
  ∀ ρ : ElemRepl S α, ρ.head = h → ∀ s t u v : Term S α,
    Conv E s t → Replaces E ρ s u → Replaces E ρ t v → Conv E u v

/-- One rewrite step survives a replacement whose head symbol does not occur in the rules.
This is the case analysis of the thesis' proof of (1) ⇒ (2), with the positions replaced by
the structure of the `Step` derivation. -/
theorem conv_of_step_replaces {E₀ : Rules S α} {ρ : ElemRepl S α}
    (hsound : ∀ p ∈ E₀, Conv E p.1 p.2)
    (hfree : ∀ p ∈ E₀, ¬ Occurs ρ.head p.1 ∧ ¬ Occurs ρ.head p.2) {a b : Term S α}
    (hab : Step E₀ a b) : ∀ u v : Term S α,
      Replaces E ρ a u → Replaces E ρ b v → Conv E u v := by
  induction hab with
  | @rule l r σ hlr =>
    intro u v hu hv
    obtain ⟨hl, hr⟩ := hfree (l, r) hlr
    have hσ : ∀ x, Replaces E ρ (σ x) ((Replaces.total (E := E) ρ (σ x)).choose) :=
      fun x => (Replaces.total (E := E) ρ (σ x)).choose_spec
    have hu' := Replaces.subst_of_not_occurs hl hσ
    have hv' := Replaces.subst_of_not_occurs hr hσ
    rw [hu.unique hu', hv.unique hv']
    exact conv_subst (hsound _ hlr) _
  | @congr f ts us i hstep hj ih =>
    intro u v hu hv
    have hconv : ∀ j, Conv E (ts j) (us j) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact conv_of_step_sound hsound hstep
      · rw [hj j hji]; exact Relation.EqvGen.refl _
    by_cases hm : ρ.Matches E (.app f ts)
    · have hm' : ρ.Matches E (.app f us) := ElemRepl.matches_congr hconv hm
      rcases hu.app_inv with ⟨_, rfl⟩ | ⟨hnm, _, _, _⟩
      · rcases hv.app_inv with ⟨_, rfl⟩ | ⟨hnm', _, _, _⟩
        · exact Relation.EqvGen.refl _
        · exact absurd hm' hnm'
      · exact absurd hm hnm
    · have hm' : ¬ ρ.Matches E (.app f us) := fun hc =>
        hm (ElemRepl.matches_congr (fun j => Relation.EqvGen.symm _ _ (hconv j)) hc)
      rcases hu.app_inv with ⟨hc, _⟩ | ⟨_, us₁, rfl, hall₁⟩
      · exact absurd hc hm
      rcases hv.app_inv with ⟨hc, _⟩ | ⟨_, us₂, rfl, hall₂⟩
      · exact absurd hc hm'
      refine conv_congr fun j => ?_
      by_cases hji : j = i
      · subst hji; exact ih _ _ (hall₁ j) (hall₂ j)
      · have hjj : ts j = us j := hj j hji
        have h2 : Replaces E ρ (ts j) (us₂ j) := by rw [hjj]; exact hall₂ j
        rw [Replaces.unique (hall₁ j) h2]
        exact Relation.EqvGen.refl _

/-- **(1) ⇒ (2) of Theorem-definition 2.2.** A symbol that can be kept out of a generating
set of equations may be replaced modulo `E` without disturbing `E`-equality. -/
theorem freeSem_of_freeSyn {h : S.Op} (hfree : FreeSyn E h) : FreeSem E h := by
  obtain ⟨E₀, hsound, hfree₀, hgen⟩ := hfree
  intro ρ hρ s t u v hst hsu htv
  have hfree₀' : ∀ p ∈ E₀, ¬ Occurs ρ.head p.1 ∧ ¬ Occurs ρ.head p.2 := by
    rw [hρ]; exact hfree₀
  suffices H : ∀ a b : Term S α, Conv E₀ a b → ∀ u v : Term S α,
      Replaces E ρ a u → Replaces E ρ b v → Conv E u v from
    H s t (hgen s t hst) u v hsu htv
  intro a b hab
  induction hab with
  | rel x y hxy => exact conv_of_step_replaces hsound hfree₀' hxy
  | refl x =>
    intro u v hu hv
    rw [Replaces.unique hu hv]
    exact Relation.EqvGen.refl _
  | symm x y _ ih =>
    intro u v hu hv
    exact Relation.EqvGen.symm _ _ (ih v u hv hu)
  | trans x y z _ _ ih1 ih2 =>
    intro u v hu hv
    obtain ⟨w, hw⟩ := Replaces.total (E := E) ρ y
    exact Relation.EqvGen.trans _ _ _ (ih1 u w hu hw) (ih2 w v hw hv)

end Preliminaires
