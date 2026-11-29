import Preliminaires.Equational

/-!
# Replacement modulo `E` and free symbols

§2.5 of the thesis: elementary replacements `{h(U₁,…,Uₘ) ↦_E S'}`, applied outermost
first, with the head symbol matched syntactically and the arguments only modulo `E`.

The thesis defines the application of a replacement as a *function*, by case analysis on
"`∀ i, Tᵢ =_E Uᵢ`". That test is undecidable in general, so here it is an inductive
*relation* `Replaces`; the thesis' non-ambiguity condition becomes the lemma
`Replaces.unique`, and definedness becomes `Replaces.total`.

A replacement applies to terms of every sort — it descends into arguments — but only
matches terms of the sort of its head symbol, which is why `Matches` carries the sort
equation `S.resSort ρ.head = τ`.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {E : Rules S α}

/-- An elementary replacement modulo `E`: `{head(args) ↦_E target}`. -/
structure ElemRepl (S : Signature) (α : S.Srt → Type) where
  /-- The head symbol of the replaced term. -/
  head : S.Op
  /-- The arguments it must match, modulo `E`. -/
  args : (i : Fin (S.arity head)) → Term S α (S.argSort head i)
  /-- What it is replaced by; necessarily of the head symbol's sort. -/
  target : Term S α (S.resSort head)

/-- The terms the replacement applies to: same head symbol, arguments `E`-equal. -/
def ElemRepl.Matches (E : Rules S α) (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) :
    Prop :=
  ∃ (hτ : S.resSort ρ.head = τ)
    (ts : (i : Fin (S.arity ρ.head)) → Term S α (S.argSort ρ.head i)),
    t = .app ρ.head hτ ts ∧ ∀ i, Conv E (ts i) (ρ.args i)

theorem ElemRepl.matches_app {ρ : ElemRepl S α} {τ : S.Srt} (hτ : S.resSort ρ.head = τ)
    {ts : (i : Fin (S.arity ρ.head)) → Term S α (S.argSort ρ.head i)}
    (h : ∀ i, Conv E (ts i) (ρ.args i)) : ρ.Matches E (.app ρ.head hτ ts) :=
  ⟨hτ, ts, rfl, h⟩

theorem ElemRepl.matches_app_inv {ρ : ElemRepl S α} {τ : S.Srt}
    {hτ : S.resSort ρ.head = τ}
    {ts : (i : Fin (S.arity ρ.head)) → Term S α (S.argSort ρ.head i)}
    (h : ρ.Matches E (.app ρ.head hτ ts)) : ∀ i, Conv E (ts i) (ρ.args i) := by
  obtain ⟨hτ', us, hus, hall⟩ := h
  injection hus with _ _ h3
  have hts : ts = us := h3
  subst hts
  exact hall

theorem ElemRepl.not_matches_var {ρ : ElemRepl S α} {τ : S.Srt} {x : α τ} :
    ¬ ρ.Matches E (.var x) := by
  rintro ⟨hτ, ts, hts, _⟩
  simp at hts

theorem ElemRepl.not_matches_of_head_ne {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hne : f ≠ ρ.head) : ¬ ρ.Matches E (.app f hf ts) := by
  rintro ⟨hτ, us, hus, _⟩
  injection hus with _ h2 _
  exact hne h2

/-- Applying an elementary replacement modulo `E`, outermost first. -/
inductive Replaces (E : Rules S α) (ρ : ElemRepl S α) :
    ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Prop
  | /-- A variable is untouched. -/
    var {τ : S.Srt} (x : α τ) : Replaces E ρ (.var x) (.var x)
  | /-- A matching term is replaced. -/
    hit {τ : S.Srt} {t : Term S α τ} (hτ : S.resSort ρ.head = τ) (hm : ρ.Matches E t) :
      Replaces E ρ t (hτ ▸ ρ.target)
  | /-- Otherwise, descend into the arguments. -/
    miss {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
      {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} :
      ¬ ρ.Matches E (.app f hf ts) → (∀ i, Replaces E ρ (ts i) (us i)) →
      Replaces E ρ (.app f hf ts) (.app f hf us)

/-- **A replacement is a function**: it hits a term exactly when the term matches the redex, so the
`hit` and `miss` cases never both apply, and what each puts at the term is determined. §4.1.2's
syntactic replacement is therefore the one `Compute.replaceSyn` computes, and a `Narrowing` step
leaves nothing of the system it replaces into to guess. -/
theorem eq_of_replaces {ρ : ElemRepl S α} {τ : S.Srt} {t u u' : Term S α τ}
    (h : Replaces E ρ t u) (h' : Replaces E ρ t u') : u = u' := by
  induction h with
  | var x =>
    cases h' with
    | var _ => rfl
    | hit hτ hm =>
      obtain ⟨hτ', ts, heq, -⟩ := hm
      exact absurd heq (by simp)
  | @hit υ t' hτ hm =>
    cases hτ
    cases h' with
    | var x =>
      obtain ⟨hτ', ts, heq, -⟩ := hm
      exact absurd heq (by simp)
    | hit hτ' hm' => rfl
    | miss hnm hall => exact absurd hm hnm
  | @miss υ f hf ts us hnm hall ih =>
    cases h' with
    | hit hτ hm => exact absurd hm hnm
    | miss hnm' hall' => exact congrArg _ (funext fun i => ih i (hall' i))

/-- **A symbol of a replaced term is the term's or the replacement's.** -/
theorem occurs_of_replaces {ρ : ElemRepl S α} {τ : S.Srt} {t u : Term S α τ}
    (h : Replaces E ρ t u) {g : S.Op} (hg : Occurs g u) :
    Occurs g t ∨ Occurs g ρ.target := by
  induction h with
  | var x => exact absurd hg Occurs.var_inv
  | @hit τ' t' hτ hm =>
    subst hτ
    exact Or.inr hg
  | @miss τ' f hf ts us hnm hall ih =>
    rcases hg.app_inv with rfl | ⟨i, hi⟩
    · exact Or.inl (Occurs.head hf ts)
    · exact (ih i hi).imp (fun h' => Occurs.arg ts i h') id

/-! ## Inversion, uniqueness, totality -/

theorem Replaces.var_inv {ρ : ElemRepl S α} {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (h : Replaces E ρ (.var x) u) : u = .var x := by
  cases h with
  | var => rfl
  | hit hτ hm => exact absurd hm ElemRepl.not_matches_var

theorem Replaces.app_inv {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {u : Term S α τ}
    (h : Replaces E ρ (.app f hf ts) u) :
    (ρ.Matches E (.app f hf ts) ∧ ∃ hτ : S.resSort ρ.head = τ, u = hτ ▸ ρ.target) ∨
      (¬ ρ.Matches E (.app f hf ts) ∧
        ∃ us, u = .app f hf us ∧ ∀ i, Replaces E ρ (ts i) (us i)) := by
  cases h with
  | hit hτ hm => exact Or.inl ⟨hm, hτ, rfl⟩
  | miss hnm hall => exact Or.inr ⟨hnm, _, rfl, hall⟩

/-- **Non-ambiguity**: the result of applying a replacement is unique. -/
theorem Replaces.unique {ρ : ElemRepl S α} {τ : S.Srt} {t u v : Term S α τ}
    (h₁ : Replaces E ρ t u) (h₂ : Replaces E ρ t v) : u = v := by
  induction t with
  | var x => rw [h₁.var_inv, h₂.var_inv]
  | app f hf ts ih =>
    rcases h₁.app_inv with ⟨_, hτ₁, rfl⟩ | ⟨hnm, us₁, rfl, hall₁⟩ <;>
      rcases h₂.app_inv with ⟨hm', hτ₂, rfl⟩ | ⟨hnm', us₂, rfl, hall₂⟩
    · rfl
    · exact absurd ‹ρ.Matches E (.app f hf ts)› hnm'
    · exact absurd hm' hnm
    · exact congrArg _ (funext fun i => ih i (hall₁ i) (hall₂ i))

/-- Every term has a replacement. -/
theorem Replaces.total (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) :
    ∃ u, Replaces E ρ t u := by
  classical
  induction t with
  | var x => exact ⟨_, .var x⟩
  | app f hf ts ih =>
    by_cases hm : ρ.Matches E (.app f hf ts)
    · exact ⟨_, .hit hm.choose hm⟩
    · exact ⟨_, .miss hm fun i => (ih i).choose_spec⟩

/-- The replacement matches somewhere inside the term, so applying it changes something.
Stated directly rather than through subterms, which would compare terms of different
sorts. (The second constructor must not be called `below`: that name collides with the
auxiliary `HasMatch.below` that Lean generates for structural recursion.) -/
inductive HasMatch (E : Rules S α) (ρ : ElemRepl S α) : ∀ {τ : S.Srt}, Term S α τ → Prop
  | /-- At the root. -/
    here {τ : S.Srt} (hτ : S.resSort ρ.head = τ)
      (ts : (i : Fin (S.arity ρ.head)) → Term S α (S.argSort ρ.head i))
      (h : ∀ i, Conv E (ts i) (ρ.args i)) : HasMatch E ρ (.app ρ.head hτ ts)
  | /-- Inside an argument. -/
    inArg {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f)) :
      HasMatch E ρ (ts i) → HasMatch E ρ (.app f hf ts)

theorem HasMatch.var_inv {ρ : ElemRepl S α} {τ : S.Srt} {x : α τ}
    (h : HasMatch E ρ (.var x)) : False := by
  cases h

theorem HasMatch.app_inv {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : HasMatch E ρ (.app f hf ts)) :
    ρ.Matches E (.app f hf ts) ∨ ∃ i, HasMatch E ρ (ts i) := by
  cases h with
  | here hτ ws hw => exact Or.inl (ElemRepl.matches_app _ hw)
  | inArg hf' ws i hi => exact Or.inr ⟨i, hi⟩

/-! ## Occurrences of a symbol

`Occurs` itself is in `Preliminaires/Terms.lean`, with the two readings of a substituted term
(`occurs_subst`, `occurs_subst_var_iff`): it is pure syntax, and §2.2's unification needs it to say
what the symbols of a unifier's images are.
-/

/-- A replacement passes through a term that does not contain its head symbol. -/
theorem Replaces.subst_of_not_occurs {ρ : ElemRepl S α} {τ : S.Srt} {l : Term S α τ}
    (hl : ¬ Occurs ρ.head l) {σ σ' : Subst S α α}
    (hσ : ∀ υ (x : α υ), Replaces E ρ (σ υ x) (σ' υ x)) :
    Replaces E ρ (l.subst σ) (l.subst σ') := by
  induction l with
  | var x => exact hσ _ x
  | app f hf ts ih =>
    have hne : f ≠ ρ.head := by
      rintro rfl
      exact hl (Occurs.head hf ts)
    rw [Term.subst_app, Term.subst_app]
    exact Replaces.miss (ElemRepl.not_matches_of_head_ne hne)
      fun i => ih i fun hc => hl (Occurs.arg ts i hc)

/-- Matching modulo `E` only depends on the arguments up to `E`-equality. -/
theorem ElemRepl.matches_congr {ρ : ElemRepl S α} {τ : S.Srt} {f : S.Op}
    {hf : S.resSort f = τ} {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ∀ i, Conv E (ts i) (us i)) (hm : ρ.Matches E (.app f hf ts)) :
    ρ.Matches E (.app f hf us) := by
  obtain ⟨hτ, ws, hws, hall⟩ := hm
  injection hws with _ h2 h3
  subst h2
  have hts : ts = ws := eq_of_heq h3
  subst hts
  exact ElemRepl.matches_app _ fun i =>
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (h i)) (hall i)

/-! ## Free symbols (Theorem-definition 2.2) -/

/-- Condition (1): `E` is generated by equations in which `h` does not occur. -/
def FreeSyn (E : Rules S α) (h : S.Op) : Prop :=
  ∃ E₀ : Rules S α, (∀ p ∈ E₀, Conv E p.lhs p.rhs) ∧
    (∀ p ∈ E₀, ¬ Occurs h p.lhs ∧ ¬ Occurs h p.rhs) ∧
    ∀ (τ : S.Srt) (s t : Term S α τ), Conv E s t → Conv E₀ s t

/-- A sound set of axioms only proves `E`-equalities. -/
theorem conv_of_step_sound {E₀ : Rules S α} (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (h : Step E₀ a b) : Conv E a b := by
  induction h with
  | rule σ hr => exact conv_subst (hsound _ hr) σ
  | congr i _ hj ih => exact conv_congr_single i ih fun j hji => hj j hji

/-- Condition (2): replacements headed by `h` preserve `E`-equality. -/
def FreeSem (E : Rules S α) (h : S.Op) : Prop :=
  ∀ ρ : ElemRepl S α, ρ.head = h → ∀ (τ : S.Srt) (s t u v : Term S α τ),
    Conv E s t → Replaces E ρ s u → Replaces E ρ t v → Conv E u v

/-- One rewrite step survives a replacement whose head symbol does not occur in the rules.
This is the case analysis of the thesis' proof of (1) ⇒ (2). -/
theorem conv_of_step_replaces {E₀ : Rules S α} {ρ : ElemRepl S α}
    (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    (hfree : ∀ p ∈ E₀, ¬ Occurs ρ.head p.lhs ∧ ¬ Occurs ρ.head p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (hab : Step E₀ a b) :
    ∀ u v : Term S α τ, Replaces E ρ a u → Replaces E ρ b v → Conv E u v := by
  induction hab with
  | @rule υ l r σ hlr =>
    intro u v hu hv
    obtain ⟨hl, hr⟩ := hfree ⟨υ, l, r⟩ hlr
    have hσ : ∀ ν (x : α ν),
        Replaces E ρ (σ ν x) ((Replaces.total (E := E) ρ (σ ν x)).choose) :=
      fun ν x => (Replaces.total (E := E) ρ (σ ν x)).choose_spec
    have hu' := Replaces.subst_of_not_occurs hl hσ
    have hv' := Replaces.subst_of_not_occurs hr hσ
    rw [hu.unique hu', hv.unique hv']
    exact conv_subst (hsound _ hlr) _
  | @congr υ f hf ts us i hstep hj ih =>
    intro u v hu hv
    have hconv : ∀ j, Conv E (ts j) (us j) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact conv_of_step_sound hsound hstep
      · rw [hj j hji]; exact Relation.EqvGen.refl _
    by_cases hm : ρ.Matches E (.app f hf ts)
    · have hm' : ρ.Matches E (.app f hf us) := ElemRepl.matches_congr hconv hm
      rcases hu.app_inv with ⟨_, hτ₁, rfl⟩ | ⟨hnm, _, _, _⟩
      · rcases hv.app_inv with ⟨_, hτ₂, rfl⟩ | ⟨hnm', _, _, _⟩
        · exact Relation.EqvGen.refl _
        · exact absurd hm' hnm'
      · exact absurd hm hnm
    · have hm' : ¬ ρ.Matches E (.app f hf us) := fun hc =>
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

/-- **A symbol the theory does not mention is free**, syntactically: the theory is its own set of
axioms. The thesis says "constante libre" of every constant it introduces fresh, and this is why it
may — the condition is on `E`, not on the constant. -/
theorem freeSyn_of_not_occurs {h : S.Op}
    (hE : ∀ p ∈ E, ¬ Occurs h p.lhs ∧ ¬ Occurs h p.rhs) : FreeSyn E h :=
  ⟨E, fun _ hp => Relation.EqvGen.rel _ _ (Step.of_mem hp), hE, fun _ _ _ h => h⟩

/-- **(1) ⇒ (2) of Theorem-definition 2.2.** -/
theorem freeSem_of_freeSyn {h : S.Op} (hfree : FreeSyn E h) : FreeSem E h := by
  obtain ⟨E₀, hsound, hfree₀, hgen⟩ := hfree
  intro ρ hρ τ s t u v hst hsu htv
  have hfree₀' : ∀ p ∈ E₀, ¬ Occurs ρ.head p.lhs ∧ ¬ Occurs ρ.head p.rhs := by
    rw [hρ]; exact hfree₀
  suffices H : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E₀ a b → ∀ u v : Term S α υ,
      Replaces E ρ a u → Replaces E ρ b v → Conv E u v from
    H τ s t (hgen τ s t hst) u v hsu htv
  intro υ a b hab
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
