import Procedure.Extended

/-!
# The main rules (§4.1.2, Table 4.2)

The four rules of Table 4.1 (`Extended.lean`) *pre-resolve* a system; the six rules of Table 4.2
are "le coeur de l'algorithme": `Narrowing` and `Constrain` guess the reductions and solve the
equations by unification, `Context-1` and `Context-2` account for the reductions happening inside
a context of known terms, and `Relate` and `Discard` collect the visible equalities between them.

This file carries `Narrowing`, `Constrain`, `Relate` and `Discard`, with their soundness.
`Context-1` and `Context-2` need the decompositions of a rewrite rule (`lem:decomp`), which the
development does not have yet.

## How soundness splits

`prop:correction` proves soundness in two groups. `Project`, `Imitate`, `Coalesce`, `Narrowing`
and `Constrain` are *locally* sound: a weak solution of `Σ'` is one of `Σ`, for the restricted
assignment. For `Relate`, `Discard`, `Context-1` and `Context-2` the thesis says this argument is
unavailable — "la correction de ces règles ne peut reposer sur la correction locale de `⊨♯` du fait
des équations ajoutées au système" — and goes through the global invariant of `prop:correction`
and `lem:sol_faibles` instead.

Reading the proof in this encoding sharpens the line. What the last four rules break is the link
between `θ` and the assignment (`XLinked`), which the equations they add to `Ψ` constrain; the
*assignment* part (`XSatBy`) is a different matter, and there only **`Context-1`** is genuinely
non-local, because it alone adds a rule to `Φ` — a solution of `Σ'` may use that rule to justify a
constraint, and `Σ` does not have it. For `Relate`, `Discard` and `Context-2` the assignment part
transfers locally, by the same three lines: the items they add are constraints, equations and
normalisation conditions, which offer no new environment rule and publish no parameter, so erasing
them from a satisfied system leaves it satisfied (`XSatBy.erase_middle`).

## What the rules need

* `Narrowing` replaces a subterm: `Φ{t₀ ↦ r}` and `𝒞{t₀ ↦ r}`. Positions are not needed —
  §2.5's elementary replacements (`Preliminaires.Replaces`) are exactly this notation, with the
  arguments matched syntactically rather than modulo `E`.
* Its soundness is the `=ᴱ`-invariance of the weak semantics (`XSatBy.congr_vals`): the
  replacement changes the values only up to `=ᴱ`, because `t₀μ →_R rμ`. This is where the *weak*
  solutions of Definition 4.6 earn their place a second time — the normalisation conditions of a
  strict solution are not `=ᴱ`-invariant.
* `Constrain` and `Narrowing` unify, so they compose the assignment with the unifier, as `Project`
  already did (`XSatBy_substFo`). As there, soundness needs only that `μ` unifies; that it is a
  *most general* unifier is what completeness will need.
-/

namespace Specification.Val

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {E : Rules S α}

/-! ## Three missing lemmas on `=ᴱ` -/

/-- `=ᴱ` is reflexive. -/
theorem Eqv.refl {τ : S.Srt} (u : Val S α ι τ) : Eqv E u u := fun _ => Relation.EqvGen.refl _

/-- `=ᴱ` is transitive, since `=_E` is. -/
theorem Eqv.trans {τ : S.Srt} {u v w : Val S α ι τ} (h : Eqv E u v) (h' : Eqv E v w) :
    Eqv E u w := fun i => Relation.EqvGen.trans _ _ _ (h i) (h' i)

/-- `≠ᴱ` only depends on its arguments up to `=ᴱ`. -/
theorem Neqv.congr {τ : S.Srt} {u u' v v' : Val S α ι τ} (hu : Eqv E u u') (hv : Eqv E v v')
    (h : Neqv E u' v') : Neqv E u v := fun i hi =>
  h i (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (hu i))
    (Relation.EqvGen.trans _ _ _ hi (hv i)))

end Specification.Val

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The facts of a concatenation -/

@[simp] theorem xFacts_append (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ Δ : XSystem S α ι) :
    xFacts rc lv (Γ ++ Δ) = xFacts rc lv Γ ∪ xFacts rc lv Δ := by
  ext F
  simp [xFacts, List.mem_append]

@[simp] theorem xFacts_nil (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv ([] : XSystem S α ι) = ∅ := by ext F; simp [xFacts]

/-- A block of constraints, equations and normalisation conditions offers no environment rule. -/
theorem xFacts_eq_empty (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {Γ : XSystem S α ι} (h : ∀ it ∈ Γ, XItem.fact rc lv it = none) : xFacts rc lv Γ = ∅ := by
  ext F
  simp only [xFacts, List.mem_map, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists]
  rintro it ⟨hit, hfact⟩
  rw [h it hit] at hfact
  exact absurd hfact (by simp)

/-- A block of constraints, equations and normalisation conditions publishes no parameter. -/
theorem xPars_eq_empty {Γ : XSystem S α ι} (h : ∀ it ∈ Γ, XItem.par it = none) :
    xPars Γ = ∅ := by
  ext p
  simp only [xPars, List.mem_map, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists]
  rintro it ⟨hit, hp⟩
  rw [h it hit] at hp
  exact absurd hp (by simp)

/-- Two items publishing the same parameter are interchangeable as far as arities go. -/
theorem xPars_eq_of_par_eq {it it' : XItem S α ι} (h : XItem.par it = XItem.par it') :
    xPars [it] = xPars [it'] := by ext p; simp [xPars, h]

/-! ## Surgery on a satisfied system

The rules insert, erase and replace items in the middle of a system. Three lemmas do all of it. -/

section Surgery

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Erasing a block** that offers no environment rule and publishes no parameter: the remaining
items keep their conditions, their prefixes being unchanged where it matters. This is the
soundness of `Relate` — and of `Context-2` — as far as the assignment is concerned. -/
theorem XSatBy.erase_middle {Γ₁ Δ Γ₂ : XSystem S α ι} (hpar : xPars Δ = ∅)
    (hfacts : xFacts rc lv Δ = ∅) (h : XSatBy E R weak rc lv (Γ₁ ++ Δ ++ Γ₂)) :
    XSatBy E R weak rc lv (Γ₁ ++ Γ₂) := by
  have hsub : xFacts rc lv (Γ₁ ++ Δ ++ Γ₂) ⊆ xFacts rc lv (Γ₁ ++ Γ₂) := by
    simp only [xFacts_append, hfacts, Set.union_empty]
    exact subset_rfl
  have hp : xPars (Γ₁ ++ Δ) = xPars Γ₁ := by simp [hpar]
  rw [XSatBy, XRunsFrom_append] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [XRunsFrom_append] at h₁
  rw [XSatBy, XRunsFrom_append]
  refine ⟨h₁.1.mono_facts hsub, XRunsFrom.mono_pre ?_ (h₂.mono_facts hsub)⟩
  simp only [List.nil_append, hp]
  exact subset_rfl

/-- **Inserting one item** whose condition already holds: the items after it only gain
parameters, and the system only gains facts. -/
theorem XSatBy.insert_one {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    (hok : XItemOk E R weak rc lv (Γ₁ ++ it :: Γ₂) Γ₁ it)
    (h : XSatBy E R weak rc lv (Γ₁ ++ Γ₂)) :
    XSatBy E R weak rc lv (Γ₁ ++ it :: Γ₂) := by
  have hsub : xFacts rc lv (Γ₁ ++ Γ₂) ⊆ xFacts rc lv (Γ₁ ++ it :: Γ₂) :=
    xFacts_mono rc lv fun _ hit => by
      rcases List.mem_append.mp hit with h1 | h1
      · exact List.mem_append.mpr (Or.inl h1)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))
  rw [XSatBy, XRunsFrom_append] at h
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
  refine ⟨h.1.mono_facts hsub, hok, XRunsFrom.mono_pre ?_ (h.2.mono_facts hsub)⟩
  simp only [List.nil_append, xPars_append]
  exact Set.subset_union_left

/-- **Replacing one item** by one that publishes the same parameter, whose condition holds, and
that offers no environment rule the old one did not. This is the soundness of `Discard` as far as
the assignment is concerned: the rule turns a rule of `Φ` into an equation of `Ψ`, and a solution
of the smaller `Φ` is one of the larger. -/
theorem XSatBy.of_replace {Γ₁ Γ₂ : XSystem S α ι} {it it' : XItem S α ι}
    (hpar : XItem.par it = XItem.par it')
    (hok : XItemOk E R weak rc lv (Γ₁ ++ it :: Γ₂) Γ₁ it)
    (hfacts : xFacts rc lv (Γ₁ ++ it' :: Γ₂) ⊆ xFacts rc lv (Γ₁ ++ it :: Γ₂))
    (h : XSatBy E R weak rc lv (Γ₁ ++ it' :: Γ₂)) :
    XSatBy E R weak rc lv (Γ₁ ++ it :: Γ₂) := by
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons] at h
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
  refine ⟨h.1.mono_facts hfacts, hok, XRunsFrom.mono_pre ?_ (h.2.2.mono_facts hfacts)⟩
  simp only [List.nil_append, xPars_append, xPars_eq_of_par_eq hpar]
  exact subset_rfl

end Surgery

/-! ## Weak solutions read the values only up to `=ᴱ`

Definition 4.6 asks its equalities modulo `E`, its deducibility modulo `E`, and nothing at all of
the normalisation conditions. The semantics of a *weak* solution therefore does not distinguish
two systems whose values are `=ᴱ`-equal one by one — which is what `Narrowing` needs, its
replacement changing the values by exactly that much. -/

section CongrVals

variable {E : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Two frames offering the same recipes, up to `=ᴱ` on what they compute. -/
def XFactsEqv (E : Rules S α) (F F' : Set (XFact S α ι)) : Prop :=
  ∀ p ∈ F, ∃ u', (⟨p.1, p.2.1, u'⟩ : XFact S α ι) ∈ F' ∧ Val.Eqv E p.2.2 u'

/-- Two items differing only in their values, and those only up to `=ᴱ` once the assignment has
been applied — which is all the replacement of `Narrowing` achieves. -/
inductive XItem.EqvVals (E : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    XItem S α ι → XItem S α ι → Prop
  | pub {τ : S.Srt} (w : α τ) {t t' : Val S α ι τ}
      (h : Val.Eqv E (Val.isubst lv t) (Val.isubst lv t')) : EqvVals E lv (.pub w t) (.pub w t')
  | ded {τ : S.Srt} (X : α τ) {t t' : Val S α ι τ}
      (h : Val.Eqv E (Val.isubst lv t) (Val.isubst lv t')) : EqvVals E lv (.ded X t) (.ded X t')
  | eq {τ : S.Srt} {u u' v v' : Val S α ι τ}
      (hu : Val.Eqv E (Val.isubst lv u) (Val.isubst lv u'))
      (hv : Val.Eqv E (Val.isubst lv v) (Val.isubst lv v')) :
      EqvVals E lv (.eq u v) (.eq u' v')
  | neq {τ : S.Srt} {u u' v v' : Val S α ι τ}
      (hu : Val.Eqv E (Val.isubst lv u) (Val.isubst lv u'))
      (hv : Val.Eqv E (Val.isubst lv v) (Val.isubst lv v')) :
      EqvVals E lv (.neq u v) (.neq u' v')
  | know {τ : S.Srt} (M : Term S α τ) {t t' : Val S α ι τ}
      (h : Val.Eqv E (Val.isubst lv t) (Val.isubst lv t')) :
      EqvVals E lv (.know M t) (.know M t')
  | eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
      EqvVals E lv (.eqn Zs M N) (.eqn Zs M N)
  | norm {τ : S.Srt} {t t' : Val S α ι τ}
      (h : Val.Eqv E (Val.isubst lv t) (Val.isubst lv t')) : EqvVals E lv (.norm t) (.norm t')
  | solFo {τ : S.Srt} (x : α τ) {t t' : Val S α ι τ}
      (h : Val.Eqv E (Val.isubst lv t) (Val.isubst lv t')) :
      EqvVals E lv (.solFo x t) (.solFo x t')
  | solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) : EqvVals E lv (.solSo X M) (.solSo X M)

/-- The relation is symmetric, `=ᴱ` being so. -/
theorem XItem.EqvVals.symm {it it' : XItem S α ι} (h : XItem.EqvVals E lv it it') :
    XItem.EqvVals E lv it' it := by
  cases h with
  | pub w h => exact .pub w h.symm
  | ded X h => exact .ded X h.symm
  | eq hu hv => exact .eq hu.symm hv.symm
  | neq hu hv => exact .neq hu.symm hv.symm
  | know M h => exact .know M h.symm
  | eqn Zs M N => exact .eqn Zs M N
  | norm h => exact .norm h.symm
  | solFo x h => exact .solFo x h.symm
  | solSo X M => exact .solSo X M

/-- The relation being symmetric, so is its extension to lists. -/
theorem forall₂_eqvVals_symm : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.EqvVals E lv) Γ Γ' → List.Forall₂ (XItem.EqvVals E lv) Γ' Γ
  | _, _, .nil => .nil
  | _, _, .cons h ht => .cons h.symm (forall₂_eqvVals_symm ht)

/-- Neither item publishes more than the other: no arity moves. -/
theorem XItem.EqvVals.par_eq {it it' : XItem S α ι} (h : XItem.EqvVals E lv it it') :
    XItem.par it = XItem.par it' := by cases h <;> rfl

/-- And the environment rule an item offers changes only in what it computes. -/
theorem XItem.EqvVals.fact_eqv {it it' : XItem S α ι} (h : XItem.EqvVals E lv it it')
    {p : XFact S α ι} (hp : XItem.fact rc lv it = some p) :
    ∃ u', XItem.fact rc lv it' = some ⟨p.1, p.2.1, u'⟩ ∧ Val.Eqv E p.2.2 u' := by
  cases h with
  | pub w h =>
    rw [XItem.fact] at hp
    cases Option.some.inj hp
    exact ⟨_, rfl, h⟩
  | know M h =>
    rw [XItem.fact] at hp
    cases Option.some.inj hp
    exact ⟨_, rfl, h⟩
  | _ => exact absurd hp (by simp [XItem.fact])

/-- Hence the frames of two such systems are `=ᴱ`-equal. -/
theorem xFactsEqv_of_forall₂ : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.EqvVals E lv) Γ Γ' → XFactsEqv E (xFacts rc lv Γ) (xFacts rc lv Γ')
  | _, _, .nil, p, hp => by simp [xFacts] at hp
  | _, _, .cons hit htl, p, hp => by
    rcases List.mem_cons.mp hp with heq | hmem
    · obtain ⟨u', hu', heqv⟩ := hit.fact_eqv heq.symm
      exact ⟨u', List.mem_cons.mpr (Or.inl hu'.symm), heqv⟩
    · obtain ⟨u', hu', heqv⟩ := xFactsEqv_of_forall₂ htl p hmem
      exact ⟨u', List.mem_cons.mpr (Or.inr hu'), heqv⟩

variable [Kinds S]

/-- **Deducibility reads the frame only up to `=ᴱ`**: a recipe computing a value out of one frame
computes an `=ᴱ`-equal value out of an `=ᴱ`-equal frame. The thesis writes `⊩^E` for the relation
this makes of `⊩`. -/
theorem XDed.congr_facts {F F' : Set (XFact S α ι)} (hFF : XFactsEqv E F F') {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XDed F M t) :
    ∃ t', XDed F' M t' ∧ Val.Eqv E t t' := by
  induction h with
  | @fact υ N u hmem =>
    obtain ⟨u', hu', heqv⟩ := hFF ⟨υ, N, u⟩ hmem
    exact ⟨u', .fact hu', heqv⟩
  | @app υ f hf hpub Ms ts _ ih =>
    refine ⟨fun j => .app f hf fun i => (ih i).choose j,
      .app hf hpub Ms _ fun i => (ih i).choose_spec.1, fun j => ?_⟩
    exact conv_congr fun i => (ih i).choose_spec.2 j

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- One item's condition, transported. -/
theorem XItemOk.congr_vals {Γ Γ' pre pre' : XSystem S α ι} {it it' : XItem S α ι}
    (hit : XItem.EqvVals E lv it it')
    (hfacts : XFactsEqv E (xFacts rc lv Γ) (xFacts rc lv Γ')) (hpre : xPars pre = xPars pre')
    (h : XItemOk E R true rc lv Γ pre it) : XItemOk E R true rc lv Γ' pre' it' := by
  cases hit with
  | pub => trivial
  | ded X ht =>
    obtain ⟨hrec, u, hded, heqv⟩ := h
    obtain ⟨u', hded', heqv'⟩ := hded.congr_facts hfacts
    exact ⟨RecipeIn.mono hpre.subset hrec, u', hded', (heqv'.symm.trans heqv).trans ht⟩
  | eq hu hv => exact (hu.symm.trans h).trans hv
  | neq hu hv => exact Val.Neqv.congr hu.symm hv.symm h
  | know => trivial
  | eqn => trivial
  | norm => trivial
  | solFo x ht => exact h.trans ht
  | solSo => exact h

/-- A run, transported. -/
theorem XRunsFrom.congr_vals {Γ Γ' : XSystem S α ι}
    (hfacts : XFactsEqv E (xFacts rc lv Γ) (xFacts rc lv Γ')) :
    ∀ {pre pre' Δ Δ' : XSystem S α ι}, xPars pre = xPars pre' →
      List.Forall₂ (XItem.EqvVals E lv) Δ Δ' →
      XRunsFrom E R true rc lv Γ pre Δ → XRunsFrom E R true rc lv Γ' pre' Δ'
  | _, _, _, _, _, .nil, _ => trivial
  | _, _, _, _, hpre, .cons hit htl, h =>
    ⟨h.1.congr_vals hit hfacts hpre,
      XRunsFrom.congr_vals hfacts
        (by simp only [xPars_append, hpre, xPars_eq_of_par_eq hit.par_eq]) htl h.2⟩

/-- **The weak semantics is `=ᴱ`-invariant in the values.** -/
theorem XSatBy.congr_vals {Γ Γ' : XSystem S α ι} (h : List.Forall₂ (XItem.EqvVals E lv) Γ Γ')
    (hsat : XSatBy E R true rc lv Γ) : XSatBy E R true rc lv Γ' :=
  XRunsFrom.congr_vals (xFactsEqv_of_forall₂ h) rfl h hsat

end CongrVals

/-! ## The replacement `{t₀ ↦ r}` on a system -/

section Replace

variable {E E₀ : Rules S α} {ρ : ElemRepl S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- The replacement changes a *value* only up to `=ᴱ`: `conv_replaces`, component by component. -/
theorem eqv_of_replaces (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    (hkey : Val.Eqv E (dsubst lv (Term.app ρ.head rfl ρ.args)) (dsubst lv ρ.target))
    {τ : S.Srt} {t t' : Val S α ι τ} (h : ∀ i, Replaces E₀ ρ (t i) (t' i)) :
    Val.Eqv E (Val.isubst lv t) (Val.isubst lv t') :=
  fun i => conv_replaces hsound (hkey i) (h i)

/-- Applying `{t₀ ↦ r}` to an item, as §4.1.2 applies it to `Φ` and `𝒞` — and to nothing else:
the equations of `Ψ`, the normalisation conditions of `𝒩` and the records of `σ` are left
alone. -/
inductive XItem.Narrows (ρ : ElemRepl S α) : XItem S α ι → XItem S α ι → Prop
  | pub {τ : S.Srt} (w : α τ) {t t' : Val S α ι τ} (h : ∀ i, SynReplaces ρ (t i) (t' i)) :
      Narrows ρ (.pub w t) (.pub w t')
  | ded {τ : S.Srt} (X : α τ) {t t' : Val S α ι τ} (h : ∀ i, SynReplaces ρ (t i) (t' i)) :
      Narrows ρ (.ded X t) (.ded X t')
  | eq {τ : S.Srt} {u u' v v' : Val S α ι τ} (hu : ∀ i, SynReplaces ρ (u i) (u' i))
      (hv : ∀ i, SynReplaces ρ (v i) (v' i)) : Narrows ρ (.eq u v) (.eq u' v')
  | neq {τ : S.Srt} {u u' v v' : Val S α ι τ} (hu : ∀ i, SynReplaces ρ (u i) (u' i))
      (hv : ∀ i, SynReplaces ρ (v i) (v' i)) : Narrows ρ (.neq u v) (.neq u' v')
  | know {τ : S.Srt} (M : Term S α τ) {t t' : Val S α ι τ}
      (h : ∀ i, SynReplaces ρ (t i) (t' i)) : Narrows ρ (.know M t) (.know M t')
  | eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
      Narrows ρ (.eqn Zs M N) (.eqn Zs M N)
  | norm {τ : S.Srt} (t : Val S α ι τ) : Narrows ρ (.norm t) (.norm t)
  | solFo {τ : S.Srt} (x : α τ) (t : Val S α ι τ) : Narrows ρ (.solFo x t) (.solFo x t)
  | solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) : Narrows ρ (.solSo X M) (.solSo X M)

/-- **The replacement changes an item's values only up to `=ᴱ`.** -/
theorem XItem.Narrows.eqvVals
    (hkey : Val.Eqv E (dsubst lv (Term.app ρ.head rfl ρ.args)) (dsubst lv ρ.target))
    {it it' : XItem S α ι} (h : XItem.Narrows ρ it it') : XItem.EqvVals E lv it it' := by
  have hsound : ∀ p ∈ (∅ : Rules S α), Conv E p.lhs p.rhs := by simp
  cases h with
  | pub w h => exact .pub w (eqv_of_replaces hsound hkey h)
  | ded X h => exact .ded X (eqv_of_replaces hsound hkey h)
  | eq hu hv => exact .eq (eqv_of_replaces hsound hkey hu) (eqv_of_replaces hsound hkey hv)
  | neq hu hv => exact .neq (eqv_of_replaces hsound hkey hu) (eqv_of_replaces hsound hkey hv)
  | know M h => exact .know M (eqv_of_replaces hsound hkey h)
  | eqn Zs M N => exact .eqn Zs M N
  | norm t => exact .norm (Val.Eqv.refl _)
  | solFo x t => exact .solFo x (Val.Eqv.refl _)
  | solSo X M => exact .solSo X M

/-- The normalisation conditions `Narrowing` records: the arguments of the narrowed term are now
"surréduits", which is the *basic* narrowing strategy of §4.1.2. -/
def xNorms (ρ : ElemRepl S α) : XSystem S α ι :=
  List.ofFn fun i => XItem.norm (ι := ι) fun _ => ρ.args i

@[simp] theorem xPars_xNorms : xPars (xNorms (ι := ι) ρ) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    rfl

@[simp] theorem xFacts_xNorms (rc : Subst S α α) :
    xFacts rc lv (xNorms (ι := ι) ρ) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    rfl

/-- The assignment `μ` then `lv`, on a simple term. -/
theorem dsubst_compFo (μ : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : dsubst (compFo μ lv) M = dsubst lv (M.subst μ) := by
  funext i
  simp only [dsubst, compFo, Term.subst_subst]

end Replace

/-! ## The rules

`Narrowing` and `Constrain` unify, and apply the unifier to the whole system; `Relate` appends
a fresh constraint, its equation and its normalisation condition; `Discard` turns a rule of `Φ`
into an equation of `Ψ`.

As with `Project` and `Imitate`, the conditions the rules do *not* state are the ones the thesis
needs for termination and completeness, not for soundness: that `μ` is a *most general* unifier,
that the fresh variables really are fresh, that `Narrowing` applies to a `t₀ ∈ st¹(Φ,𝒞) − st(𝒩)`
and to a *fresh instance* of a rule of `R`, that `Discard`'s recipes satisfy `N ⪯ M`, and the
first-order records `σ` accumulates for the unifiers. -/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `⊩_{Φ,𝒞}` read on the system as written, which is what the side condition of `Discard` asks:
`XDed` over the system's own recipes and values. -/
abbrev xFactsSyn (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  xFactsC Term.idSubst (dsubstVars S α ι) Γ

/-- Four of the six main rules of Table 4.2. `Context-1` and `Context-2` need the decompositions
of a rewrite rule (`lem:decomp`), which the development does not have yet. -/
inductive XMainStep (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- **Narrowing**: guess a reduction inside the known terms and the constraints. The rule
    `l → r` of `R` is matched against a subterm `t₀ = f(t₁,…,tₙ)` of `Φ` and `𝒞`, which is
    replaced by `r` throughout, and its arguments are recorded as reduced. -/
    narrowing {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
      {μ : Subst S α α} (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
      (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
      (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') :
      XMainStep R Γ (xSubstFo μ (Γ' ++ xNorms ρ))
  | /-- **Constrain**: solve an equation of `𝒞` by syntactic unification. -/
    constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α}
      (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v) :
      XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂) (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
  | /-- **Relate**: collect a new visible equality between known terms. `X₀` is fresh of the
    maximal arity, so its constraint goes at the end of the system. -/
    relate {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ) {M₀ : Term S α τ} {t₀ : Val S α ι τ}
      (hrule : XRule Γ M₀ t₀) :
      XMainStep R Γ (Γ ++ [XItem.eqn [] (.var X₀) M₀, XItem.ded X₀ t₀, XItem.norm t₀])
  | /-- **Discard**: a rule of `Φ` whose value is already deducible by a smaller recipe is
    replaced by the equation between the two recipes. -/
    discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
      (hded : XDed (xFactsSyn (Γ₁ ++ XItem.know M t :: Γ₂)) N t) :
      XMainStep R (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂)

end Rules

/-! ## The four rules are sound -/

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Erasing a block at the end of a system. -/
theorem XSatBy.erase_tail {Γ Δ : XSystem S α ι} (hpar : xPars Δ = ∅)
    (hfacts : xFacts rc lv Δ = ∅) (h : XSatBy E R weak rc lv (Γ ++ Δ)) :
    XSatBy E R weak rc lv Γ := by
  have h' : XSatBy E R weak rc lv (Γ ++ Δ ++ []) := by simpa using h
  simpa using XSatBy.erase_middle hpar hfacts h'

/-- **Narrowing is sound.** The replaced term and its replacement are `E`-equal under the
unifier, because `l → r` is a rule of `R`; so the two systems have `=ᴱ`-equal values, and the weak
semantics does not tell them apart. The normalisation conditions the rule adds are dropped, and
the unifier is undone by composing it with the assignment. -/
theorem narrowing_sound {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
    (h : XSatBy E R true rc lv (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ))) :
    XSatBy E R true rc (compFo μ lv) Γ := by
  have hkey : Val.Eqv E (dsubst (compFo μ lv) (Term.app ρ.head rfl ρ.args))
      (dsubst (compFo μ lv) ρ.target) := by
    rw [dsubst_compFo, dsubst_compFo, hunif]
    exact fun i => conv_subst (conv_of_step_sound hRE (Step.rule μ hR)) _
  have h₁ : XSatBy E R true rc (compFo μ lv) (Γ' ++ xNorms ρ) := (XSatBy_substFo hμ).mp h
  have h₂ : XSatBy E R true rc (compFo μ lv) Γ' :=
    XSatBy.erase_tail xPars_xNorms (xFacts_xNorms rc) h₁
  exact XSatBy.congr_vals
    (forall₂_eqvVals_symm (hnar.imp fun _ _ hit => hit.eqvVals hkey)) h₂

/-- **Constrain is sound.** The unifier makes the two sides of the equation equal, so the
equation holds of the composed assignment. -/
theorem constrain_sound {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (h : XSatBy E R true rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))) :
    XSatBy E R true rc (compFo μ lv) (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  have h₁ : XSatBy E R true rc (compFo μ lv) (Γ₁ ++ Γ₂ ++ [XItem.norm u]) :=
    (XSatBy_substFo hμ).mp h
  have h₂ : XSatBy E R true rc (compFo μ lv) (Γ₁ ++ Γ₂) :=
    XSatBy.erase_tail (xPars_eq_empty (by simp [XItem.par]))
      (xFacts_eq_empty _ _ (by simp [XItem.fact])) h₁
  refine XSatBy.insert_one ?_ h₂
  have h₃ : Val.isubst (compFo μ lv) u = Val.isubst (compFo μ lv) v := by
    rw [← isubst_diag, ← isubst_diag, hunif]
  change Val.Eqv E (Val.isubst (compFo μ lv) u) (Val.isubst (compFo μ lv) v)
  rw [h₃]
  exact Val.Eqv.refl _

/-- **Relate is sound**, as far as the assignment is concerned: the three items it appends are a
constraint, an equation and a normalisation condition, which offer no environment rule and publish
no parameter. What the rule *does* change is the link between `θ` and the assignment, which its
equation constrains — and that is what `prop:correction`'s global invariant is for. -/
theorem relate_sound {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ}
    (h : XSatBy E R weak rc lv
      (Γ ++ [XItem.eqn [] (.var X₀) M₀, XItem.ded X₀ t₀, XItem.norm t₀])) :
    XSatBy E R weak rc lv Γ :=
  XSatBy.erase_tail (xPars_eq_empty (by simp [XItem.par]))
    (xFacts_eq_empty _ _ (by simp [XItem.fact])) h

/-- **Discard is sound**, as far as the assignment is concerned: the rule it removes from `Φ` can
only help a solution, and the equation that replaces it asks nothing of the assignment. -/
theorem discard_sound {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (h : XSatBy E R weak rc lv (Γ₁ ++ XItem.eqn [] N M :: Γ₂)) :
    XSatBy E R weak rc lv (Γ₁ ++ XItem.know M t :: Γ₂) := by
  refine XSatBy.of_replace (it := XItem.know M t) (it' := XItem.eqn [] N M) rfl trivial ?_ h
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  refine List.mem_map.mpr ⟨it, ?_, hfact⟩
  rcases List.mem_append.mp hit with h1 | h1
  · exact List.mem_append.mpr (Or.inl h1)
  · rcases List.mem_cons.mp h1 with rfl | h1
    · exact absurd hfact (by simp [XItem.fact])
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))

end Sound

end Procedure
