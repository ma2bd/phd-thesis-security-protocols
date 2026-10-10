import Procedure.Extended
import Procedure.Arity
import Procedure.Decomp

/-!
# The main rules (§4.1.2, Table 4.2)

The four rules of Table 4.1 (`Extended.lean`) *pre-resolve* a system; the six rules of Table 4.2
are "le coeur de l'algorithme": `Narrowing` and `Constrain` guess the reductions and solve the
equations by unification, `Context-1` and `Context-2` account for the reductions happening inside
a context of known terms, and `Relate` and `Discard` collect the visible equalities between them.

This file carries all six, with their soundness. The two `Context` rules rest on the decompositions
of a rewrite rule (Definition 4.5, `Procedure/Decomp.lean`); Lemma 4.6, which says that every way of
cutting a rule's left-hand side out of a public context comes from a decomposition, is not needed to
*state* them and belongs to §4.4's completeness.

## How soundness splits

Proposition 4.12 proves soundness in two groups. `Project`, `Imitate`, `Coalesce`, `Narrowing`
and `Constrain` are *locally* sound: a weak solution of `Σ'` is one of `Σ`, for the restricted
assignment. For `Relate`, `Discard`, `Context-1` and `Context-2` the thesis says this argument is
unavailable — "la correction de ces règles ne peut reposer sur la correction locale de `⊨♯` du fait
des équations ajoutées au système" — and goes through the global invariant of Proposition 4.12
and Lemma 4.11 instead.

Reading the proof in this encoding sharpens the line. What the last four rules break is the link
between `θ` and the assignment (`XLinked`), which the equations they add to `Ψ` constrain; the
*assignment* part (`XSatBy`) is a different matter, and there only **`Context-1`** is genuinely
non-local, because it alone adds a rule to `Φ` — a solution of `Σ'` may use that rule to justify a
constraint, and `Σ` does not have it. For `Relate`, `Discard` and `Context-2` the assignment part
transfers locally, by the same three lines: the items they add are constraints, equations and
normalisation conditions, which offer no new environment rule and publish no parameter, so erasing
them from a satisfied system leaves it satisfied (`XSatBy.erase_middle`).

And `Context-1` is non-local in a way the encoding measures exactly: what saves it is that the rule
it adds is *redundant* — its own recipe already computes, out of the frame alone, something
`E`-equal to what it offers — so any deduction that used it can be rewritten without it
(`XDed.cut`, `XSatBy.erase_middle_cut`). That rewriting only ever gives an `=ᴱ`-equal value, which
is the weak solutions of Definition 4.9 earning their place a fourth time. The step's own fresh
constraints are what make the redundancy computation go through, and they are met without the new
rule because the recipe it offers is too large to sit inside theirs — the thesis' occurs-check on
`Y_j ∈ var(M')`, here `Decomp.not_mem_subterms_inst` and `XDed.restrict`.

## What the rules need

* `Narrowing` replaces a subterm: `Φ{t₀ ↦ r}` and `𝒞{t₀ ↦ r}`. Positions are not needed —
  §2.5's elementary replacements (`Preliminaires.Replaces`) are exactly this notation, with the
  arguments matched syntactically rather than modulo `E`.
* Its soundness is the `=ᴱ`-invariance of the weak semantics (`XSatBy.congr_vals`): the
  replacement changes the values only up to `=ᴱ`, because `t₀μ →_R rμ`. This is where the *weak*
  solutions of Definition 4.9 earn their place a second time — the normalisation conditions of a
  strict solution are not `=ᴱ`-invariant.
* `Constrain` and `Narrowing` unify, so they compose the assignment with the unifier, as `Project`
  already did (`XSatBy_substFo`). As there, soundness needs only that `μ` unifies; that it is a
  *most general* unifier is what completeness will need.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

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

/-! ### Erasing a block that offers a *redundant* rule

`Context-1` is the one rule that adds an environment rule to `Φ`, so erasing its block is not
covered by `erase_middle`. What saves it is that the rule it adds is redundant: its recipe already
computes, out of the frame alone, something `E`-equal to what it offers. The cut rule of `XDed` then
rewrites any deduction that used it — and the *weak* semantics, which asks for deducibility only up
to `=ᴱ`, is what makes the rewritten deduction good enough. This is the weak solutions of
Definition 4.9 earning their place a fourth time.
-/

/-- One item's condition, with a redundant fact dropped. -/
theorem XItemOk.cut_fact {Γ Γ' pre : XSystem S α ι} {F₀ : XFact S α ι} {it : XItem S α ι}
    (hsub : xFacts rc lv Γ ⊆ insert F₀ (xFacts rc lv Γ'))
    (h₀ : ∃ u, XDed (xFacts rc lv Γ') F₀.2.1 u ∧ Val.Eqv E u F₀.2.2)
    (h : XItemOk E R true rc lv Γ pre it) : XItemOk E R true rc lv Γ' pre it := by
  cases it with
  | ded X t =>
    obtain ⟨hrec, u, hded, heqv⟩ := h
    obtain ⟨u', hded', heqv'⟩ := XDed.cut h₀ (hded.mono hsub)
    exact ⟨hrec, u', hded', heqv'.trans heqv⟩
  | _ => exact h

theorem XRunsFrom.cut_fact {Γ Γ' : XSystem S α ι} {F₀ : XFact S α ι}
    (hsub : xFacts rc lv Γ ⊆ insert F₀ (xFacts rc lv Γ'))
    (h₀ : ∃ u, XDed (xFacts rc lv Γ') F₀.2.1 u ∧ Val.Eqv E u F₀.2.2) :
    ∀ {pre Δ : XSystem S α ι}, XRunsFrom E R true rc lv Γ pre Δ →
      XRunsFrom E R true rc lv Γ' pre Δ
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1.cut_fact hsub h₀, XRunsFrom.cut_fact hsub h₀ h.2⟩

/-- **Erasing a block that publishes no parameter and whose one environment rule is redundant.**
This is the soundness of `Context-1`, as far as the assignment is concerned. -/
theorem XSatBy.erase_middle_cut {Γ₁ Δ Γ₂ : XSystem S α ι} {F₀ : XFact S α ι}
    (hpar : xPars Δ = ∅) (hfacts : xFacts rc lv Δ ⊆ {F₀})
    (h₀ : ∃ u, XDed (xFacts rc lv (Γ₁ ++ Γ₂)) F₀.2.1 u ∧ Val.Eqv E u F₀.2.2)
    (h : XSatBy E R true rc lv (Γ₁ ++ Δ ++ Γ₂)) :
    XSatBy E R true rc lv (Γ₁ ++ Γ₂) := by
  have hsub : xFacts rc lv (Γ₁ ++ Δ ++ Γ₂) ⊆ insert F₀ (xFacts rc lv (Γ₁ ++ Γ₂)) := by
    intro F hF
    rw [xFacts_append, xFacts_append] at hF
    rcases hF with (hF | hF) | hF
    · exact Set.mem_insert_of_mem _ (by rw [xFacts_append]; exact Or.inl hF)
    · exact Set.mem_insert_iff.mpr (Or.inl (hfacts hF))
    · exact Set.mem_insert_of_mem _ (by rw [xFacts_append]; exact Or.inr hF)
  have hp : xPars (Γ₁ ++ Δ) = xPars Γ₁ := by simp [hpar]
  rw [XSatBy, XRunsFrom_append] at h
  obtain ⟨h₁, h₂⟩ := h
  rw [XRunsFrom_append] at h₁
  rw [XSatBy, XRunsFrom_append]
  refine ⟨h₁.1.cut_fact hsub h₀, XRunsFrom.mono_pre ?_ (h₂.cut_fact hsub h₀)⟩
  simp only [List.nil_append, hp]
  exact subset_rfl

end Surgery

/-! ## Weak solutions read the values only up to `=ᴱ`

Definition 4.9 asks its equalities modulo `E`, its deducibility modulo `E`, and nothing at all of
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
  | pub {τ : S.Srt} (w : α τ) : EqvVals E lv (.pub w) (.pub w)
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
  | pub w => exact .pub w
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
  | pub w => exact absurd hp (by simp [XItem.fact])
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
computes an `=ᴱ`-equal value out of an `=ᴱ`-equal frame. The thesis writes `▷^E` for the relation
this makes of `▷`. -/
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

/-! ## Weak solutions read the assignment only up to `=ᴱ`

The same argument, for the assignment rather than the items: two `=ᴱ`-equal assignments satisfy the
same systems weakly. This is what the records `σ` accumulates will be read with — a record
`x ↦ xμ` says exactly that the assignment is `=ᴱ`-unchanged by `μ`. -/

section CongrAssign

variable {E : Rules S α} {rc : Subst S α α} {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Facts computed from `=ᴱ`-equal assignments are `=ᴱ`-equal. -/
theorem xFactsEqv_of_eqv (h : ∀ (τ : S.Srt) (x : α τ), Val.Eqv E (lv τ x) (lv' τ x))
    (Γ : XSystem S α ι) : XFactsEqv E (xFacts rc lv Γ) (xFacts rc lv' Γ) := by
  classical
  intro p hp
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hp
  cases it with
  | pub w => exact absurd hfact (by simp [XItem.fact])
  | know M t =>
    rw [XItem.fact] at hfact
    cases Option.some.inj hfact
    exact ⟨Val.isubst lv' t, List.mem_map.mpr ⟨XItem.know M t, hit, rfl⟩,
      Val.eqv_isubst fun q _ => h q.1 q.2⟩
  | _ => exact absurd hfact (by simp [XItem.fact])

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- One item's condition, under an `=ᴱ`-equal assignment. -/
theorem XItemOk.congr_assign (h : ∀ (τ : S.Srt) (x : α τ), Val.Eqv E (lv τ x) (lv' τ x))
    {Γ pre : XSystem S α ι} {it : XItem S α ι} (hok : XItemOk E R true rc lv Γ pre it) :
    XItemOk E R true rc lv' Γ pre it := by
  have hval : ∀ {τ : S.Srt} (t : Val S α ι τ),
      Val.Eqv E (Val.isubst lv t) (Val.isubst lv' t) := fun t =>
    Val.eqv_isubst fun q _ => h q.1 q.2
  cases it with
  | pub => trivial
  | ded X t =>
    obtain ⟨hrec, u, hded, heq⟩ := hok
    obtain ⟨u', hded', heqv'⟩ := hded.congr_facts (xFactsEqv_of_eqv h Γ)
    exact ⟨hrec, u', hded', (heqv'.symm.trans heq).trans (hval t)⟩
  | eq u v => exact ((hval u).symm.trans hok).trans (hval v)
  | neq u v => exact Val.Neqv.congr (hval u).symm (hval v).symm hok
  | know => trivial
  | eqn => trivial
  | norm => trivial
  | solFo x t => exact ((h _ x).symm.trans hok).trans (hval t)
  | solSo => exact hok

/-- A run, under an `=ᴱ`-equal assignment. -/
theorem XRunsFrom.congr_assign (h : ∀ (τ : S.Srt) (x : α τ), Val.Eqv E (lv τ x) (lv' τ x))
    {Γ : XSystem S α ι} : ∀ {pre Δ : XSystem S α ι},
      XRunsFrom E R true rc lv Γ pre Δ → XRunsFrom E R true rc lv' Γ pre Δ
  | _, [], _ => trivial
  | _, _ :: _, hrun => ⟨hrun.1.congr_assign h, XRunsFrom.congr_assign h hrun.2⟩

/-- **The weak semantics is `=ᴱ`-invariant in the assignment.** -/
theorem XSatBy.congr_assign (h : ∀ (τ : S.Srt) (x : α τ), Val.Eqv E (lv τ x) (lv' τ x))
    {Γ : XSystem S α ι} (hsat : XSatBy E R true rc lv Γ) : XSatBy E R true rc lv' Γ :=
  XRunsFrom.congr_assign h hsat

end CongrAssign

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

/-- **A replacement changes a value only by reduction**, as soon as what it replaces reduces to
what it puts there — and the assignment may move by reduction too. This is `eqv_of_replaces` read in
one direction, and it is what `Narrowing` needs of the values it moves. -/
theorem reflTransGen_of_replaces {R : Rules S α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hkey : ∀ i : ι, Relation.ReflTransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst fun υ z => lv' υ z i)
      (ρ.target.subst fun υ z => lv' υ z i))
    (hlv : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    {τ : S.Srt} {t t' : Val S α ι τ} (h : ∀ i, SynReplaces ρ (t i) (t' i)) (i : ι) :
    Relation.ReflTransGen (Step R) (Val.isubst lv t i) (Val.isubst lv' t' i) := by
  classical
  exact (Step.reflTransGen_subst_of_varFinset (t i) fun q _ => hlv q.1 q.2 i).trans
    (reflTransGen_synReplaces (hkey i) (h i))

/-- **And it is a *strict* reduction where the replacement fires**: the occurrence it replaces is
rewritten. This is the witness the measure's first component needs of a `Narrowing` step. -/
theorem transGen_of_replaces {R : Rules S α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hkey : ∀ i : ι, Relation.TransGen (Step R)
      ((Term.app ρ.head rfl ρ.args).subst fun υ z => lv' υ z i)
      (ρ.target.subst fun υ z => lv' υ z i))
    (hlv : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    {τ : S.Srt} {t t' : Val S α ι τ} (h : ∀ i, SynReplaces ρ (t i) (t' i)) {i : ι}
    (hm : HasMatch (∅ : Rules S α) ρ (t i)) :
    Relation.TransGen (Step R) (Val.isubst lv t i) (Val.isubst lv' t' i) := by
  classical
  exact Relation.TransGen.trans_right
    (Step.reflTransGen_subst_of_varFinset (t i) fun q _ => hlv q.1 q.2 i)
    (transGen_synReplaces (hkey i) (h i) hm)

/-- **And an assignment that moves by reduction moves every value by reduction.** -/
theorem reflTransGen_isubst {R : Rules S α} {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hlv : ∀ (τ : S.Srt) (y : α τ) (i : ι),
      Relation.ReflTransGen (Step R) (lv τ y i) (lv' τ y i))
    {τ : S.Srt} (t : Val S α ι τ) (i : ι) :
    Relation.ReflTransGen (Step R) (Val.isubst lv t i) (Val.isubst lv' t i) := by
  classical
  exact Step.reflTransGen_subst_of_varFinset (t i) fun q _ => hlv q.1 q.2 i

/-- **An item of the image of a relation between lists comes from one of the source.** -/
theorem exists_mem_of_forall₂_right {β γ : Type*} {R : β → γ → Prop} :
    ∀ {as : List β} {bs : List γ}, List.Forall₂ R as bs → ∀ {b : γ}, b ∈ bs → ∃ a ∈ as, R a b
  | _, _, .nil, b, hb => absurd hb (by simp)
  | _, _, .cons hhd htl, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hhd⟩
    · obtain ⟨a, ha, hR⟩ := exists_mem_of_forall₂_right htl hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

/-- Applying `{t₀ ↦ r}` to an item, as §4.1.2 applies it to `Φ` and `𝒞` — and to nothing else:
the equations of `Ψ`, the normalisation conditions of `𝒩` and the records of `σ` are left
alone. -/
inductive XItem.Narrows (ρ : ElemRepl S α) : XItem S α ι → XItem S α ι → Prop
  | pub {τ : S.Srt} (w : α τ) : Narrows ρ (.pub w) (.pub w)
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
  | pub w => exact .pub w
  | ded X h => exact .ded X (eqv_of_replaces hsound hkey h)
  | eq hu hv => exact .eq (eqv_of_replaces hsound hkey hu) (eqv_of_replaces hsound hkey hv)
  | neq hu hv => exact .neq (eqv_of_replaces hsound hkey hu) (eqv_of_replaces hsound hkey hv)
  | know M h => exact .know M (eqv_of_replaces hsound hkey h)
  | eqn Zs M N => exact .eqn Zs M N
  | norm t => exact .norm (Val.Eqv.refl _)
  | solFo x t => exact .solFo x (Val.Eqv.refl _)
  | solSo X M => exact .solSo X M

/-- **The narrowing of an item is unique**, `Replaces` being deterministic. -/
theorem XItem.Narrows.unique {e : ElemRepl S α} : ∀ {it jt kt : XItem S α ι},
    XItem.Narrows e it jt → XItem.Narrows e it kt → jt = kt := by
  intro it jt kt h₁ h₂
  cases h₁ with
  | pub w => cases h₂ with | pub _ => rfl
  | @ded τ X t t' hr =>
    cases h₂ with
    | @ded _ _ _ t'' hr' =>
      obtain rfl : t' = t'' := funext fun i => Replaces.unique (hr i) (hr' i)
      rfl
  | @eq τ u u' v v' hu hv =>
    cases h₂ with
    | @eq _ _ u'' _ v'' hu' hv' =>
      obtain rfl : u' = u'' := funext fun i => Replaces.unique (hu i) (hu' i)
      obtain rfl : v' = v'' := funext fun i => Replaces.unique (hv i) (hv' i)
      rfl
  | @neq τ u u' v v' hu hv =>
    cases h₂ with
    | @neq _ _ u'' _ v'' hu' hv' =>
      obtain rfl : u' = u'' := funext fun i => Replaces.unique (hu i) (hu' i)
      obtain rfl : v' = v'' := funext fun i => Replaces.unique (hv i) (hv' i)
      rfl
  | @know τ M t t' hr =>
    cases h₂ with
    | @know _ _ _ t'' hr' =>
      obtain rfl : t' = t'' := funext fun i => Replaces.unique (hr i) (hr' i)
      rfl
  | eqn Zs M N => cases h₂ with | eqn => rfl
  | norm t => cases h₂ with | norm => rfl
  | solFo x t => cases h₂ with | solFo => rfl
  | solSo X M => cases h₂ with | solSo => rfl

theorem forall₂_narrows_unique {e : ElemRepl S α} : ∀ {L A : XSystem S α ι},
    List.Forall₂ (XItem.Narrows e) L A → ∀ {B : XSystem S α ι},
      List.Forall₂ (XItem.Narrows e) L B → A = B := by
  intro L A h₁
  induction h₁ with
  | nil =>
    intro B h₂
    cases h₂
    rfl
  | cons hhd htl ih =>
    intro B h₂
    cases h₂ with
    | cons hhd' htl' => rw [hhd.unique hhd', ih htl']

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

end Replace

/-! ## The rules

`Narrowing` and `Constrain` unify, and apply the unifier to the whole system; `Relate` appends
a fresh constraint, its equation and its normalisation condition; `Discard` turns a rule of `Φ`
into an equation of `Ψ`.

Each rule states everything about *itself* that any part of the chapter reads: `hmgu`, that the
unifier is most general; `hlfresh`, that the rule of `R` is taken with its variables fresh; `ht₀st`
and `hnorm`, that `Narrowing` fires at a `t₀ ∈ st¹(Φ,𝒞) − st(𝒩)`; `hprec`, that `Discard`'s recipes
satisfy `N ⪯ M`; and the records `xRecordsFo xs μ` that `σ` accumulates for the unifiers. What a
rule cannot state is what belongs to the *derivation* it sits in — where a `Context` block goes, and
the `Discard` that takes `Context-1`'s own rule away again — and §4.5 reads those as conditions on
the phase (`XCtxSideOwed`). -/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `▷_{Φ,𝒞}` read on the system as written, which is what the side condition of `Discard` asks:
`XDed` over the system's own recipes and values. -/
abbrev xFactsSyn (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  xFactsC Term.idSubst (dsubstVars S α ι) Γ

/-- **The six main rules of Table 4.2.** `Context-1` and `Context-2` read a decomposition of a
rewrite rule's left-hand side (Definition 4.5, Lemma 4.6), which `Procedure/Decomp.lean`
supplies. -/
inductive XMainStep (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- **Narrowing**: guess a reduction inside the known terms and the constraints. The rule
    `l → r` of `R` is matched against a subterm `t₀ = f(t₁,…,tₙ)` of `Φ` and `𝒞`, which is
    replaced by `r` throughout, and its arguments are recorded as reduced.

    Two of §4.1's conventions are premises here, as they are on `Project` and the `Context` rules:
    the rewrite rule's own variables are fresh for the system, and the unifier creates no
    variables — its support *and* its images staying inside the two terms it unifies.
    Corollary 4.27 needs both. -/
    narrowing {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
      (hl : ∀ y : α (S.resSort ρ.head), l ≠ .var y)
      (hrvars : ρ.target.varFinset ⊆ l.varFinset)
      (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
      (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
      (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
        (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
          ∉ (t i).subterms)
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ)
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ)
      (hvfo : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
      (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
      (ht₀vars : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ xPhiVars Γ)
      (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
      (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)])
      (ht₀st : ∃ i : ι, (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ i) :
      XMainStep R Γ (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ)
  | /-- **Constrain**: solve an equation of `𝒞` by syntactic unification. §4.1's convention that the
    unifier creates no variables is a premise here, as it is on `Project` and the other rules that
    unify: its support *and* its images stay inside the two values it unifies. -/
    constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α}
      {xs : List (Sigma α)} (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
      (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
      (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
      XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
  | /-- **Context-1**: a reduction takes place inside a context of terms the frame knows, and what
    it yields is *new* knowledge. The rule `l → r` is cut by a proper decomposition
    `l = D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`; the `lᵢ` are matched against the values of `n` environment
    rules, whose recipes `Mᵢ` the step reuses; the `yᵢ` become fresh constraints `Yᵢ ▷? yᵢ`; and the
    `z_j`, which the rule's right-hand side does not see, become fresh variables the offered recipe
    may not keep — so the step offers `M'`, where public closed terms stand at the `z_j`, and
    records the equation `∀Z. M ⋈ M'` between the two readings. The fresh items go at the position
    the step chooses, which is the thesis' free arity `k ∈ {0,…,k₀}`: in this encoding the insertion
    point is the split `Γ₁ ++ Γ₂`, and `Examples.lean` says why that freedom is load-bearing.

    Two of §4.1's conventions are premises here, as they are on `Project`: the rewrite rule's own
    variables are fresh for the system — the thesis' "quitte à renommer les variables de la
    règle" — and the unifier creates no variables, its support *and* its images staying inside the
    terms it unifies. §4.3.5 needs both (Corollary 4.26). -/
    context₁ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
      (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
          (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
        (r.varFinset = ∅ ∧ Normal R r))
      (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
      {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      (Ys : (q : Sigma (Hole S α)) → α q.1)
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
      (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
      (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
      (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
      (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
      (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
      (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
        (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = .var p.2) :
      XMainStep R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
  | /-- **Context-2**: the same, when the reduction yields a term the *same* decomposition already
    covers — `r = D'[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`. Then nothing new is learnt, and the step records
    only the equation between the recipe for `l` and the recipe for `r`. -/
    context₂ {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
      (ctx' : Term S (Hole S α) τ₀) (hpub' : PubTerm ctx')
      (hinst' : ctx'.subst (fun _ m => m) = r)
      (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
      (rcp : Subst S (Hole S α) α) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      (Ys : (q : Sigma (Hole S α)) → α q.1)
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
      (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
      (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
        (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = .var p.2) :
      XMainStep R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
  | /-- **Relate**: collect a new visible equality between known terms. `X₀` is fresh of the
    maximal arity, so its constraint goes at the end of the system. -/
    relate {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ) {M₀ : Term S α τ} {t₀ : Val S α ι τ}
      (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
      XMainStep R Γ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (.var X₀) M₀, XItem.norm t₀])
  | /-- **Discard**: a rule of `Φ` whose value is already deducible by a smaller recipe is
    replaced by the equation between the two recipes. The replacing recipe deduces the value from
    the system **without** that rule — the thesis' `Φ ⊎ {M ▷ t}`, which reads on the list as the
    system with the item removed. Deducing it *with* the rule would make the step lose a fact of
    `Φ` for nothing (`N = M` would fire the rule vacuously), which soundness does not notice but
    Lemma 4.21 does. The other premise, the thesis' `N ⪯ M`, is what Proposition 4.29 needs of the
    equation the rule creates; it is independent of the positional legality `hN`, which is about
    *which* variables `N` may use where `⪯` is about their levels. -/
    discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
      (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
      (hN : XRecipeOpen Γ₁ N)
      (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
      XMainStep R (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂)

/-- **The `Context-1` rule read as a relation of its own**, its premises bundled, for the same
reason `XNarrowStep` and `XContext₂Step` are: a hypothesis `XMainStep R Γ Γ'` cannot be taken apart
without answering for the other five rules. `Context-1` is the half of §4.1's `Context` that **adds
an environment rule**, so the phase it opens is the one that needs Proposition 4.28 in its excused
form and the frame with that rule's recipe kept out of the cut. -/
inductive XContext₁Step (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- `XMainStep.context₁`'s premises, named: the rule of `R` and a proper decomposition of its
    left-hand side, the recipes the holes take, the fresh family the block binds, the unifier, and
    the branch condition on the right-hand side — a strict subterm of one of the matched terms, or
    closed and already normal. -/
    mk {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
      (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
          (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
        (r.varFinset = ∅ ∧ Normal R r))
      (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
      {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      (Ys : (q : Sigma (Hole S α)) → α q.1)
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
      (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
      (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
      (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
      (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
      (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
      (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
        (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = .var p.2) :
      XContext₁Step R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)

/-- **And it is a main step.** -/
theorem XContext₁Step.toMainStep {R : Rules S α} {Γ Γ' : XSystem S α ι}
    (h : XContext₁Step R Γ Γ') : XMainStep R Γ Γ' := by
  cases h with
  | mk hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp hxs
      hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact .context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
      hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix

/-- **The `Context-2` rule read as a relation of its own**, its premises bundled, for the same
reason `XNarrowStep` is: a hypothesis `XMainStep R Γ Γ'` cannot be taken apart without answering for
the other five rules, and the invariant this one keeps is read off its data. `Context-2` is the half
of §4.1's `Context` that adds **no** environment rule, so Proposition 4.28 survives it
(`xTotStratSys_context₂`) and the phase it opens needs nothing of §4.3 that the other branches do
not. -/
inductive XContext₂Step (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- `XMainStep.context₂`'s premises, named: the rule of `R` and a proper decomposition of its
    left-hand side, the **public context** that reconstructs the right-hand side from the
    decomposition's parameters, the recipes the holes take, the fresh family, and the unifier. -/
    mk {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
      (ctx' : Term S (Hole S α) τ₀) (hpub' : PubTerm ctx')
      (hinst' : ctx'.subst (fun _ m => m) = r)
      (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
      (rcp : Subst S (Hole S α) α) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      (Ys : (q : Sigma (Hole S α)) → α q.1)
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
      (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁)
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
      (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
        (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ r ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, r ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
      (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = .var p.2) :
      XContext₂Step R (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)

/-- **And it is a main step.** -/
theorem XContext₂Step.toMainStep {R : Rules S α} {Γ Γ' : XSystem S α ι}
    (h : XContext₂Step R Γ Γ') : XMainStep R Γ Γ' := by
  cases h with
  | mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact .context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix


/-! ### The two `Context` rules' premises, named

`XContext₁Step` and `XContext₂Step` pack their premises existentially, which is what a *consumer* of
the rule wants. A *producer* that has to report which datum it fired at wants them named instead —
the search's completeness reads a step's covering at the datum — and this is that reading. The two
are interchangeable (`XContext₁Prem.toStep`, `XContext₂Prem.toStep`), the structure being the
constructor's binder list with the data moved into the parameters.
-/

/-- **`Context-1`'s premises as data.** -/
structure XContext₁Prem (R : Rules S α) (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
    (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (μ : Subst S α α) (xs : List (Sigma α)) : Prop where
  /-- The rule the step rewrites with. -/
  hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R
  /-- The decomposition is proper. -/
  hproper : d.Proper
  /-- The reduct is a proper subterm of one of the `lᵢ`, or is closed and reduced. -/
  hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
      (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
    (r.varFinset = ∅ ∧ Normal R r)
  /-- Each `lᵢ` is matched by an environment rule of the system. -/
  hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2)
  /-- The other holes take the fresh names the block binds. -/
  hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q)
  /-- The two recipe families agree away from the `z`-holes. -/
  hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2
  /-- And at the `z`-holes the second is the public constant. -/
  hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1
  /-- The closing substitution reads the `z`-holes. -/
  hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2
  /-- And fixes the others. -/
  hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2
  /-- The unifier unifies. -/
  hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)
  /-- It fixes what the system has resolved. -/
  hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
  /-- Its support is inside the records. -/
  hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2
  /-- Which are variables of the problem. -/
  hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset
  /-- The recipes at the `lᵢ` are legal in the prefix. -/
  hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2)
  /-- And their values are covered there. -/
  hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁
  /-- The names the block binds are new. -/
  hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
    xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset
  /-- And distinct. -/
  hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
    (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q'
  /-- The records mention no variable twice. -/
  hxsnd : xs.Nodup
  /-- And none the system introduced. -/
  hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)
  /-- The unifier's images avoid its support and what the system has resolved. -/
  hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)
  /-- The rule's own variables are unresolved. -/
  hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂)
  /-- And fresh for the system. -/
  hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂)
  /-- The unifier's images are variables of the problem. -/
  hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
    ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset
  /-- And it is most general. -/
  hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))
  /-- Where the problem has a common matcher, it moves nothing of the system. -/
  hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
    ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2

/-- **And the premises are the step.** -/
theorem XContext₁Prem.toStep {R : Rules S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (h : XContext₁Prem R Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs) :
    XContext₁Step R (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
  .mk h.hR d h.hproper h.hr rcp rcp' zc Ys h.hrules h.hfresh h.hsame h.hzpub h.hzc h.hzfix
    h.hunif h.hμ h.hsupp h.hxs h.hleg h.hcovls h.hYnew h.hYinj h.hxsnd h.hxsfresh h.hμimg
    h.hqfo h.hqfresh h.hμvars h.hmgu h.hμfix

/-- **`Context-2`'s premises as data.** -/
structure XContext₂Prem (R : Rules S α) (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (ctx' : Term S (Hole S α) τ₀)
    (rcp : Subst S (Hole S α) α) (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (μ : Subst S α α) (xs : List (Sigma α)) : Prop where
  /-- The rule the step rewrites with. -/
  hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R
  /-- The decomposition is proper. -/
  hproper : d.Proper
  /-- The reduct is cut as a public context over the same holes. -/
  hpub' : PubTerm ctx'
  /-- Which reads back as the reduct. -/
  hinst' : ctx'.subst (fun _ m => m) = r
  /-- Over holes the decomposition already has. -/
  hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars
  /-- Each `lᵢ` is matched by an environment rule of the system. -/
  hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2)
  /-- The other holes take the fresh names the block binds. -/
  hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q)
  /-- The unifier unifies. -/
  hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2)
  /-- It fixes what the system has resolved. -/
  hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
  /-- Its support is inside the records. -/
  hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2
  /-- Which are variables of the problem. -/
  hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset
  /-- The recipes at the `lᵢ` are legal in the prefix. -/
  hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2)
  /-- And their values are covered there. -/
  hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ₁
  /-- The names the block binds are new. -/
  hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
    xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset
  /-- And distinct. -/
  hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
    (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q'
  /-- The records mention no variable twice. -/
  hxsnd : xs.Nodup
  /-- And none the system introduced. -/
  hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ Γ₂)
  /-- The unifier's images avoid its support and what the system has resolved. -/
  hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ Γ₂)
  /-- The rule's own variables are unresolved. -/
  hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved (Γ₁ ++ Γ₂)
  /-- And fresh for the system. -/
  hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂)
  /-- The unifier's images are variables of the problem. -/
  hμvars : ∀ p ∈ xs, ∀ r' ∈ (μ p.1 p.2).varFinset,
    ∃ q ∈ d.ls, r' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset
  /-- And it is most general. -/
  hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))
  /-- Where the problem has a common matcher, it moves nothing of the system. -/
  hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
    ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2

/-- **And the premises are the step.** -/
theorem XContext₂Prem.toStep {R : Rules S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (h : XContext₂Prem R Γ₁ Γ₂ (r := r) d ctx' rcp tv Ys μ xs) :
    XContext₂Step R (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) :=
  .mk h.hR d h.hproper ctx' h.hpub' h.hinst' h.hvars' rcp Ys h.hrules h.hfresh h.hunif h.hμ
    h.hsupp h.hxs h.hleg h.hcovls h.hYnew h.hYinj h.hxsnd h.hxsfresh h.hμimg h.hqfo h.hqfresh
    h.hμvars h.hmgu h.hμfix

/-- **The `Narrowing` rule read as a relation of its own**, its premises bundled. `XMainStep`'s
constructor carries all of them, but a hypothesis `XMainStep R Γ Γ'` cannot be taken apart without
answering for the other five rules; so the statements that need the rule's data — the invariant it
keeps and Corollary 4.27 — are stated of this. -/
inductive XNarrowStep (R : Rules S α) : XSystem S α ι → XSystem S α ι → Prop
  | /-- `XMainStep.narrowing`'s premises, named: the rule of `R`, the elementary replacement the
    step fires at, the unifier with its support and records, and the two conditions that put the
    redex in `st¹(Φ,𝒞) − st(𝒩)`. -/
    mk {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
      (hl : ∀ y : α (S.resSort ρ.head), l ≠ .var y)
      (hrvars : ρ.target.varFinset ⊆ l.varFinset)
      (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
      (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
      (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
        (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
          ∉ (t i).subterms)
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ)
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ)
      (hvfo : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ)
      (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
      (ht₀vars : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ xPhiVars Γ)
      (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
      (hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)])
      (ht₀st : ∃ i : ι, (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ i)
      :
      XNarrowStep R Γ (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ)

/-- **And it is a main step.** -/
theorem XNarrowStep.toMainStep {R : Rules S α} {Γ Γ' : XSystem S α ι}
    (h : XNarrowStep R Γ Γ') : XMainStep R Γ Γ' := by
  cases h with
  | mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    exact .narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo
      hlfresh ht₀vars hμvars hmgu ht₀st


end Rules

section NarrowPrem

variable [DecidableEq (Sigma α)]

/-- **`Narrowing`'s premises as data**, for the same reason the two `Context` rules have theirs
named: a producer that has to report the datum it fired at cannot read it back out of the
inductive. -/
structure XNarrowPrem (R : Rules S α) (Γ Γ' : XSystem S α ι) (ρ : ElemRepl S α)
    (l : Term S α (S.resSort ρ.head)) (μ : Subst S α α) (xs : List (Sigma α)) : Prop where
  /-- The rule the step rewrites with. -/
  hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R
  /-- Whose left-hand side is not a variable. -/
  hl : ∀ y : α (S.resSort ρ.head), l ≠ Term.var y
  /-- And whose right-hand side invents none. -/
  hrvars : ρ.target.varFinset ⊆ l.varFinset
  /-- The unifier unifies the redex with it. -/
  hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ
  /-- The replacement is the one `XItem.Narrows` determines. -/
  hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'
  /-- The unifier fixes what the system has resolved. -/
  hμ : FoOk μ (Γ' ++ xNorms ρ)
  /-- Its support is inside the records. -/
  hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2
  /-- Which are variables of the problem. -/
  hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset
  /-- No normalisation condition of the system holds the redex. -/
  hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
    (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
      ∉ (t i).subterms
  /-- The records mention no variable twice. -/
  hxsnd : xs.Nodup
  /-- And none the system introduced. -/
  hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ
  /-- The unifier's images avoid its support and what the system has resolved. -/
  hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ
  /-- The problem's variables are unresolved. -/
  hvfo : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ
  /-- The rule's own variables are fresh for the system. -/
  hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ
  /-- The redex's are the frame's. -/
  ht₀vars : ∀ p ∈ (Term.app ρ.head rfl ρ.args).varFinset, p ∈ xPhiVars Γ
  /-- The unifier's images are variables of the problem. -/
  hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
    q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset
  /-- And it is most general. -/
  hmgu : Mgu μ [(⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args, l⟩ : Rule S α)]
  /-- The redex is a term of the system. -/
  ht₀st : ∃ i : ι, (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ i

/-- **And the premises are the step.** -/
theorem XNarrowPrem.toStep {R : Rules S α} {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (h : XNarrowPrem R Γ Γ' ρ l μ xs) :
    XNarrowStep R Γ (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) :=
  .mk h.hR h.hl h.hrvars h.hunif h.hnar h.hμ h.hsupp h.hxs h.hnorm h.hxsnd h.hxsfresh h.hμimg
    h.hvfo h.hlfresh h.ht₀vars h.hμvars h.hmgu h.ht₀st

end NarrowPrem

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
equation constrains — and that is what Proposition 4.12's global invariant is for. -/
theorem relate_sound {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ}
    (h : XSatBy E R weak rc lv
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (.var X₀) M₀, XItem.norm t₀])) :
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

/-- **Context-2 is sound**, as far as the assignment is concerned: what the step inserts are
constraints, normalisation conditions and an equation, which publish no parameter and offer no
environment rule, so erasing them leaves the system satisfied; the unifier is undone by composing it
with the assignment. This is the "one instance of `erase_middle`" the chapter's discussion promises
for `Context-2`. -/
theorem context₂_sound {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {μ : Subst S α α}
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (h : XSatBy E R true rc lv (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))) :
    XSatBy E R true rc (compFo μ lv) (Γ₁ ++ Γ₂) :=
  XSatBy.erase_middle (by simp) (by simp) ((XSatBy_substFo hμ).mp h)

/-- The fact a rule the step matched offers: with the parameters left alone by the assignment, the
recipe the step reuses is the fact's own recipe. -/
theorem context_fact_of_mem_ls {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (_hrc : RcOk rc (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    (⟨q.1, (rcp q.1 q.2).subst rc, Val.isubst lv (tv q.1 q.2)⟩ : XFact S α ι)
      ∈ xFacts rc lv (Γ₁ ++ Γ₂) := by
  exact List.mem_map.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, rfl⟩

/-- **The fresh constraints of a `Context-1` step are met without the rule that step derives.** The
recipe the rule offers is the decomposition's context instantiated, so it is strictly larger than
what any one of its parameters became — in particular than the recipe of any of the step's own fresh
constraints, which therefore cannot have used it (`Decomp.not_mem_subterms_inst`, `XDed.restrict`).
This is the thesis' occurs-check on `Y_j ∈ var(M')`. -/
theorem context₁_ys_ded {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} (hproper : d.Proper)
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (h₁ : XSatBy E R true rc lv (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)) :
    ∀ q ∈ d.ys, ∃ u, XDed (xFacts rc lv (Γ₁ ++ Γ₂)) (rc q.1 (Ys q)) u ∧
      Val.Eqv E u (dsubst lv q.2) := by
  intro p hp
  have hnotsub : (⟨τ₀, (d.ctx.subst rcp').subst rc⟩ : (υ : S.Srt) × Term S α υ)
      ∉ (rc p.1 (Ys p)).subterms := by
    have hval : (Subst.comp rcp' rc) p.1 p.2 = rc p.1 (Ys p) := by
      simp only [Subst.comp, hsame p (List.mem_append.mpr (Or.inr hp)),
        hfresh p (List.mem_append.mpr (Or.inl hp)), Term.subst_var]
    rw [← Term.subst_comp d.ctx rcp' rc, ← hval]
    exact d.not_mem_subterms_inst hproper
      (d.holeIn_of_mem_pars (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp)))))
  have hmem : XItem.ded (Ys p) (fun _ => p.2) ∈
      Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂ := by
    refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
    rw [Decomp.block₁]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨p, hp, rfl⟩))))
  obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem h₁ _ hmem
  obtain ⟨-, u, hded, heqv⟩ := hok
  refine ⟨u, XDed.restrict ?_ (Term.self_mem_subterms _) hded, heqv⟩
  intro G hG hsubG
  rw [xFacts_append, xFacts_append] at hG
  rcases hG with (hG | hG) | hG
  · rw [xFacts_append]
    exact Or.inl hG
  · have hGeq : G = ⟨τ₀, (d.ctx.subst rcp').subst rc, Val.isubst lv (fun _ => r)⟩ :=
      Set.mem_singleton_iff.mp (d.xFacts_block₁ Ys rcp rcp' r rc lv hG)
    rw [hGeq] at hsubG
    exact absurd hsubG hnotsub
  · rw [xFacts_append]
    exact Or.inr hG

/-- **Context-1 is sound**, as far as the assignment is concerned. This is the one rule whose block
offers an environment rule, so `erase_middle` does not apply; what replaces it is that the rule
offered is *redundant* — its recipe computes, out of the frame alone, something `E`-equal to what it
offers (`Decomp.redundant`) — and that a deduction using a redundant fact has one that does not
(`XSatBy.erase_middle_cut`). The step's own fresh constraints are what make the computation go
through, and they are deducible *without* the new rule because the recipe the rule offers is too
large to sit inside theirs (`Decomp.not_mem_subterms_inst`): that is the thesis' occurs-check on
`Y_j ∈ var(M')`. -/
theorem context₁_sound {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hproper : d.Proper)
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hrc : RcOk rc (Γ₁ ++ Γ₂)) (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (h : XSatBy E R true rc lv (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))) :
    XSatBy E R true rc (compFo μ lv) (Γ₁ ++ Γ₂) := by
  classical
  have h₁ : XSatBy E R true rc (compFo μ lv) (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) :=
    (XSatBy_substFo hμ).mp h
  have hys := context₁_ys_ded hproper hfresh hsame h₁
  -- the rules the step matched deduce what the decomposition put at the `lᵢ`
  have hls : ∀ q ∈ d.ls, ∃ u, XDed (xFacts rc (compFo μ lv) (Γ₁ ++ Γ₂))
      ((rcp q.1 q.2).subst rc) u ∧ Val.Eqv E u (dsubst (compFo μ lv) q.2) := by
    intro p hp
    refine ⟨_, .fact (context_fact_of_mem_ls hrc hrules hp), ?_⟩
    have hu : Val.isubst (compFo μ lv) (tv p.1 p.2)
        = Val.isubst (compFo μ lv) (fun _ => p.2) := by
      rw [← isubst_diag, ← isubst_diag, hunif p hp]
    rw [hu]
    exact Val.Eqv.refl _
  -- whence the redundancy of the rule the step offers
  have hred : ∃ u, XDed (xFacts rc (compFo μ lv) (Γ₁ ++ Γ₂)) ((d.ctx.subst rcp').subst rc) u ∧
      Val.Eqv E u (dsubst (compFo μ lv) r) := by
    rw [← Term.subst_comp d.ctx rcp' rc]
    refine d.redundant hRE hR (rcp' := Subst.comp rcp' rc) (zc := zc) ?_ ?_ ?_ hzfix hrvars
    · intro p hp
      rcases List.mem_append.mp hp with hp' | hp'
      · have hval : (Subst.comp rcp' rc) p.1 p.2 = (rcp p.1 p.2).subst rc := by
          simp only [Subst.comp, hsame p (List.mem_append.mpr (Or.inl hp'))]
        rw [hval]
        exact hls p hp'
      · have hval : (Subst.comp rcp' rc) p.1 p.2 = rc p.1 (Ys p) := by
          simp only [Subst.comp, hsame p (List.mem_append.mpr (Or.inr hp')),
            hfresh p (List.mem_append.mpr (Or.inl hp')), Term.subst_var]
        rw [hval]
        exact hys p hp'
    · intro p hp
      obtain ⟨hpub, hcl⟩ := hzpub p hp
      have hval : (Subst.comp rcp' rc) p.1 p.2 = rcp' p.1 p.2 := by
        simp only [Subst.comp, subst_eq_self_of_varFinset_empty hcl]
      rw [hval]
      exact ⟨hpub, hcl⟩
    · intro p hp
      obtain ⟨-, hcl⟩ := hzpub p hp
      have hval : (Subst.comp rcp' rc) p.1 p.2 = rcp' p.1 p.2 := by
        simp only [Subst.comp, subst_eq_self_of_varFinset_empty hcl]
      rw [hval]
      exact hzc p hp
  exact XSatBy.erase_middle_cut (F₀ := ⟨τ₀, (d.ctx.subst rcp').subst rc,
    Val.isubst (compFo μ lv) (fun _ => r)⟩) (by simp)
    (d.xFacts_block₁ Ys rcp rcp' r rc (compFo μ lv)) hred h₁

end Sound

/-! ## The records `σ` accumulates for a unifier

The rules that unify apply `μ` to the whole system, and the thesis has them record `μ`'s bindings in
`σ`. The soundness proofs above do without: they compose the assignment with `μ` instead, which is
why they conclude for `compFo μ lv` where the thesis concludes for the very same `λ`. The records
are what close that gap — a record `x ↦ xμ` says exactly that the assignment is `=ᴱ`-unchanged by
`μ` — and **Proposition 4.12 needs them**: its invariant is stated against the *fixed* initial
frame `Φ₀λ`, so an argument that changes `λ` along the derivation does not fit it.

Recording `μ` needs its support, which for a most general unifier is finite by construction; here
the support is data the rule carries, which is what `xs` is below. -/

section Records

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Reading the records**: they say that the assignment is `=ᴱ`-unchanged by the unifier. -/
theorem eqv_compFo_of_records {Θ : XSystem S α ι}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv (Θ ++ xRecordsFo xs μ)) :
    ∀ (τ : S.Srt) (x : α τ), Val.Eqv E (compFo μ lv τ x) (lv τ x) := by
  intro τ x
  by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xs
  · have hrun := ((XRunsFrom_append (Γ := Θ ++ xRecordsFo xs μ) [] Θ
      (xRecordsFo xs μ)).mp h).2
    have hok := hrun.ok_of_mem_of_noPars xPars_xRecordsFo _
      (List.mem_map.mpr ⟨⟨τ, x⟩, hx, rfl⟩)
    exact Val.Eqv.symm hok
  · rw [compFo, hsupp ⟨τ, x⟩ hx, dsubst_var]
    exact Val.Eqv.refl _

/-- **Project, with the records**: the assignment itself is a weak solution of the system the rule
started from, as Proposition 4.12 needs. -/
theorem project_sound_records {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t v : Val S α ι τ} {M : Term S α τ}
    (hrule : XRule (Γ₁ ++ XItem.solSo X M :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) v)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X v :: Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)) :
    XSatBy E R true rc lv (Γ₁ ++ XItem.ded X v :: Γ₂) :=
  XSatBy.congr_assign (eqv_compFo_of_records hsupp h)
    (project_sound hrule hleg hXM hunif hμ hrc
      (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo h))

/-- **Narrowing, with the records.** -/
theorem narrowing_sound_records {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ)) :
    XSatBy E R true rc lv Γ :=
  XSatBy.congr_assign (eqv_compFo_of_records hsupp h)
    (narrowing_sound hRE hR hunif hnar hμ
      (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo h))

/-- **Constrain, with the records.** -/
theorem constrain_sound_records {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)) :
    XSatBy E R true rc lv (Γ₁ ++ XItem.eq u v :: Γ₂) :=
  XSatBy.congr_assign (eqv_compFo_of_records hsupp h)
    (constrain_sound hunif hμ (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo h))

/-- **Context-1, with the records.** -/
theorem context₁_sound_records {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {zc : Subst S α α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (hproper : d.Proper)
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = .var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ (rcp' q.1 q.2).varFinset = ∅)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hrc : RcOk rc (Γ₁ ++ Γ₂)) (hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)) :
    XSatBy E R true rc lv (Γ₁ ++ Γ₂) :=
  XSatBy.congr_assign (eqv_compFo_of_records hsupp h)
    (context₁_sound hRE hR hproper hrvars hrules hfresh hsame hzpub hzc hzfix hunif hrc hμ
      (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo h))

/-- **Context-2, with the records.** -/
theorem context₂_sound_records {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀}
    (hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (h : XSatBy E R true rc lv
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)) :
    XSatBy E R true rc lv (Γ₁ ++ Γ₂) :=
  XSatBy.congr_assign (eqv_compFo_of_records hsupp h)
    (context₂_sound hμ (XSatBy.erase_tail xPars_xRecordsFo xFacts_xRecordsFo h))

end Records

end Procedure
