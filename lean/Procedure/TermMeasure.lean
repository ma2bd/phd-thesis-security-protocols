import Procedure.Reduce

/-!
# §4.5's syntactic measure, component by component

§4.5 bounds the main rules other than `Discard` with a **seven-component** measure
(procedure.tex:6252–6267),
`𝔪_t(Σ) = (narr(Σ), c(Σ), ℓ(Σ), nmatch(Σ), nres(Σ), qadd(Σ), sar(Σ))`,
read lexicographically. It is a different measure from §4.4's semantic `>_c`, and the thesis says
why the two coexist: "dans le cas des systèmes sous-terme-convergents, l'emploi de la mesure `>_c`
est en partie redondant avec la preuve de terminaison syntaxique […] nous trouvons plus instructif
de prouver la propriété de complétude indépendamment de la terminaison" (procedure.tex:4107–4113).

This file builds the components, starting with the two that are purely syntactic.

**First component, `narr(Σ)`** — the *narrowable* terms. A narrowable term of `Σ` is a subterm
`t ∈ st¹(Φ; 𝒞) − st(𝒩) − 𝓕[∅]↓_R`: a first-order subterm of a rule of the frame or of a
constraint, which is not already a subterm of a normality condition and not a closed `R`-reduced
term (procedure.tex:6065–6071). It is what a `Narrowing` step consumes.

`Procedure/Reduce.lean`'s `xSt` **is** the thesis' `st¹(Φ; 𝒞)`, not its `st(Σ)`: it reads the
items' `measVals`, which are a constraint's value, a rule's value and both sides of an equality or
a disequality, and *not* a normality condition's term nor a record's. For `lem:comp_prio`'s third
case the difference does not show — the dispatch looks at `Φ` and `𝒞` — but here it is exactly
what is wanted, `Narr(Σ)` being cut out of `st¹(Φ; 𝒞)` and not out of `st(Σ)`.

**Second component, `c(Σ)`** — the number of equality constraints. The thesis says outright that
this is the one the semantic measure already uses ("le cardinal de `𝒞_=` est notée `c(Σ)` comme
précédemment", procedure.tex:6074–6076), so it is `Procedure/Measure.lean`'s `cCount` and there is
nothing to build. One reading to record: `cCount` counts the *items* of the list, where the thesis
counts the elements of a set `𝒞_=`, so two syntactically equal equality constraints count twice
here and once there. That is the reading §4.4 already took for `>_c`, where it is the conservative
one — a count that can only be larger is harder to lower — and the rules that touch `𝒞_=` remove a
named item, so nothing in either measure reads the difference.

Everything here is at **one index** `i`, as finding 48 reads everything: the values a system
carries are indexed, and a term of the system is a subterm of one of their components.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The terms of a system are finitely many -/

section Finite

/-- **`st¹(Φ; 𝒞)` is finite**: a finite list of items, each carrying finitely many values, each
with finitely many subterms. Without this `ncard` says nothing, every infinite set having `ncard`
zero. -/
theorem xSt_finite (Γ : XSystem S α ι) (i : ι) : (xSt Γ i).Finite := by
  rw [xSt]
  exact Set.Finite.biUnion (List.finite_toSet _)
    fun (q : (τ : S.Srt) × Val S α ι τ) _ => Term.subterms_finite (q.2 i)

/-- **`st(𝒩)`, at the same index**: the subterms of the terms the system asks to be `R`-normal. The
frame and the constraints are read by `xSt`; this is the component `Narr(Σ)` takes away. -/
def xStNorm (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  ⋃ q ∈ xNormVals Γ, Term.subterms (q.2 i)

/-- A normality condition's own term is one of them. -/
theorem mem_xStNorm_of_mem_xNormVals {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ xNormVals Γ) (i : ι) : (⟨q.1, q.2 i⟩ : STerm S α) ∈ xStNorm Γ i :=
  Set.mem_biUnion hq (Term.self_mem_subterms _)

/-- And so is each of their subterms. -/
theorem mem_xStNorm_of_mem_subterms {Γ : XSystem S α ι} {i : ι} {q w : STerm S α}
    (hq : q ∈ xStNorm Γ i) (hw : w ∈ q.2.subterms) : w ∈ xStNorm Γ i := by
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion hp (Term.subterms_subset hqp hw)

end Finite

/-! ## The first component: the narrowable terms -/

section Narr

variable [DecidableEq (Sigma α)] (R : Rules S α)

/-- **A closed `R`-reduced term**, the thesis' `𝓕[∅]↓_R`: ground, and in normal form. These are the
terms a `Narrowing` step can do nothing with and nothing can turn into anything else. -/
def ClosedRed (q : STerm S α) : Prop := q.2.varFinset = ∅ ∧ Normal R q.2

/-- **The narrowable terms of a system** (procedure.tex:6065–6071): a first-order subterm of a rule
of the frame or of a constraint, which is not a subterm of a normality condition and is not a
closed `R`-reduced term. -/
def xNarrSet (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  {q ∈ xSt Γ i | q ∉ xStNorm Γ i ∧ ¬ ClosedRed R q}

/-- **And their number**, the measure's first component. -/
noncomputable def xNarr (Γ : XSystem S α ι) (i : ι) : ℕ := (xNarrSet R Γ i).ncard

variable {R}

theorem xNarrSet_subset_xSt (Γ : XSystem S α ι) (i : ι) : xNarrSet R Γ i ⊆ xSt Γ i :=
  fun _ hq => hq.1

theorem xNarrSet_finite (Γ : XSystem S α ι) (i : ι) : (xNarrSet R Γ i).Finite :=
  (xSt_finite Γ i).subset (xNarrSet_subset_xSt Γ i)

/-- **The thesis' own remark**, `narr(Σ) ≤ |Σ|¹_st`, read at the set the narrowable terms are
actually cut out of. -/
theorem xNarr_le_ncard_xSt (Γ : XSystem S α ι) (i : ι) : xNarr R Γ i ≤ (xSt Γ i).ncard :=
  Set.ncard_le_ncard (xNarrSet_subset_xSt Γ i) (xSt_finite Γ i)

/-- **What it takes to be narrowable**, in the shape the per-rule lemmas read. -/
theorem mem_xNarrSet_iff {Γ : XSystem S α ι} {i : ι} {q : STerm S α} :
    q ∈ xNarrSet R Γ i ↔ q ∈ xSt Γ i ∧ q ∉ xStNorm Γ i ∧ ¬ ClosedRed R q := Iff.rfl

/-- **A term asked to be normal is not narrowable**, which is the point of taking `st(𝒩)` away:
`Narrowing` fires at a redex, and a normality condition says there is none below its term. -/
theorem not_mem_xNarrSet_of_mem_xStNorm {Γ : XSystem S α ι} {i : ι} {q : STerm S α}
    (hq : q ∈ xStNorm Γ i) : q ∉ xNarrSet R Γ i := fun h => h.2.1 hq

/-- **And neither is a closed reduced one.** -/
theorem not_mem_xNarrSet_of_closedRed {Γ : XSystem S α ι} {i : ι} {q : STerm S α}
    (hq : ClosedRed R q) : q ∉ xNarrSet R Γ i := fun h => h.2.2 hq

/-- **The measure's first component drops with the terms it is read over**, which is the form every
per-rule lemma of §4.5 wants: a step that can only lose first-order subterms, keeps the normality
conditions and keeps `R`, cannot raise `narr`. -/
theorem xNarr_le_of_subset {Γ Δ : XSystem S α ι} {i : ι} (hst : xSt Δ i ⊆ xSt Γ i)
    (hnorm : xStNorm Γ i ⊆ xStNorm Δ i) : xNarr R Δ i ≤ xNarr R Γ i :=
  Set.ncard_le_ncard (fun _ hq => ⟨hst hq.1, fun hc => hq.2.1 (hnorm hc), hq.2.2⟩)
    (xNarrSet_finite Γ i)

end Narr

/-! ## The fourth component: the matches a `Context` rule has still to try -/

section StRules

variable {R : Rules S α}

/-- **`st(R)`**: the subterms of the rules of `R`, both sides. §4.5's bounds are read over it, and
it is finite exactly when `R` is — which is the one place §4.5 needs `R` **finite** and §4.4 never
did (finding 83). -/
def xStRules (R : Rules S α) : Set (STerm S α) :=
  ⋃ p ∈ R, (Term.subterms p.lhs ∪ Term.subterms p.rhs)

theorem xStRules_finite (hR : R.Finite) : (xStRules R).Finite :=
  hR.biUnion fun p _ => (Term.subterms_finite p.lhs).union (Term.subterms_finite p.rhs)

/-- A strict subterm of a left-hand side is one of them. -/
theorem mem_xStRules_of_isProperSubterm_lhs {p : Rule S α} (hp : p ∈ R) {q : STerm S α}
    (h : IsProperSubterm q.2 p.lhs) : q ∈ xStRules R :=
  Set.mem_biUnion hp (Or.inl (mem_subterms_of_subOrSelf (SubOrSelf.proper h)))

end StRules

section Nmatch

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`Nmatch(Σ)`** (procedure.tex:6132–6145): the pairs `(t, l')` where `t` is the value of a rule
of `Φ^𝒩`, `l'` is a **strict** subterm of the left-hand side of a rule of `R`, and `t` is *not* an
instance of `l'`. They are the matches a `Context` rule might still have to try and that the system
has not yet ruled out, and `nmatch(Σ)` counts them.

The non-instance condition is read at `STerm` equality rather than at the sort of `l'`, so a pair
whose two sorts differ satisfies it for nothing — which is right, no substitution turning a term of
one sort into a term of another. -/
def xNmatchSet (R : Rules S α) (Γ : XSystem S α ι) (i : ι) : Set (STerm S α × STerm S α) :=
  {q | (∃ (M : Term S α q.1.1) (t : Val S α ι q.1.1),
          XRule Γ M t ∧ XNormBased R Γ t ∧ t i = q.1.2) ∧
       (∃ p ∈ R, IsProperSubterm q.2.2 p.lhs) ∧
       ∀ μ : Subst S α α, (⟨q.2.1, q.2.2.subst μ⟩ : STerm S α) ≠ q.1}

/-- **And their number**, the measure's fourth component. -/
noncomputable def xNmatch (R : Rules S α) (Γ : XSystem S α ι) (i : ι) : ℕ :=
  (xNmatchSet R Γ i).ncard

/-- **A pair of `Nmatch(Σ)` is a term of `Φ; 𝒞` and a subterm of a rule**, which is where the
thesis' bound `nmatch(Σ) ≤ |Σ|¹_st |R|_st` comes from. -/
theorem xNmatchSet_subset (Γ : XSystem S α ι) (i : ι) :
    xNmatchSet R Γ i ⊆ xSt Γ i ×ˢ xStRules R := by
  rintro q ⟨⟨M, t, hrule, -, ht⟩, ⟨p, hp, hsub⟩, -⟩
  refine ⟨?_, mem_xStRules_of_isProperSubterm_lhs hp hsub⟩
  have h : (⟨q.1.1, t i⟩ : STerm S α) ∈ xSt Γ i :=
    mem_xSt_of_mem_measVals (it := XItem.know M t) hrule (q := ⟨q.1.1, t⟩)
      (by simp [XItem.measVals]) i
  rwa [ht] at h

theorem xNmatchSet_finite (hR : R.Finite) (Γ : XSystem S α ι) (i : ι) :
    (xNmatchSet R Γ i).Finite :=
  ((xSt_finite Γ i).prod (xStRules_finite hR)).subset (xNmatchSet_subset Γ i)

/-- **The fourth component can only drop with the pairs it is read over.** -/
theorem xNmatch_le_of_subset (hR : R.Finite) {Γ Δ : XSystem S α ι} {i : ι}
    (h : xNmatchSet R Δ i ⊆ xNmatchSet R Γ i) : xNmatch R Δ i ≤ xNmatch R Γ i :=
  Set.ncard_le_ncard h (xNmatchSet_finite hR Γ i)

end Nmatch

/-! ## The fifth component: the unresolved first-order variables -/

section Nres

variable [DecidableEq (Sigma α)]

/-- **`Nres(Σ) = var¹(Φ; 𝒞)`** (procedure.tex:6148–6153): the first-order variables of the frame
and the constraints. `xValVars` is broader — it reads a normality condition's term and a record's
value as well — so this is read over `measVals`, which is `Φ; 𝒞` exactly, the same set `xSt` takes
its subterms from.

The thesis adds that for a **stratified** system `Nres(Σ) = var¹(𝒞)`, every variable of a rule of
the frame being some constraint's; that is `XSysWF`'s own content here, and the reading is kept at
`Φ; 𝒞` because it is the one the definition makes. -/
def xNresSet (Γ : XSystem S α ι) : Set (Sigma α) :=
  ⋃ q ∈ Γ.flatMap XItem.measVals, Val.vars q.2

/-- **And their number**, the measure's fifth component. -/
noncomputable def xNres (Γ : XSystem S α ι) : ℕ := (xNresSet Γ).ncard

/-- **A variable of `Φ` or `𝒞` is a variable of the system's values**, which is the bridge to
everything §4.3 proves about them. -/
theorem xNresSet_subset_xValVars (Γ : XSystem S α ι) : xNresSet Γ ⊆ xValVars Γ := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  exact Set.mem_biUnion hit (vars_subset_valVars_of_mem_measVals hqit hpq)

/-- **And `Nres(Σ)` is finite**, so its cardinal says something. -/
theorem xNresSet_finite [Finite ι] (Γ : XSystem S α ι) : (xNresSet Γ).Finite := by
  refine Set.Finite.biUnion (List.finite_toSet _) fun q _ => ?_
  exact Set.finite_iUnion fun i => (q.2 i).varFinset.finite_toSet

/-- **The first-order variables of the frame and the constraints can only shrink along a step that
loses values**, which is the shape §4.5's per-rule lemmas read the fifth component in. -/
theorem xNres_le_of_subset [Finite ι] {Γ Δ : XSystem S α ι} (h : xNresSet Δ ⊆ xNresSet Γ) :
    xNres Δ ≤ xNres Γ :=
  Set.ncard_le_ncard h (xNresSet_finite Γ)

end Nres

end Procedure
