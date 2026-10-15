import Procedure.Reduce
import Procedure.Fresh
import Procedure.DecompFinite
import Procedure.RuleFresh
import Mathlib.Algebra.BigOperators.Finprod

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

Everything here is at **one index** `i`, as everything in this development is: the values a system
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

/-- **A closed reduced term cannot unify with a rewrite rule's left-hand side.** So the thesis'
exclusion of the closed reduced terms from the narrowable ones is *not* a premise `Narrowing` has
to carry: its own unifier rules them out. (The rule's third exclusion, `− 𝒳`, is of the
**variables** — procedure.tex:1230 — which the form `t₀ = f(t₁,…,tₙ)` already does; the measure
excludes `𝓕[∅]↓_R` instead, and that is this lemma.) -/
theorem not_closedRed_of_unif {υ : S.Srt} {l r t : Term S α υ} {μ : Subst S α α}
    (hR : (⟨υ, l, r⟩ : Rule S α) ∈ R) (hunif : t.subst μ = l.subst μ) :
    ¬ ClosedRed R (⟨υ, t⟩ : STerm S α) := by
  rintro ⟨hv, hn⟩
  rw [Term.subst_eq_self_of_eq_var_empty hv] at hunif
  refine hn (r.subst μ) ?_
  rw [hunif]
  exact Step.rule μ hR

/-- **And so `Narrowing`'s redex is a narrowable term of the system**, which is §4.5's first
reading of the rule, read off the rule itself. The three conditions come from three different
places: that the redex is a term of `Φ;𝒞` is the rule's own premise (procedure.tex:1230), that it
is not a subterm of a normality condition is the side condition the rule carries for `𝒩`, and that
it is not closed and reduced is the lemma above. -/
theorem mem_xNarrSet_of_narrowing [Subsingleton ι] {Γ : XSystem S α ι} {e : ElemRepl S α}
    {l : Term S α (S.resSort e.head)} {μ : Subst S α α} (i : ι)
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ i : ι,
      (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∉ (t i).subterms)
    (ht₀st : ∃ i : ι, (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i) :
    (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i := by
  obtain ⟨i', hi'⟩ := ht₀st
  have hi : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i := by
    rw [Subsingleton.elim i i']
    exact hi'
  refine ⟨hi, fun hc => ?_, not_closedRed_of_unif R hR hunif⟩
  obtain ⟨q, hq, hqw⟩ := Set.mem_iUnion₂.mp hc
  exact hnorm q.1 q.2 hq i hqw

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

/-! ## The third component: how visible the secrets are -/

section Strict

/-- **The strict subterms of a finite set of values are finitely many**, which is what makes the
secrets a finite set and so `ℓ(Σ)` a finite sum. -/
theorem termSubsStrict_finite [Finite ι] {T : Set (XVal S α ι)} (hT : T.Finite) :
    (termSubsStrict T).Finite := by
  refine Set.Finite.subset
    (hT.biUnion fun t _ => Set.finite_iUnion fun i => Term.subterms_finite (t.2 i)) ?_
  rintro q ⟨t, ht, i, hsub⟩
  exact Set.mem_biUnion ht
    (Set.mem_iUnion.mpr ⟨i, mem_subterms_of_subOrSelf (SubOrSelf.proper hsub)⟩)

end Strict

section Secrets

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A closed `R`-reduced term has closed `R`-reduced subterms**, so the terms `Narr(Σ)` takes
away stay away — and the secrets a closed right-hand side carries are closed and reduced too. -/
theorem ClosedRed.subterm {q w : STerm S α} (hq : ClosedRed R q) (hw : w ∈ q.2.subterms) :
    ClosedRed R w :=
  ⟨Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have := Term.varFinset_subset_of_mem_subterms hw hp
      rw [hq.1] at this
      exact absurd this (by simp),
    normal_of_mem_subterms hq.2 hw⟩

/-- The values of `Φ^𝒩` — the right-hand sides of the environment rules the invariant of §4.3
controls. -/
def xPhiNormVals (R : Rules S α) (Γ : XSystem S α ι) : Set (XVal S α ι) :=
  {p | ∃ M : Term S α p.1, XRule Γ M p.2 ∧ XNormBased R Γ p.2}

theorem xPhiNormVals_subset (Γ : XSystem S α ι) :
    xPhiNormVals R Γ ⊆ {p : XVal S α ι | p ∈ Γ.flatMap XItem.measVals} := by
  rintro ⟨τ, t⟩ ⟨M, hrule, -⟩
  exact List.mem_flatMap.mpr ⟨XItem.know M t, hrule, by simp [XItem.measVals]⟩

theorem xPhiNormVals_finite (Γ : XSystem S α ι) : (xPhiNormVals R Γ).Finite :=
  (List.finite_toSet _).subset (xPhiNormVals_subset Γ)

/-- **`𝓡^∅`** (procedure.tex:6045–6047): the right-hand sides of `R` that are closed and
`R`-reduced. For a subterm-convergent `R` every right-hand side is a strict subterm of its own
left-hand side or one of these, which is why these terms are secrets outright: nothing in the
system has to produce them, a rule can hand one over at any time. -/
def xRulesClosedRhs (R : Rules S α) : Set (STerm S α) :=
  {q | (∃ p ∈ R, (⟨p.sort, p.rhs⟩ : STerm S α) = q) ∧ ClosedRed R q}

theorem xRulesClosedRhs_finite (hR : R.Finite) : (xRulesClosedRhs R).Finite :=
  (hR.image fun p => (⟨p.sort, p.rhs⟩ : STerm S α)).subset <| by
    rintro q ⟨⟨p, hp, rfl⟩, -⟩
    exact ⟨p, hp, rfl⟩

/-- **And `𝒡^∅` closed under subterms**, which is what `Secr` has to be read over,
`lem:term_princ`'s `Context-1` case being false in one branch without it. The thesis' bound
`ℓ(Σ) ≤ (k₀+1)(|Σ|¹_st + |𝒡^∅|_st)` (procedure.tex:6130) already counts the **subterms** of `𝒡^∅`,
so nothing downstream of it moves. -/
def xRulesClosedSub (R : Rules S α) : Set (STerm S α) :=
  {q | (∃ p ∈ R, q ∈ (p.rhs).subterms) ∧ ClosedRed R q}

theorem xRulesClosedRhs_subset_sub : xRulesClosedRhs R ⊆ xRulesClosedSub R := by
  rintro q ⟨⟨p, hp, rfl⟩, hcl⟩
  exact ⟨⟨p, hp, Term.self_mem_subterms _⟩, hcl⟩

theorem xRulesClosedSub_finite (hR : R.Finite) : (xRulesClosedSub R).Finite :=
  (hR.biUnion fun p _ => Term.subterms_finite (p.rhs)).subset (by
    rintro q ⟨⟨p, hp, hq⟩, -⟩
    exact Set.mem_biUnion hp hq)

/-- **A subterm of one is one again**, which is the whole point of the enlargement. -/
theorem xRulesClosedSub_subterm {q : STerm S α} (hq : q ∈ xRulesClosedSub R) {u : STerm S α}
    (hu : u ∈ (q.2).subterms) : u ∈ xRulesClosedSub R := by
  obtain ⟨⟨p, hp, hqs⟩, hcl⟩ := hq
  exact ⟨⟨p, hp, Term.subterms_subset hqs hu⟩, ClosedRed.subterm hcl hu⟩

end Secrets

section Level

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`t` is visible at level `k`** (procedure.tex:6109–6115): some recipe `N` derives it from
`Φ^𝒩, 𝒞` with `maxar(N) < k` and `maxpar(N) ≤ k`. The thesis is explicit that the notion is read
in the **empty** equational theory and over the narrowed environment rules only, which is what
`XDed` over `xFactsNorm` is.

The term is read as the value that is *constant* at it. With `ι` a subsingleton — which is what
§4.4 and §4.5 both work under — a value is a term and this is the thesis' statement verbatim; read
at several indices it asks for the derivation at every one of them. -/
def XVisibleAt (R : Rules S α) (Γ : XSystem S α ι) (q : STerm S α) (k : ℕ) : Prop :=
  ∃ N : Term S α q.1, XDed (xFactsNorm R Γ) N (fun _ => q.2) ∧
    maxar Γ N < k ∧ maxpar Γ N ≤ k

/-- **The level of a term**, `ℓ(Σ,t)`: the least `k` it is visible at, and `k₀ + 1` when it is
visible at none — `k₀` being the number of parameters the frame publishes (`nPars`). The union with
`{k₀+1}` is what makes the set non-empty, so `sInf` is a genuine minimum. -/
noncomputable def xLevel (R : Rules S α) (Γ : XSystem S α ι) (q : STerm S α) : ℕ :=
  sInf ({k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1})

/-- **The level is at most `k₀ + 1`**, which is the thesis' remark that `ℓ(Σ,t) = k₀ + 1` exactly
when `t` is visible at no level. -/
theorem xLevel_le (Γ : XSystem S α ι) (q : STerm S α) : xLevel R Γ q ≤ nPars Γ + 1 :=
  Nat.sInf_le (Or.inr rfl)

/-- **A level it is visible at bounds the level**, which is how the per-rule lemmas lower this
component: exhibit the recipe the step has just made available. -/
theorem xLevel_le_of_visibleAt {Γ : XSystem S α ι} {q : STerm S α} {k : ℕ}
    (h : XVisibleAt R Γ q k) : xLevel R Γ q ≤ k :=
  Nat.sInf_le (Or.inl h)

/-- **Nothing is visible at level `0`**: `maxar N < 0` has no solution. -/
theorem not_xVisibleAt_zero (Γ : XSystem S α ι) (q : STerm S α) : ¬ XVisibleAt R Γ q 0 :=
  fun ⟨_, _, hlt, _⟩ => Nat.not_lt_zero _ hlt

/-- **So every level is positive**, which is what makes the third component *count* its secrets: a
secret lost between two systems is a positive term lost from the sum (`xLevel_eq_of_xLevelSum_eq`,
`Procedure/TermStep.lean`). -/
theorem xLevel_pos (Γ : XSystem S α ι) (q : STerm S α) : 0 < xLevel R Γ q := by
  have hne : ({k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1}).Nonempty := ⟨_, Or.inr rfl⟩
  have hmem : xLevel R Γ q ∈ {k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1} := Nat.sInf_mem hne
  rcases hmem with h | h
  · refine Nat.pos_of_ne_zero fun h0 => not_xVisibleAt_zero (R := R) Γ q ?_
    rw [h0] at h
    exact h
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact Nat.succ_pos _

/-- **The secrets of `Σ`** (procedure.tex:6089–6103): a closed reduced right-hand side of `R`, or a
**strict** subterm `t` of the value `t₀` of a rule `M₀ ▷ t₀` of `Φ^𝒩` such that (ii) no constraint
`X ▷? s` with `X ⪯ M₀` already asks for something `t` sits strictly inside, and (iii) no recipe
`N ⪯ M₀` derives `t` from `Φ^𝒩, 𝒞`. A secret is a term "intéressant à deviner" for the attacker —
one the procedure has not yet handed it a way to build. -/
def xSecrSet (R : Rules S α) (Γ : XSystem S α ι) : Set (STerm S α) :=
  xRulesClosedSub R ∪
    {q | ∃ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀),
        XRule Γ M₀ t₀ ∧ XNormBased R Γ t₀ ∧
        (∃ i : ι, IsProperSubterm q.2 (t₀ i)) ∧
        (∀ (υ : S.Srt) (X : α υ) (s : Val S α ι υ), XItem.ded X s ∈ Γ →
          XPrec Γ (Term.var X : Term S α υ) M₀ → ∀ i : ι, ¬ IsProperSubterm q.2 (s i)) ∧
        ∀ N : Term S α q.1, XPrec Γ N M₀ → ¬ XDed (xFactsNorm R Γ) N (fun _ => q.2)}

/-- **A secret is a closed reduced right-hand side or a strict subterm of a rule's value**, which
is where its finiteness comes from. -/
theorem xSecrSet_subset (Γ : XSystem S α ι) :
    xSecrSet R Γ ⊆ xRulesClosedSub R ∪ termSubsStrict (xPhiNormVals R Γ) := by
  rintro q (hq | ⟨τ₀, M₀, t₀, hrule, hnb, ⟨i, hsub⟩, -, -⟩)
  · exact Or.inl hq
  · exact Or.inr ⟨⟨τ₀, t₀⟩, ⟨M₀, hrule, hnb⟩, i, hsub⟩

theorem xSecrSet_finite [Finite ι] (hR : R.Finite) (Γ : XSystem S α ι) :
    (xSecrSet R Γ).Finite :=
  ((xRulesClosedSub_finite hR).union
    (termSubsStrict_finite (xPhiNormVals_finite Γ))).subset (xSecrSet_subset Γ)

/-- **The global level** `ℓ(Σ) = ∑_{t ∈ Secr(Σ)} ℓ(Σ,t)`, the measure's third component. It is the
one component that measures *progress in learning*: each rule the procedure derives makes some
secret visible at a lower level, and a secret visible nowhere contributes `k₀ + 1`. -/
noncomputable def xLevelSum (R : Rules S α) (Γ : XSystem S α ι) : ℕ :=
  ∑ᶠ q ∈ xSecrSet R Γ, xLevel R Γ q

end Level

/-! ## The fourth component: the matches a `Context` rule has still to try -/

section StRules

variable {R : Rules S α}

/-- **`st(R)`**: the subterms of the rules of `R`, both sides. §4.5's bounds are read over it, and
it is finite exactly when `R` is — which is the one place §4.5 needs `R` **finite** and §4.4 never
did. -/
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

/-! ## The sixth component: the equations a rule could add

`Qadd(Σ)` is the set of equations *directly addable* to `Σ` (procedure.tex:6159–6237): three
clauses, one for each rule that records an equation. Clause (a) is `Discard`'s and binds no
variable; clauses (b) and (c) are `Context-2`'s and `Context-1`'s, and each is an equation
`∀Z₁,…,Z_q. M ⋈ N` over **fresh** second-order variables `Z̄` "deux à deux distinctes, d'arité
`k₀`".

Clause (a) is below. Clauses (b) and (c) are **not statable as the thesis writes them** in this
encoding, and the reason is worth recording rather than patched over.

The thesis fixes, once and for all, parameters `w₁,…,w_{k₀}` and a **finite** set `𝒴 ⊆ 𝒳` of
second-order variables with `maxar(𝒴) ≤ k₀` (procedure.tex:66–76), and reserves `M, N, …` for
second-order terms over them. That is exactly what makes `Qadd(Σ)` finite, and finiteness is what
`qadd(Σ) = card(Qadd(Σ))` needs to be a number at all: for each decomposition and each `μ` there are
finitely many choices of `Z̄` because there are finitely many second-order variables to choose from.

This encoding has one supply of variables per sort and it is **infinite**
(`[∀ τ, Infinite (α τ)]`), which is what every freshness argument of §4.3 and §4.4 draws on. So the
choices of `Z̄` are infinite, each gives a different `XItem.eqn` — the item carries its binders by
name — and `Qadd(Σ)` read literally is infinite. The counting argument for the *recipes* survives
untouched (`finite_xDed_eq` is exactly the thesis' `(card(Φ)+card(𝒞)+1)^{|t|}` bound, and it does
not care how many variables there are); it is the **binders** alone that break.

Three ways out, of quite different cost, and the choice should be made deliberately:

* read `Qadd(Σ)` **modulo renaming of the binders**, which is what `∀Z̄. M ⋈ N` means anyway — the
  faithful reading, but it wants an α-equivalence on equation items, and `Ψ` is compared
  syntactically elsewhere in the development;
* **canonicalise** the binders, making `Z̄` a function of the decomposition rather than an
  existential — cheap, but it defines a smaller set than the thesis', so `lem:term_princ`'s
  inequality has to be rechecked against it;
* give the encoding a finite second-order supply as the thesis has — faithful, and a large change,
  since `Infinite (α τ)` is what freshness runs on throughout.
-/

section FactsFinite

/-- **The facts of `Φ, 𝒞` are finitely many**, read off the list as every other reading of it is.
`Procedure/Measure.lean` has this for `Φ` and for `Φ^S`; `Qadd`'s clauses read `Φ, 𝒞`. -/
theorem xFactsC_finite (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : (xFactsC rc lv Γ).Finite :=
  finite_some_mem (Γ.map (XItem.factC rc lv))

end FactsFinite

section Qadd

variable [Kinds S]

/-- **The recipes deriving one of finitely many values are finitely many.** The thesis' own count
is `(card(Φ) + card(𝒞) + 1)^{|t|}` for one value `t` (procedure.tex:6210–6215); read over a finite
set of values it is what bounds the recipes `Qadd`'s clauses put at the holes of a decomposition —
the value at a hole being a subterm of the value of a rule of `Φ`. -/
theorem finite_recipes_of_vals [Subsingleton ι] (i₀ : ι) {F : Set (XFact S α ι)} (hF : F.Finite)
    {V : Set ((υ : S.Srt) × Term S α υ)} (hV : V.Finite) :
    {p : (υ : S.Srt) × Term S α υ | ∃ v : Val S α ι p.1,
        XDed F p.2 v ∧ (⟨p.1, v i₀⟩ : (υ : S.Srt) × Term S α υ) ∈ V}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion hV fun q _ =>
    Set.Finite.image (fun p : Term S α q.1 × Val S α ι q.1 =>
      (⟨q.1, p.1⟩ : (υ : S.Srt) × Term S α υ))
      (finite_xDed_eq (lv := dsubstVars S α ι) hF i₀ q.2)) ?_
  rintro p ⟨v, hded, hmem⟩
  exact Set.mem_biUnion hmem ⟨(p.2, v), ⟨hded, by rw [Val.isubst_dsubstVars]⟩, rfl⟩

/-- **Clause (a) of `Qadd(Σ)`** (procedure.tex:6163–6165), the equation a `Discard` step records:
`M ⋈ N` where some rule `M ▷ t` of `Φ` has a value that `N` already derives from `Φ, 𝒞`. The clause
binds no variable, which is why it is the one of the three that this encoding states as it stands —
see the note at the head of this section on the other two. -/
def xQaddDiscardSet (Γ : XSystem S α ι) : Set (XItem S α ι) :=
  {e | ∃ (τ : S.Srt) (M N : Term S α τ) (t : Val S α ι τ),
    e = XItem.eqn [] M N ∧ XRule Γ M t ∧ XDed (xFactsSyn Γ) N t}

/-- **And they are finitely many.** The rule `M ▷ t` is one of the system's own facts, and for a
given value the recipes deriving it are finitely many — the thesis' own two counting arguments,
which `Procedure/Measure.lean` already has as `facts_pairs_finite` and `finite_xDed_eq`. -/
theorem xQaddDiscardSet_finite [Subsingleton ι] (i₀ : ι) (Γ : XSystem S α ι) :
    (xQaddDiscardSet Γ).Finite := by
  classical
  refine Set.Finite.subset (Set.Finite.biUnion
    (xFacts_finite Term.idSubst (dsubstVars S α ι) Γ) fun F _ =>
      Set.Finite.image (fun p : Term S α F.1 × Val S α ι F.1 => XItem.eqn [] F.2.1 p.1)
        (finite_xDed_eq (lv := dsubstVars S α ι) (xFactsC_finite Term.idSubst
          (dsubstVars S α ι) Γ) i₀ (Val.isubst (dsubstVars S α ι) F.2.2 i₀))) ?_
  rintro e ⟨τ, M, N, t, rfl, hrule, hded⟩
  refine Set.mem_biUnion (x := (⟨τ, M, t⟩ : XFact S α ι)) ?_ ⟨(N, t), ⟨hded, rfl⟩, rfl⟩
  refine List.mem_map.mpr ⟨XItem.know M t, hrule, ?_⟩
  simp [XItem.fact, Term.subst_id, Val.isubst_dsubstVars]

end Qadd

section QaddCtx

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **The constraints the binders contribute**, `{Zₖ ▷? zₖ}`: clause (b) looks for a recipe of
`rμ` over `Φ, 𝒞` *and* these. -/
def xZFacts {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Z : (q : Sigma (Hole S α)) → α q.1) : Set (XFact S α ι) :=
  {F | ∃ q ∈ d.zs, F = ⟨q.1, Term.var (Z q), fun _ => q.2⟩}

/-- **What clauses (b) and (c) share** (procedure.tex:6167–6181 and 6183–6198): a proper
decomposition `l = D[l̄, ȳ, z̄]` of a rule's left-hand side, a substitution `μ` moving only
variables of `l` that are none of the `z̄`, whose images on the `l̄` and the `ȳ` stay inside the
*values* already mention — which is how the thesis' `var(Σ)` reads at those variables, they being
first-order and a first-order variable of `Σ` occurring only in a value — binders `Z̄` pairwise
distinct, and a recipe assignment giving each `lᵢ` a rule of `Φ`, each `yⱼ` a derivation over
`Φ, 𝒞`, and each `zₖ` its own binder — so that the recipe for `l` is
`M = D[M₁,…,Mₙ,N₁,…,N_p,Z₁…Z_q]`, which is `d.ctx.subst rcp`.

Two readings to record. The binders are **named by a family `Z` fixed once**, which is this
encoding's stand-in for the thesis' finite `𝒴`: read with the binders existential, `Qadd(Σ)` is
infinite here and `qadd(Σ)` is not a number at all. And the thesis' "`Z̄` d'arité `k₀`" is dropped,
arity being positional here and the `Z̄` sitting in no system — it is a condition that only
*shrinks* the set, so it is one to re-check when `lem:term_princ` is proved rather than a difference
that could make the component too small. -/
def XQaddCtxOk (Γ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (μ : Subst S α α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) : Prop :=
  d.Proper ∧
  (∀ p : Sigma α, (p ∉ l.varFinset ∨
      ∃ q ∈ d.zs, (⟨q.1, q.2⟩ : STerm S α) = ⟨p.1, Term.var p.2⟩) →
    μ p.1 p.2 = Term.var p.2) ∧
  (∀ q ∈ d.ls ++ d.ys, ∀ p ∈ (q.2.subst μ).varFinset, p ∈ xValVarsFinset Γ) ∧
  (∀ q ∈ d.zs, ∀ q' ∈ d.zs, (⟨q.1, Z q⟩ : Sigma α) = ⟨q'.1, Z q'⟩ → q = q') ∧
  (∀ q ∈ d.ls, XRule Γ (rcp q.1 q.2) (fun _ => q.2.subst μ)) ∧
  (∀ q ∈ d.ys, XDed (xFactsSyn Γ) (rcp q.1 q.2) (fun _ => q.2.subst μ)) ∧
  (∀ q ∈ d.zs, rcp q.1 q.2 = Term.var (Z q))

/-- **The premise of the two `Context` clauses is monotone in the system**: it reads the system
only through the variables it mentions, the rules it has and the facts it offers. -/
theorem XQaddCtxOk.mono {Γ Δ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {μ : Subst S α α} {Z : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    (hvar : xValVarsFinset Δ ⊆ xValVarsFinset Γ)
    (hrule : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t → XRule Γ M t)
    (hfacts : xFactsSyn Δ ⊆ xFactsSyn Γ) (h : XQaddCtxOk Δ d μ Z rcp) :
    XQaddCtxOk Γ d μ Z rcp :=
  ⟨h.1, h.2.1, fun q hq p hp => hvar (h.2.2.1 q hq p hp), h.2.2.2.1,
    fun q hq => hrule _ _ (h.2.2.2.2.1 q hq),
    fun q hq => (h.2.2.2.2.2.1 q hq).mono hfacts,
    h.2.2.2.2.2.2⟩

/-- **Clause (b)**, `Context-2`'s equation: `∀Z̄. M ⋈ N` where `N` derives `rμ` from `Φ, 𝒞` together
with the constraints the binders carry. -/
def XQaddContext₂ (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (Γ : XSystem S α ι)
    (e : XItem S α ι) : Prop :=
  ∃ (τ₀ : S.Srt) (l r : Term S α τ₀), (⟨τ₀, l, r⟩ : Rule S α) ∈ R ∧
    ∃ (d : Decomp l) (μ : Subst S α α) (rcp : Subst S (Hole S α) α) (N : Term S α τ₀),
      XQaddCtxOk Γ d μ Z rcp ∧
      XDed (xFactsSyn Γ ∪ xZFacts d Z) N (fun _ => r.subst μ) ∧
      e = XItem.eqn (d.binders Z) (d.ctx.subst rcp) N

/-- **The substitution clause (c) closes the binders with**: the fixed constant of its sort at each
`Zₖ`, and the identity elsewhere. The thesis writes `N = M{Zₖ ↦ c_{sort(Zₖ)}}`, with one closed
public constant `c_τ` fixed per sort — the same device as the fixed `𝒴`, and §4.4 already carries
the family's existence as a hypothesis (`hconst`). Taking it as a parameter rather than
existentially is what makes `N` a *function* of `M`, and so `Qadd(Σ)` finite: a sort has in general
infinitely many closed public terms. -/
noncomputable def cstOf {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Z : (q : Sigma (Hole S α)) → α q.1) (C : (τ : S.Srt) → Term S α τ) : Subst S α α :=
  open scoped Classical in
  fun υ y => if ∃ q ∈ d.zs, (⟨q.1, Z q⟩ : Sigma α) = ⟨υ, y⟩ then C υ else Term.var y

/-- **Clause (c)**, `Context-1`'s equation: the same data, with `r` a strict subterm of the `lᵢ` or
a closed reduced right-hand side of `R`, and the other side of the equation `M` with its binders
closed off by the fixed constants. -/
def XQaddContext₁ (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) (e : XItem S α ι) : Prop :=
  ∃ (τ₀ : S.Srt) (l r : Term S α τ₀), (⟨τ₀, l, r⟩ : Rule S α) ∈ R ∧
    ∃ (d : Decomp l) (μ : Subst S α α) (rcp : Subst S (Hole S α) α),
      XQaddCtxOk Γ d μ Z rcp ∧
      ((∃ q ∈ d.ls, IsProperSubterm r q.2) ∨ (⟨τ₀, r⟩ : STerm S α) ∈ xRulesClosedRhs R) ∧
      e = XItem.eqn (d.binders Z) (d.ctx.subst rcp)
        ((d.ctx.subst rcp).subst (cstOf d Z C))

end QaddCtx

/-! ### The finiteness of the two `Context` clauses -/

section Cands

/-- The recipes the rules of `Φ` carry, which is what a clause puts at an `lᵢ`. -/
def xRuleRecipes (Γ : XSystem S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  {q | ∃ t : Val S α ι q.1, XRule Γ q.2 t}

theorem xRuleRecipes_finite (Γ : XSystem S α ι) : (xRuleRecipes Γ).Finite := by
  refine Set.Finite.subset (Set.Finite.image (fun F : XFact S α ι =>
    (⟨F.1, F.2.1⟩ : (υ : S.Srt) × Term S α υ))
    (xFacts_finite Term.idSubst (dsubstVars S α ι) Γ)) ?_
  rintro q ⟨t, hrule⟩
  refine ⟨⟨q.1, q.2, t⟩, ?_, rfl⟩
  refine List.mem_map.mpr ⟨XItem.know q.2 t, hrule, ?_⟩
  simp [XItem.fact, Term.subst_id, Val.isubst_dsubstVars]

end Cands

section CandsCtx

variable [Kinds S] [DecidableEq (Sigma α)]

theorem xZFacts_finite {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Z : (q : Sigma (Hole S α)) → α q.1) : (xZFacts (ι := ι) d Z).Finite := by
  refine Set.Finite.subset (Set.Finite.image
    (fun q : Sigma (Hole S α) => (⟨q.1, Term.var (Z q), fun _ => q.2⟩ : XFact S α ι))
    d.zs.finite_toSet) ?_
  rintro F ⟨q, hq, rfl⟩
  exact ⟨q, hq, rfl⟩

/-- **The terms `μ` can take at the variables of a rule**: a subterm of the value of a rule of `Φ`,
at a variable of one of the `lᵢ`, or the variable itself, at one of the `z_k` — `μ` being the
identity there. -/
def xValCands (Γ : XSystem S α ι) (i₀ : ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    Set ((υ : S.Srt) × Term S α υ) :=
  xSt Γ i₀ ∪ {q | ∃ z ∈ d.zs, q = ⟨z.1, z.2⟩}

theorem xValCands_finite (Γ : XSystem S α ι) (i₀ : ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) : (xValCands Γ i₀ d).Finite :=
  (xSt_finite Γ i₀).union (Set.Finite.subset
    (Set.Finite.image (fun z : Sigma (Hole S α) => (⟨z.1, z.2⟩ : (υ : S.Srt) × Term S α υ))
      d.zs.finite_toSet) (by rintro q ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩))

/-- **And the recipes it can put at the holes**: the recipe of a rule of `Φ` at an `lᵢ`, a recipe
deriving a subterm of the value of one at a `yⱼ`, and the binder itself at a `z_k`. -/
def xHoleCands (Γ : XSystem S α ι) (i₀ : ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Z : (q : Sigma (Hole S α)) → α q.1) : Set ((υ : S.Srt) × Term S α υ) :=
  xRuleRecipes Γ ∪
    {q | ∃ v : Val S α ι q.1, XDed (xFactsSyn Γ) q.2 v ∧
      (⟨q.1, v i₀⟩ : (υ : S.Srt) × Term S α υ) ∈ xSt Γ i₀} ∪
    {q | ∃ z ∈ d.zs, q = ⟨z.1, Term.var (Z z)⟩}

theorem xHoleCands_finite [Subsingleton ι] (Γ : XSystem S α ι) (i₀ : ι) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (Z : (q : Sigma (Hole S α)) → α q.1) :
    (xHoleCands Γ i₀ d Z).Finite :=
  ((xRuleRecipes_finite Γ).union
    (finite_recipes_of_vals i₀ (xFactsC_finite Term.idSubst (dsubstVars S α ι) Γ)
      (xSt_finite Γ i₀))).union
    (Set.Finite.subset (Set.Finite.image
      (fun z : Sigma (Hole S α) => (⟨z.1, Term.var (Z z)⟩ : (υ : S.Srt) × Term S α υ))
      d.zs.finite_toSet) (by rintro q ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩))

end CandsCtx

section CandsOk

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **The recipe for `l` is the context filled from `xHoleCands`**, which `XQaddCtxOk` pins hole by
hole: a rule's recipe at an `lᵢ`, a recipe of `μ y` at a `yⱼ` — and `μ y` is a subterm of the value
the rule at the `lᵢ` it sits in carries — and the binder at a `z_k`. -/
theorem mem_substsFrom_ctx_of_qaddCtxOk [Subsingleton ι] {Γ : XSystem S α ι} (i₀ : ι)
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {μ : Subst S α α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    (hok : XQaddCtxOk Γ d μ Z rcp) :
    d.ctx.subst rcp ∈ substsFrom d.ctx (xHoleCands Γ i₀ d Z) := by
  obtain ⟨-, -, -, -, hls, hys, hzs⟩ := hok
  refine ⟨rcp, fun q hq => ?_, rfl⟩
  have hmem : q ∈ d.pars := d.mem_pars_of_holeIn hq
  rw [Decomp.pars_eq, List.mem_append, List.mem_append] at hmem
  rcases hmem with (hq' | hq') | hq'
  · exact Or.inl (Or.inl ⟨_, hls q hq'⟩)
  · obtain ⟨p, hp, y, hy, hyp⟩ := d.ysVar q hq'
    refine Or.inl (Or.inr ⟨fun _ => q.2.subst μ, hys q hq', ?_⟩)
    have hval : (⟨p.1, p.2.subst μ⟩ : (υ : S.Srt) × Term S α υ) ∈ xSt Γ i₀ :=
      mem_xSt_of_mem_measVals (it := XItem.know (rcp p.1 p.2) (fun _ => p.2.subst μ))
        (hls p hp) (q := ⟨p.1, fun _ => p.2.subst μ⟩) (by simp [XItem.measVals]) i₀
    refine mem_xSt_of_mem_subterms hval ?_
    rw [hy]
    exact mem_subterms_subst_of_mem_varFinset μ hyp
  · exact Or.inr ⟨q, hq', by rw [hzs q hq']⟩

/-- **And the instance `rμ` is `r` filled from `xValCands`**, as soon as `var(r) ⊆ var(l)`: every
variable of `l` is a variable of one of the `lᵢ` or one of the `z_k`
(`Decomp.varFinset_subset_lsVars_union_zsVars`), `μ` carries the first kind into a subterm of a
value of `Φ`, and it is the identity on the second. -/
theorem mem_substsFrom_rhs_of_qaddCtxOk {Γ : XSystem S α ι} (i₀ : ι)
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {μ : Subst S α α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    (hok : XQaddCtxOk Γ d μ Z rcp)
    (hrv : (↑r.varFinset : Set (Sigma α)) ⊆ (↑l.varFinset : Set (Sigma α))) :
    r.subst μ ∈ substsFrom r (xValCands Γ i₀ d) := by
  obtain ⟨-, hsupp, -, -, hls, -, -⟩ := hok
  refine ⟨μ, fun q hq => ?_, rfl⟩
  have hql : q ∈ d.lsVars ∪ d.zsVars :=
    d.varFinset_subset_lsVars_union_zsVars (hrv (mem_varFinset_of_holeIn hq))
  rcases hql with hql | hql
  · obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hql
    have hval : (⟨p.1, p.2.subst μ⟩ : (υ : S.Srt) × Term S α υ) ∈ xSt Γ i₀ :=
      mem_xSt_of_mem_measVals (it := XItem.know (rcp p.1 p.2) (fun _ => p.2.subst μ))
        (hls p hp) (q := ⟨p.1, fun _ => p.2.subst μ⟩) (by simp [XItem.measVals]) i₀
    exact Or.inl (mem_xSt_of_mem_subterms hval
      (mem_subterms_subst_of_mem_varFinset μ (Finset.mem_coe.mp hqp)))
  · obtain ⟨z, hz, hqz⟩ := Set.mem_iUnion₂.mp hql
    obtain ⟨y, hy⟩ := (d.zsVar z hz).1
    rw [hy, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hqz
    have hz2 : (⟨z.1, z.2⟩ : (υ : S.Srt) × Term S α υ) = ⟨q.1, Term.var q.2⟩ := by
      rw [hqz, hy]
    refine Or.inr ⟨z, hz, ?_⟩
    rw [hsupp q (Or.inr ⟨z, hz, hz2⟩)]
    exact hz2.symm

end CandsOk

section RecipeCount

variable [Kinds S] [Subsingleton ι]

/-- **The recipe count at a fixed sort**, which is the form the `Context` clauses read it in. -/
theorem finite_recipes_of_vals' (i₀ : ι) {F : Set (XFact S α ι)} (hF : F.Finite)
    {τ : S.Srt} {V : Set (Term S α τ)} (hV : V.Finite) :
    {N : Term S α τ | ∃ v : Val S α ι τ, XDed F N v ∧ v i₀ ∈ V}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion hV fun u _ =>
    Set.Finite.image (fun p : Term S α τ × Val S α ι τ => p.1)
      (finite_xDed_eq (lv := dsubstVars S α ι) hF i₀ u)) ?_
  rintro N ⟨v, hded, hmem⟩
  exact Set.mem_biUnion hmem ⟨(N, v), ⟨hded, by rw [Val.isubst_dsubstVars]⟩, rfl⟩

end RecipeCount

section QaddFinite

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R : Rules S α}

/-- **Clause (b) is finite.** Everything is now in place: finitely many rules, finitely many
decompositions of each (`Decomp.finite`), the recipe for `l` filled from a finite set
(`mem_substsFrom_ctx_of_qaddCtxOk`, `substsFrom_finite`), and finitely many recipes for `rμ` —
itself one of finitely many terms, `var(r) ⊆ var(l)` coming from the subterm property. -/
theorem xQaddContext₂_finite (i₀ : ι) (hR : R.Finite) (hsub : SubtermProperty R)
    (Z : (q : Sigma (Hole S α)) → α q.1) (Γ : XSystem S α ι) :
    {e | XQaddContext₂ R Z Γ e}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion hR fun p _ =>
    Set.Finite.biUnion (Set.finite_univ (α := Decomp p.lhs)) fun d _ =>
      Set.Finite.image (fun MN : Term S α p.sort × Term S α p.sort =>
        XItem.eqn (ι := ι) (d.binders Z) MN.1 MN.2)
        (Set.Finite.prod (substsFrom_finite (xHoleCands_finite Γ i₀ d Z) d.ctx)
          (finite_recipes_of_vals' i₀
            ((xFactsC_finite Term.idSubst (dsubstVars S α ι) Γ).union (xZFacts_finite d Z))
            (substsFrom_finite (xValCands_finite Γ i₀ d) p.rhs)))) ?_
  rintro e ⟨τ₀, l, r, hmem, d, μ, rcp, N, hok, hded, rfl⟩
  exact Set.mem_biUnion (x := (⟨τ₀, l, r⟩ : Rule S α)) hmem
    (Set.mem_biUnion (x := d) (Set.mem_univ d)
      ⟨(d.ctx.subst rcp, N), ⟨mem_substsFrom_ctx_of_qaddCtxOk i₀ hok,
        ⟨fun _ => r.subst μ, hded,
          mem_substsFrom_rhs_of_qaddCtxOk i₀ hok (rhsVars_of_subtermProperty hsub _ hmem)⟩⟩, rfl⟩)

end QaddFinite

section QaddFinite₁

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Subsingleton ι] {R : Rules S α}

/-- **And clause (c) is too**, more easily: its other side is a *function* of the first, the
binders being closed off by the fixed constants. -/
theorem xQaddContext₁_finite (i₀ : ι) (hR : R.Finite)
    (Z : (q : Sigma (Hole S α)) → α q.1) (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) :
    {e | XQaddContext₁ R Z C Γ e}.Finite := by
  refine Set.Finite.subset (Set.Finite.biUnion hR fun p _ =>
    Set.Finite.biUnion (Set.finite_univ (α := Decomp p.lhs)) fun d _ =>
      Set.Finite.image (fun M : Term S α p.sort =>
        XItem.eqn (ι := ι) (d.binders Z) M (M.subst (cstOf d Z C)))
        (substsFrom_finite (xHoleCands_finite Γ i₀ d Z) d.ctx)) ?_
  rintro e ⟨τ₀, l, r, hmem, d, μ, rcp, hok, -, rfl⟩
  exact Set.mem_biUnion (x := (⟨τ₀, l, r⟩ : Rule S α)) hmem
    (Set.mem_biUnion (x := d) (Set.mem_univ d)
      ⟨d.ctx.subst rcp, mem_substsFrom_ctx_of_qaddCtxOk i₀ hok, rfl⟩)

end QaddFinite₁

section QaddSet

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **`Qadd(Σ)`**, the equations directly addable to `Σ`: the three clauses, with the ones the
system already carries taken away — the thesis' "elle n'appartient pas à `Ψ`". -/
def xQaddSet (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) : Set (XItem S α ι) :=
  {e | e ∉ Γ ∧ (e ∈ xQaddDiscardSet Γ ∨ XQaddContext₂ R Z Γ e ∨ XQaddContext₁ R Z C Γ e)}

/-- **And their number**, the measure's sixth component. -/
noncomputable def xQadd (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) : ℕ := (xQaddSet R Z C Γ).ncard

/-- **`Qadd(Σ)` is monotone in the system**, up to the one thing that is not monotone: an equation
*of* the system is not addable to it. A step that keeps the variables, the rules and the facts
therefore cannot grow `Qadd` — and the equation it **adds** is the one that leaves the set, which
is where the thesis' strict drop comes from. -/
theorem xQaddSet_mono {Γ Δ : XSystem S α ι} {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} (hvar : xValVarsFinset Δ ⊆ xValVarsFinset Γ)
    (hrule : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t → XRule Γ M t)
    (hfacts : xFactsSyn Δ ⊆ xFactsSyn Γ)
    (hmem : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (A B : Term S α τ),
      XItem.eqn Zs A B ∉ Δ → XItem.eqn (ι := ι) Zs A B ∉ Γ) :
    xQaddSet R Z C Δ ⊆ xQaddSet R Z C Γ := by
  rintro e ⟨hne, h | h | h⟩
  · obtain ⟨τ, M, N, t, rfl, hr, hd⟩ := h
    exact ⟨hmem _ _ _ _ hne, Or.inl ⟨τ, M, N, t, rfl, hrule _ _ hr, hd.mono hfacts⟩⟩
  · obtain ⟨τ₀, l, r, hR, d, μ, rcp, N, hok, hd, rfl⟩ := h
    exact ⟨hmem _ _ _ _ hne, Or.inr (Or.inl ⟨τ₀, l, r, hR, d, μ, rcp, N,
      hok.mono hvar hrule hfacts, hd.mono (Set.union_subset_union_left _ hfacts), rfl⟩)⟩
  · obtain ⟨τ₀, l, r, hR, d, μ, rcp, hok, hr, rfl⟩ := h
    exact ⟨hmem _ _ _ _ hne, Or.inr (Or.inr ⟨τ₀, l, r, hR, d, μ, rcp,
      hok.mono hvar hrule hfacts, hr, rfl⟩)⟩

/-- **The clause `Discard` contributes is finite**, which is the part of the thesis' finiteness
lemma that needs nothing but its two counting arguments. What the other two clauses need beyond
them is that a rule of `R` have finitely many **decompositions** — which the thesis asserts in
passing, "le nombre de décompositions de règles dans `𝓡` est fini" (procedure.tex:1700–1704), and
which is not yet proved here. -/
theorem xQaddSet_subset (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) :
    xQaddSet R Z C Γ ⊆ xQaddDiscardSet Γ ∪ {e | XQaddContext₂ R Z Γ e} ∪
      {e | XQaddContext₁ R Z C Γ e} := by
  rintro e ⟨-, h | h | h⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- **`Qadd(Σ)` is finite**, which is the thesis' own lemma (procedure.tex:6207–6234) and what makes
`qadd(Σ)` a number. The three clauses are finite one by one: `Discard`'s by the two counting
arguments §4.4 already had, and the two `Context` ones by those together with the finiteness of the
decompositions of a rule — asserted in passing by the thesis, and proved here
(`Procedure/DecompFinite.lean`). -/
theorem xQaddSet_finite [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι) {R : Rules S α}
    (hR : R.Finite) (hsub : SubtermProperty R) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) : (xQaddSet R Z C Γ).Finite :=
  (((xQaddDiscardSet_finite i₀ Γ).union
    (xQaddContext₂_finite i₀ hR hsub Z Γ)).union
      (xQaddContext₁_finite i₀ hR Z C Γ)).subset (xQaddSet_subset R Z C Γ)

end QaddSet

/-! ## The seventh component: the arities of the unresolved second-order variables -/

section Sar

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- **What one item contributes to `var*(Σ)`**: all of its variables, except that a
**first-order** record contributes none. The thesis' `var*(Σ) = var(Φ; Ψ; 𝒞; 𝒩; 𝒴σ)`
(procedure.tex:6246) reads `σ` at the second-order variables only, and those are the `solSo`
records. -/
def XItem.varsStarFinset : XItem S α ι → Finset (Sigma α)
  | .solFo _ _ => ∅
  | it => it.varsFinset

/-- **`var*(Σ)`**, the variables the measure's last component sums over. -/
def xVarStarFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.varsStarFinset it ∪ acc) ∅

theorem mem_xVarStarFinset {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ XItem.varsStarFinset it) : p ∈ xVarStarFinset Γ := by
  induction Γ with
  | nil => exact absurd hit (by simp)
  | cons it₀ rest ih =>
    rw [xVarStarFinset, List.foldr_cons]
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (ih hit')

/-- **And it is no more than the variables the system mentions**, an item's star-contribution being
its own variables or nothing. -/
theorem xVarStarFinset_subset (Γ : XSystem S α ι) : xVarStarFinset Γ ⊆ xVarFinset Γ := by
  intro p hp
  induction Γ with
  | nil => exact absurd hp (by simp [xVarStarFinset])
  | cons it rest ih =>
    rw [xVarStarFinset, List.foldr_cons, Finset.mem_union] at hp
    rw [xVarFinset, List.foldr_cons, Finset.mem_union]
    rcases hp with hp | hp
    · refine Or.inl ?_
      cases it with
      | solFo x t => exact absurd hp (by simp [XItem.varsStarFinset])
      | _ => exact hp
    · exact Or.inr (ih hp)

/-- **`sar(Σ) = ∑_{X ∈ var*(Σ)} ar(X)`** (procedure.tex:6239–6246), the measure's seventh and last
component. The thesis sums over the *second-order* variables of `var*(Σ)`, and summing over all of
them comes to the same thing here: `ar(X)` is `dedLevel`, which is `0` at a variable no constraint
introduces (`Procedure/Arity.lean`), so the first-order ones contribute nothing on their own. -/
def xSar (Γ : XSystem S α ι) : ℕ := ∑ p ∈ xVarStarFinset Γ, dedLevel Γ p

/-- **A constraint's variable is one of `var*(Σ)`.** -/
theorem mem_xVarStarFinset_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDed Γ) :
    p ∈ xVarStarFinset Γ := by
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  cases it with
  | ded X w =>
    rw [XItem.dedVar, Option.some.injEq] at hdv
    subst hdv
    exact mem_xVarStarFinset hit (Finset.mem_insert_self _ _)
  | _ => exact absurd hdv (by simp [XItem.dedVar])

/-- **The last component is read over the constraint variables alone**: a first-order variable has
arity `0`, so it contributes nothing to the sum, whatever `var*(Σ)` does with it. Hence a step that
moves no arity leaves `sar` where it was — which is the thesis' `sar(Σ) = sar(Σ')` for the rules
that neither publish nor resolve. -/
theorem xSar_congr_of_dedLevel {Γ Δ : XSystem S α ι}
    (hdedl : ∀ p : Sigma α, dedLevel Δ p = dedLevel Γ p) : xSar Δ = xSar Γ := by
  classical
  have hz : ∀ (Θ : XSystem S α ι) (p : Sigma α), dedLevel Θ p ≠ 0 → p ∈ xVarStarFinset Θ :=
    fun Θ p h => mem_xVarStarFinset_of_mem_xDed (by
      by_contra hc
      exact h (dedLevel_eq_zero_of_not_mem hc))
  have e1 : ∑ p ∈ xVarStarFinset Δ, dedLevel Δ p
      = ∑ p ∈ xVarStarFinset Δ ∪ xVarStarFinset Γ, dedLevel Δ p :=
    Finset.sum_subset Finset.subset_union_left fun p _ hp => by
      by_contra hc
      exact hp (hz Δ p hc)
  have e2 : ∑ p ∈ xVarStarFinset Γ, dedLevel Γ p
      = ∑ p ∈ xVarStarFinset Δ ∪ xVarStarFinset Γ, dedLevel Γ p :=
    Finset.sum_subset Finset.subset_union_right fun p _ hp => by
      by_contra hc
      exact hp (hz Γ p hc)
  rw [xSar, xSar, e1, e2]
  exact Finset.sum_congr rfl fun p _ => hdedl p

/-- **The last component drops with the variables it is read over**, at a step that leaves the
arities alone — which is what a record of the solution does, every rule that creates one being a
rule that resolves a variable. -/
theorem xSar_le_of_subset {Γ Δ : XSystem S α ι} (hvars : xVarStarFinset Δ ⊆ xVarStarFinset Γ)
    (hlev : ∀ p ∈ xVarStarFinset Δ, dedLevel Δ p ≤ dedLevel Γ p) : xSar Δ ≤ xSar Γ :=
  le_trans (Finset.sum_le_sum hlev) (Finset.sum_le_sum_of_subset hvars)

/-- **The seventh component under a renaming of `var*(Σ)`**: if the map is injective there, carries
`var*(Σ)` *onto* `var*(Σ')`, and lowers no arity, then `sar` does not rise — and if it lowers one,
`sar` strictly drops. This is the shape `lem:term_princ`'s endgame reads the renaming dichotomy in:
`ρ|var*(Σ)` either keeps every arity, and is an invertible well-formed renaming, or lowers one. -/
theorem xSar_le_of_ren {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (himg : xVarStarFinset Δ = (xVarStarFinset Γ).image f)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) ≤ dedLevel Γ p) :
    xSar Δ ≤ xSar Γ := by
  rw [xSar, xSar, himg, Finset.sum_image hinj]
  exact Finset.sum_le_sum hle

theorem xSar_lt_of_ren {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (himg : xVarStarFinset Δ = (xVarStarFinset Γ).image f)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) ≤ dedLevel Γ p)
    {q : Sigma α} (hq : q ∈ xVarStarFinset Γ) (hlt : dedLevel Δ (f q) < dedLevel Γ q) :
    xSar Δ < xSar Γ := by
  rw [xSar, xSar, himg, Finset.sum_image hinj]
  exact Finset.sum_lt_sum hle ⟨q, hq, hlt⟩

/-- **The renaming dichotomy, as `lem:term_princ`'s endgame uses it**: a map that is injective on
`var*(Σ)`, carries it onto `var*(Σ')` and raises no arity either **keeps every arity** — and is then
an invertible well-formed renaming, so that `Σ ≥ Σ'` and the derivation's stopping condition is
contradicted — **or lowers one, and then `sar` strictly drops**. The thesis states it as "si le
renommage `ρ|var*(Σ)` est bien formé inversible … ; sinon, il existe `Y ∈ var*(Σ)` tel que
`ar(Yρ) < ar(Y)`" (procedure.tex:7290–7297); here it is a consequence of `ar(Yρ) ≤ ar(Y)`, which
`lem:preres_nounif` now carries. -/
theorem arity_eq_or_xSar_lt {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (himg : xVarStarFinset Δ = (xVarStarFinset Γ).image f)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p ∨
      dedLevel Δ (f p) < dedLevel Γ p) :
    (∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p) ∨ xSar Δ < xSar Γ := by
  classical
  by_cases hc : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p
  · exact Or.inl hc
  · refine Or.inr ?_
    obtain ⟨q, hq, hne⟩ : ∃ q ∈ xVarStarFinset Γ, dedLevel Δ (f q) ≠ dedLevel Γ q := by
      by_contra hcc
      refine hc fun p hp => ?_
      by_contra hpp
      exact hcc ⟨p, hp, hpp⟩
    rcases hle q hq with heq | hlt
    · exact absurd heq hne
    · exact xSar_lt_of_ren hinj himg (fun p hp => (hle p hp).elim le_of_eq le_of_lt) hq hlt

/-- **The seventh component under a map that need not be onto `var*(Σ')`.** `xSar_le_of_ren` asks
for `var*(Σ') = var*(Σ)f`, which is the thesis' reading of `𝒴σ` — the records read at the reserved
family only. This encoding reads them at **every** second-order record (`XItem.varsStarFinset`), so
a run that resolves a second-order variable the thesis would not read leaves that variable in
`var*(Σ')` and the equality fails. It is harmless, and this is why: `sar` sums `ar`, a variable that
is no longer a constraint has `ar = 0`, and a sum does not see its zero terms. Note what is *not*
asked for either: the image need not be contained in `var*(Σ')`, because a variable the renaming
carries nowhere only makes the target's sum smaller. -/
theorem xSar_le_of_ren_of_zero {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (hzero : ∀ q ∈ xVarStarFinset Δ, q ∉ (xVarStarFinset Γ).image f → dedLevel Δ q = 0)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) ≤ dedLevel Γ p) :
    xSar Δ ≤ xSar Γ := by
  have h1 : xSar Δ ≤ ∑ q ∈ (xVarStarFinset Γ).image f, dedLevel Δ q :=
    Finset.sum_le_sum_of_ne_zero fun q hq hq' => by
      by_contra hc
      exact hq' (hzero q hq hc)
  refine le_trans h1 ?_
  rw [Finset.sum_image hinj]
  exact Finset.sum_le_sum hle

/-- **And it drops strictly as soon as one arity does**, the variables outside the image again
contributing nothing. -/
theorem xSar_lt_of_ren_of_zero {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (hzero : ∀ q ∈ xVarStarFinset Δ, q ∉ (xVarStarFinset Γ).image f → dedLevel Δ q = 0)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) ≤ dedLevel Γ p)
    {q : Sigma α} (hq : q ∈ xVarStarFinset Γ) (hlt : dedLevel Δ (f q) < dedLevel Γ q) :
    xSar Δ < xSar Γ := by
  have h1 : xSar Δ ≤ ∑ q ∈ (xVarStarFinset Γ).image f, dedLevel Δ q :=
    Finset.sum_le_sum_of_ne_zero fun q hq hq' => by
      by_contra hc
      exact hq' (hzero q hq hc)
  refine lt_of_le_of_lt h1 ?_
  rw [Finset.sum_image hinj]
  exact Finset.sum_lt_sum hle ⟨q, hq, hlt⟩

/-- **The renaming dichotomy at that reading**, which is the form `lem:term_princ`'s endgame can
actually supply: either the renaming keeps every arity of `var*(Σ)` — and is then invertible and
well formed, so the derivation's stopping condition is contradicted — or one arity drops and `sar`
drops with it, whatever `var*(Σ')` holds beyond the image. -/
theorem arity_eq_or_xSar_lt_of_zero {Γ Δ : XSystem S α ι} {f : Sigma α → Sigma α}
    (hinj : ∀ p ∈ xVarStarFinset Γ, ∀ q ∈ xVarStarFinset Γ, f p = f q → p = q)
    (hzero : ∀ q ∈ xVarStarFinset Δ, q ∉ (xVarStarFinset Γ).image f → dedLevel Δ q = 0)
    (hle : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p ∨
      dedLevel Δ (f p) < dedLevel Γ p) :
    (∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p) ∨ xSar Δ < xSar Γ := by
  classical
  by_cases hc : ∀ p ∈ xVarStarFinset Γ, dedLevel Δ (f p) = dedLevel Γ p
  · exact Or.inl hc
  · refine Or.inr ?_
    obtain ⟨q, hq, hne⟩ : ∃ q ∈ xVarStarFinset Γ, dedLevel Δ (f q) ≠ dedLevel Γ q := by
      by_contra hcc
      refine hc fun p hp => ?_
      by_contra hpp
      exact hcc ⟨p, hp, hpp⟩
    rcases hle q hq with heq | hlt
    · exact absurd heq hne
    · exact xSar_lt_of_ren_of_zero hinj hzero
        (fun p hp => (hle p hp).elim le_of_eq le_of_lt) hq hlt

end Sar

/-! ## The measure, assembled -/

section Meas

/-- **The seven components, lexicographically.** Unlike §4.4's `>_c`, whose first component is a
multiset of terms under `→*_R ⪰_st` and whose third is a `Finsupp`, every component here is a
natural number — so the order is the plain lexicographic one on `ℕ⁷` and its well-foundedness is
an instance rather than an argument. -/
abbrev MeasT : Type := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- **`>_t` is well founded**, which is all §4.5 asks of the measure: the induction that iterates
`lem:term_princ` runs on it. -/
theorem wellFounded_measT : WellFounded (fun m m' : MeasT => m < m') :=
  inferInstance

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **§4.5's termination measure** (procedure.tex:6252–6267):
`𝔪_t(Σ) = (narr(Σ), c(Σ), ℓ(Σ), nmatch(Σ), nres(Σ), qadd(Σ), sar(Σ))`.

Two of the seven are read at an index, as everything in this development is: the narrowable terms
and the matches a `Context` rule has still to try. The binders of `Qadd`'s equations are named by
the family `Z`, fixed once — this encoding's stand-in for the thesis' finite set `𝒴` of second-order
variables — and `C` is the family of closed public constants its `Context-1` clause closes them off
with, fixed the same way. -/
noncomputable def measT (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (C : (τ : S.Srt) → Term S α τ) (Γ : XSystem S α ι) (i : ι) : MeasT :=
  (xNarr R Γ i, cCount Γ, xLevelSum R Γ, xNmatch R Γ i, xNres Γ, xQadd R Z C Γ, xSar Γ)

/-- **A drop in the first component is a drop in the measure** — the case most of §4.5's per-rule
lemmas are in, `Narrowing` and the `Context` rules consuming a narrowable term. The deeper
components are reached through `Prod.Lex.right`, as the thesis reaches them: equality on the
earlier ones and a strict drop on the next. -/
theorem measT_lt_of_narr {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (h : xNarr R Δ i < xNarr R Γ i) : measT R Z C Δ i < measT R Z C Γ i :=
  Prod.Lex.left _ _ h


/-- **A drop at the second component**, the first unmoved. -/
theorem measT_lt_of_c {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (h : cCount Δ < cCount Γ) :
    measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ h)

/-- **A drop at the third**, the first two unmoved. -/
theorem measT_lt_of_level {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (hc : cCount Δ = cCount Γ)
    (h : xLevelSum R Δ < xLevelSum R Γ) : measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn, hc]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))

/-- **A drop at the fourth.** -/
theorem measT_lt_of_nmatch {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ) (h : xNmatch R Δ i < xNmatch R Γ i) :
    measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn, hc, hl]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h)))

/-- **A drop at the fifth.** -/
theorem measT_lt_of_nres {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ) (hm : xNmatch R Δ i = xNmatch R Γ i)
    (h : xNres Δ < xNres Γ) : measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn, hc, hl, hm]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
    (Prod.Lex.right _ (Prod.Lex.left _ _ h))))

/-- **A drop at the sixth.** -/
theorem measT_lt_of_qadd {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ) (hm : xNmatch R Δ i = xNmatch R Γ i)
    (hr : xNres Δ = xNres Γ) (h : xQadd R Z C Δ < xQadd R Z C Γ) :
    measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn, hc, hl, hm, hr]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
    (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h)))))

/-- **And a drop at the last**, which is where `lem:term_princ`'s endgame lands: the five earlier
components all equal, and the arities are what has moved. -/
theorem measT_lt_of_sar {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i) (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ) (hm : xNmatch R Δ i = xNmatch R Γ i)
    (hr : xNres Δ = xNres Γ) (hq : xQadd R Z C Δ = xQadd R Z C Γ) (h : xSar Δ < xSar Γ) :
    measT R Z C Δ i < measT R Z C Γ i := by
  rw [measT, measT, hn, hc, hl, hm, hr, hq]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _
    (Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h)))))

end Meas

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The five components a *main* step has to bound**, which is `XTermPreStep` without the
auxiliary count of terms: the `Context` rules **raise** that count — the thesis' own
`|Σ₁|¹_st ≤ |Σ|¹_st + |𝒳|_st` (procedure.tex:7076–7077) — and it is not one of the seven. So this is
the bundle every case of `lem:term_princ` composes: the step's five and the priority tail's. -/
structure XTermMain (R : Rules S α) (i : ι) (Γ Δ : XSystem S α ι) : Prop where
  /-- `narr(Σ') ≤ narr(Σ)`. -/
  narr : xNarr R Δ i ≤ xNarr R Γ i
  /-- `c(Σ') = c(Σ)`. -/
  c : cCount Δ = cCount Γ
  /-- `ℓ(Σ') ≤ ℓ(Σ)`, once the first component has not moved. -/
  level : xNarr R Δ i = xNarr R Γ i → xLevelSum R Δ ≤ xLevelSum R Γ
  /-- `nmatch(Σ') ≤ nmatch(Σ)`, under the same condition. -/
  nmatch : xNarr R Δ i = xNarr R Γ i → xNmatch R Δ i ≤ xNmatch R Γ i
  /-- `nres(Σ') ≤ nres(Σ)`, once the **fourth** has not moved either — which is where the thesis
  states it (procedure.tex:7262–7266): the two `Context` rules' bound on the fifth component rests
  on a convention on their unifier that the thesis takes in the branch where the fourth component is
  equal, and the cascade reads the fourth one component earlier, so the conditioning costs it
  nothing. -/
  nres : xNarr R Δ i = xNarr R Γ i → xNmatch R Δ i = xNmatch R Γ i → xNres Δ ≤ xNres Γ

/-- **And they compose**, the conditional ones for the same reason as before: the first component
never rises, so if it has not moved from one end to the other it has not moved at either step — and
then neither does the fourth, which is monotone under that condition. -/
theorem XTermMain.trans {i : ι} {Γ Δ Θ : XSystem S α ι} (h₁ : XTermMain R i Γ Δ)
    (h₂ : XTermMain R i Δ Θ) : XTermMain R i Γ Θ := by
  have hmid : xNarr R Θ i = xNarr R Γ i →
      xNarr R Δ i = xNarr R Γ i ∧ xNarr R Θ i = xNarr R Δ i := by
    intro heq
    have h1 := h₁.narr
    have h2 := h₂.narr
    omega
  have hmid' : ∀ heq : xNarr R Θ i = xNarr R Γ i, xNmatch R Θ i = xNmatch R Γ i →
      xNmatch R Δ i = xNmatch R Γ i ∧ xNmatch R Θ i = xNmatch R Δ i := by
    intro heq hnm
    have h1 := h₁.nmatch (hmid heq).1
    have h2 := h₂.nmatch (hmid heq).2
    omega
  exact ⟨h₂.narr.trans h₁.narr, h₂.c.trans h₁.c,
    fun heq => le_trans (h₂.level (hmid heq).2) (h₁.level (hmid heq).1),
    fun heq => le_trans (h₂.nmatch (hmid heq).2) (h₁.nmatch (hmid heq).1),
    fun heq hnm => le_trans (h₂.nres (hmid heq).2 (hmid' heq hnm).2)
      (h₁.nres (hmid heq).1 (hmid' heq hnm).1)⟩

end Main

section Meas2

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-! ### The cascade the per-rule proofs run

Every per-rule proof of `lem:term_princ` reads the components in order: a bound on the next one
given equality on all the earlier ones, and either the bound is strict — and the measure drops
there — or it is an equality and the proof moves on. These seven say exactly that, one component
each, so a per-rule proof is the seven of them chained and the endgame at the end.
-/

/-- **The cascade at the first component**, the narrowable terms. -/
theorem measT_lt_or_eq_of_narr {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (h : xNarr R Δ i ≤ xNarr R Γ i) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xNarr R Δ i = xNarr R Γ i := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_narr hlt)
  · exact Or.inr heq

/-- **At the second**, the number of constraints. -/
theorem measT_lt_or_eq_of_c {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (h : cCount Δ ≤ cCount Γ) :
    measT R Z C Δ i < measT R Z C Γ i ∨ cCount Δ = cCount Γ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_c hn hlt)
  · exact Or.inr heq

/-- **At the third**, the sum of the arities' levels. -/
theorem measT_lt_or_eq_of_level {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (hc : cCount Δ = cCount Γ)
    (h : xLevelSum R Δ ≤ xLevelSum R Γ) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xLevelSum R Δ = xLevelSum R Γ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_level hn hc hlt)
  · exact Or.inr heq

/-- **At the fourth**, the matches still to try. -/
theorem measT_lt_or_eq_of_nmatch {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ)
    (h : xNmatch R Δ i ≤ xNmatch R Γ i) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xNmatch R Δ i = xNmatch R Γ i := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_nmatch hn hc hl hlt)
  · exact Or.inr heq

/-- **At the fifth**, the unresolved first-order variables. -/
theorem measT_lt_or_eq_of_nres {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ)
    (hm : xNmatch R Δ i = xNmatch R Γ i)
    (h : xNres Δ ≤ xNres Γ) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xNres Δ = xNres Γ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_nres hn hc hl hm hlt)
  · exact Or.inr heq

/-- **At the sixth**, the equations a `Discard` may still add. -/
theorem measT_lt_or_eq_of_qadd {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ)
    (hm : xNmatch R Δ i = xNmatch R Γ i)
    (hr : xNres Δ = xNres Γ)
    (h : xQadd R Z C Δ ≤ xQadd R Z C Γ) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xQadd R Z C Δ = xQadd R Z C Γ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_qadd hn hc hl hm hr hlt)
  · exact Or.inr heq

/-- **At the seventh**, the sum of the constraints' arities — where the endgame lands. -/
theorem measT_lt_or_eq_of_sar {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ Δ : XSystem S α ι} {i : ι}
    (hn : xNarr R Δ i = xNarr R Γ i)
    (hc : cCount Δ = cCount Γ)
    (hl : xLevelSum R Δ = xLevelSum R Γ)
    (hm : xNmatch R Δ i = xNmatch R Γ i)
    (hr : xNres Δ = xNres Γ)
    (hq : xQadd R Z C Δ = xQadd R Z C Γ)
    (h : xSar Δ ≤ xSar Γ) :
    measT R Z C Δ i < measT R Z C Γ i ∨ xSar Δ = xSar Γ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact Or.inl (measT_lt_of_sar hn hc hl hm hr hq hlt)
  · exact Or.inr heq

end Meas2

/-! ## Which components notice the closure

§4.1's rules ask for a "règle fraîche issue de `ℛ`" — a rule of `ℛ` with its variables renamed fresh
— and this development presents that renaming as a **rule set**, `renClosureInj ℛ`, so that the
convention is a theorem rather than a hypothesis a fixed finite rule set makes false. §4.5's
measure, on the other hand, is about `ℛ` itself, which the thesis asks to be finite. The two have to
be two parameters and are at present one (`PLAN-CH4.md`'s finding 144).

This section settles how much of the measure the difference costs, and the answer is: **five
components of seven, nothing**. They read `ℛ` only through `Normal ℛ` — which the two rule sets
share, a renamed rule rewriting exactly as the rule does — and through the *closed* subterms of its
right-hand sides, which a renaming fixes. So `narr` and `ℓ` are literally the same number at the two
rule sets, and `c`, `nres` and `sar` do not read the rules at all.

What is left to the decoupling is `nmatch` and `qadd`, which read the rules' left-hand sides where
they have variables, and the reservation `XResvd` asks of the derivation
(`not_xResvd_renClosureInj`).
-/

section Closure

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A closed reduced term is one at either rule set**: the two rewrite alike. -/
theorem closedRed_renClosureInj_iff {q : STerm S α} :
    ClosedRed (renClosureInj R) q ↔ ClosedRed R q :=
  and_congr_right' normal_renClosureInj_iff

/-- **So the narrowable terms are the same**, which is the first component. -/
theorem xNarrSet_renClosureInj (Γ : XSystem S α ι) (i : ι) :
    xNarrSet (renClosureInj R) Γ i = xNarrSet R Γ i := by
  refine Set.ext fun q => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hc => ?_⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun hc => ?_⟩⟩
  · exact h3 (closedRed_renClosureInj_iff.mpr hc)
  · exact h3 (closedRed_renClosureInj_iff.mp hc)

@[simp] theorem xNarr_renClosureInj (Γ : XSystem S α ι) (i : ι) :
    xNarr (renClosureInj R) Γ i = xNarr R Γ i := by
  rw [xNarr, xNarr, xNarrSet_renClosureInj]

/-- **A value `Φ^𝒩` keeps is one at either rule set.** -/
theorem xNormBased_renClosureInj_iff {Γ : XSystem S α ι} {τ : S.Srt} {t : Val S α ι τ} :
    XNormBased (renClosureInj R) Γ t ↔ XNormBased R Γ t :=
  or_congr_right (and_congr_right' (forall_congr' fun _ => normal_renClosureInj_iff))

/-- **A closed reduced subterm of a right-hand side of the closure is one of `ℛ`'s own.** A
renaming carries a term to one of the same shape, so a *closed* node of a renamed right-hand side
is a closed node of the right-hand side, and the renaming fixes it. -/
theorem xRulesClosedSub_renClosureInj :
    xRulesClosedSub (renClosureInj R) = xRulesClosedSub R := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro q ⟨⟨p, hp, hq⟩, hcl⟩
    obtain ⟨υ, a, b⟩ := p
    obtain ⟨l, r, κ, hR, hren, -, rfl, rfl⟩ := mem_renClosureInj_iff.mp hp
    have hcl' : ClosedRed R q := closedRed_renClosureInj_iff.mp hcl
    refine ⟨⟨⟨υ, l, r⟩, hR, ?_⟩, hcl'⟩
    rcases Preliminaires.Term.subterms_subst r κ hq with ⟨q₀, hq₀, rfl⟩ | hc
    · -- the node is a node of `r`, substituted; being closed, it is that node
      have hvar : q₀.2.varFinset = ∅ := by
        by_contra hne
        obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨w, hw⟩ := hren z.1 z.2
        refine absurd hcl'.1 (Finset.nonempty_iff_ne_empty.mp ⟨⟨z.1, w⟩, ?_⟩)
        rw [Term.varFinset_subst]
        exact Finset.mem_biUnion.mpr ⟨z, hz, by rw [hw]; simp⟩
      change (⟨q₀.1, q₀.2.subst κ⟩ : STerm S α) ∈ r.subterms
      rw [Term.subst_eq_self_of_eq_var_empty hvar κ]
      exact hq₀
    · -- or it is a node of an image, which is a variable and so not closed
      obtain ⟨z, -, hqz⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨w, hw⟩ := hren z.1 z.2
      rw [hw] at hqz
      obtain rfl : q = ⟨z.1, Term.var w⟩ := hqz
      exact absurd hcl'.1 (by simp)
  · rintro q ⟨⟨p, hp, hq⟩, hcl⟩
    exact ⟨⟨p, subset_renClosureInj hp, hq⟩, closedRed_renClosureInj_iff.mpr hcl⟩

/-- **A pair `Nmatch` counts at the closure is one it counts at `ℛ` itself**, with the rule's own
subterm in place of the fresh copy's. This is the fourth component's half of the decoupling, and the
set itself is *not* the same — over the closure it holds every renaming of every proper subterm of
every left-hand side, so it is infinite and its `ncard` is `0`. What is true is this correspondence,
and it has two halves. The subterm side pulls back along the renaming
(`exists_isProperSubterm_of_ren`), a renaming's images being variables and nothing being a proper
subterm of a variable. The non-instance side survives it: an instance of a renamed term is an
instance of the term, by composition, and conversely the renaming has a left inverse on the term's
variables (`exists_subst_subst_eq_self`), so the pair at a fresh copy and the pair at the rule stand
or fall together. -/
theorem exists_mem_xNmatchSet_of_renClosureInj {Γ : XSystem S α ι} {i : ι}
    {q : STerm S α × STerm S α} (hq : q ∈ xNmatchSet (renClosureInj R) Γ i) :
    ∃ s₀ : STerm S α, (q.1, s₀) ∈ xNmatchSet R Γ i := by
  obtain ⟨⟨M, t, hrule, hnb, hti⟩, ⟨p, hp, hsub⟩, hni⟩ := hq
  obtain ⟨l, r, ρ, hR, hren, hinj, hl, -⟩ := hp
  rw [hl] at hsub
  obtain ⟨s₀, hs₀, hqs⟩ := exists_isProperSubterm_of_ren hren hsub
  refine ⟨⟨q.2.1, s₀⟩, ⟨M, t, hrule, xNormBased_renClosureInj_iff.mp hnb, hti⟩,
    ⟨_, hR, hs₀⟩, fun μ hc => ?_⟩
  -- an instance of the rule's own subterm is an instance of the fresh copy's, through the inverse
  obtain ⟨ν, hν⟩ := exists_subst_subst_eq_self hren
    (fun υ x y hx hy => hinj υ x y (varFinset_subset_of_isProperSubterm hs₀ hx)
      (varFinset_subset_of_isProperSubterm hs₀ hy))
  refine hni (fun υ z => (ν υ z).subst μ) ?_
  rw [hqs, ← Term.subst_subst, hν]
  exact hc

/-- **So `Φ^𝒩, 𝒞` is the same set of facts**, and with it the level of a term. -/
theorem xFactsNorm_renClosureInj (Γ : XSystem S α ι) :
    xFactsNorm (renClosureInj R) Γ = xFactsNorm R Γ := by
  have h : xFactsPhiNorm (renClosureInj R) Γ = xFactsPhiNorm R Γ :=
    Set.ext fun _ => and_congr_right' xNormBased_renClosureInj_iff
  rw [xFactsNorm, xFactsNorm, h]

end Closure

section ClosureKinds

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

theorem xVisibleAt_renClosureInj_iff {Γ : XSystem S α ι} {q : STerm S α} {k : ℕ} :
    XVisibleAt (renClosureInj R) Γ q k ↔ XVisibleAt R Γ q k := by
  rw [XVisibleAt, XVisibleAt, xFactsNorm_renClosureInj]

@[simp] theorem xLevel_renClosureInj (Γ : XSystem S α ι) (q : STerm S α) :
    xLevel (renClosureInj R) Γ q = xLevel R Γ q := by
  change sInf ({k | XVisibleAt (renClosureInj R) Γ q k} ∪ {nPars Γ + 1})
      = sInf ({k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1})
  exact congrArg sInf (Set.ext fun _ => or_congr xVisibleAt_renClosureInj_iff Iff.rfl)

/-- **So the secrets are the same**, and the third component with them. -/
theorem xSecrSet_renClosureInj (Γ : XSystem S α ι) :
    xSecrSet (renClosureInj R) Γ = xSecrSet R Γ := by
  simp only [xSecrSet, xRulesClosedSub_renClosureInj, xNormBased_renClosureInj_iff,
    xFactsNorm_renClosureInj]

@[simp] theorem xLevelSum_renClosureInj (Γ : XSystem S α ι) :
    xLevelSum (renClosureInj R) Γ = xLevelSum R Γ := by
  rw [xLevelSum, xLevelSum, xSecrSet_renClosureInj]
  exact finsum_mem_congr rfl fun q _ => xLevel_renClosureInj Γ q

end ClosureKinds

end Procedure
