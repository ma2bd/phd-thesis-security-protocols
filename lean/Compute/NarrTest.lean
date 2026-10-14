import Compute.Lists
import Compute.Rewrite
import Procedure.TermMeasure

/-!
# The first component of §4.5's measure, computed

`narr(Σ)` counts the narrowable terms of a system: the first-order subterms of its rules and
constraints that are not under a normality condition and are not closed and `R`-reduced
(`xNarrSet`, procedure.tex:6065–6071). The decision needs the number itself, because
`lem:term_princ`'s `Context-1` case asks for two readings only when that component has **not**
moved across the phase — that the rule the step added is gone by the phase's end, and that the
source does not subsume the pre-resolved system cut at that rule (`Procedure/TermPrinc.lean`,
`measT_lt_context₁_cut_renClosureInj`) — so a search that can see the component drop asks nothing
more there. The set is finite and every one of its three conditions is decidable: the subterms are
`xStList`'s, the normality conditions' subterms a list, and closed reducedness is the rewriting
oracle's `step?` on a ground term. -/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section NarrTest

/-- The value a normality condition carries. -/
def XItem.normVal? : XItem S α ι → Option (XVal S α ι)
  | .norm t => some ⟨_, t⟩
  | _ => none

/-- **The subterms of the normality conditions' values**, as a list: `xStNorm`'s twin. -/
def normSubList (Γ : XSystem S α ι) (i : ι) : List (STerm S α) :=
  (Γ.filterMap XItem.normVal?).flatMap fun q => Term.subtermsList (q.2 i)

theorem mem_normSubList_iff {Γ : XSystem S α ι} {i : ι} {q : STerm S α} :
    q ∈ normSubList Γ i ↔ q ∈ xStNorm Γ i := by
  rw [normSubList, List.mem_flatMap, xStNorm, Set.mem_iUnion₂]
  constructor
  · rintro ⟨p, hp, hq⟩
    rw [List.mem_filterMap] at hp
    obtain ⟨it, hit, hp⟩ := hp
    cases it with
    | norm t =>
      rw [XItem.normVal?, Option.some.injEq] at hp
      subst hp
      exact ⟨⟨_, t⟩, hit, Term.mem_subtermsList.mp hq⟩
    | _ => exact absurd hp (by simp [XItem.normVal?])
  · rintro ⟨⟨τ, t⟩, hp, hq⟩
    exact ⟨⟨τ, t⟩, List.mem_filterMap.mpr ⟨XItem.norm t, hp, rfl⟩, Term.mem_subtermsList.mpr hq⟩

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **Whether a term is closed and `R`-reduced**, `ClosedRed`'s test. -/
def closedRedTest (R₀ : RuleList S α) (q : STerm S α) : Bool :=
  decide (q.2.varFinset = ∅) && (step? R₀ q.2).isNone

theorem closedRedTest_iff {R₀ : RuleList S α} {q : STerm S α} :
    closedRedTest R₀ q = true ↔ ClosedRed R₀.toRules q := by
  rw [closedRedTest, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none]
  refine and_congr_right fun _ => ⟨step?_eq_none, fun hn => ?_⟩
  cases h : step? R₀ q.2 with
  | none => rfl
  | some u => exact absurd (step?_sound h) (hn u)

/-- **The narrowable terms of a system, as a finite set**: `xNarrSet`'s twin. -/
def narrFinset (R₀ : RuleList S α) (Γ : XSystem S α ι) (i : ι) : Finset (STerm S α) :=
  ((xStList Γ i).filter fun q =>
    !decide (q ∈ normSubList Γ i) && !closedRedTest R₀ q).toFinset

theorem coe_narrFinset (R₀ : RuleList S α) (Γ : XSystem S α ι) (i : ι) :
    (narrFinset R₀ Γ i : Set (STerm S α)) = xNarrSet R₀.toRules Γ i := by
  ext q
  rw [narrFinset, Finset.mem_coe, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, mem_normSubList_iff,
    xNarrSet, Set.mem_sep_iff]
  constructor
  · rintro ⟨hst, hnorm, hcl⟩
    refine ⟨mem_xStList hst, hnorm, fun hc => ?_⟩
    rw [closedRedTest_iff.mpr hc] at hcl
    exact Bool.noConfusion hcl
  · rintro ⟨hst, hnorm, hcl⟩
    exact ⟨mem_xStList_of_mem_xSt hst, hnorm,
      Bool.eq_false_iff.mpr fun hc => hcl (closedRedTest_iff.mp hc)⟩

/-- **And its cardinality is the first component.** -/
theorem card_narrFinset (R₀ : RuleList S α) (Γ : XSystem S α ι) (i : ι) :
    (narrFinset R₀ Γ i).card = xNarr R₀.toRules Γ i := by
  rw [xNarr, ← coe_narrFinset, Set.ncard_coe_finset]

end NarrTest

end Compute
