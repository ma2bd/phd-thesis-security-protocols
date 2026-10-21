import Compute.Rewrite
import Compute.Unify
import Preliminaires.Overlap
import Preliminaires.NoFreeSymbols

/-!
# Confluence, decided

Stage D of `PLAN-CH4.md`'s findings 186–192, and the last one: the computation. The mathematics is
`Preliminaires/Overlap.lean`'s

    confluent_of_overlapJoinable :
      SubtermProperty R → fr.Ok → OverlapJoinable R fr → Confluent R

whose hypothesis asks, for every ordered pair of rules, every proper overlap position of the first's
left-hand side, and the fresh copy the freshening chooses, that the critical pair join at the mgu of
the overlap. At a rule **list** those are finitely many, so the condition is a `Bool`.

`confluentTest` is that `Bool`: three nested `List.all`s over the rules, the positions
(`properCtxs`) and the rules again, and at each overlap one `unify` and a comparison of two normal
forms. `unify` failing means there is no critical pair there, and the test passes the position
vacuously — which is the common case, and the only one the tool's own examples reach.

**Why normal forms and not `convDec`.** `convDec` decides convertibility by comparing normal forms,
and `convDec_eq_true` asks `Confluent R.toRules`: using it here would be circular. It is not
needed. Only one direction is wanted — equal normal forms give a **common reduct** — and that holds
with no confluence at all, `normalise` reaching a normal form of its argument by
`normalise_normalFormOf`. Where the test answers `false` nothing is claimed; the test is sound and
this file does not prove it complete, although the mathematics for that is in place (finding 189's
`confluent_iff_criticalPairsJoinable` plus the uniqueness of normal forms that confluence gives).

**What the test does not choose** is the freshening: a renaming of the second rule's variables clear
of the first's, which `Preliminaires.Freshening` carries and `Freshening.Ok` certifies, is a
parameter here as it is there. A general variable supply has no canonical one — the obligation
belongs to the signature, and at the tool's it is a shift above every variable of the first rule.
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

section Test

variable [DecidableEq S.Srt] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- **One overlap, at matching sorts**: unify the first rule's subterm against the second's
left-hand side renamed apart, and compare the critical pair's normal forms. A clash means there is
no critical pair here. -/
def overlapAt (R : RuleList S α) (hsub : SubtermProperty R.toRules) (fr : Freshening S α)
    {τ ν : S.Srt} (l₁ r₁ : Term S α τ) (l₂ r₂ : Term S α ν) (D : Ctx1 S α ν τ)
    (p : Term S α ν) : Bool :=
  let ρ := renSubst (fr.ren τ ν l₁ l₂)
  match unify [(⟨ν, p, l₂.subst ρ⟩ : Rule S α)] [] with
  | .fail => true
  | .success a =>
    let μ := Assoc.toSubst a
    decide (normalise R hsub (r₁.subst μ) = normalise R hsub ((D.fill (r₂.subst ρ)).subst μ))

/-- And at a rule and a position whose sorts may not match, where there is no overlap to test. -/
def overlapOk (R : RuleList S α) (hsub : SubtermProperty R.toRules) (fr : Freshening S α)
    {τ : S.Srt} (l₁ r₁ : Term S α τ) (p₂ : Rule S α)
    (q : (ν : S.Srt) × Ctx1 S α ν τ × Term S α ν) : Bool :=
  if h : p₂.1 = q.1 then
    overlapAt R hsub fr l₁ r₁ (cast (congrArg (Term S α) h) p₂.2.1)
      (cast (congrArg (Term S α) h) p₂.2.2) q.2.1 q.2.2
  else true

/-- At matching sorts the cast disappears, and this is the only form the proof needs. -/
@[simp] theorem overlapOk_mk {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} {τ ν : S.Srt} (l₁ r₁ : Term S α τ) (l₂ r₂ : Term S α ν)
    (D : Ctx1 S α ν τ) (p : Term S α ν) :
    overlapOk R hsub fr l₁ r₁ (⟨ν, l₂, r₂⟩ : Rule S α) ⟨ν, D, p⟩
      = overlapAt R hsub fr l₁ r₁ l₂ r₂ D p := by
  simp [overlapOk]

/-- **The test**: every ordered pair of rules, at every proper overlap position of the first's
left-hand side. -/
def confluentTest (R : RuleList S α) (hsub : SubtermProperty R.toRules)
    (fr : Freshening S α) : Bool :=
  R.all fun p₁ => (properCtxs p₁.2.1).all fun q =>
    R.all fun p₂ => overlapOk R hsub fr p₁.2.1 p₁.2.2 p₂ q

/-! ## Soundness -/

/-- **Equal normal forms are a common reduct**, which is all the test needs and which asks nothing
of the system beyond the subterm property `normalise` already has. -/
theorem joinable_of_normalise_eq {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {τ : S.Srt} {u v : Term S α τ} (h : normalise R hsub u = normalise R hsub v) :
    ARS.Joinable (Step R.toRules) u v :=
  ⟨normalise R hsub u, (normalise_normalFormOf hsub u).1,
    h ▸ (normalise_normalFormOf hsub v).1⟩

/-- **One overlap passing the test is a joinable critical pair**, at whatever mgu the caller has:
`unify`'s answer is *an* mgu (`unify_mgu`), and `Joinable.of_mgu` carries joinability from it to any
unifier — the caller's mgu being one. A clash cannot happen when the caller has an mgu, that mgu
unifying (`unify_fail`). -/
theorem joinable_of_overlapAt {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} {τ ν : S.Srt} {l₁ r₁ : Term S α τ} {l₂ r₂ : Term S α ν}
    {D : Ctx1 S α ν τ} {p : Term S α ν} (h : overlapAt R hsub fr l₁ r₁ l₂ r₂ D p = true)
    {μ : Subst S α α} (hmgu : Mgu μ [(⟨ν, p, l₂.subst (renSubst (fr.ren τ ν l₁ l₂))⟩ : Rule S α)]) :
    ARS.Joinable (Step R.toRules) (r₁.subst μ)
      ((D.fill (r₂.subst (renSubst (fr.ren τ ν l₁ l₂)))).subst μ) := by
  rw [overlapAt] at h
  cases ha : unify [(⟨ν, p, l₂.subst (renSubst (fr.ren τ ν l₁ l₂))⟩ : Rule S α)] [] with
  | fail =>
    exact absurd ⟨hmgu.unifies, solves_nil _⟩ (unify_fail _ _ ha μ)
  | success a =>
    rw [ha] at h
    refine Joinable.of_mgu (unify_mgu ha) (joinable_of_normalise_eq (by simpa using h)) ?_
    exact hmgu.unifies _ List.mem_cons_self

/-- **And the test is the condition.** -/
theorem overlapJoinable_of_confluentTest {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} (h : confluentTest R hsub fr = true) :
    OverlapJoinable R.toRules fr := by
  intro ν τ D p l₁ r₁ l₂ r₂ μ hR₁ hR₂ hmem hmgu
  rw [confluentTest, List.all_eq_true] at h
  have h₁ := List.all_eq_true.mp (h _ (RuleList.mem_toRules.mp hR₁)) _ hmem
  have h₂ := List.all_eq_true.mp h₁ _ (RuleList.mem_toRules.mp hR₂)
  rw [overlapOk_mk] at h₂
  exact joinable_of_overlapAt h₂ hmgu

/-- **Confluence, decided** — the one hypothesis of the tool's verdicts that was decidable in
principle and not decided (finding 186), now a `Bool`. -/
theorem confluent_of_confluentTest {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} (hfr : fr.Ok) (h : confluentTest R hsub fr = true) :
    Confluent R.toRules :=
  confluent_of_overlapJoinable hsub hfr (overlapJoinable_of_confluentTest h)

/-! ## Completeness

The test is **exact**, not merely sound, and that is what lets a negative answer be reported as
non-confluence rather than as "the comparison failed". A critical peak is a peak of `Step R`: the
renamed second rule belongs to `renClosure R`, which rewrites exactly as `R` does
(`step_renClosure_iff`), so confluence joins the peak — and a terminating confluent system has
*unique* normal forms, which is what the test compares (`conv_iff_normalise_eq`). Note that
`convDec` is still not used; what is used is its correctness theorem's ingredient, under the
confluence that is the hypothesis here rather than the conclusion.
-/

/-- **A confluent system passes the test.** -/
theorem confluentTest_eq_true_of_confluent {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} (hconf : Confluent R.toRules) : confluentTest R hsub fr = true := by
  rw [confluentTest, List.all_eq_true]
  intro p₁ hp₁
  rw [List.all_eq_true]
  intro q hq
  rw [List.all_eq_true]
  intro p₂ hp₂
  obtain ⟨τ, l₁, r₁⟩ := p₁
  obtain ⟨ν', l₂, r₂⟩ := p₂
  obtain ⟨ν, D, p⟩ := q
  dsimp only at hq ⊢
  by_cases hν : ν' = ν
  · subst hν
    rw [overlapOk_mk, overlapAt]
    cases ha : unify
        [(⟨ν', p, l₂.subst (renSubst (fr.ren τ ν' l₁ l₂))⟩ : Rule S α)] [] with
    | fail => rfl
    | success a =>
      rw [decide_eq_true_eq]
      -- the critical peak's two sides are one step from `l₁μ`, over the closure and so over `R`
      set μ := Assoc.toSubst a with hμ
      have hpμ :
          p.subst μ = (l₂.subst (renSubst (fr.ren τ ν' l₁ l₂))).subst μ :=
        (unify_mgu ha).unifies _ List.mem_cons_self
      have hR₁ : (⟨τ, l₁, r₁⟩ : Rule S α) ∈ renClosure R.toRules :=
        subset_renClosure hp₁
      have hR₂ : (⟨ν', l₂.subst (renSubst (fr.ren τ ν' l₁ l₂)),
          r₂.subst (renSubst (fr.ren τ ν' l₁ l₂))⟩ : Rule S α) ∈ renClosure R.toRules :=
        mem_renClosure_subst (subset_renClosure hp₂) (isRen_renSubst _)
      obtain ⟨h₁, h₂⟩ :=
        Joinable.criticalPeak D hR₁ hR₂ (fill_of_mem_properCtxs l₁ hq).1 hpμ
      rw [step_renClosure_iff] at h₁ h₂
      obtain ⟨w, hw₁, hw₂⟩ := hconf τ _ _ _ (.single h₁) (.single h₂)
      rw [← Ctx1.fill_subst] at hw₂
      refine (conv_iff_normalise_eq hsub hconf _ _).mp ?_
      exact Relation.EqvGen.trans _ _ _ (ARS.eqvGen_of_reflTransGen hw₁)
        (Relation.EqvGen.symm _ _ (ARS.eqvGen_of_reflTransGen hw₂))
  · simp [overlapOk, hν]

/-- **So the test decides confluence**, after the subterm property. -/
theorem confluentTest_eq_true_iff {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} (hfr : fr.Ok) :
    confluentTest R hsub fr = true ↔ Confluent R.toRules :=
  ⟨confluent_of_confluentTest hfr, confluentTest_eq_true_of_confluent⟩

/-- **And a negative answer is a refutation** — which needs no `Freshening.Ok`, completeness being
the direction that does not use it: *any* renaming of the second rule gives a genuine peak. -/
theorem not_confluent_of_confluentTest_eq_false {R : RuleList S α}
    {hsub : SubtermProperty R.toRules} {fr : Freshening S α}
    (h : confluentTest R hsub fr = false) : ¬ Confluent R.toRules := by
  intro hconf
  rw [confluentTest_eq_true_of_confluent hconf] at h
  exact absurd h (by simp)

/-! ## Interreducedness, and the whole of §4.1's convention on `ℛ`

§4.1 asks one more thing of the rules, and the thesis asks it *without loss of generality*: that no
symbol they mention be **free** for the theory they generate (procedure.tex:77, citing
interreduction). `prop:symb_libres_syst_canoniques` is why — a *canonical* system, convergent and
interreduced, contains no free symbol (`Preliminaires.not_freeSem_of_canonical`) — and both halves
of canonical are now decidable: convergence by `confluentTest` above with the subterm property, and
interreducedness by `def:interreduced` read as a check, every right-hand side normal and no
left-hand side reducible by the **other** rules.

The second is where the rule list's duplicates matter: `R \ {p}` removes *every* copy of `p`, so the
list to normalise against is `R.filter (· ≠ p)` and not `R.erase p`, which drops one.
-/

/-- **`def:interreduced`, as a check.** -/
def interreducedTest (R : RuleList S α) : Bool :=
  R.all fun p =>
    (step? R p.rhs).isNone && (step? (R.filter fun q => decide (q ≠ p)) p.lhs).isNone

/-- Filtering a rule out of the list is removing it from the set. -/
theorem toRules_filter_ne (R : RuleList S α) (p : Rule S α) :
    RuleList.toRules (R.filter fun q => decide (q ≠ p)) = R.toRules \ {p} := by
  ext q
  simp [RuleList.toRules, List.mem_filter]

/-- **And the check is right.** -/
theorem interreduced_of_test {R : RuleList S α} (h : interreducedTest R = true) :
    Interreduced R.toRules := by
  intro p hp
  have h := List.all_eq_true.mp h p (RuleList.mem_toRules.mp hp)
  rw [Bool.and_eq_true] at h
  refine ⟨step?_eq_none (Option.isNone_iff_eq_none.mp h.1), ?_⟩
  have h₂ := step?_eq_none (Option.isNone_iff_eq_none.mp h.2)
  rwa [toRules_filter_ne] at h₂

/-- **A canonical system, decided**: convergence from the subterm property and `confluentTest`,
interreducedness from `interreducedTest`. -/
theorem canonical_of_tests {R : RuleList S α} {hsub : SubtermProperty R.toRules}
    {fr : Freshening S α} (hfr : fr.Ok) (hconf : confluentTest R hsub fr = true)
    (hint : interreducedTest R = true) : Canonical R.toRules :=
  ⟨⟨terminating_of_subtermProperty hsub, confluent_of_confluentTest hfr hconf⟩,
    interreduced_of_test hint⟩

/-- **So §4.1's free-symbol condition is decided too** — it is not an assumption but a consequence
of being canonical, which is what the thesis' "on peut supposer" meant. -/
theorem not_freeSem_of_tests [∀ τ, Infinite (α τ)] {R : RuleList S α}
    {hsub : SubtermProperty R.toRules} {fr : Freshening S α} (hfr : fr.Ok)
    (hconf : confluentTest R hsub fr = true) (hint : interreducedTest R = true) :
    ∀ p ∈ R.toRules, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem R.toRules f :=
  not_freeSem_of_canonical (canonical_of_tests hfr hconf hint)

end Test

end Compute
