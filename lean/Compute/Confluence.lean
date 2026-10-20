import Compute.Rewrite
import Compute.Unify
import Preliminaires.Overlap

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

end Test

end Compute
