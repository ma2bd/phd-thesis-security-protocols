import Tool.Sig
import Compute.Confluence
import Compute.LevelTest

/-!
# Confluence of the input's rules, decided

`Compute/Confluence.lean` leaves one thing to the signature: the **freshening**, a renaming of the
second rule's variables clear of the first's. A general variable supply has no canonical one; this
one does, the variables being `ℕ`, so the renaming is a shift and its undoing is a subtraction
(`PLAN-CH4.md`, findings 186–193).

With it, `Confluent (RuleList.toRules R₀)` — the hypothesis the tool's four verdicts carried from
the start — is a `Bool`.
-/

namespace Tool

open Preliminaires Specification Compute

/-- **The tool's fresh copy of a rule**: every variable shifted above those of the first rule, which
is what `Apart.avoid` asks, with subtraction undoing the shift. -/
def freshening : Freshening sig var where
  ren := fun _ _ l₁ _ _ x => x + ((l₁.varFinset.sup fun q => q.2) + 1)
  undo := fun _ _ l₁ _ _ x => x - ((l₁.varFinset.sup fun q => q.2) + 1)

/-- **And it is a usable one.** `undo` is `Nat.add_sub_cancel`; `avoid` is that a shifted variable
exceeds every variable of `l₁`, the shift being one more than their supremum. -/
theorem freshening_ok : (freshening : Freshening sig var).Ok := by
  intro τ ν l₁ l₂
  refine ⟨fun q _ => by simp [freshening], fun q _ hmem => ?_⟩
  simp only [freshening] at hmem
  have hle := Finset.le_sup (f := fun z : Sigma var => z.2) hmem
  simp only at hle
  omega

/-- **Confluence of the input's rules, decided**, after the subterm property — which is what makes
`normalise` available to the test in the first place, and which the tool decides separately
(`subtermPropertyTest`). The hypothesis is the *proposition* and not its test, so that the
statements carrying it can take either; two proofs of it give the same `Bool`. -/
def confluenceTest (R₀ : List (Rule sig var)) (hsub : SubtermProperty (RuleList.toRules R₀)) :
    Bool :=
  confluentTest R₀ hsub freshening

/-- **And a positive answer is confluence.** -/
theorem confluent_of_confluenceTest {R₀ : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules R₀)} (h : confluenceTest R₀ hsub = true) :
    Confluent (RuleList.toRules R₀) :=
  confluent_of_confluentTest freshening_ok h

/-- **And a negative answer is a refutation**: the rules are *not* confluent, which is what the
verdict reports. Completeness needs no `Freshening.Ok` — any renaming of the second rule gives a
genuine peak, and a confluent system joins it. -/
theorem not_confluent_of_confluenceTest {R₀ : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules R₀)} (h : confluenceTest R₀ hsub = false) :
    ¬ Confluent (RuleList.toRules R₀) :=
  not_confluent_of_confluentTest_eq_false h

/-- **So the test decides it.** -/
theorem confluenceTest_eq_true_iff {R₀ : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules R₀)} :
    confluenceTest R₀ hsub = true ↔ Confluent (RuleList.toRules R₀) :=
  confluentTest_eq_true_iff freshening_ok

/-! ## And §4.1's free-symbol condition, which is not an assumption

The chapter's standing convention asks that no symbol the rules mention be **free** for the theory
they generate (procedure.tex:77) — and asks it *without loss of generality*, "on peut supposer",
citing interreduction. `prop:symb_libres_syst_canoniques` is the reason: a canonical system contains
no free symbol. Both halves of canonical are decidable here, convergence by `confluenceTest` and
interreducedness by `interreducedTest`, so the condition the tool carried as `hRfree` is a
**consequence** of two tests rather than a hypothesis.
-/

/-- The variables are `ℕ` at every sort, which is what `prop:symb_libres_syst_canoniques`'s proof
needs. -/
instance : ∀ τ : sig.Srt, Infinite (var τ) := fun _ => inferInstanceAs (Infinite ℕ)

/-- **No symbol of the rules is free for the theory**, from the two tests. -/
theorem noFree_of_tests {R₀ : List (Rule sig var)}
    {hsub : SubtermProperty (RuleList.toRules R₀)}
    (hconf : confluenceTest R₀ hsub = true) (hint : interreducedTest R₀ = true) :
    ∀ p ∈ R₀, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem (RuleList.toRules R₀) f :=
  fun p hp => not_freeSem_of_tests freshening_ok hconf hint p (RuleList.mem_toRules.mpr hp)

/-- The two tests the rules must pass, as a message: what `verdict` reports when either fails. -/
def rulesReport (R₀ : List (Rule sig var)) : String :=
  if hsub : subtermPropertyTest R₀ = true then
    if confluenceTest R₀ (subtermProperty_of_test hsub) then "the rules are subterm-convergent"
    else "the rules have the subterm property but a critical pair of theirs does not join"
  else "the rules lack the subterm property"

end Tool
