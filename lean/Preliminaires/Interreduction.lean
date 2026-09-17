import Preliminaires.Size

/-!
# The corrected Proposition 2.6

The thesis claims that for a convergent `R`, the system

  `R' = { l → r↓ | (l → r) ∈ R and l is (R \ {l → r})-reduced }`

is convergent, interreduced, and generates the same equational theory.
`Preliminaires.Counterexample` shows this is false as stated: two rules whose left-hand
sides are variants remove each other. Adding `VariantFree R` repairs it, and this file
proves the repaired statement, `thesisReduct_correct`.

The proof is *not* the one in the thesis, which inducts on `→_R` from the term being
reduced and applies the induction hypothesis to `l[r'σ']_q`, not an `R`-successor of that
term. Here the induction is on `Term.measure` of the rule's left-hand side: every
`R`-reducible term is `R'`-reducible (`exists_step_reduct`), and the rest follows.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α} {nf : Normaliser S α}

/-! ## `R'`-steps are `R`-steps -/

/-- Each `R'`-step is a non-empty sequence of `R`-steps. -/
theorem stepReduct_transGen (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    {τ : S.Srt} {s t : Term S α τ} (h : Step (thesisReduct R nf) s t) :
    TransGen (Step R) s t := by
  induction h with
  | @rule υ l r σ hmem =>
    obtain ⟨⟨ν, pl, pr⟩, hp, _, heq⟩ := hmem
    injection heq with h1 h2
    subst h1
    have hpair := eq_of_heq h2
    have hl : l = pl := congrArg Prod.fst hpair
    have hr : r = nf _ pr := congrArg Prod.snd hpair
    have h1 : TransGen (Step R) pl pr := .single (Step.of_mem hp)
    have h3 := Step.transGen_subst (h1.trans_left (hnf _ pr).1) σ
    rw [hl, hr]
    exact h3
  | congr i _ hj ih => exact Step.transGen_congr i ih hj

theorem reflTransGen_of_reduct (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    {τ : S.Srt} {a b : Term S α τ} (h : ReflTransGen (Step (thesisReduct R nf)) a b) :
    ReflTransGen (Step R) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (stepReduct_transGen hnf hstep).to_reflTransGen

/-- Termination passes to sequences of steps. -/
theorem terminating_transGen {τ : S.Srt} {r : Term S α τ → Term S α τ → Prop}
    (h : ARS.Terminating r) : WellFounded fun b a => TransGen r a b := by
  refine Subrelation.wf (fun {a b} hab => ?_) (WellFounded.transGen h)
  exact Relation.transGen_swap.mpr hab

theorem reduct_terminating (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    (hterm : Terminating R) : Terminating (thesisReduct R nf) := fun τ =>
  Subrelation.wf (fun h => stepReduct_transGen hnf h) (terminating_transGen (hterm τ))

/-! ## Every `R`-reducible term is `R'`-reducible -/

theorem exists_step_of_rule [DecidableEq (Sigma α)] (hvf : VariantFree R) :
    ∀ (n : Nat) (υ : S.Srt) (l r : Term S α υ), l.measure = n →
      (⟨υ, l, r⟩ : Rule S α) ∈ R → ∀ (τ : S.Srt) (s : Term S α τ), Encompasses s l →
      ∃ u, Step (thesisReduct R nf) s u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro υ l r hn hmem τ s henc
    by_cases hnorm : Normal (R \ {(⟨υ, l, r⟩ : Rule S α)}) l
    · -- the rule survives interreduction, and applies wherever `l` matched
      refine Step.of_encompasses henc (Step.of_mem (p := ⟨υ, l, nf υ r⟩) ?_)
      exact ⟨⟨υ, l, r⟩, hmem, hnorm, rfl⟩
    · -- the rule is dropped: another rule reduces `l`, with a smaller left-hand side
      obtain ⟨w, hw⟩ : ∃ w, Step (R \ {(⟨υ, l, r⟩ : Rule S α)}) l w := by
        by_contra hcon
        exact hnorm fun w hw => hcon ⟨w, hw⟩
      obtain ⟨ν, l', r', hmem', henc'⟩ := Step.exists_rule hw
      have hne : (⟨ν, l', r'⟩ : Rule S α) ≠ ⟨υ, l, r⟩ := fun heq => hmem'.2 heq
      have hnv : ¬ IsVariant l l' := fun hvar =>
        hne (hvf ⟨υ, l, r⟩ hmem ⟨ν, l', r'⟩ hmem'.1 hvar).symm
      have hlt : l'.measure < n := hn ▸ Term.measure_lt_of_encompasses henc' hnv
      exact ih _ hlt ν l' r' rfl hmem'.1 τ s (henc.trans henc')

/-- **The key lemma.** Anything `R` can rewrite, `R'` can rewrite. -/
theorem exists_step_reduct (hvf : VariantFree R) {τ : S.Srt} {s t : Term S α τ}
    (h : Step R s t) : ∃ u, Step (thesisReduct R nf) s u := by
  classical
  obtain ⟨υ, l, r, hmem, henc⟩ := Step.exists_rule h
  exact exists_step_of_rule hvf _ υ l r rfl hmem τ s henc

/-! ## Normal forms -/

theorem normal_reduct_of_normal (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    {τ : S.Srt} {t : Term S α τ} (h : Normal R t) : Normal (thesisReduct R nf) t := by
  intro u hu
  obtain ⟨v, hv, _⟩ := TransGen.head'_iff.mp (stepReduct_transGen hnf hu)
  exact h v hv

theorem normal_of_normal_reduct (hvf : VariantFree R) {τ : S.Srt} {t : Term S α τ}
    (h : Normal (thesisReduct R nf) t) : Normal R t := by
  intro u hu
  obtain ⟨v, hv⟩ := exists_step_reduct (nf := nf) hvf hu
  exact h v hv

theorem nf_eq_of_reflTransGen (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    (hconf : Confluent R) {τ : S.Srt} {a b : Term S α τ}
    (h : ReflTransGen (Step R) a b) : nf τ a = nf τ b :=
  ARS.normalFormOf_unique (hconf τ) (hnf τ a) ⟨h.trans (hnf τ b).1, (hnf τ b).2⟩

/-- Every term reaches its `R`-normal form using only `R'`. -/
theorem reflTransGen_reduct_nf (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    (hvf : VariantFree R) (hconv : Convergent R) {τ : S.Srt} (t : Term S α τ) :
    ReflTransGen (Step (thesisReduct R nf)) t (nf τ t) := by
  refine WellFounded.induction
    (C := fun t => ReflTransGen (Step (thesisReduct R nf)) t (nf τ t))
    (terminating_transGen (hconv.1 τ)) t ?_
  clear t
  intro t ih
  by_cases hstep : ∃ u, Step R t u
  · obtain ⟨u0, hu0⟩ := hstep
    obtain ⟨u, hu⟩ := exists_step_reduct (nf := nf) hvf hu0
    have htg : TransGen (Step R) t u := stepReduct_transGen hnf hu
    have hrec := ih u htg
    have hnfeq : nf τ t = nf τ u := nf_eq_of_reflTransGen hnf hconv.2 htg.to_reflTransGen
    rw [hnfeq]
    exact (ReflTransGen.single hu).trans hrec
  · have hnorm : Normal R t := fun u hu => hstep ⟨u, hu⟩
    have heq : t = nf τ t := ARS.Normal.eq_of_reflTransGen hnorm (hnf τ t).1
    rw [← heq]

/-! ## Convergence, interreducedness, and the equational theory -/

theorem reduct_confluent (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    (hvf : VariantFree R) (hconv : Convergent R) : Confluent (thesisReduct R nf) := by
  intro τ a b c hab hac
  have hb : nf τ a = nf τ b :=
    nf_eq_of_reflTransGen hnf hconv.2 (reflTransGen_of_reduct hnf hab)
  have hc : nf τ a = nf τ c :=
    nf_eq_of_reflTransGen hnf hconv.2 (reflTransGen_of_reduct hnf hac)
  refine ⟨nf τ a, ?_, ?_⟩
  · rw [hb]; exact reflTransGen_reduct_nf hnf hvf hconv b
  · rw [hc]; exact reflTransGen_reduct_nf hnf hvf hconv c

theorem eqvGen_of_reflTransGen {τ : S.Srt} {r : Term S α τ → Term S α τ → Prop}
    {a b : Term S α τ} (h : ReflTransGen r a b) : EqvGen r a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

theorem conv_reduct_iff (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t))
    (hvf : VariantFree R) (hconv : Convergent R) {τ : S.Srt} (s t : Term S α τ) :
    Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      exact eqvGen_of_reflTransGen (stepReduct_transGen hnf hxy).to_reflTransGen
    | refl x => exact Relation.EqvGen.refl x
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    obtain ⟨c, hsc, htc⟩ := ARS.joinable_of_eqvGen (hconv.2 τ) h
    have h1 : nf τ s = nf τ c := nf_eq_of_reflTransGen hnf hconv.2 hsc
    have h2 : nf τ t = nf τ c := nf_eq_of_reflTransGen hnf hconv.2 htc
    have hs := eqvGen_of_reflTransGen (reflTransGen_reduct_nf hnf hvf hconv s)
    have ht := eqvGen_of_reflTransGen (reflTransGen_reduct_nf hnf hvf hconv t)
    rw [h1] at hs
    rw [h2] at ht
    exact Relation.EqvGen.trans _ _ _ hs (Relation.EqvGen.symm _ _ ht)

/-- Interreducedness needs no `VariantFree` hypothesis. -/
theorem reduct_interreduced (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t)) :
    Interreduced (thesisReduct R nf) := by
  rintro q ⟨p, hp, hpnorm, rfl⟩
  refine ⟨normal_reduct_of_normal hnf (hnf _ p.rhs).2, ?_⟩
  intro w hw
  obtain ⟨ν, l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hw
  obtain ⟨⟨p₂, hp₂, _, heq₂⟩, hne₂⟩ := hmem₂
  have hpne : p₂ ≠ p := by
    rintro rfl
    exact hne₂ heq₂
  obtain ⟨w', hw'⟩ : ∃ w', Step (R \ {p}) p.lhs w' := by
    have hmem : p₂ ∈ R \ {p} := ⟨hp₂, hpne⟩
    refine Step.of_encompasses ?_ (Step.of_mem hmem)
    have hl₂ : (⟨ν, l₂, r₂⟩ : Rule S α) = ⟨p₂.sort, p₂.lhs, nf p₂.sort p₂.rhs⟩ := heq₂
    injection hl₂ with e1 e2
    subst e1
    have hpair := eq_of_heq e2
    rw [Prod.mk.injEq] at hpair
    rw [← hpair.1] at *
    exact henc₂
  exact hpnorm w' hw'

/-- **Corrected Proposition 2.6.** For a convergent `R` in which no two distinct rules have
left-hand sides that are variants, the interreduction `R'` is convergent, interreduced, and
generates the same equational theory. -/
theorem thesisReduct_correct (hconv : Convergent R) (hvf : VariantFree R)
    (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t)) :
    Convergent (thesisReduct R nf) ∧ Interreduced (thesisReduct R nf) ∧
      ∀ (τ : S.Srt) (s t : Term S α τ), Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  classical
  exact ⟨⟨reduct_terminating hnf hconv.1, reduct_confluent hnf hvf hconv⟩,
    reduct_interreduced hnf, fun _ => conv_reduct_iff hnf hvf hconv⟩

end Preliminaires
