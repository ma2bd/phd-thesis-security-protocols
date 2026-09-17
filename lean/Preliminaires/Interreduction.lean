import Preliminaires.Size

/-!
# The corrected Proposition 2.6

The thesis claims that for a convergent `R`, the system

  `R' = { l → r↓ | (l → r) ∈ R and l is (R \ {l → r})-reduced }`

is convergent, interreduced, and generates the same equational theory.
`Preliminaires.Counterexample` shows this is false as stated: two rules whose left-hand
sides are variants remove each other. Adding `VariantFree R` repairs it, and this file
proves the repaired statement, `thesisReduct_correct`.

The proof is *not* the one in the thesis. The thesis argues by induction on `→_R` from the
term being reduced, and applies the induction hypothesis to `l[r'σ']_q`, which is not an
`R`-successor of that term. Here the induction is on the measure of `Term.measure` of the
left-hand side, i.e. on strict encompassment: every `R`-reducible term is `R'`-reducible
(`exists_step_reduct`), and everything else follows.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {R : Rules S α} {nf : Term S α → Term S α}

/-! ## `R'`-steps are `R`-steps -/

/-- Each `R'`-step is a non-empty sequence of `R`-steps. -/
theorem stepReduct_transGen (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) {s t : Term S α}
    (h : Step (thesisReduct R nf) s t) : TransGen (Step R) s t := by
  induction h with
  | @rule l r σ hmem =>
    obtain ⟨p, hp, _, heq⟩ := hmem
    rw [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h1 : TransGen (Step R) p.1 p.2 := .single (Step.of_mem (by simpa using hp))
    exact Step.transGen_subst (h1.trans_left (hnf p.2).1) σ
  | @congr f ts us i _ hj ih => exact Step.transGen_congr i ih hj

theorem reflTransGen_of_reduct (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) {a b : Term S α}
    (h : ReflTransGen (Step (thesisReduct R nf)) a b) : ReflTransGen (Step R) a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.trans (stepReduct_transGen hnf hstep).to_reflTransGen

/-- Termination passes to sequences of steps. -/
theorem terminating_transGen {r : Term S α → Term S α → Prop} (h : Terminating r) :
    WellFounded fun b a => TransGen r a b := by
  refine Subrelation.wf (fun {a b} hab => ?_) (WellFounded.transGen h)
  exact Relation.transGen_swap.mpr hab

theorem reduct_terminating (hnf : ∀ t, NormalFormOf (Step R) t (nf t))
    (hterm : Terminating (Step R)) : Terminating (Step (thesisReduct R nf)) :=
  Subrelation.wf (fun h => stepReduct_transGen hnf h) (terminating_transGen hterm)

/-! ## Every `R`-reducible term is `R'`-reducible

This is where `VariantFree` is used, and where the thesis' induction is replaced by
induction on `Term.measure` of the rule's left-hand side. -/

theorem exists_step_of_rule [DecidableEq α] (hvf : VariantFree R) :
    ∀ (n : Nat) (l r : Term S α), l.measure = n → (l, r) ∈ R →
      ∀ s : Term S α, Encompasses s l → ∃ u, Step (thesisReduct R nf) s u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l r hn hmem s henc
    by_cases hnorm : Normal (Step (R \ {(l, r)})) l
    · -- the rule survives interreduction, and applies wherever `l` matched
      exact Step.of_encompasses henc
        (Step.of_mem (show (l, nf r) ∈ thesisReduct R nf from ⟨(l, r), hmem, hnorm, rfl⟩))
    · -- the rule is dropped: another rule reduces `l`, and its left-hand side is smaller
      obtain ⟨w, hw⟩ : ∃ w, Step (R \ {(l, r)}) l w := by
        by_contra hcon
        exact hnorm fun w hw => hcon ⟨w, hw⟩
      obtain ⟨l', r', hmem', henc'⟩ := Step.exists_rule hw
      have hne : (l', r') ≠ (l, r) := fun heq => hmem'.2 heq
      have hnv : ¬ IsVariant l l' := fun hvar =>
        hne (hvf (l, r) hmem (l', r') hmem'.1 hvar).symm
      have hlt : l'.measure < n := hn ▸ Term.measure_lt_of_encompasses henc' hnv
      exact ih _ hlt l' r' rfl hmem'.1 s (henc.trans henc')

/-- **The key lemma.** Anything `R` can rewrite, `R'` can rewrite. -/
theorem exists_step_reduct (hvf : VariantFree R) {s t : Term S α}
    (h : Step R s t) : ∃ u, Step (thesisReduct R nf) s u := by
  classical
  obtain ⟨l, r, hmem, henc⟩ := Step.exists_rule h
  exact exists_step_of_rule hvf _ l r rfl hmem s henc

/-! ## Normal forms -/

theorem normal_reduct_of_normal (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) {t : Term S α}
    (h : Normal (Step R) t) : Normal (Step (thesisReduct R nf)) t := by
  intro u hu
  obtain ⟨v, hv, _⟩ := TransGen.head'_iff.mp (stepReduct_transGen hnf hu)
  exact h v hv

theorem normal_of_normal_reduct (hvf : VariantFree R) {t : Term S α}
    (h : Normal (Step (thesisReduct R nf)) t) : Normal (Step R) t := by
  classical
  intro u hu
  obtain ⟨v, hv⟩ := exists_step_reduct (nf := nf) hvf hu
  exact h v hv

theorem nf_eq_of_reflTransGen (hnf : ∀ t, NormalFormOf (Step R) t (nf t))
    (hconf : Confluent (Step R)) {a b : Term S α} (h : ReflTransGen (Step R) a b) :
    nf a = nf b :=
  normalFormOf_unique hconf (hnf a) ⟨h.trans (hnf b).1, (hnf b).2⟩

/-- Every term reaches its `R`-normal form using only `R'`. -/
theorem reflTransGen_reduct_nf (hnf : ∀ t, NormalFormOf (Step R) t (nf t))
    (hvf : VariantFree R) (hconv : Convergent (Step R)) (t : Term S α) :
    ReflTransGen (Step (thesisReduct R nf)) t (nf t) := by
  classical
  refine WellFounded.induction
    (C := fun t => ReflTransGen (Step (thesisReduct R nf)) t (nf t))
    (terminating_transGen hconv.1) t ?_
  clear t
  intro t ih
  by_cases hstep : ∃ u, Step R t u
  · obtain ⟨u0, hu0⟩ := hstep
    obtain ⟨u, hu⟩ := exists_step_reduct (nf := nf) hvf hu0
    have htg : TransGen (Step R) t u := stepReduct_transGen hnf hu
    have hrec := ih u htg
    have hnfeq : nf t = nf u := nf_eq_of_reflTransGen hnf hconv.2 htg.to_reflTransGen
    rw [hnfeq]
    exact (ReflTransGen.single hu).trans hrec
  · have hnorm : Normal (Step R) t := fun u hu => hstep ⟨u, hu⟩
    have heq : t = nf t := hnorm.eq_of_reflTransGen (hnf t).1
    rw [← heq]

/-! ## Convergence, interreducedness, and the equational theory -/

theorem reduct_confluent (hnf : ∀ t, NormalFormOf (Step R) t (nf t))
    (hvf : VariantFree R) (hconv : Convergent (Step R)) :
    Confluent (Step (thesisReduct R nf)) := by
  intro a b c hab hac
  have hb : nf a = nf b := nf_eq_of_reflTransGen hnf hconv.2 (reflTransGen_of_reduct hnf hab)
  have hc : nf a = nf c := nf_eq_of_reflTransGen hnf hconv.2 (reflTransGen_of_reduct hnf hac)
  refine ⟨nf a, ?_, ?_⟩
  · rw [hb]; exact reflTransGen_reduct_nf hnf hvf hconv b
  · rw [hc]; exact reflTransGen_reduct_nf hnf hvf hconv c

theorem eqvGen_of_reflTransGen {r : Term S α → Term S α → Prop} {a b : Term S α}
    (h : ReflTransGen r a b) : EqvGen r a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

theorem conv_reduct_iff (hnf : ∀ t, NormalFormOf (Step R) t (nf t))
    (hvf : VariantFree R) (hconv : Convergent (Step R)) (s t : Term S α) :
    Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  constructor
  · intro h
    induction h with
    | rel x y hxy =>
      exact eqvGen_of_reflTransGen (stepReduct_transGen hnf hxy).to_reflTransGen
    | refl x => exact Relation.EqvGen.refl x
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    obtain ⟨c, hsc, htc⟩ := joinable_of_eqvGen hconv.2 h
    have h1 : nf s = nf c := nf_eq_of_reflTransGen hnf hconv.2 hsc
    have h2 : nf t = nf c := nf_eq_of_reflTransGen hnf hconv.2 htc
    have hs := eqvGen_of_reflTransGen (reflTransGen_reduct_nf hnf hvf hconv s)
    have ht := eqvGen_of_reflTransGen (reflTransGen_reduct_nf hnf hvf hconv t)
    rw [h1] at hs
    rw [h2] at ht
    exact Relation.EqvGen.trans _ _ _ hs (Relation.EqvGen.symm _ _ ht)

/-- Interreducedness needs no `VariantFree` hypothesis. -/
theorem reduct_interreduced (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) :
    Interreduced (thesisReduct R nf) := by
  rintro q ⟨p, hp, hpnorm, rfl⟩
  refine ⟨normal_reduct_of_normal hnf (hnf p.2).2, ?_⟩
  intro w hw
  obtain ⟨l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hw
  obtain ⟨⟨p₂, hp₂, _, heq₂⟩, hne₂⟩ := hmem₂
  have hl₂ : l₂ = p₂.1 := congrArg Prod.fst heq₂
  have hpne : p₂ ≠ p := by
    rintro rfl
    exact hne₂ heq₂
  obtain ⟨w', hw'⟩ : ∃ w', Step (R \ {p}) p.1 w' := by
    have hmem : (p₂.1, p₂.2) ∈ R \ {p} := by
      rw [Prod.mk.eta]
      exact ⟨hp₂, hpne⟩
    exact Step.of_encompasses (hl₂ ▸ henc₂) (Step.of_mem hmem)
  exact hpnorm w' hw'

/-- **Corrected Proposition 2.6.** For a convergent `R` in which no two distinct rules have
left-hand sides that are variants, the interreduction `R'` is convergent, interreduced, and
generates the same equational theory. -/
theorem thesisReduct_correct (hconv : Convergent (Step R)) (hvf : VariantFree R)
    (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) :
    Convergent (Step (thesisReduct R nf)) ∧ Interreduced (thesisReduct R nf) ∧
      ∀ s t : Term S α, Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  classical
  exact ⟨⟨reduct_terminating hnf hconv.1, reduct_confluent hnf hvf hconv⟩,
    reduct_interreduced hnf, conv_reduct_iff hnf hvf hconv⟩

end Preliminaires
