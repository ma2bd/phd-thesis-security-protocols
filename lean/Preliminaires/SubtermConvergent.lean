import Preliminaires.Interreduction

/-!
# Subterm-convergent theories

§2.7 of the thesis: Definition 2.2 (the subterm property), Proposition 2.8 (the subterm
property implies termination) and the part of Proposition 2.9 that does not depend on
Proposition 2.7.

Proposition 2.8 is proved with the thesis' measure — the number of non-normal positions —
written here structurally, since the development has no positions.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {R : Rules S α}

/-- A term is closed when substitution does not change it. -/
def IsGround (t : Term S α) : Prop := ∀ σ : α → Term S α, t.subst σ = t

/-- **Definition 2.2.** Every right-hand side is a proper subterm of the corresponding
left-hand side, or a closed term in normal form. -/
def SubtermProperty (R : Rules S α) : Prop :=
  ∀ p ∈ R, IsProperSubterm p.2 p.1 ∨ (IsGround p.2 ∧ Normal (Step R) p.2)

/-- Subterm-convergent: convergent with the subterm property. -/
def SubtermConvergent (R : Rules S α) : Prop := Convergent (Step R) ∧ SubtermProperty R

/-! ## Normal terms have normal subterms -/

theorem Normal.of_isProperSubterm {a b : Term S α} (hb : Normal (Step R) b)
    (hsub : IsProperSubterm a b) : Normal (Step R) a := by
  intro u hu
  obtain ⟨t, ht⟩ := Step.of_isProperSubterm hsub hu
  exact hb t ht

/-! ## The measure: number of non-normal subterms -/

open Classical in
/-- The thesis' `μ`: the number of positions carrying a non-normal subterm. -/
noncomputable def mu (R : Rules S α) : Term S α → Nat
  | .var x => if Normal (Step R) (.var x) then 0 else 1
  | .app f ts => (if Normal (Step R) (.app f ts) then 0 else 1) + ∑ i, mu R (ts i)

open Classical in
@[simp] theorem mu_var (x : α) :
    mu R (.var x) = if Normal (Step R) (.var x : Term S α) then 0 else 1 := rfl

open Classical in
@[simp] theorem mu_app (f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    mu R (.app f ts) = (if Normal (Step R) (.app f ts) then 0 else 1) + ∑ i, mu R (ts i) := rfl

theorem mu_eq_zero_of_normal {t : Term S α} (h : Normal (Step R) t) : mu R t = 0 := by
  classical
  induction t with
  | var x => simp [h]
  | app f ts ih =>
    have hall : ∀ i, mu R (ts i) = 0 := fun i =>
      ih i (Normal.of_isProperSubterm h (IsProperSubterm.direct ts i))
    simp [h, hall]

theorem mu_pos_of_not_normal {t : Term S α} (h : ¬ Normal (Step R) t) : 0 < mu R t := by
  classical
  cases t with
  | var x => simp [h]
  | app f ts =>
    have hif : (if Normal (Step R) (Term.app f ts) then 0 else 1) = 1 := by simp [h]
    simp only [mu_app, hif]
    omega

theorem mu_le_of_isProperSubterm {a b : Term S α} (hsub : IsProperSubterm a b) :
    mu R a ≤ mu R b := by
  classical
  induction hsub with
  | @direct f ts i =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [mu_app]
    omega
  | @nested f ts i a _ ih =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [mu_app]
    omega

/-- A proper subterm of a reducible term has a strictly smaller measure: the root itself
contributes. -/
theorem mu_lt_of_isProperSubterm {a b : Term S α} (hsub : IsProperSubterm a b)
    (hb : ¬ Normal (Step R) b) : mu R a < mu R b := by
  classical
  cases hsub with
  | @direct f ts i =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hif : (if Normal (Step R) (Term.app f ts) then 0 else 1) = 1 := by simp [hb]
    simp only [mu_app, hif]
    omega
  | @nested f ts i a hi =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h1 : mu R a ≤ mu R (ts i) := mu_le_of_isProperSubterm hi
    have hif : (if Normal (Step R) (Term.app f ts) then 0 else 1) = 1 := by simp [hb]
    simp only [mu_app, hif]
    omega

theorem mu_lt_of_step (hsub : SubtermProperty R) {s t : Term S α} (h : Step R s t) :
    mu R t < mu R s := by
  classical
  induction h with
  | @rule l r σ hlr =>
    have hs : ¬ Normal (Step R) (l.subst σ) := fun hc => hc _ (Step.rule σ hlr)
    rcases hsub (l, r) hlr with hsubterm | ⟨hground, hnormal⟩
    · exact mu_lt_of_isProperSubterm (hsubterm.subst σ) hs
    · rw [hground σ, mu_eq_zero_of_normal hnormal]
      exact mu_pos_of_not_normal hs
  | @congr f ts us i hstep hj ih =>
    have hne : ¬ Normal (Step R) (Term.app f ts) := fun hc => hc _ (Step.congr i hstep hj)
    have hsum : ∑ j, mu R (us j) < ∑ j, mu R (ts j) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ih⟩
      by_cases hji : j = i
      · subst hji; exact le_of_lt ih
      · rw [hj j hji]
    have hif : (if Normal (Step R) (Term.app f ts) then 0 else 1) = 1 := by simp [hne]
    simp only [mu_app, hif]
    split <;> omega

/-- **Proposition 2.8.** A system with the subterm property terminates. -/
theorem terminating_of_subtermProperty (hsub : SubtermProperty R) : Terminating (Step R) :=
  Subrelation.wf (fun h => mu_lt_of_step hsub h) (InvImage.wf (mu R) wellFounded_lt)

/-- Consequently such a system is convergent as soon as it is locally confluent. -/
theorem convergent_of_locallyConfluent (hsub : SubtermProperty R)
    (hloc : LocallyConfluent (Step R)) : Convergent (Step R) :=
  ⟨terminating_of_subtermProperty hsub,
    newman (terminating_of_subtermProperty hsub) hloc⟩

/-! ## Proposition 2.9: interreduction preserves the subterm property -/

/-- The second description of `R'` in Proposition 2.9: a kept rule already has a normal
right-hand side, so normalising it changes nothing. -/
theorem normal_rhs_of_kept (hsub : SubtermProperty R) {l r : Term S α} (hmem : (l, r) ∈ R)
    (hkept : Normal (Step (R \ {(l, r)})) l) : Normal (Step R) r := by
  classical
  by_contra hnr
  obtain ⟨w, hw⟩ : ∃ w, Step R r w := by
    by_contra hcon
    exact hnr fun w hw => hcon ⟨w, hw⟩
  rcases hsub (l, r) hmem with hsubterm | ⟨_, hnormal⟩
  case inr => exact hnormal w hw
  -- `r` is a proper subterm of `l`, and it is reducible
  obtain ⟨l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hw
  have hlr₂ : (l₂, r₂) ≠ (l, r) := by
    intro heq
    -- `r` would contain an instance of `l`, which is impossible by size
    have hl : l₂ = l := congrArg Prod.fst heq
    obtain ⟨u, hu, σ, hσ⟩ := henc₂
    have h1 : l₂.size ≤ u.size := by rw [hσ]; exact Term.size_le_subst _ _
    have h2 : u.size ≤ r.size := by
      rcases hu with rfl | husub
      · exact le_rfl
      · exact le_of_lt (Term.size_lt_of_isProperSubterm husub)
    have h3 : r.size < l.size := Term.size_lt_of_isProperSubterm hsubterm
    rw [hl] at h1
    omega
  -- so `l` is reducible by another rule, contradicting the filter condition
  have hencl : Encompasses l l₂ :=
    Encompasses.trans ⟨r, Or.inr hsubterm, Term.var, (Term.subst_id r).symm⟩ henc₂
  obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
    (Step.of_mem (show (l₂, r₂) ∈ R \ {(l, r)} from ⟨hmem₂, hlr₂⟩))
  exact hkept w' hw'

/-- **Proposition 2.9** (the part not depending on Proposition 2.7): interreduction keeps
the subterm property, so a subterm-convergent system has a subterm-convergent, interreduced
presentation generating the same theory.

As for Proposition 2.6, this needs the `VariantFree` hypothesis that the thesis omits. -/
theorem subtermConvergent_thesisReduct {nf : Term S α → Term S α}
    (hsc : SubtermConvergent R) (hvf : VariantFree R)
    (hnf : ∀ t, NormalFormOf (Step R) t (nf t)) :
    SubtermConvergent (thesisReduct R nf) ∧ Interreduced (thesisReduct R nf) ∧
      ∀ s t : Term S α, Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  classical
  obtain ⟨hconv, hsub⟩ := hsc
  obtain ⟨hconv', hinter, hconvth⟩ := thesisReduct_correct hconv hvf hnf
  refine ⟨⟨hconv', ?_⟩, hinter, hconvth⟩
  rintro q ⟨p, hp, hkept, rfl⟩
  -- a kept rule is unchanged: its right-hand side is already normal
  have hnormal : Normal (Step R) p.2 := normal_rhs_of_kept hsub (by simpa using hp) hkept
  have hfix : nf p.2 = p.2 :=
    (hnormal.eq_of_reflTransGen (hnf p.2).1).symm
  rw [hfix]
  rcases hsub p (by simpa using hp) with hsubterm | ⟨hground, _⟩
  · exact Or.inl hsubterm
  · exact Or.inr ⟨hground, normal_reduct_of_normal hnf hnormal⟩

end Preliminaires
