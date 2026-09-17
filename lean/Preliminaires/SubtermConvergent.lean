import Preliminaires.Interreduction

/-!
# Subterm-convergent theories

§2.7 of the thesis: Definition 2.2 (the subterm property), Proposition 2.8 (the subterm
property implies termination) and the part of Proposition 2.9 that does not depend on
Proposition 2.7.

Proposition 2.8 uses the thesis' measure — the number of non-normal positions — written
structurally, since the development has no positions.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-- A term is closed when substitution does not change it. -/
def IsGround {τ : S.Srt} (t : Term S α τ) : Prop := ∀ σ : Subst S α α, t.subst σ = t

/-- **Definition 2.2.** Every right-hand side is a proper subterm of the corresponding
left-hand side, or a closed term in normal form. -/
def SubtermProperty (R : Rules S α) : Prop :=
  ∀ p ∈ R, IsProperSubterm p.rhs p.lhs ∨ (IsGround p.rhs ∧ Normal R p.rhs)

/-- Subterm-convergent: convergent with the subterm property. -/
def SubtermConvergent (R : Rules S α) : Prop := Convergent R ∧ SubtermProperty R

/-! ## Normal terms have normal subterms -/

theorem Normal.of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (hb : Normal R b) (hsub : IsProperSubterm a b) : Normal R a := by
  intro u hu
  obtain ⟨t, ht⟩ := Step.of_isProperSubterm hsub hu
  exact hb t ht

/-! ## The measure: number of non-normal subterms -/

open Classical in
/-- The thesis' `μ`: the number of positions carrying a non-normal subterm. -/
noncomputable def mu (R : Rules S α) : ∀ {τ : S.Srt}, Term S α τ → Nat
  | _, .var x => if Normal R (.var x) then 0 else 1
  | _, .app f hf ts => (if Normal R (.app f hf ts) then 0 else 1) + ∑ i, mu R (ts i)

open Classical in
@[simp] theorem mu_var {τ : S.Srt} (x : α τ) :
    mu R (.var x) = if Normal R (.var x : Term S α τ) then 0 else 1 := rfl

open Classical in
@[simp] theorem mu_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    mu R (.app f hf ts) = (if Normal R (.app f hf ts) then 0 else 1) + ∑ i, mu R (ts i) :=
  rfl

theorem mu_eq_zero_of_normal {τ : S.Srt} {t : Term S α τ} (h : Normal R t) :
    mu R t = 0 := by
  classical
  induction t with
  | var x => simp [h]
  | app f hf ts ih =>
    have hall : ∀ i, mu R (ts i) = 0 := fun i =>
      ih i (Normal.of_isProperSubterm h (IsProperSubterm.direct hf ts i))
    simp [h, hall]

theorem mu_pos_of_not_normal {τ : S.Srt} {t : Term S α τ} (h : ¬ Normal R t) :
    0 < mu R t := by
  classical
  cases t with
  | var x => simp [h]
  | app f hf ts =>
    have hif : (if Normal R (Term.app f hf ts) then 0 else 1) = 1 := by simp [h]
    simp only [mu_app, hif]
    omega

theorem mu_le_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (hsub : IsProperSubterm a b) : mu R a ≤ mu R b := by
  classical
  induction hsub with
  | @direct τ' f hf ts i =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [mu_app]
    omega
  | @nested τ' f hf ts i υ a _ ih =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    simp only [mu_app]
    omega

/-- A proper subterm of a reducible term has a strictly smaller measure. -/
theorem mu_lt_of_isProperSubterm {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (hsub : IsProperSubterm a b) (hb : ¬ Normal R b) : mu R a < mu R b := by
  classical
  cases hsub with
  | @direct τ' f hf ts i =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hif : (if Normal R (Term.app f hf ts) then 0 else 1) = 1 := by simp [hb]
    simp only [mu_app, hif]
    omega
  | @nested τ' f hf ts i υ a hi =>
    have hle : mu R (ts i) ≤ ∑ j, mu R (ts j) :=
      Finset.single_le_sum (f := fun j => mu R (ts j)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h1 : mu R a ≤ mu R (ts i) := mu_le_of_isProperSubterm hi
    have hif : (if Normal R (Term.app f hf ts) then 0 else 1) = 1 := by simp [hb]
    simp only [mu_app, hif]
    omega

theorem mu_lt_of_step (hsub : SubtermProperty R) {τ : S.Srt} {s t : Term S α τ}
    (h : Step R s t) : mu R t < mu R s := by
  classical
  induction h with
  | @rule υ l r σ hlr =>
    have hs : ¬ Normal R (l.subst σ) := fun hc => hc _ (Step.rule σ hlr)
    rcases hsub ⟨υ, l, r⟩ hlr with hsubterm | ⟨hground, hnormal⟩
    · exact mu_lt_of_isProperSubterm (hsubterm.subst σ) hs
    · rw [hground σ, mu_eq_zero_of_normal hnormal]
      exact mu_pos_of_not_normal hs
  | @congr υ f hf ts us i hstep hj ih =>
    have hne : ¬ Normal R (Term.app f hf ts) := fun hc => hc _ (Step.congr i hstep hj)
    have hsum : ∑ j, mu R (us j) < ∑ j, mu R (ts j) := by
      refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ih⟩
      by_cases hji : j = i
      · subst hji; exact le_of_lt ih
      · rw [hj j hji]
    have hif : (if Normal R (Term.app f hf ts) then 0 else 1) = 1 := by simp [hne]
    simp only [mu_app, hif]
    split <;> omega

/-- **Proposition 2.8.** A system with the subterm property terminates. -/
theorem terminating_of_subtermProperty (hsub : SubtermProperty R) : Terminating R :=
  fun _ => Subrelation.wf (fun h => mu_lt_of_step hsub h) (InvImage.wf (mu R) wellFounded_lt)

/-- Consequently such a system is convergent as soon as it is locally confluent. -/
theorem convergent_of_locallyConfluent (hsub : SubtermProperty R)
    (hloc : LocallyConfluent R) : Convergent R :=
  ⟨terminating_of_subtermProperty hsub,
    newman (terminating_of_subtermProperty hsub) hloc⟩

/-! ## Proposition 2.9: interreduction preserves the subterm property -/

/-- A kept rule already has a normal right-hand side, so normalising it changes nothing. -/
theorem normal_rhs_of_kept (hsub : SubtermProperty R) {υ : S.Srt} {l r : Term S α υ}
    (hmem : (⟨υ, l, r⟩ : Rule S α) ∈ R)
    (hkept : Normal (R \ {(⟨υ, l, r⟩ : Rule S α)}) l) : Normal R r := by
  classical
  by_contra hnr
  obtain ⟨w, hw⟩ : ∃ w, Step R r w := by
    by_contra hcon
    exact hnr fun w hw => hcon ⟨w, hw⟩
  rcases hsub ⟨υ, l, r⟩ hmem with hsubterm | ⟨_, hnormal⟩
  case inr => exact hnormal w hw
  obtain ⟨ν, l₂, r₂, hmem₂, henc₂⟩ := Step.exists_rule hw
  have hlr₂ : (⟨ν, l₂, r₂⟩ : Rule S α) ≠ ⟨υ, l, r⟩ := by
    intro heq
    injection heq with hν h2
    subst hν
    have hpair : (l₂, r₂) = (l, r) := eq_of_heq h2
    have hl : l₂ = l := congrArg Prod.fst hpair
    obtain ⟨u, hu, σ, hσ⟩ := henc₂
    have h1 : l₂.size ≤ u.size := by rw [hσ]; exact Term.size_le_subst _ _
    have h2 : u.size ≤ r.size := by
      cases hu with
      | refl _ => exact le_rfl
      | proper husub => exact le_of_lt (Term.size_lt_of_isProperSubterm husub)
    have h3 : r.size < l.size := Term.size_lt_of_isProperSubterm hsubterm
    rw [hl] at h1
    omega
  have hencl : Encompasses l l₂ :=
    Encompasses.trans (show Encompasses l r from
      ⟨r, SubOrSelf.proper hsubterm, Term.idSubst, (Term.subst_id r).symm⟩) henc₂
  obtain ⟨w', hw'⟩ := Step.of_encompasses hencl
    (Step.of_mem (p := ⟨ν, l₂, r₂⟩)
      (show (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R \ {(⟨υ, l, r⟩ : Rule S α)} from ⟨hmem₂, hlr₂⟩))
  exact hkept w' hw'

/-- **Proposition 2.9** (the part not depending on Proposition 2.7). -/
theorem subtermConvergent_thesisReduct {nf : Normaliser S α} (hsc : SubtermConvergent R)
    (hvf : VariantFree R) (hnf : ∀ τ (t : Term S α τ), NormalFormOf R t (nf τ t)) :
    SubtermConvergent (thesisReduct R nf) ∧ Interreduced (thesisReduct R nf) ∧
      ∀ (τ : S.Srt) (s t : Term S α τ), Conv (thesisReduct R nf) s t ↔ Conv R s t := by
  classical
  obtain ⟨hconv, hsub⟩ := hsc
  obtain ⟨hconv', hinter, hconvth⟩ := thesisReduct_correct hconv hvf hnf
  refine ⟨⟨hconv', ?_⟩, hinter, hconvth⟩
  rintro q ⟨⟨υ, pl, pr⟩, hp, hkept, rfl⟩
  have hnormal : Normal R pr := normal_rhs_of_kept hsub hp hkept
  have hfix : nf υ pr = pr := (ARS.Normal.eq_of_reflTransGen hnormal (hnf υ pr).1).symm
  rw [hfix]
  rcases hsub ⟨υ, pl, pr⟩ hp with hsubterm | ⟨hground, _⟩
  · exact Or.inl hsubterm
  · exact Or.inr ⟨hground, normal_reduct_of_normal hnf hnormal⟩

end Preliminaires
