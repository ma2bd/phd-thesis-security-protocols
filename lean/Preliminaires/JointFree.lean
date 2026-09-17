import Preliminaires.FreeSymbols

/-!
# Families of free symbols

The review of §2.5 noted that Proposition 2.5 ("la démonstration est identique") needs more
than the freeness of each head symbol separately: the proof of (1) ⇒ (2) uses a generating
set `E₀` avoiding the head symbol, and for several symbols one needs a *single* `E₀`
avoiding all of them at once.

This file supplies the missing lemma: the argument of `FreeSymbols` generalises from one
symbol to an arbitrary family `P`, counting occurrences of all symbols of `P` together.

As a concrete consequence, `conv_replaceConsts` proves what the thesis states after
Proposition 2.5 and what later chapters use: an equational theory is stable under the
simultaneous replacement of free constants by arbitrary terms.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {E : Rules S α}

/-- Some symbol of the family `P` occurs in the term. -/
def OccursAny (P : S.Op → Prop) {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∃ h, P h ∧ Occurs h t

/-- Condition (1) for a family of symbols. -/
def FreeSynAny (E : Rules S α) (P : S.Op → Prop) : Prop :=
  ∃ E₀ : Rules S α, (∀ p ∈ E₀, Conv E p.lhs p.rhs) ∧
    (∀ p ∈ E₀, ¬ OccursAny P p.lhs ∧ ¬ OccursAny P p.rhs) ∧
    ∀ (τ : S.Srt) (s t : Term S α τ), Conv E s t → Conv E₀ s t

theorem occursAny_var {P : S.Op → Prop} {τ : S.Srt} {x : α τ} :
    ¬ OccursAny P (.var x : Term S α τ) := by
  rintro ⟨h, _, hocc⟩
  exact Occurs.var_inv hocc

theorem occursAny_app_iff {P : S.Op → Prop} {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} :
    OccursAny P (.app f hf ts) ↔ P f ∨ ∃ i, OccursAny P (ts i) := by
  constructor
  · rintro ⟨h, hP, hocc⟩
    rcases hocc.app_inv with rfl | ⟨i, hi⟩
    · exact Or.inl hP
    · exact Or.inr ⟨i, h, hP, hi⟩
  · rintro (hP | ⟨i, h, hP, hi⟩)
    · exact ⟨f, hP, Occurs.head hf ts⟩
    · exact ⟨h, hP, Occurs.arg ts i hi⟩

open Classical in
/-- The number of positions whose head symbol belongs to the family `P`. -/
noncomputable def occAny (P : S.Op → Prop) : ∀ {τ : S.Srt}, Term S α τ → Nat
  | _, .var _ => 0
  | _, .app f _ ts => (if P f then 1 else 0) + ∑ i, occAny P (ts i)

open Classical in
@[simp] theorem occAny_var (P : S.Op → Prop) {τ : S.Srt} (x : α τ) :
    occAny P (.var x : Term S α τ) = 0 := rfl

open Classical in
@[simp] theorem occAny_app (P : S.Op → Prop) {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    occAny P (.app f hf ts) = (if P f then 1 else 0) + ∑ i, occAny P (ts i) := rfl

theorem occAny_eq_zero_iff {P : S.Op → Prop} {τ : S.Srt} {t : Term S α τ} :
    occAny P t = 0 ↔ ¬ OccursAny P t := by
  classical
  induction t with
  | var x => simpa using occursAny_var
  | app f hf ts ih =>
    constructor
    · intro hzero hocc
      simp only [occAny_app] at hzero
      rcases occursAny_app_iff.mp hocc with hP | ⟨i, hi⟩
      · simp [hP] at hzero
      · have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
          Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have : occAny P (ts i) = 0 := by omega
        exact ((ih i).mp this) hi
    · intro hnocc
      have hfP : ¬ P f := fun hc => hnocc (occursAny_app_iff.mpr (Or.inl hc))
      have hall : ∀ i, occAny P (ts i) = 0 := fun i =>
        (ih i).mpr fun hc => hnocc (occursAny_app_iff.mpr (Or.inr ⟨i, hc⟩))
      simp [hfP, hall]

theorem occAny_arg_lt {P : S.Op → Prop} {τ : S.Srt} {f : S.Op} (hP : P f)
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
    (i : Fin (S.arity f)) : occAny P (ts i) < occAny P (.app f hf ts) := by
  classical
  have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
    Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hif : (if P f then 1 else 0) = 1 := by simp [hP]
  simp only [occAny_app, hif]
  omega

/-- An innermost occurrence of the family. -/
theorem exists_innermost_any {P : S.Op → Prop} {τ : S.Srt} {t : Term S α τ}
    (hocc : OccursAny P t) :
    ∃ (f : S.Op) (args : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
      P f ∧ (∀ i, ¬ OccursAny P (args i)) ∧
      ∀ target : Term S α (S.resSort f), HasMatch E ⟨f, args, target⟩ t := by
  classical
  induction t with
  | var x => exact absurd hocc occursAny_var
  | app f hf ts ih =>
    by_cases hargs : ∃ i, OccursAny P (ts i)
    · obtain ⟨i, hi⟩ := hargs
      obtain ⟨g, args, hP, hfree, hmatch⟩ := ih i hi
      exact ⟨g, args, hP, hfree, fun target => HasMatch.inArg hf ts i (hmatch target)⟩
    · have hargs' : ∀ i, ¬ OccursAny P (ts i) := fun i hi => hargs ⟨i, hi⟩
      rcases occursAny_app_iff.mp hocc with hP | ⟨i, hi⟩
      · refine ⟨f, ts, hP, hargs', fun target => ?_⟩
        exact HasMatch.here (E := E) (ρ := ⟨f, ts, target⟩) hf ts fun i =>
          Relation.EqvGen.refl _
      · exact absurd hi (hargs' i)

theorem occAny_replaces_le {P : S.Op → Prop} {ρ : ElemRepl S α}
    (htarget : ¬ OccursAny P ρ.target) {τ : S.Srt} {t u : Term S α τ}
    (h : Replaces E ρ t u) : occAny P u ≤ occAny P t := by
  classical
  induction h with
  | var x => simp
  | hit hτ hm =>
    subst hτ
    rw [occAny_eq_zero_iff.mpr htarget]
    exact Nat.zero_le _
  | @miss υ f hf ts us _ _ ih =>
    simp only [occAny_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

theorem occAny_replaces_lt {P : S.Op → Prop} {ρ : ElemRepl S α} (hP : P ρ.head)
    (htarget : ¬ OccursAny P ρ.target) {τ : S.Srt} {t u : Term S α τ}
    (h : Replaces E ρ t u) (hmatch : HasMatch E ρ t) : occAny P u < occAny P t := by
  classical
  induction h with
  | var x => exact absurd hmatch (fun hc => hc.var_inv)
  | @hit υ t hτ hm =>
    subst hτ
    obtain ⟨hτ', ws, rfl, _⟩ := hm
    rw [occAny_eq_zero_iff.mpr htarget]
    have := occAny_arg_lt (P := P) hP hτ' ws
    have hif : (if P ρ.head then 1 else 0) = 1 := by simp [hP]
    simp only [occAny_app, hif]
    omega
  | @miss υ f hf ts us hnm hall ih =>
    rcases hmatch.app_inv with hm | ⟨i, hi⟩
    · exact absurd hm hnm
    · have hlt : occAny P (us i) < occAny P (ts i) := ih i hi
      have hle : ∀ j, occAny P (us j) ≤ occAny P (ts j) := fun j =>
        occAny_replaces_le htarget (hall j)
      have hsum : ∑ j, occAny P (us j) < ∑ j, occAny P (ts j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [occAny_app]
      omega

/-- The equations of the theory avoiding the whole family `P`. -/
def freePartAny (E : Rules S α) (P : S.Op → Prop) : Rules S α :=
  {p | Conv E p.lhs p.rhs ∧ ¬ OccursAny P p.lhs ∧ ¬ OccursAny P p.rhs}

section Main

variable [DecidableEq (Sigma α)]

theorem conv_freePartAny_undo {P : S.Op → Prop} {f : S.Op}
    {args : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {x : α (S.resSort f)} {n : Nat} (hP : P f)
    (hIH : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E a b → occAny P a + occAny P b < n →
      Conv (freePartAny E P) a b)
    (hargs : ∀ i, ¬ OccursAny P (args i)) {τ : S.Srt} {s u : Term S α τ}
    (hs : Replaces E ⟨f, args, .var x⟩ s u) :
    occAny P s ≤ n → (⟨S.resSort f, x⟩ : Sigma α) ∉ s.varFinset →
      Conv (freePartAny E P) s (u.subst (Term.substVar x (.app f rfl args))) := by
  classical
  induction hs with
  | var y =>
    intro _ hx
    have hy : (⟨_, y⟩ : Sigma α) ≠ ⟨S.resSort f, x⟩ := by
      intro hc
      exact hx (by simp [← hc])
    rw [Term.subst_var, Term.substVar_of_ne _ _ _ hy]
    exact Relation.EqvGen.refl _
  | @hit υ t hτ hm =>
    intro hocc _
    subst hτ
    obtain ⟨hτ', ws, rfl, hconv⟩ := hm
    dsimp only at hocc ⊢
    simp only [Term.subst_var, Term.substVar_self]
    refine conv_congr fun i => ?_
    refine hIH _ (ws i) (args i) (hconv i) ?_
    have h1 : occAny P (args i) = 0 := occAny_eq_zero_iff.mpr (hargs i)
    have h2 : occAny P (ws i) < occAny P (Term.app f hτ' ws) := occAny_arg_lt hP hτ' ws i
    omega
  | @miss υ g hg ts us hnm hall ih =>
    intro hocc hx
    simp only [Term.subst_app]
    refine conv_congr fun i => ?_
    refine ih i ?_ ?_
    · have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
        Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occAny_app] at hocc
      omega
    · intro hc
      exact hx (by
        simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hc⟩)

variable [∀ τ, Infinite (α τ)]

omit [DecidableEq (Sigma α)] in
theorem conv_freePartAny_step {P : S.Op → Prop} (hfree : ∀ h, P h → FreeSem E h) {n : Nat}
    (ih : ∀ m, m < n → ∀ (υ : S.Srt) (a b : Term S α υ), occAny P a + occAny P b ≤ m →
      Conv E a b → Conv (freePartAny E P) a b)
    {τ : S.Srt} {s t : Term S α τ} (hn : occAny P s + occAny P t ≤ n) (hst : Conv E s t)
    (hs : OccursAny P s) : Conv (freePartAny E P) s t := by
  classical
  obtain ⟨f, args, hPf, hargs, hmatch⟩ := exists_innermost_any (E := E) hs
  obtain ⟨x, hx⟩ := exists_fresh_var (s.varFinset ∪ t.varFinset) (S.resSort f)
  have hxs : (⟨S.resSort f, x⟩ : Sigma α) ∉ s.varFinset := fun hc =>
    hx (Finset.mem_union_left _ hc)
  have hxt : (⟨S.resSort f, x⟩ : Sigma α) ∉ t.varFinset := fun hc =>
    hx (Finset.mem_union_right _ hc)
  set ρ : ElemRepl S α := ⟨f, args, .var x⟩ with hρ
  have htarget : ¬ OccursAny P ρ.target := occursAny_var
  obtain ⟨u, hu⟩ := Replaces.total (E := E) ρ s
  obtain ⟨v, hv⟩ := Replaces.total (E := E) ρ t
  have hconv : Conv E u v := hfree f hPf ρ rfl τ s t u v hst hu hv
  have hlt : occAny P u < occAny P s := occAny_replaces_lt hPf htarget hu (hmatch _)
  have hle : occAny P v ≤ occAny P t := occAny_replaces_le htarget hv
  have hIH : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E a b → occAny P a + occAny P b < n →
      Conv (freePartAny E P) a b := fun υ a b hab hlt' => ih _ hlt' υ a b le_rfl hab
  have hrec : Conv (freePartAny E P) u v := hIH _ u v hconv (by omega)
  have hsubst := conv_subst hrec (Term.substVar x (.app f rfl args))
  have hus := conv_freePartAny_undo hPf hIH hargs hu (by omega) hxs
  have hvt := conv_freePartAny_undo hPf hIH hargs hv (by omega) hxt
  exact Relation.EqvGen.trans _ _ _ hus
    (Relation.EqvGen.trans _ _ _ hsubst (Relation.EqvGen.symm _ _ hvt))

omit [DecidableEq (Sigma α)] in
/-- **A family of free symbols is jointly free.** -/
theorem freeSynAny_of_forall_freeSem {P : S.Op → Prop} (hfree : ∀ h, P h → FreeSem E h) :
    FreeSynAny E P := by
  classical
  refine ⟨freePartAny E P, fun p hp => hp.1, fun p hp => ⟨hp.2.1, hp.2.2⟩, ?_⟩
  suffices H : ∀ n (τ : S.Srt) (s t : Term S α τ), occAny P s + occAny P t ≤ n →
      Conv E s t → Conv (freePartAny E P) s t from fun τ s t hst => H _ τ s t le_rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ s t hn hst
    by_cases hs : OccursAny P s
    · exact conv_freePartAny_step hfree ih hn hst hs
    · by_cases ht : OccursAny P t
      · refine Relation.EqvGen.symm _ _ (conv_freePartAny_step hfree ih ?_ ?_ ht)
        · omega
        · exact Relation.EqvGen.symm _ _ hst
      · exact Relation.EqvGen.rel _ _ (Step.of_mem (p := ⟨τ, s, t⟩) ⟨hst, hs, ht⟩)

end Main

/-! ## Replacing free constants -/

/-- Replace every term headed by a symbol in the domain of `g` by the corresponding term. -/
def replaceConsts (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) :
    ∀ {τ : S.Srt}, Term S α τ → Term S α τ
  | _, .var x => .var x
  | _, .app f hf ts =>
    match g f with
    | some u => hf ▸ u
    | none => .app f hf fun i => replaceConsts g (ts i)

@[simp] theorem replaceConsts_var (g : ∀ f : S.Op, Option (Term S α (S.resSort f)))
    {τ : S.Srt} (x : α τ) : replaceConsts g (.var x) = .var x := rfl

theorem replaceConsts_app_some {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {τ : S.Srt} {f : S.Op} {u : Term S α (S.resSort f)} (hg : g f = some u)
    (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    replaceConsts g (.app f hf ts) = hf ▸ u := by
  simp [replaceConsts, hg]

theorem replaceConsts_app_none {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {τ : S.Srt} {f : S.Op} (hg : g f = none) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    replaceConsts g (.app f hf ts) = .app f hf fun i => replaceConsts g (ts i) := by
  simp [replaceConsts, hg]

/-- The family of symbols that `g` replaces. -/
def Replaced (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) : S.Op → Prop :=
  fun f => (g f).isSome = true

theorem eq_none_of_not_replaced {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {f : S.Op} (h : ¬ Replaced g f) : g f = none := by
  cases hg : g f with
  | none => rfl
  | some u => exact absurd (by simp [Replaced, hg]) h

/-- On a term avoiding the replaced symbols, the replacement commutes with substitution. -/
theorem replaceConsts_subst {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    {τ : S.Srt} {l : Term S α τ} (hl : ¬ OccursAny (Replaced g) l) (σ : Subst S α α) :
    replaceConsts g (l.subst σ) = l.subst fun υ x => replaceConsts g (σ υ x) := by
  induction l with
  | var x => rfl
  | app f hf ts ih =>
    have hfP : ¬ Replaced g f := fun hc => hl (occursAny_app_iff.mpr (Or.inl hc))
    have hnone : g f = none := eq_none_of_not_replaced hfP
    simp only [Term.subst_app, replaceConsts_app_none hnone]
    exact congrArg _ (funext fun i => ih i fun hc =>
      hl (occursAny_app_iff.mpr (Or.inr ⟨i, hc⟩)))

theorem conv_replaceConsts_step {E₀ : Rules S α}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    (hfree₀ : ∀ p ∈ E₀, ¬ OccursAny (Replaced g) p.lhs ∧ ¬ OccursAny (Replaced g) p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (hab : Step E₀ a b) :
    Conv E (replaceConsts g a) (replaceConsts g b) := by
  classical
  induction hab with
  | @rule υ l r σ hlr =>
    obtain ⟨hl, hr⟩ := hfree₀ ⟨υ, l, r⟩ hlr
    rw [replaceConsts_subst hl, replaceConsts_subst hr]
    exact conv_subst (hsound _ hlr) _
  | @congr υ f hf ts us i _ hj ih =>
    cases hg : g f with
    | some u =>
      rw [replaceConsts_app_some hg, replaceConsts_app_some hg]
      exact Relation.EqvGen.refl _
    | none =>
      rw [replaceConsts_app_none hg, replaceConsts_app_none hg]
      exact conv_congr_single i ih fun j hji => by rw [hj j hji]

variable [DecidableEq (Sigma α)] [∀ τ, Infinite (α τ)]

omit [DecidableEq (Sigma α)] in
/-- **Stability under replacement of free constants.** -/
theorem conv_replaceConsts {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hfree : ∀ f, Replaced g f → FreeSem E f) {τ : S.Srt} {s t : Term S α τ}
    (h : Conv E s t) : Conv E (replaceConsts g s) (replaceConsts g t) := by
  classical
  obtain ⟨E₀, hsound, hfree₀, hgen⟩ :=
    freeSynAny_of_forall_freeSem (P := Replaced g) hfree
  suffices H : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E₀ a b →
      Conv E (replaceConsts g a) (replaceConsts g b) from H τ s t (hgen τ s t h)
  intro υ a b hab
  induction hab with
  | rel x y hxy => exact conv_replaceConsts_step hsound hfree₀ hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end Preliminaires
