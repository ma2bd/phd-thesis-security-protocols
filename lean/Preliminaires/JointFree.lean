import Preliminaires.FreeSymbols

/-!
# Families of free symbols

The review of §2.5 noted that Proposition 2.5 ("la démonstration est identique") needs more
than the freeness of each head symbol separately: the proof of (1) ⇒ (2) uses a generating
set `E₀` avoiding the head symbol, and for several symbols one needs a *single* `E₀`
avoiding all of them at once. Freeness of `h₁` and of `h₂` gives two possibly different
generating sets.

This file supplies the missing lemma: the argument of `FreeSymbols` generalises from one
symbol to an arbitrary family `P`, counting occurrences of all symbols of `P` together.
The single-symbol results are recovered as the special case `P = (· = h)`.

As a concrete consequence, `conv_replaceConsts` proves the statement the thesis draws from
Proposition 2.5 and that later chapters use: an equational theory is stable under the
simultaneous replacement of free constants by arbitrary terms.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {E : Rules S α}

/-- Some symbol of the family `P` occurs in the term. -/
def OccursAny (P : S.Op → Prop) (t : Term S α) : Prop := ∃ h, P h ∧ Occurs h t

theorem occursAny_var {P : S.Op → Prop} {x : α} : ¬ OccursAny P (.var x : Term S α) := by
  rintro ⟨h, _, hocc⟩
  exact Occurs.var_inv hocc

theorem occursAny_app_iff {P : S.Op → Prop} {f : S.Op} {ts : Fin (S.arity f) → Term S α} :
    OccursAny P (.app f ts) ↔ P f ∨ ∃ i, OccursAny P (ts i) := by
  constructor
  · rintro ⟨h, hP, hocc⟩
    rcases hocc.app_inv with rfl | ⟨i, hi⟩
    · exact Or.inl hP
    · exact Or.inr ⟨i, h, hP, hi⟩
  · rintro (hP | ⟨i, h, hP, hi⟩)
    · exact ⟨f, hP, Occurs.head⟩
    · exact ⟨h, hP, Occurs.arg i hi⟩

/-- Condition (1) for a family of symbols. -/
def FreeSynAny (E : Rules S α) (P : S.Op → Prop) : Prop :=
  ∃ E₀ : Rules S α, (∀ p ∈ E₀, Conv E p.1 p.2) ∧
    (∀ p ∈ E₀, ¬ OccursAny P p.1 ∧ ¬ OccursAny P p.2) ∧ ∀ s t, Conv E s t → Conv E₀ s t

open Classical in
/-- The number of positions whose head symbol belongs to the family `P`. -/
noncomputable def occAny (P : S.Op → Prop) : Term S α → Nat
  | .var _ => 0
  | .app f ts => (if P f then 1 else 0) + ∑ i, occAny P (ts i)

open Classical in
@[simp] theorem occAny_var (P : S.Op → Prop) (x : α) :
    occAny P (.var x : Term S α) = 0 := rfl

open Classical in
@[simp] theorem occAny_app (P : S.Op → Prop) (f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    occAny P (.app f ts) = (if P f then 1 else 0) + ∑ i, occAny P (ts i) := rfl

theorem occAny_eq_zero_iff {P : S.Op → Prop} {t : Term S α} :
    occAny P t = 0 ↔ ¬ OccursAny P t := by
  classical
  induction t with
  | var x => simpa using occursAny_var
  | app f ts ih =>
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
      have hf : ¬ P f := fun hc => hnocc (occursAny_app_iff.mpr (Or.inl hc))
      have hall : ∀ i, occAny P (ts i) = 0 := fun i =>
        (ih i).mpr fun hc => hnocc (occursAny_app_iff.mpr (Or.inr ⟨i, hc⟩))
      simp [hf, hall]

theorem occAny_arg_lt {P : S.Op → Prop} {f : S.Op} (hP : P f)
    (ts : Fin (S.arity f) → Term S α) (i : Fin (S.arity f)) :
    occAny P (ts i) < occAny P (.app f ts) := by
  classical
  have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
    Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hif : (if P f then 1 else 0) = 1 := by simp [hP]
  simp only [occAny_app, hif]
  omega

theorem occAny_le_of_subOrSelf {P : S.Op → Prop} {a b : Term S α} (hsub : SubOrSelf a b) :
    occAny P a ≤ occAny P b := by
  classical
  rcases hsub with rfl | hsub
  · exact le_rfl
  · induction hsub with
    | @direct f ts i =>
      have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
        Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occAny_app]
      omega
    | @nested f ts i a _ ih =>
      have hle : occAny P (ts i) ≤ ∑ j, occAny P (ts j) :=
        Finset.single_le_sum (f := fun j => occAny P (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occAny_app]
      omega

/-- An innermost occurrence of the family: a subterm headed by a symbol of `P` whose
arguments avoid `P` entirely. -/
theorem exists_innermost_any {P : S.Op → Prop} {t : Term S α} (hocc : OccursAny P t) :
    ∃ (f : S.Op) (args : Fin (S.arity f) → Term S α),
      P f ∧ (∀ i, ¬ OccursAny P (args i)) ∧ SubOrSelf (.app f args) t := by
  classical
  induction t with
  | var x => exact absurd hocc occursAny_var
  | app f ts ih =>
    by_cases hargs : ∃ i, OccursAny P (ts i)
    · obtain ⟨i, hi⟩ := hargs
      obtain ⟨g, args, hP, hfree, hsub⟩ := ih i hi
      refine ⟨g, args, hP, hfree, Or.inr ?_⟩
      rcases hsub with heq | hsub
      · rw [heq]; exact IsProperSubterm.direct ts i
      · exact IsProperSubterm.nested ts i hsub
    · have hargs' : ∀ i, ¬ OccursAny P (ts i) := fun i hi => hargs ⟨i, hi⟩
      rcases occursAny_app_iff.mp hocc with hP | ⟨i, hi⟩
      · exact ⟨f, ts, hP, hargs', Or.inl rfl⟩
      · exact absurd hi (hargs' i)

theorem occAny_replaces_le {P : S.Op → Prop} {ρ : ElemRepl S α}
    (htarget : ¬ OccursAny P ρ.target) {t u : Term S α} (h : Replaces E ρ t u) :
    occAny P u ≤ occAny P t := by
  classical
  induction h with
  | var x => simp
  | hit hm => rw [occAny_eq_zero_iff.mpr htarget]; exact Nat.zero_le _
  | @miss f ts us _ _ ih =>
    simp only [occAny_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

theorem occAny_replaces_lt {P : S.Op → Prop} {ρ : ElemRepl S α} (hP : P ρ.head)
    (htarget : ¬ OccursAny P ρ.target) {t u : Term S α} (h : Replaces E ρ t u)
    (hsub : SubOrSelf (.app ρ.head ρ.args) t) : occAny P u < occAny P t := by
  classical
  induction h with
  | var x => exact absurd hsub.var_inv (by simp)
  | @hit t hm =>
    obtain ⟨ws, rfl, _⟩ := hm
    have hif : (if P ρ.head then 1 else 0) = 1 := by simp [hP]
    rw [occAny_eq_zero_iff.mpr htarget]
    simp only [occAny_app, hif]
    omega
  | @miss f ts us hnm hall ih =>
    rcases hsub.app_inv with heq | ⟨i, hi⟩
    · exact absurd ⟨ρ.args, heq.symm, fun j => Relation.EqvGen.refl _⟩ hnm
    · have hlt : occAny P (us i) < occAny P (ts i) := ih i hi
      have hle : ∀ j, occAny P (us j) ≤ occAny P (ts j) := fun j =>
        occAny_replaces_le htarget (hall j)
      have hsum : ∑ j, occAny P (us j) < ∑ j, occAny P (ts j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [occAny_app]
      omega

/-- The equations of the theory avoiding the whole family `P`. -/
def freePartAny (E : Rules S α) (P : S.Op → Prop) : Rules S α :=
  {p | Conv E p.1 p.2 ∧ ¬ OccursAny P p.1 ∧ ¬ OccursAny P p.2}

section Main

variable [DecidableEq α]

theorem conv_freePartAny_undo {P : S.Op → Prop} {f : S.Op}
    {args : Fin (S.arity f) → Term S α} {x : α} {n : Nat} (hP : P f)
    (hIH : ∀ a b : Term S α, Conv E a b → occAny P a + occAny P b < n →
      Conv (freePartAny E P) a b)
    (hargs : ∀ i, ¬ OccursAny P (args i)) {s u : Term S α}
    (hs : Replaces E ⟨f, args, .var x⟩ s u) :
    occAny P s ≤ n → x ∉ s.varFinset →
      Conv (freePartAny E P) s (u.subst fun z => if z = x then .app f args else .var z) := by
  classical
  induction hs with
  | var y =>
    intro _ hx
    have hy : y ≠ x := fun hc => hx (by simp [hc])
    have hsub : (Term.var y : Term S α).subst
        (fun z => if z = x then Term.app f args else Term.var z) = Term.var y := by
      simp [hy]
    rw [hsub]
    exact Relation.EqvGen.refl _
  | @hit t hm =>
    intro hocc _
    obtain ⟨ws, rfl, hconv⟩ := hm
    dsimp only at hocc ⊢
    simp only [Term.subst_var]
    refine conv_congr fun i => ?_
    refine hIH (ws i) (args i) (hconv i) ?_
    have h1 : occAny P (args i) = 0 := occAny_eq_zero_iff.mpr (hargs i)
    have h2 : occAny P (ws i) < occAny P (.app f ws) := occAny_arg_lt hP ws i
    omega
  | @miss g ts us hnm hall ih =>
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

variable [Infinite α]

omit [DecidableEq α] in
theorem conv_freePartAny_step {P : S.Op → Prop} (hfree : ∀ h, P h → FreeSem E h) {n : Nat}
    (ih : ∀ m, m < n → ∀ a b : Term S α, occAny P a + occAny P b ≤ m → Conv E a b →
      Conv (freePartAny E P) a b)
    {s t : Term S α} (hn : occAny P s + occAny P t ≤ n) (hst : Conv E s t)
    (hs : OccursAny P s) : Conv (freePartAny E P) s t := by
  classical
  obtain ⟨f, args, hPf, hargs, hsub⟩ := exists_innermost_any hs
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s.varFinset ∪ t.varFinset)
  have hxs : x ∉ s.varFinset := fun hc => hx (Finset.mem_union_left _ hc)
  have hxt : x ∉ t.varFinset := fun hc => hx (Finset.mem_union_right _ hc)
  set ρ : ElemRepl S α := ⟨f, args, .var x⟩ with hρ
  have htarget : ¬ OccursAny P ρ.target := occursAny_var
  obtain ⟨u, hu⟩ := Replaces.total (E := E) ρ s
  obtain ⟨v, hv⟩ := Replaces.total (E := E) ρ t
  have hconv : Conv E u v := hfree f hPf ρ rfl s t u v hst hu hv
  have hlt : occAny P u < occAny P s := occAny_replaces_lt hPf htarget hu hsub
  have hle : occAny P v ≤ occAny P t := occAny_replaces_le htarget hv
  have hIH : ∀ a b : Term S α, Conv E a b → occAny P a + occAny P b < n →
      Conv (freePartAny E P) a b := fun a b hab hlt' => ih _ hlt' a b le_rfl hab
  have hrec : Conv (freePartAny E P) u v := hIH u v hconv (by omega)
  have hsubst := conv_subst hrec (fun z => if z = x then .app f args else .var z)
  have hus := conv_freePartAny_undo hPf hIH hargs hu (by omega) hxs
  have hvt := conv_freePartAny_undo hPf hIH hargs hv (by omega) hxt
  exact Relation.EqvGen.trans _ _ _ hus
    (Relation.EqvGen.trans _ _ _ hsubst (Relation.EqvGen.symm _ _ hvt))

omit [DecidableEq α] in
/-- **A family of free symbols is jointly free.** If every symbol of `P` is free, the
equations of the theory avoiding *all* of them already generate it. This is the lemma
Proposition 2.5 needs and that the thesis' "même démonstration" glosses over. -/
theorem freeSynAny_of_forall_freeSem {P : S.Op → Prop} (hfree : ∀ h, P h → FreeSem E h) :
    FreeSynAny E P := by
  classical
  refine ⟨freePartAny E P, fun p hp => hp.1, fun p hp => ⟨hp.2.1, hp.2.2⟩, ?_⟩
  suffices H : ∀ n (s t : Term S α), occAny P s + occAny P t ≤ n → Conv E s t →
      Conv (freePartAny E P) s t from fun s t hst => H _ s t le_rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hn hst
    by_cases hs : OccursAny P s
    · exact conv_freePartAny_step hfree ih hn hst hs
    · by_cases ht : OccursAny P t
      · refine Relation.EqvGen.symm _ _ (conv_freePartAny_step hfree ih ?_ ?_ ht)
        · omega
        · exact Relation.EqvGen.symm _ _ hst
      · exact Relation.EqvGen.rel _ _ (Step.of_mem ⟨hst, hs, ht⟩)

end Main

/-! ## Replacing free constants

The paragraph after Proposition 2.5 says that `E` is stable under the simultaneous
replacement of free constants by arbitrary terms. That is the form later chapters use, and
it follows from joint freeness: the replacement is an ordinary structural map, because for
arity-0 symbols the matching condition "arguments `E`-equal" is vacuous. -/

/-- Replace every term headed by a symbol in the domain of `g` by the corresponding term.
For arity-0 symbols this is the simultaneous replacement of constants. -/
def replaceConsts (g : S.Op → Option (Term S α)) : Term S α → Term S α
  | .var x => .var x
  | .app f ts =>
    match g f with
    | some u => u
    | none => .app f fun i => replaceConsts g (ts i)

@[simp] theorem replaceConsts_var (g : S.Op → Option (Term S α)) (x : α) :
    replaceConsts g (.var x) = .var x := rfl

theorem replaceConsts_app_some {g : S.Op → Option (Term S α)} {f : S.Op} {u : Term S α}
    (hg : g f = some u) (ts : Fin (S.arity f) → Term S α) :
    replaceConsts g (.app f ts) = u := by
  simp [replaceConsts, hg]

theorem replaceConsts_app_none {g : S.Op → Option (Term S α)} {f : S.Op} (hg : g f = none)
    (ts : Fin (S.arity f) → Term S α) :
    replaceConsts g (.app f ts) = .app f fun i => replaceConsts g (ts i) := by
  simp [replaceConsts, hg]

/-- The family of symbols that `g` replaces. -/
def Replaced (g : S.Op → Option (Term S α)) : S.Op → Prop := fun f => (g f).isSome = true

theorem eq_none_of_not_replaced {g : S.Op → Option (Term S α)} {f : S.Op}
    (h : ¬ Replaced g f) : g f = none := by
  cases hg : g f with
  | none => rfl
  | some u => exact absurd (by simp [Replaced, hg]) h

/-- On a term avoiding the replaced symbols, the replacement commutes with substitution. -/
theorem replaceConsts_subst {g : S.Op → Option (Term S α)} {l : Term S α}
    (hl : ¬ OccursAny (Replaced g) l) (σ : α → Term S α) :
    replaceConsts g (l.subst σ) = l.subst fun x => replaceConsts g (σ x) := by
  induction l with
  | var x => rfl
  | app f ts ih =>
    have hf : ¬ Replaced g f := fun hc => hl (occursAny_app_iff.mpr (Or.inl hc))
    have hnone : g f = none := eq_none_of_not_replaced hf
    simp only [Term.subst_app, replaceConsts_app_none hnone]
    exact congrArg _ (funext fun i => ih i fun hc =>
      hl (occursAny_app_iff.mpr (Or.inr ⟨i, hc⟩)))

theorem conv_replaceConsts_step {E₀ : Rules S α} {g : S.Op → Option (Term S α)}
    (hsound : ∀ p ∈ E₀, Conv E p.1 p.2)
    (hfree₀ : ∀ p ∈ E₀, ¬ OccursAny (Replaced g) p.1 ∧ ¬ OccursAny (Replaced g) p.2)
    {a b : Term S α} (hab : Step E₀ a b) :
    Conv E (replaceConsts g a) (replaceConsts g b) := by
  classical
  induction hab with
  | @rule l r σ hlr =>
    obtain ⟨hl, hr⟩ := hfree₀ (l, r) hlr
    rw [replaceConsts_subst hl, replaceConsts_subst hr]
    exact conv_subst (hsound _ hlr) _
  | @congr f ts us i _ hj ih =>
    cases hg : g f with
    | some u => rw [replaceConsts_app_some hg, replaceConsts_app_some hg]; exact .refl _
    | none =>
      rw [replaceConsts_app_none hg, replaceConsts_app_none hg]
      exact conv_congr_single i ih fun j hji => by rw [hj j hji]

/-- **Stability under replacement of free constants.** If every symbol replaced by `g` is
free in `E`, then `E`-equality survives the replacement. With `g` supported on arity-0
symbols this is the thesis' statement that `E` is stable under simultaneous replacement of
free constants by arbitrary terms. -/
theorem conv_replaceConsts [Infinite α] {g : S.Op → Option (Term S α)}
    (hfree : ∀ f, Replaced g f → FreeSem E f) {s t : Term S α} (h : Conv E s t) :
    Conv E (replaceConsts g s) (replaceConsts g t) := by
  classical
  obtain ⟨E₀, hsound, hfree₀, hgen⟩ := freeSynAny_of_forall_freeSem (P := Replaced g) hfree
  suffices H : ∀ a b : Term S α, Conv E₀ a b →
      Conv E (replaceConsts g a) (replaceConsts g b) from H s t (hgen s t h)
  intro a b hab
  induction hab with
  | rel x y hxy => exact conv_replaceConsts_step hsound hfree₀ hxy
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

end Preliminaires
