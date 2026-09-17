import Preliminaires.Replacement
import Preliminaires.Size
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Preimage

/-!
# (2) ⇒ (1) of Theorem-definition 2.2

The thesis proves this direction by mapping each equation `T ≐ S` of `E` to an `h`-free
equation `α(T ≐ S)`, and concludes with "chaque `T ≐ S` est une instance de `α(T ≐ S)`".
That claim is false: the replacement modulo `E` also replaces subterms `h(V)` with
`V =_E U`, so substituting `x ↦ S₁` back only returns terms *`E`-equal* to `T` and `S`, and
deriving those equalities from `E₀` is exactly what has to be proved.

The repair: take `E₀` to be the `h`-free equations of the theory, and induct on the number
of occurrences of `h`, always choosing an *innermost* occurrence so that the equations
needed to undo the replacement are smaller.

Variables are assumed infinite *at each sort*, as in §2.1 of the thesis.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {E : Rules S α}

/-! ## Occurrences -/

theorem Occurs.var_inv {h : S.Op} {τ : S.Srt} {x : α τ} :
    ¬ Occurs h (.var x : Term S α τ) := by
  intro hc; cases hc

theorem Occurs.app_inv {h f : S.Op} {τ : S.Srt} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hocc : Occurs h (.app f hf ts)) : f = h ∨ ∃ i, Occurs h (ts i) := by
  cases hocc with
  | head _ _ => exact Or.inl rfl
  | arg _ i hi => exact Or.inr ⟨i, hi⟩

section Occ

variable [DecidableEq S.Op]

/-- The number of occurrences of `h` in a term. -/
def occ (h : S.Op) : ∀ {τ : S.Srt}, Term S α τ → Nat
  | _, .var _ => 0
  | _, .app f _ ts => (if f = h then 1 else 0) + ∑ i, occ h (ts i)

@[simp] theorem occ_var (h : S.Op) {τ : S.Srt} (x : α τ) :
    occ h (.var x : Term S α τ) = 0 := rfl

@[simp] theorem occ_app (h f : S.Op) {τ : S.Srt} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    occ h (.app f hf ts) = (if f = h then 1 else 0) + ∑ i, occ h (ts i) := rfl

theorem occ_eq_zero_iff {h : S.Op} {τ : S.Srt} {t : Term S α τ} :
    occ h t = 0 ↔ ¬ Occurs h t := by
  induction t with
  | var x => simpa using Occurs.var_inv
  | app f hf ts ih =>
    constructor
    · intro hzero hocc
      simp only [occ_app] at hzero
      rcases hocc.app_inv with rfl | ⟨i, hi⟩
      · simp at hzero
      · have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
          Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
            (Finset.mem_univ i)
        have : occ h (ts i) = 0 := by omega
        exact ((ih i).mp this) hi
    · intro hnocc
      have hfne : f ≠ h := fun hc => hnocc (hc ▸ Occurs.head hf ts)
      have hall : ∀ i, occ h (ts i) = 0 := fun i =>
        (ih i).mpr fun hc => hnocc (Occurs.arg ts i hc)
      simp [hfne, hall]

theorem occ_arg_lt {h : S.Op} {τ : S.Srt} (hf : S.resSort h = τ)
    (ts : (i : Fin (S.arity h)) → Term S α (S.argSort h i)) (i : Fin (S.arity h)) :
    occ h (ts i) < occ h (.app h hf ts) := by
  have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
    Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hif : (if h = h then 1 else 0) = 1 := by simp
  rw [occ_app, hif]
  omega

omit [DecidableEq S.Op] in
/-- An innermost occurrence: a subterm `h(args)` whose arguments are `h`-free, which the
corresponding replacement therefore matches. -/
theorem exists_innermost {h : S.Op} {τ : S.Srt} {t : Term S α τ} (hocc : Occurs h t) :
    ∃ args : (i : Fin (S.arity h)) → Term S α (S.argSort h i),
      (∀ i, ¬ Occurs h (args i)) ∧ (∀ i, IsProperSubterm (args i) t) ∧
      ∀ target : Term S α (S.resSort h), HasMatch E ⟨h, args, target⟩ t := by
  classical
  induction t with
  | var x => exact absurd hocc Occurs.var_inv
  | app f hf ts ih =>
    by_cases hargs : ∃ i, Occurs h (ts i)
    · obtain ⟨i, hi⟩ := hargs
      obtain ⟨args, hfree, hsub, hmatch⟩ := ih i hi
      exact ⟨args, hfree, fun j => (hsub j).trans (IsProperSubterm.direct hf ts i),
        fun target => HasMatch.inArg hf ts i (hmatch target)⟩
    · have hargs' : ∀ i, ¬ Occurs h (ts i) := fun i hi => hargs ⟨i, hi⟩
      rcases hocc.app_inv with rfl | ⟨i, hi⟩
      · refine ⟨ts, hargs', fun j => IsProperSubterm.direct hf ts j, fun target => ?_⟩
        exact HasMatch.here (E := E) (ρ := ⟨f, ts, target⟩) hf ts fun i =>
          Relation.EqvGen.refl _
      · exact absurd hi (hargs' i)

/-! ## Replacement decreases the number of occurrences -/

theorem occ_replaces_le {ρ : ElemRepl S α} (htarget : ¬ Occurs ρ.head ρ.target)
    {τ : S.Srt} {t u : Term S α τ} (h : Replaces E ρ t u) :
    occ ρ.head u ≤ occ ρ.head t := by
  induction h with
  | var x => simp
  | hit hτ hm =>
    subst hτ
    rw [occ_eq_zero_iff.mpr htarget]
    exact Nat.zero_le _
  | @miss υ f hf ts us _ _ ih =>
    simp only [occ_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

theorem occ_replaces_lt {ρ : ElemRepl S α} (htarget : ¬ Occurs ρ.head ρ.target)
    {τ : S.Srt} {t u : Term S α τ} (h : Replaces E ρ t u) (hmatch : HasMatch E ρ t) :
    occ ρ.head u < occ ρ.head t := by
  induction h with
  | var x => exact absurd hmatch (fun hc => hc.var_inv)
  | @hit υ t hτ hm =>
    subst hτ
    obtain ⟨hτ', ws, rfl, _⟩ := hm
    rw [occ_eq_zero_iff.mpr htarget]
    have := occ_arg_lt (h := ρ.head) hτ' ws
    have hif : (if ρ.head = ρ.head then 1 else 0) = 1 := by simp
    rw [occ_app, hif]
    omega
  | @miss υ f hf ts us hnm hall ih =>
    rcases hmatch.app_inv with hm | ⟨i, hi⟩
    · exact absurd hm hnm
    · have hlt : occ ρ.head (us i) < occ ρ.head (ts i) := ih i hi
      have hle : ∀ j, occ ρ.head (us j) ≤ occ ρ.head (ts j) := fun j =>
        occ_replaces_le htarget (hall j)
      have hsum : ∑ j, occ ρ.head (us j) < ∑ j, occ ρ.head (ts j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [occ_app]
      omega

end Occ

/-! ## The `h`-free part of the theory -/

/-- The `h`-free equations that `E` proves: the `E₀` of condition (1). -/
def freePart (E : Rules S α) (h : S.Op) : Rules S α :=
  {p | Conv E p.lhs p.rhs ∧ ¬ Occurs h p.lhs ∧ ¬ Occurs h p.rhs}

section Main

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- Undoing a replacement: substituting the replaced subterm back for `x` returns a term
`E₀`-equal to the original. -/
theorem conv_freePart_undo {h : S.Op} {args : (i : Fin (S.arity h)) → Term S α (S.argSort h i)}
    {x : α (S.resSort h)} {n : Nat}
    (hIH : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E a b → occ h a + occ h b < n →
      Conv (freePart E h) a b)
    (hargs : ∀ i, ¬ Occurs h (args i)) {τ : S.Srt} {s u : Term S α τ}
    (hs : Replaces E ⟨h, args, .var x⟩ s u) :
    occ h s ≤ n → (⟨S.resSort h, x⟩ : Sigma α) ∉ s.varFinset →
      Conv (freePart E h) s (u.subst (Term.substVar x (.app h rfl args))) := by
  induction hs with
  | var y =>
    intro _ hx
    have hy : (⟨_, y⟩ : Sigma α) ≠ ⟨S.resSort h, x⟩ := by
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
    have h1 : occ h (args i) = 0 := occ_eq_zero_iff.mpr (hargs i)
    have h2 : occ h (ws i) < occ h (Term.app h hτ' ws) := occ_arg_lt hτ' ws i
    omega
  | @miss υ f hf ts us hnm hall ih =>
    intro hocc hx
    simp only [Term.subst_app]
    refine conv_congr fun i => ?_
    refine ih i ?_ ?_
    · have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
        Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occ_app] at hocc
      omega
    · intro hc
      exact hx (by
        simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨i, hc⟩)

variable [∀ τ, Infinite (α τ)]

omit [DecidableEq S.Op] [DecidableEq (Sigma α)] in
/-- A variable of a given sort avoiding a finite set. -/
theorem exists_fresh_var (F : Finset (Sigma α)) (υ₀ : S.Srt) :
    ∃ x : α υ₀, (⟨υ₀, x⟩ : Sigma α) ∉ F := by
  classical
  have hinj : Set.InjOn (fun x : α υ₀ => (⟨υ₀, x⟩ : Sigma α))
      ((fun x : α υ₀ => (⟨υ₀, x⟩ : Sigma α)) ⁻¹' ↑F) := by
    intro a _ b _ hab
    simpa using hab
  obtain ⟨x, hx⟩ :=
    Infinite.exists_notMem_finset (F.preimage (fun x : α υ₀ => (⟨υ₀, x⟩ : Sigma α)) hinj)
  exact ⟨x, fun hc => hx (Finset.mem_preimage.mpr hc)⟩

omit [DecidableEq (Sigma α)] in
/-- The inductive step: an equation with an occurrence of `h` on the left is reduced to
equations with fewer occurrences. -/
theorem conv_freePart_step {h : S.Op} (hfree : FreeSem E h) {n : Nat}
    (ih : ∀ m, m < n → ∀ (υ : S.Srt) (a b : Term S α υ), occ h a + occ h b ≤ m →
      Conv E a b → Conv (freePart E h) a b)
    {τ : S.Srt} {s t : Term S α τ} (hn : occ h s + occ h t ≤ n) (hst : Conv E s t)
    (hs : Occurs h s) : Conv (freePart E h) s t := by
  classical
  obtain ⟨args, hargs, _, hmatch⟩ := exists_innermost (E := E) hs
  obtain ⟨x, hx⟩ := exists_fresh_var (s.varFinset ∪ t.varFinset) (S.resSort h)
  have hxs : (⟨S.resSort h, x⟩ : Sigma α) ∉ s.varFinset := fun hc =>
    hx (Finset.mem_union_left _ hc)
  have hxt : (⟨S.resSort h, x⟩ : Sigma α) ∉ t.varFinset := fun hc =>
    hx (Finset.mem_union_right _ hc)
  set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
  have htarget : ¬ Occurs ρ.head ρ.target := Occurs.var_inv
  obtain ⟨u, hu⟩ := Replaces.total (E := E) ρ s
  obtain ⟨v, hv⟩ := Replaces.total (E := E) ρ t
  have hconv : Conv E u v := hfree ρ rfl τ s t u v hst hu hv
  have hlt : occ h u < occ h s := occ_replaces_lt htarget hu (hmatch _)
  have hle : occ h v ≤ occ h t := occ_replaces_le htarget hv
  have hIH : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E a b → occ h a + occ h b < n →
      Conv (freePart E h) a b := fun υ a b hab hlt' => ih _ hlt' υ a b le_rfl hab
  have hrec : Conv (freePart E h) u v := hIH _ u v hconv (by omega)
  have hsubst := conv_subst hrec (Term.substVar x (.app h rfl args))
  have hus := conv_freePart_undo hIH hargs hu (by omega) hxs
  have hvt := conv_freePart_undo hIH hargs hv (by omega) hxt
  exact Relation.EqvGen.trans _ _ _ hus
    (Relation.EqvGen.trans _ _ _ hsubst (Relation.EqvGen.symm _ _ hvt))

omit [DecidableEq S.Op] [DecidableEq (Sigma α)] in
/-- **(2) ⇒ (1) of Theorem-definition 2.2.** -/
theorem freeSyn_of_freeSem {h : S.Op} (hfree : FreeSem E h) : FreeSyn E h := by
  classical
  refine ⟨freePart E h, fun p hp => hp.1, fun p hp => ⟨hp.2.1, hp.2.2⟩, ?_⟩
  suffices H : ∀ n (τ : S.Srt) (s t : Term S α τ), occ h s + occ h t ≤ n → Conv E s t →
      Conv (freePart E h) s t from fun τ s t hst => H _ τ s t le_rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro τ s t hn hst
    by_cases hs : Occurs h s
    · exact conv_freePart_step hfree ih hn hst hs
    · by_cases ht : Occurs h t
      · refine Relation.EqvGen.symm _ _ (conv_freePart_step hfree ih ?_ ?_ ht)
        · omega
        · exact Relation.EqvGen.symm _ _ hst
      · exact Relation.EqvGen.rel _ _ (Step.of_mem (p := ⟨τ, s, t⟩) ⟨hst, hs, ht⟩)

omit [DecidableEq S.Op] [DecidableEq (Sigma α)] in
/-- **Theorem-definition 2.2**: the two characterisations of a free symbol agree. -/
theorem freeSyn_iff_freeSem {h : S.Op} : FreeSyn E h ↔ FreeSem E h :=
  ⟨freeSem_of_freeSyn, freeSyn_of_freeSem⟩

end Main

end Preliminaires
