import Preliminaires.Replacement
import Preliminaires.Size
import Mathlib.Data.Fintype.EquivFin

/-!
# (2) ⇒ (1) of Theorem-definition 2.2

The thesis proves this direction by mapping each equation `T ≐ S` of `E` to an `h`-free
equation `α(T ≐ S)`, and concludes with "chaque `T ≐ S` est une instance de `α(T ≐ S)`".
That last claim is false: the replacement modulo `E` also replaces subterms `h(V)` with
`V =_E U`, so substituting `x ↦ S₁` back only returns terms *`E`-equal* to `T` and `S`,
and deriving those equalities from `E₀` is exactly what has to be proved.

The repair, formalised here:

* take `E₀` to be the `h`-free equations of the theory (`freePart`);
* prove `Conv E s t → Conv E₀ s t` by strong induction on the number of occurrences of `h`
  in `s` and `t`;
* at each step pick an *innermost* occurrence `h(args)`, so that `args` is `h`-free and the
  equations `wᵢ ≐ argsᵢ` needed to undo the replacement have strictly fewer occurrences of
  `h`, which is what makes the induction go through.

Variables are assumed infinite, as in §2.1 of the thesis, so that a fresh `x` exists.
-/

namespace Preliminaires

open ARS Relation

variable {S : Signature} {α : Type} {E : Rules S α}

/-! ## Occurrences -/

theorem Occurs.var_inv {h : S.Op} {x : α} : ¬ Occurs h (.var x : Term S α) := by
  intro hc; cases hc

theorem Occurs.app_inv {h f : S.Op} {ts : Fin (S.arity f) → Term S α}
    (hocc : Occurs h (.app f ts)) : f = h ∨ ∃ i, Occurs h (ts i) := by
  cases hocc with
  | head => exact Or.inl rfl
  | arg i hi => exact Or.inr ⟨i, hi⟩

/-- `a` is `b` or a proper subterm of `b`. -/
def SubOrSelf (a b : Term S α) : Prop := a = b ∨ IsProperSubterm a b

theorem SubOrSelf.var_inv {a : Term S α} {x : α} (h : SubOrSelf a (.var x)) : a = .var x := by
  rcases h with rfl | hsub
  · rfl
  · cases hsub

theorem SubOrSelf.app_inv {a : Term S α} {f : S.Op} {ts : Fin (S.arity f) → Term S α}
    (h : SubOrSelf a (.app f ts)) : a = .app f ts ∨ ∃ i, SubOrSelf a (ts i) := by
  rcases h with rfl | hsub
  · exact Or.inl rfl
  · cases hsub with
    | direct ts i => exact Or.inr ⟨i, Or.inl rfl⟩
    | nested ts i hi => exact Or.inr ⟨i, Or.inr hi⟩

section Occ

variable [DecidableEq S.Op]

/-- The number of occurrences of `h` in a term. -/
def occ (h : S.Op) : Term S α → Nat
  | .var _ => 0
  | .app f ts => (if f = h then 1 else 0) + ∑ i, occ h (ts i)

@[simp] theorem occ_var (h : S.Op) (x : α) : occ h (.var x : Term S α) = 0 := rfl

@[simp] theorem occ_app (h f : S.Op) (ts : Fin (S.arity f) → Term S α) :
    occ h (.app f ts) = (if f = h then 1 else 0) + ∑ i, occ h (ts i) := rfl

theorem occ_eq_zero_iff {h : S.Op} {t : Term S α} : occ h t = 0 ↔ ¬ Occurs h t := by
  induction t with
  | var x => simpa using Occurs.var_inv
  | app f ts ih =>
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
      have hf : f ≠ h := fun hc => hnocc (hc ▸ Occurs.head)
      have hall : ∀ i, occ h (ts i) = 0 := fun i =>
        (ih i).mpr fun hc => hnocc (Occurs.arg i hc)
      simp [hf, hall]

theorem occ_arg_lt {h : S.Op} {ts : Fin (S.arity h) → Term S α} (i : Fin (S.arity h)) :
    occ h (ts i) < occ h (.app h ts) := by
  have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
    Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hif : (if h = h then 1 else 0) = 1 := by simp
  rw [occ_app, hif]
  omega

theorem occ_le_of_subOrSelf {h : S.Op} {a b : Term S α} (hsub : SubOrSelf a b) :
    occ h a ≤ occ h b := by
  rcases hsub with rfl | hsub
  · exact le_rfl
  · induction hsub with
    | @direct f ts i =>
      have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
        Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occ_app]
      omega
    | @nested f ts i a _ ih =>
      have hle : occ h (ts i) ≤ ∑ j, occ h (ts j) :=
        Finset.single_le_sum (f := fun j => occ h (ts j)) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      simp only [occ_app]
      omega

omit [DecidableEq S.Op] in
/-- An innermost occurrence: a subterm `h(args)` whose arguments are `h`-free. -/
theorem exists_innermost {h : S.Op} {t : Term S α} (hocc : Occurs h t) :
    ∃ args : Fin (S.arity h) → Term S α,
      (∀ i, ¬ Occurs h (args i)) ∧ SubOrSelf (.app h args) t := by
  classical
  induction t with
  | var x => exact absurd hocc Occurs.var_inv
  | app f ts ih =>
    by_cases hargs : ∃ i, Occurs h (ts i)
    · obtain ⟨i, hi⟩ := hargs
      obtain ⟨args, hfree, hsub⟩ := ih i hi
      refine ⟨args, hfree, Or.inr ?_⟩
      rcases hsub with heq | hsub
      · rw [heq]; exact IsProperSubterm.direct ts i
      · exact IsProperSubterm.nested ts i hsub
    · have hargs' : ∀ i, ¬ Occurs h (ts i) := fun i hi => hargs ⟨i, hi⟩
      rcases hocc.app_inv with rfl | ⟨i, hi⟩
      · exact ⟨ts, hargs', Or.inl rfl⟩
      · exact absurd hi (hargs' i)

/-! ## Replacement decreases the number of occurrences -/

theorem occ_replaces_le {ρ : ElemRepl S α} (htarget : ¬ Occurs ρ.head ρ.target)
    {t u : Term S α} (h : Replaces E ρ t u) : occ ρ.head u ≤ occ ρ.head t := by
  induction h with
  | var x => simp
  | hit hm => rw [occ_eq_zero_iff.mpr htarget]; exact Nat.zero_le _
  | @miss f ts us _ _ ih =>
    simp only [occ_app]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) _

theorem occ_replaces_lt {ρ : ElemRepl S α} (htarget : ¬ Occurs ρ.head ρ.target)
    {t u : Term S α} (h : Replaces E ρ t u)
    (hsub : SubOrSelf (.app ρ.head ρ.args) t) : occ ρ.head u < occ ρ.head t := by
  induction h with
  | var x =>
    exact absurd hsub.var_inv (by simp)
  | @hit t hm =>
    obtain ⟨ws, rfl, _⟩ := hm
    have hif : (if ρ.head = ρ.head then 1 else 0) = 1 := by simp
    rw [occ_eq_zero_iff.mpr htarget, occ_app, hif]
    omega
  | @miss f ts us hnm hall ih =>
    rcases hsub.app_inv with heq | ⟨i, hi⟩
    · exact absurd ⟨ρ.args, heq.symm, fun j => Relation.EqvGen.refl _⟩ hnm
    · have hlt : occ ρ.head (us i) < occ ρ.head (ts i) := ih i hi
      have hle : ∀ j, occ ρ.head (us j) ≤ occ ρ.head (ts j) := fun j =>
        occ_replaces_le htarget (hall j)
      have hsum : ∑ j, occ ρ.head (us j) < ∑ j, occ ρ.head (ts j) :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
      simp only [occ_app]
      omega

end Occ

/-! ## The `h`-free part of the theory -/

/-- The `h`-free equations that `E` proves. This is the `E₀` of condition (1). -/
def freePart (E : Rules S α) (h : S.Op) : Rules S α :=
  {p | Conv E p.1 p.2 ∧ ¬ Occurs h p.1 ∧ ¬ Occurs h p.2}

section Main

variable [DecidableEq S.Op] [DecidableEq α]

/-- Undoing a replacement: substituting the replaced subterm back for `x` returns a term
`E₀`-equal to the original. The hypothesis `hIH` supplies the equations `wᵢ ≐ argsᵢ`, which
have fewer occurrences of `h`. -/
theorem conv_freePart_undo {h : S.Op} {args : Fin (S.arity h) → Term S α} {x : α} {n : Nat}
    (hIH : ∀ a b : Term S α, Conv E a b → occ h a + occ h b < n → Conv (freePart E h) a b)
    (hargs : ∀ i, ¬ Occurs h (args i)) {s u : Term S α}
    (hs : Replaces E ⟨h, args, .var x⟩ s u) :
    occ h s ≤ n → x ∉ s.varFinset →
      Conv (freePart E h) s (u.subst fun z => if z = x then .app h args else .var z) := by
  induction hs with
  | var y =>
    intro _ hx
    have hy : y ≠ x := by
      intro hc
      exact hx (by simp [hc])
    have hsub : (Term.var y : Term S α).subst
        (fun z => if z = x then Term.app h args else Term.var z) = Term.var y := by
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
    have h1 : occ h (args i) = 0 := occ_eq_zero_iff.mpr (hargs i)
    have h2 : occ h (ws i) < occ h (.app h ws) := occ_arg_lt i
    omega
  | @miss f ts us hnm hall ih =>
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

variable [Infinite α]

omit [DecidableEq α] in
/-- The inductive step: an equation with an occurrence of `h` on the left is reduced to
equations with fewer occurrences. -/
theorem conv_freePart_step {h : S.Op} (hfree : FreeSem E h) {n : Nat}
    (ih : ∀ m, m < n → ∀ a b : Term S α, occ h a + occ h b ≤ m → Conv E a b →
      Conv (freePart E h) a b)
    {s t : Term S α} (hn : occ h s + occ h t ≤ n) (hst : Conv E s t) (hs : Occurs h s) :
    Conv (freePart E h) s t := by
  classical
  obtain ⟨args, hargs, hsub⟩ := exists_innermost hs
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (s.varFinset ∪ t.varFinset)
  have hxs : x ∉ s.varFinset := fun hc => hx (Finset.mem_union_left _ hc)
  have hxt : x ∉ t.varFinset := fun hc => hx (Finset.mem_union_right _ hc)
  set ρ : ElemRepl S α := ⟨h, args, .var x⟩ with hρ
  have htarget : ¬ Occurs ρ.head ρ.target := Occurs.var_inv
  obtain ⟨u, hu⟩ := Replaces.total (E := E) ρ s
  obtain ⟨v, hv⟩ := Replaces.total (E := E) ρ t
  have hconv : Conv E u v := hfree ρ rfl s t u v hst hu hv
  have hlt : occ h u < occ h s := occ_replaces_lt htarget hu hsub
  have hle : occ h v ≤ occ h t := occ_replaces_le htarget hv
  have hIH : ∀ a b : Term S α, Conv E a b → occ h a + occ h b < n →
      Conv (freePart E h) a b := fun a b hab hlt' => ih _ hlt' a b le_rfl hab
  have hrec : Conv (freePart E h) u v := hIH u v hconv (by omega)
  have hsubst := conv_subst hrec (fun z => if z = x then .app h args else .var z)
  have hus := conv_freePart_undo hIH hargs hu (by omega) hxs
  have hvt := conv_freePart_undo hIH hargs hv (by omega) hxt
  exact Relation.EqvGen.trans _ _ _ hus
    (Relation.EqvGen.trans _ _ _ hsubst (Relation.EqvGen.symm _ _ hvt))

omit [DecidableEq S.Op] [DecidableEq α] in
/-- **(2) ⇒ (1) of Theorem-definition 2.2.** If replacements headed by `h` preserve
`E`-equality, then the `h`-free equations of the theory already generate it. -/
theorem freeSyn_of_freeSem {h : S.Op} (hfree : FreeSem E h) : FreeSyn E h := by
  classical
  refine ⟨freePart E h, fun p hp => hp.1, fun p hp => ⟨hp.2.1, hp.2.2⟩, ?_⟩
  suffices H : ∀ n (s t : Term S α), occ h s + occ h t ≤ n → Conv E s t →
      Conv (freePart E h) s t from fun s t hst => H _ s t le_rfl hst
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s t hn hst
    by_cases hs : Occurs h s
    · exact conv_freePart_step hfree ih hn hst hs
    · by_cases ht : Occurs h t
      · refine Relation.EqvGen.symm _ _ (conv_freePart_step hfree ih ?_ ?_ ht)
        · omega
        · exact Relation.EqvGen.symm _ _ hst
      · exact Relation.EqvGen.rel _ _ (Step.of_mem ⟨hst, hs, ht⟩)

omit [DecidableEq S.Op] [DecidableEq α] in
/-- **Theorem-definition 2.2**: the two characterisations of a free symbol agree. -/
theorem freeSyn_iff_freeSem {h : S.Op} : FreeSyn E h ↔ FreeSem E h :=
  ⟨freeSem_of_freeSyn, freeSyn_of_freeSem⟩

end Main

end Preliminaires
