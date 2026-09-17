import Preliminaires.FreeSymbols

/-!
# Degenerate sorts, and Corollaries 2.3 and 2.4

A sort is *degenerate* for `E` when all its terms are `E`-equal. The thesis gives the
equivalent test "two distinct variables of that sort are `E`-equal" (§2.3), which is what
the proofs of Corollaries 2.3 and 2.4 produce.

Both corollaries are about a free symbol `h` whose result sort is not degenerate.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {E : Rules S α}

/-- All terms of sort `τ` are `E`-equal. -/
def Degenerate (E : Rules S α) (τ : S.Srt) : Prop := ∀ s t : Term S α τ, Conv E s t

section

variable [DecidableEq S.Srt] [∀ τ, DecidableEq (α τ)]

omit [DecidableEq S.Srt] [∀ τ, DecidableEq (α τ)] in
/-- Two distinct convertible variables make their sort degenerate: substitute. -/
theorem degenerate_of_conv_var {τ : S.Srt} {x y : α τ} (hxy : x ≠ y)
    (h : Conv E (.var x) (.var y)) : Degenerate E τ := by
  classical
  intro s t
  have hsub := conv_subst h (Term.substAt (fun w => if w = x then s else t))
  rw [Term.subst_var, Term.subst_var, Term.substAt_self, Term.substAt_self] at hsub
  simpa [hxy.symm] using hsub

end

section Corollaries

variable [DecidableEq (Sigma α)] [∀ τ, Infinite (α τ)]

omit [DecidableEq (Sigma α)] in
/-- Two distinct variables of any sort. -/
theorem exists_two_vars (τ : S.Srt) : ∃ x y : α τ, x ≠ y := by
  classical
  obtain ⟨x, -⟩ := exists_fresh_var (∅ : Finset (Sigma α)) τ
  obtain ⟨y, hy⟩ := exists_fresh_var ({⟨τ, x⟩} : Finset (Sigma α)) τ
  exact ⟨x, y, fun hc => hy (by simp [hc])⟩

omit [DecidableEq (Sigma α)] in
/-- **Corollary 2.3.** For a free symbol of non-degenerate result sort, applications are
`E`-equal exactly when their arguments are. -/
theorem cor_2_3 {h : S.Op} (hfree : FreeSem E h)
    (hnd : ¬ Degenerate E (S.resSort h))
    {ts us : (i : Fin (S.arity h)) → Term S α (S.argSort h i)}
    (hconv : Conv E (.app h rfl ts) (.app h rfl us)) : ∀ i, Conv E (ts i) (us i) := by
  classical
  intro i₀
  by_contra hne
  -- two distinct variables of the result sort
  obtain ⟨x, x', hxx'⟩ := exists_two_vars (α := α) (S.resSort h)
  -- the first replacement hits the left-hand side and misses the right-hand side
  set ρ₁ : ElemRepl S α := ⟨h, ts, .var x⟩ with hρ₁
  have hleft : Replaces E ρ₁ (.app h rfl ts) (.var x) :=
    Replaces.hit rfl (ElemRepl.matches_app (ρ := ρ₁) rfl fun i => Relation.EqvGen.refl _)
  have hnm : ¬ ρ₁.Matches E (.app h rfl us) := by
    intro hm
    exact hne (Relation.EqvGen.symm _ _ (ElemRepl.matches_app_inv (ρ := ρ₁) hm i₀))
  have hvs : ∀ i, Replaces E ρ₁ (us i) ((Replaces.total (E := E) ρ₁ (us i)).choose) :=
    fun i => (Replaces.total (E := E) ρ₁ (us i)).choose_spec
  have hright : Replaces E ρ₁ (.app h rfl us)
      (.app h rfl fun i => (Replaces.total (E := E) ρ₁ (us i)).choose) :=
    Replaces.miss hnm hvs
  have hstep₁ : Conv E (.var x)
      (.app h rfl fun i => (Replaces.total (E := E) ρ₁ (us i)).choose) :=
    hfree ρ₁ rfl _ _ _ _ _ hconv hleft hright
  -- the second replacement hits that term and leaves the variable alone
  set vs : (i : Fin (S.arity h)) → Term S α (S.argSort h i) :=
    fun i => (Replaces.total (E := E) ρ₁ (us i)).choose with hvsdef
  set ρ₂ : ElemRepl S α := ⟨h, vs, .var x'⟩ with hρ₂
  have hleft₂ : Replaces E ρ₂ (.var x) (.var x) := Replaces.var x
  have hright₂ : Replaces E ρ₂ (.app h rfl vs) (.var x') :=
    Replaces.hit rfl (ElemRepl.matches_app (ρ := ρ₂) rfl fun i => Relation.EqvGen.refl _)
  have hstep₂ : Conv E (.var x) (.var x') :=
    hfree ρ₂ rfl _ _ _ _ _ hstep₁ hleft₂ hright₂
  -- hence the sort is degenerate
  have : DecidableEq (α (S.resSort h)) := fun a b =>
    decidable_of_iff ((⟨S.resSort h, a⟩ : Sigma α) = ⟨S.resSort h, b⟩) (by simp)
  have : DecidableEq S.Srt := fun a b =>
    Classical.propDecidable _
  exact hnd (degenerate_of_conv_var hxx' hstep₂)

omit [DecidableEq (Sigma α)] in
/-- **Corollary 2.4.** A term headed by a free symbol of non-degenerate sort is not
`E`-equal to any term avoiding that symbol. -/
theorem cor_2_4 {h : S.Op} (hfree : FreeSem E h) (hnd : ¬ Degenerate E (S.resSort h))
    {ts : (i : Fin (S.arity h)) → Term S α (S.argSort h i)}
    {t' : Term S α (S.resSort h)} (hocc : ¬ Occurs h t') :
    ¬ Conv E (.app h rfl ts) t' := by
  classical
  intro hconv
  -- a variable not occurring in `t'`
  obtain ⟨x, hx⟩ := exists_fresh_var t'.varFinset (S.resSort h)
  set ρ : ElemRepl S α := ⟨h, ts, .var x⟩ with hρ
  have hleft : Replaces E ρ (.app h rfl ts) (.var x) :=
    Replaces.hit rfl (ElemRepl.matches_app (ρ := ρ) rfl fun i => Relation.EqvGen.refl _)
  have hright : Replaces E ρ t' t' := by
    have hsub := Replaces.subst_of_not_occurs (E := E) (ρ := ρ) (l := t')
      (show ¬ Occurs ρ.head t' from hocc) (σ := Term.idSubst) (σ' := Term.idSubst)
      (fun ν z => Replaces.var z)
    simpa using hsub
  have hstep : Conv E (.var x) t' := hfree ρ rfl _ _ _ _ _ hconv hleft hright
  -- replace `x` by another variable: `t'` is untouched
  obtain ⟨y, hy⟩ := exists_fresh_var (t'.varFinset ∪ {(⟨S.resSort h, x⟩ : Sigma α)})
    (S.resSort h)
  have hxy : x ≠ y := by
    intro hc
    exact hy (by simp [hc])
  have hfix : t'.subst (Term.substVar x (.var y)) = t' := by
    refine Term.subst_eq_self_of_eq_var fun z hz => ?_
    refine Term.substVar_of_ne _ _ _ ?_
    intro hc
    exact hx (by rw [← hc]; exact hz)
  have hstep' := conv_subst hstep (Term.substVar x (.var y))
  rw [Term.subst_var, Term.substVar_self, hfix] at hstep'
  have : DecidableEq (α (S.resSort h)) := fun a b =>
    decidable_of_iff ((⟨S.resSort h, a⟩ : Sigma α) = ⟨S.resSort h, b⟩) (by simp)
  have : DecidableEq S.Srt := fun a b => Classical.propDecidable _
  exact hnd (degenerate_of_conv_var hxy
    (Relation.EqvGen.trans _ _ _ hstep (Relation.EqvGen.symm _ _ hstep')))

end Corollaries

end Preliminaires
