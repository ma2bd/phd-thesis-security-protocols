import Procedure.TermMeasure

/-!
# How §4.5's measure moves along a step

`Procedure/TermMeasure.lean` defines the seven components of `𝔪_t` and shows each is a number.
This file is the other half of §4.5: what the rules do to them. The thesis' per-rule analysis
(`lem:term_princ`, procedure.tex:6873–7307) rests on a handful of lemmas about the components
themselves, and the first of them is `lem:subst_phiN` (procedure.tex:6276–6310): **what a
first-order substitution does to the narrowable terms**.

The statement is about a step of the shape `Σ₁ = (Φ; Ψ; 𝒞; 𝒩₁; σ)μ` with `𝒩μ ⊆ 𝒩₁` and
`supp(μ)μ ⊆ st(𝒩₁)` — which is the shape of `Narrowing`'s and `Constrain`'s outputs, both of which
apply a unifier and mark its support's images normal. The conclusion `Narr(Σ₁) ⊆ Narr(Σ)μ` is what
makes those two rules *not raise* the first component, and the thesis reads the first component's
*drop* off the same inclusion.

Two things make it work, and both are the hypotheses: a subterm of `Φμ, 𝒞μ` is either a
substituted subterm of `Φ, 𝒞` or a subterm of something `μ` puts at a variable, and the second
kind is in `st(𝒩₁)` and so not narrowable; and a term already asked to be normal stays so, since
`𝒩μ ⊆ 𝒩₁`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The terms of a substituted system -/

section Subst

/-- **The terms a substituted item carries are the item's, substituted.** -/
theorem XItem.measVals_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.measVals (XItem.substFo μ it)
      = (XItem.measVals it).map fun q => (⟨q.1, Val.isubst (diag μ) q.2⟩ : XVal S α ι) := by
  cases it <;> rfl

/-- **A normality condition carries none**, so the conditions a rule adds contribute nothing to
`st¹(Φ, 𝒞)` — the coincidence `xSt` is built on. -/
theorem measVals_xNorms (e : ElemRepl S α) :
    ∀ it ∈ xNorms (ι := ι) e, XItem.measVals it = [] := by
  intro it hit
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  rfl

/-- **And neither do the records of `σ`.** -/
theorem measVals_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    ∀ it ∈ xRecordsFo (ι := ι) xs μ, XItem.measVals it = [] := by
  intro it hit
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  rfl

/-- **The terms of a concatenation.** -/
theorem xSt_append (Γ Δ : XSystem S α ι) (i : ι) :
    xSt (Γ ++ Δ) i = xSt Γ i ∪ xSt Δ i := by
  rw [xSt, xSt, xSt, List.flatMap_append]
  ext q
  simp only [Set.mem_iUnion₂, Set.mem_union]
  constructor
  · rintro ⟨w, hw, hqw⟩
    rcases List.mem_append.mp hw with hc | hc
    · exact Or.inl ⟨w, hc, hqw⟩
    · exact Or.inr ⟨w, hc, hqw⟩
  · rintro (⟨w, hw, hqw⟩ | ⟨w, hw, hqw⟩)
    · exact ⟨w, List.mem_append_left _ hw, hqw⟩
    · exact ⟨w, List.mem_append_right _ hw, hqw⟩

/-- **A block carrying no terms contributes none.** -/
theorem xSt_eq_empty (Γ : XSystem S α ι) (i : ι) (h : ∀ it ∈ Γ, XItem.measVals it = []) :
    xSt Γ i = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun q hq => ?_
  obtain ⟨w, hw, -⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  rw [h it hit] at hwit
  exact absurd hwit (by simp)

/-- **A subterm of the substituted system is either a substituted subterm or a subterm of
something the substitution puts at a variable** — and in the second case the variable itself is
one of the system's terms, which is what the identity case needs. -/
theorem mem_xSt_substFo {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    {q : STerm S α} (hq : q ∈ xSt (xSubstFo μ Γ) i) :
    (∃ p ∈ xSt Γ i, q = ⟨p.1, p.2.subst μ⟩) ∨
      ∃ x : Sigma α, (⟨x.1, Term.var x.2⟩ : STerm S α) ∈ xSt Γ i ∧
        q ∈ (μ x.1 x.2).subterms := by
  classical
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rw [XItem.measVals_substFo] at hwit
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwit
  have hjtv : (v : XVal S α ι) ∈ Γ.flatMap XItem.measVals :=
    List.mem_flatMap.mpr ⟨jt, hjt, hv⟩
  have hqw' : q ∈ ((v.2 i).subst μ).subterms := hqw
  rcases Term.subterms_subst (v.2 i) μ hqw' with hc | hc
  · obtain ⟨p, hp, rfl⟩ := hc
    exact Or.inl ⟨p, Set.mem_biUnion hjtv hp, rfl⟩
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨x, hx, hc⟩ := hc
    exact Or.inr ⟨x, Set.mem_biUnion hjtv
      (Term.var_mem_subterms (Finset.mem_coe.mp hx)), hc⟩

end Subst

/-! ## `lem:subst_phiN`: the narrowable terms under a substitution -/

section SubstNarr

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`lem:subst_phiN`** (procedure.tex:6276–6310), the half the per-rule lemmas use:
`Narr(Σ₁) ⊆ Narr(Σ)μ`. The hypotheses are the thesis': the terms of `Σ₁` are those of `Σμ`, the
conditions of `𝒩` survive the substitution into `𝒩₁`, and whatever `μ` moves it moves into
`st(𝒩₁)`. -/
theorem xNarrSet_substFo_subset {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hst : xSt Δ i ⊆ xSt (xSubstFo μ Γ) i)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarrSet R Δ i ⊆ (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i := by
  intro q hq
  obtain ⟨hqst, hqN, hqcr⟩ := hq
  rcases mem_xSt_substFo (hst hqst) with ⟨p, hp, rfl⟩ | ⟨x, hx, hc⟩
  · refine ⟨p, ⟨hp, fun hcc => hqN (hNμ p hcc), fun hcc => hqcr ?_⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Term.subst_eq_self_of_closed hcc.1]
      exact hcc.1
    · rw [Term.subst_eq_self_of_closed hcc.1]
      exact hcc.2
  · by_cases hfix : μ x.1 x.2 = Term.var x.2
    · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨⟨x.1, Term.var x.2⟩, ⟨hx, fun hcc => hqN ?_, fun hcc => ?_⟩, ?_⟩
      · have := hNμ _ hcc
        rwa [Term.subst_var, hfix] at this
      · exact absurd hcc.1 (by simp)
      · change (⟨x.1, (Term.var x.2).subst μ⟩ : STerm S α) = ⟨x.1, Term.var x.2⟩
        rw [Term.subst_var, hfix]
    · exact absurd (mem_xStNorm_of_mem_subterms (hsupp x hfix) hc) hqN

/-- **So the first component does not rise**, which is how `Narrowing` and `Constrain` enter
`lem:term_princ`. -/
theorem xNarr_le_of_substFo [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hst : xSt Δ i ⊆ xSt (xSubstFo μ Γ) i)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarr R Δ i ≤ xNarr R Γ i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_substFo_subset hst hNμ hsupp)
      ((xNarrSet_finite Γ i).image _))
    (Set.ncard_image_le (xNarrSet_finite Γ i))

end SubstNarr

/-! ## `lem:nres_idempot`: the unresolved variables under an idempotent unifier

The fifth component counts the first-order variables of `Φ` and `𝒞`. A unifier the procedure
applies is **idempotent** and creates no variables — its support and its images' variables are
already among those it is read over — and that is exactly what makes the count drop: the variables
it puts there are outside its own support, so the support's variables are gone and nothing new has
come in. The thesis' second half is what `lem:term_preres` turns into "if the fifth component did
not move, the unifier was the identity", and with it `Project` either resolves something or changes
nothing at all.
-/

section Nres

variable [DecidableEq (Sigma α)]

/-- **`lem:nres_idempot`** (procedure.tex:6315–6336), in the sharp form its proof gives: the
variables of the substituted system are the old ones **outside the unifier's support**. -/
theorem xNresSet_substFo_subset {μ : Subst S α α} {Γ : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2) :
    xNresSet (xSubstFo μ Γ) ⊆ {p : Sigma α | p ∈ xNresSet Γ ∧ μ p.1 p.2 = Term.var p.2} := by
  intro p' hp'
  obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp'
  obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp (by simpa using hw)
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rw [XItem.measVals_substFo] at hwit
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwit
  have hvmem : (v : XVal S α ι) ∈ Γ.flatMap XItem.measVals :=
    List.mem_flatMap.mpr ⟨jt, hjt, hv⟩
  rw [Val.vars_isubst_diag] at hpw
  obtain ⟨x, hx, hp'x⟩ := Set.mem_iUnion₂.mp hpw
  have hxmem : x ∈ xNresSet Γ := Set.mem_biUnion hvmem hx
  by_cases hfix : μ x.1 x.2 = Term.var x.2
  · rw [hfix, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hp'x
    subst hp'x
    exact ⟨hxmem, hfix⟩
  · exact himg x hfix p' (Finset.mem_coe.mp hp'x)

/-- **So the fifth component does not rise.** -/
theorem xNres_le_of_substFo [Finite ι] {μ : Subst S α α} {Γ : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2) :
    xNres (xSubstFo μ Γ) ≤ xNres Γ :=
  xNres_le_of_subset fun _ hp => ((xNresSet_substFo_subset himg) hp).1

/-- **And if it does not drop, the unifier was the identity** — the thesis' second half, which is
what makes `Project` either resolve a variable or leave `σ` alone. -/
theorem substFo_eq_id_of_xNres_eq [Finite ι] {μ : Subst S α α} {Γ : XSystem S α ι}
    (hsupp : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ xNresSet Γ)
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2)
    (heq : xNres (xSubstFo μ Γ) = xNres Γ) (τ : S.Srt) (x : α τ) : μ τ x = Term.var x := by
  by_contra hfix
  have hlt : xNres (xSubstFo μ Γ) < xNres Γ := by
    refine Set.ncard_lt_ncard ⟨fun _ hp => ((xNresSet_substFo_subset himg) hp).1, ?_⟩
      (xNresSet_finite Γ)
    intro hc
    exact hfix (((xNresSet_substFo_subset himg) (hc (hsupp ⟨τ, x⟩ hfix))).2)
  exact absurd heq (by omega)

end Nres

/-! ## `lem:comp_ell`: the levels of the secrets

The third component is `ℓ(Σ) = ∑_{t ∈ Secr(Σ)} ℓ(Σ,t)`, and the thesis bounds it in two steps: a
secret of the new system is a secret of the old one, carried along by whatever substitution the
step applied, and it is visible no higher than it was. The second step is the content — "visible at
`k`" is witnessed by a recipe, and the step's own hypothesis replays that recipe below `⪯`, which
is what keeps both `maxpar` and `maxar` under `k`.

Here the replay is taken as the hypothesis `hvis`, in the form the per-rule lemmas supply it: what
was visible at `k` is still visible at `k`. The fallback level is `k₀ + 1` and `k₀` is a reading of
the list rather than a global constant, so the other hypothesis is that the step publishes no new
parameter — which none of the ten rules does.
-/

section Level

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`lem:comp_ell`, the per-secret half**: a secret visible no higher than it was has no greater
level. -/
theorem xLevel_le_of_visible_mono {μ : Subst S α α} {Γ Δ : XSystem S α ι} {q : STerm S α}
    (hpars : nPars Δ ≤ nPars Γ)
    (hvis : ∀ k : ℕ, XVisibleAt R Γ q k → XVisibleAt R Δ ⟨q.1, q.2.subst μ⟩ k) :
    xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q := by
  have hne : ({k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1}).Nonempty := ⟨_, Or.inr rfl⟩
  have hmem : xLevel R Γ q ∈ {k | XVisibleAt R Γ q k} ∪ {nPars Γ + 1} := Nat.sInf_mem hne
  rcases hmem with hc | hc
  · exact xLevel_le_of_visibleAt (hvis _ hc)
  · rw [Set.mem_singleton_iff] at hc
    rw [hc]
    exact le_trans (xLevel_le Δ _) (by omega)

/-- **`lem:comp_ell`** (procedure.tex:6583–6625): the third component does not rise. -/
theorem xLevelSum_le [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι} (hR : R.Finite)
    (hsecr : xSecrSet R Δ ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ)
    (hlev : ∀ q ∈ xSecrSet R Γ,
      xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q) :
    xLevelSum R Δ ≤ xLevelSum R Γ := by
  classical
  have hfinΓ := xSecrSet_finite hR Γ
  have hfinΔ := xSecrSet_finite hR Δ
  rw [xLevelSum, xLevelSum, finsum_mem_eq_finite_toFinset_sum _ hfinΔ,
    finsum_mem_eq_finite_toFinset_sum _ hfinΓ]
  have hsub : hfinΔ.toFinset ⊆
      hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hsecr (Set.Finite.mem_toFinset _ |>.mp hq)
    exact Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr hp)
  calc ∑ q ∈ hfinΔ.toFinset, xLevel R Δ q
      ≤ ∑ q ∈ hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α),
          xLevel R Δ q := Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) :=
        Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
    _ ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Γ q :=
        Finset.sum_le_sum fun q hq => hlev q (Set.Finite.mem_toFinset _ |>.mp hq)

end Level

end Procedure
