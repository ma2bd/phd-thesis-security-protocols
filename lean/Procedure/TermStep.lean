import Procedure.Rename
import Procedure.TermMeasure

/-!
# How §4.5's measure moves along a step

`Procedure/TermMeasure.lean` defines the seven components of `𝔪_t` and shows each is a number. This
file is the other half of §4.5: what the rules do to them. The thesis' per-rule analysis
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

/-- **The terms of a block are the system's**, as soon as each value the block carries is one of
the system's terms — which is how `Imitate`'s fresh constraints enter, their values being the
arguments of the term it takes apart. -/
theorem xSt_mono_of_mem {L Γ : XSystem S α ι} {i : ι}
    (h : ∀ q ∈ L.flatMap XItem.measVals, (⟨q.1, q.2 i⟩ : STerm S α) ∈ xSt Γ i) :
    xSt L i ⊆ xSt Γ i := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  exact mem_xSt_of_mem_subterms (h q hq) hwq

/-- **A value of a block that is one of the system's own values** contributes nothing new to
either reading. -/
theorem mem_xSt_of_mem_flatMap {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ Γ.flatMap XItem.measVals) (i : ι) : (⟨q.1, q.2 i⟩ : STerm S α) ∈ xSt Γ i :=
  Set.mem_biUnion hq (Term.self_mem_subterms _)

/-- **The values a substituted system carries are the substituted values.** -/
theorem flatMap_measVals_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    (xSubstFo μ Γ).flatMap XItem.measVals
      = (Γ.flatMap XItem.measVals).map
          fun q => (⟨q.1, Val.isubst (diag μ) q.2⟩ : XVal S α ι) := by
  rw [xSubstFo, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun it _ => XItem.measVals_substFo μ it

/-- **An item of a block is an item of the system, or carries no value at all** — the shape every
rule's output comes in, its new items being records. -/
theorem flatMap_measVals_mono_of_items {L Γ : XSystem S α ι}
    (h : ∀ it ∈ L, it ∈ Γ ∨ XItem.measVals it = ([] : List (XVal S α ι))) :
    ∀ q ∈ L.flatMap XItem.measVals, q ∈ Γ.flatMap XItem.measVals := by
  intro q hq
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  rcases h it hit with hc | hc
  · exact List.mem_flatMap.mpr ⟨it, hc, hqit⟩
  · rw [hc] at hqit
    exact absurd hqit (by simp)

/-- **The same, read item by item**: an item of the block is an item of the system, or carries no
value at all — the shape `Coalesce` and `Project` come in, their new items being records. -/
theorem xSt_mono_of_items {L Γ : XSystem S α ι} {i : ι}
    (h : ∀ it ∈ L, it ∈ Γ ∨ XItem.measVals it = ([] : List (XVal S α ι))) :
    xSt L i ⊆ xSt Γ i := by
  refine xSt_mono_of_mem fun q hq => ?_
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  rcases h it hit with hc | hc
  · exact mem_xSt_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩) i
  · rw [hc] at hqit
    exact absurd hqit (by simp)

/-- **The normality conditions a block carries are the system's**, which is the other half of
both. -/
theorem xStNorm_mono_of_mem {Γ L : XSystem S α ι} {i : ι}
    (h : ∀ p : XVal S α ι, XItem.norm p.2 ∈ Γ → XItem.norm p.2 ∈ L) :
    xStNorm Γ i ⊆ xStNorm L i := by
  intro q hq
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  exact Set.mem_biUnion (h w hw) hqw

/-- **A second-order substitution leaves the values alone**, so the three pre-resolution rules'
record of the recipe they resolve changes none of the system's terms. -/
theorem XItem.measVals_substSo (θ : Subst S α α) (it : XItem S α ι) :
    XItem.measVals (XItem.substSo θ it) = XItem.measVals it := by
  cases it <;> rfl

theorem flatMap_measVals_xSubstSo (θ : Subst S α α) (Γ : XSystem S α ι) :
    (xSubstSo θ Γ).flatMap XItem.measVals = Γ.flatMap XItem.measVals := by
  rw [xSubstSo, List.flatMap_map]
  exact List.flatMap_congr fun it _ => XItem.measVals_substSo θ it

@[simp] theorem xSt_xSubstSo (θ : Subst S α α) (Γ : XSystem S α ι) (i : ι) :
    xSt (xSubstSo θ Γ) i = xSt Γ i := by
  rw [xSt, xSt, flatMap_measVals_xSubstSo]

/-- **And so the normality conditions are the same.** -/
@[simp] theorem xNormVals_xSubstSo_eq (θ : Subst S α α) (Γ : XSystem S α ι) :
    xNormVals (xSubstSo θ Γ) = xNormVals Γ := by
  ext p
  rw [mem_xNormVals, mem_xNormVals, xSubstSo]
  constructor
  · intro hp
    obtain ⟨it, hit, hite⟩ := List.mem_map.mp hp
    cases it <;> simp only [XItem.substSo, XItem.norm.injEq, reduceCtorEq] at hite
    obtain ⟨rfl, hh⟩ := hite
    rw [← eq_of_heq hh]
    exact hit
  · intro hp
    exact List.mem_map.mpr ⟨XItem.norm p.2, hp, rfl⟩

@[simp] theorem xStNorm_xSubstSo (θ : Subst S α α) (Γ : XSystem S α ι) (i : ι) :
    xStNorm (xSubstSo θ Γ) i = xStNorm Γ i := by
  rw [xStNorm, xStNorm, xNormVals_xSubstSo_eq]

/-- **The variables of the values are read off the same flatMap**, so a second-order substitution
does not move them either. -/
@[simp] theorem xNresSet_xSubstSo [DecidableEq (Sigma α)] (θ : Subst S α α)
    (Γ : XSystem S α ι) : xNresSet (xSubstSo θ Γ) = xNresSet Γ := by
  rw [xNresSet, xNresSet, flatMap_measVals_xSubstSo]

/-- **The values `Relate` leaves are the values it was given**: its constraint asks for the value
of a rule the frame already has, its normality condition carries that same value, and its equation
carries none. -/
theorem measVals_subset_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) :
    ∀ q ∈ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]).flatMap XItem.measVals, q ∈ Γ.flatMap XItem.measVals := by
  have ht₀ : (⟨τ, t₀⟩ : XVal S α ι) ∈ Γ.flatMap XItem.measVals :=
    List.mem_flatMap.mpr ⟨XItem.know M₀ t₀, hrule, List.mem_singleton_self _⟩
  intro q hq
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_append, List.mem_cons] at hit
  rcases hit with hc | rfl | rfl | rfl | hc
  · exact List.mem_flatMap.mpr ⟨it, hc, hqit⟩
  · obtain rfl : q = ⟨τ, t₀⟩ := List.mem_singleton.mp hqit
    exact ht₀
  · exact absurd hqit (by simp [XItem.measVals])
  · exact absurd hqit (by simp [XItem.measVals])
  · exact absurd hc (by simp)

/-- **So the narrowable terms it leaves are the narrowable terms it was given** — the inclusion the
third and fourth components take as a hypothesis. -/
theorem xNarrSet_subset_relate [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (i : ι) :
    xNarrSet R (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]) i ⊆ xNarrSet R Γ i := by
  intro q hq
  refine ⟨xSt_mono_of_mem
    (fun r hr => mem_xSt_of_mem_flatMap (measVals_subset_relate hrule r hr) i) hq.1,
    fun hc => hq.2.1 ?_, hq.2.2⟩
  exact xStNorm_mono_of_mem (fun r hr => List.mem_append_left _ hr) hc

/-- **The shape `Relate` leaves, read as a rule-free block step.** -/
theorem relate_eq_block {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} :
    xSubstFo (Term.idSubst : Subst S α α)
        (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
          XItem.norm t₀] ++ ([] : XSystem S α ι))
        ++ xRecordsFo ([] : List (Sigma α)) Term.idSubst
      = Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
          XItem.norm t₀] := by
  simp [xSubstFo, xRecordsFo, List.map_id'' XItem.substFo_id]

end Subst

/-! ## The terms of a system under a unifier -/

section SubstSt

/-- **What the unification algorithm has to give for `|Σμ|¹_st ≤ |Σ|¹_st`**: every
subterm of what `μ` puts at a variable is a **substituted term of the system**.

The thesis says the bound "découle de la définition de l'unificateur principal `μ`" and marks the
step with a query of its own (procedure.tex:6663–6665). What it cannot be is "the images of `μ`
are *subterms* of the terms unified": unify `f(x,y)` with `f(g(y),h(z))` and the most general
unifier is `{x ↦ g(h(z)), y ↦ h(z)}`, whose first image is a subterm of neither. What is true, and
what the algorithm gives, is this: `g(h(z)) = (g(y))μ`, the instance of a subterm. -/
def XMguClosed (Γ : XSystem S α ι) (i : ι) (μ : Subst S α α) : Prop :=
  ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
    q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' xSt Γ i

/-- **And §2.2 supplies it**: *every* most general unifier of one pair of the system's own terms has
every node of every image an *instance* of a node of the pair (`MguClosed.of_mgu`), and the system's
terms are closed under subterms, so an instance of a node of the pair is an instance of a term of
the system.

This is the bridge, and the rules supply its hypothesis: each rule that unifies records that its
unifier is most general (`hmgu`). -/
theorem xMguClosed_of_mgu {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι} {τ : S.Srt}
    {u v : Term S α τ} (hu : (⟨τ, u⟩ : STerm S α) ∈ xSt Γ i)
    (hv : (⟨τ, v⟩ : STerm S α) ∈ xSt Γ i)
    (h : Mgu μ [(⟨τ, u, v⟩ : Rule S α)]) : XMguClosed Γ i μ := by
  replace h := MguClosed.of_mgu h
  intro x hx q hq
  obtain ⟨w, hw, rfl⟩ := h x hx q hq
  obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
  obtain rfl := List.mem_singleton.mp he
  refine ⟨w, ?_, rfl⟩
  rcases hwe with hc | hc
  · exact mem_xSt_of_mem_subterms hu hc
  · exact mem_xSt_of_mem_subterms hv hc

/-- **And `Project` supplies it outright**: the pair that rule unifies is a rule's value against a
constraint's, both of them the system's own terms, so `XMguClosed` — which reads the images against
*the system* — is the right reading there, unlike at the three rules that unify against a rewrite
rule. This is `XPhaseConv`'s `cl` discharged at the only priority rule that unifies. -/
theorem xMguClosed_of_project {Γ₁ Γ₂ : XSystem S α ι} {i : ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (k : Fin (S.arity f)) → Val S α ι (S.argSort f k)} {μ : Subst S α α}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) M t)
    (hmgu : ∀ j : ι, Mgu μ [(⟨τ, t j, Term.app f hf fun k => ts k j⟩ : Rule S α)]) :
    XMguClosed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) i μ :=
  xMguClosed_of_mgu
    (mem_xSt_of_mem_measVals (q := ⟨τ, t⟩) hrule (by simp [XItem.measVals]) i)
    (mem_xSt_of_mem_measVals (q := ⟨τ, fun j => Term.app f hf fun k => ts k j⟩)
      (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i)
    (hmgu i)

/-- **The terms of a substituted system are substituted terms of a set the step bounds**, which is
what the bound on the number of them comes to.

The set is a parameter because `XMguClosed` — the images' nodes being instances of the *system's*
terms — is **too strong at the rules that unify against a rewrite rule**: there the
unifier's images may mention the rule's own variables, and the right reading allows the nodes of
`ℛ` as well, which is exactly what the `+ |ℛ|_st` in the bound pays for. -/
theorem xSt_substFo_subset_image_of_mem {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    {W : Set (STerm S α)} (hst : xSt Γ i ⊆ W)
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) '' W) :
    xSt (xSubstFo μ Γ) i ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' W := by
  intro q hq
  rcases mem_xSt_substFo hq with ⟨p, hp, rfl⟩ | ⟨x, hx, hc⟩
  · exact ⟨p, hst hp, rfl⟩
  · by_cases hfix : μ x.1 x.2 = Term.var x.2
    · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨⟨x.1, Term.var x.2⟩, hst hx, ?_⟩
      change (⟨x.1, (Term.var x.2).subst μ⟩ : STerm S α) = ⟨x.1, Term.var x.2⟩
      rw [Term.subst_var, hfix]
    · exact hcl x hfix q hc

/-- **And at `XMguClosed` itself**, where the set is the system's own terms. -/
theorem xSt_substFo_subset_image {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    (hcl : XMguClosed Γ i μ) :
    xSt (xSubstFo μ Γ) i ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSt Γ i :=
  xSt_substFo_subset_image_of_mem subset_rfl hcl

/-- **The same when the substituted list is only part of a bigger system**, which is the shape
`Constrain` and `Narrowing` leave: the list they substitute has lost an item and gained normality
conditions, which carry no term. -/
theorem xSt_substFo_subset_image_of_subset {μ : Subst S α α} {Γ L : XSystem S α ι} {i : ι}
    (hcl : XMguClosed Γ i μ) (hsub : xSt L i ⊆ xSt Γ i) :
    xSt (xSubstFo μ L) i ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSt Γ i := by
  intro q hq
  rcases mem_xSt_substFo hq with ⟨p, hp, rfl⟩ | ⟨x, hx, hc⟩
  · exact ⟨p, hsub hp, rfl⟩
  · by_cases hfix : μ x.1 x.2 = Term.var x.2
    · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hc
      subst hc
      refine ⟨⟨x.1, Term.var x.2⟩, hsub hx, ?_⟩
      change (⟨x.1, (Term.var x.2).subst μ⟩ : STerm S α) = ⟨x.1, Term.var x.2⟩
      rw [Term.subst_var, hfix]
    · exact hcl x hfix q hc

/-- **So `|Σ|¹_st` does not rise under one.** -/
theorem ncard_xSt_substFo_le {μ : Subst S α α} {Γ : XSystem S α ι} {i : ι}
    (hcl : XMguClosed Γ i μ) : (xSt (xSubstFo μ Γ) i).ncard ≤ (xSt Γ i).ncard :=
  le_trans (Set.ncard_le_ncard (xSt_substFo_subset_image hcl)
      ((xSt_finite Γ i).image _))
    (Set.ncard_image_le (xSt_finite Γ i))

/-! ## What the unifier's images are, at a rule that unifies against a rewrite rule

The thesis' `Narrowing` case reads two things off the rule and calls them obvious: the unifier's
images are strict subterms of the redex instantiated — "car `l ∉ 𝒳`" (procedure.tex:6940) — and the
rule's right-hand side lands in `𝒩₁` or is a closed reduced term, which is the subterm property.
Both are theorems here, and the first needs `MguClosed` to say what the images are at all.
-/

section MguImages

/-- **Every image of the unifier is a node of the instance of either side**, which for a problem
whose two sides are identified is a node of *one* of them. This is `MguClosed` read at the image
itself. -/
theorem mem_subterms_of_mgu {υ : S.Srt} {t l : Term S α υ} {μ : Subst S α α}
    (hmgu : Mgu μ [(⟨υ, t, l⟩ : Rule S α)]) (hunif : t.subst μ = l.subst μ)
    {x : Sigma α} (hx : μ x.1 x.2 ≠ Term.var x.2) :
    (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ (t.subst μ).subterms := by
  obtain ⟨w, hw, hwe⟩ := MguClosed.of_mgu hmgu x hx _ (Term.self_mem_subterms _)
  obtain ⟨e, he, hwe'⟩ := Set.mem_iUnion₂.mp hw
  obtain rfl := List.mem_singleton.mp he
  rw [hwe]
  rcases hwe' with hc | hc
  · exact Term.mem_subterms_subst μ hc
  · rw [hunif]
    exact Term.mem_subterms_subst μ hc

/-! ## The replacement a `Narrowing` carries the system along, as a map on terms

§4.6's last case is the `Narrowing`, and what makes it different from every other step is that its
target does not merely substitute the source: it **rewrites** the redex `t₀` wherever it occurs
(`XItem.Narrows`, `SynReplaces`). So the secrets do not travel by `σ'` but by the step's own map,
and the third component has to be read along that map (`xLevelSum_le_add_of_map`). The map is a
function — the replacement hits a term exactly when it matches the redex — and the three facts this
section proves about it are the ones the count needs: a term the map moves **contains** the redex
(so it is one of the `narr(Σ)` narrowable nodes, `mem_xNarrSet_of_mem_subterms`), and a node of a
replaced term is either the image of a node or a node of the reduct.
-/

section SynRep

variable {ρ : ElemRepl S α}

/-- **The replacement is total**: it hits a term that matches the redex and descends otherwise. -/
theorem exists_synReplaces (ρ : ElemRepl S α) :
    ∀ {τ : S.Srt} (t : Term S α τ), ∃ u : Term S α τ, SynReplaces ρ t u
  | _, .var x => ⟨_, Replaces.var x⟩
  | τ, .app f hf ts => by
    classical
    by_cases hm : ρ.Matches (∅ : Rules S α) (Term.app f hf ts)
    · obtain ⟨hτ, -⟩ := id hm
      exact ⟨hτ ▸ ρ.target, Replaces.hit hτ hm⟩
    · choose us hus using fun i => exists_synReplaces ρ (ts i)
      exact ⟨Term.app f hf us, Replaces.miss hm hus⟩

/-- **So it is a map on terms**, the one `Compute.replaceSyn` computes. -/
noncomputable def synRep (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) : Term S α τ :=
  Classical.choose (exists_synReplaces ρ t)

theorem synReplaces_synRep (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) :
    SynReplaces ρ t (synRep ρ t) := Classical.choose_spec (exists_synReplaces ρ t)

/-- **And the map is the relation**, the replacement being deterministic (`eq_of_replaces`). -/
theorem eq_synRep_of_synReplaces {τ : S.Srt} {t u : Term S α τ} (h : SynReplaces ρ t u) :
    u = synRep ρ t := eq_of_replaces h (synReplaces_synRep ρ t)

@[simp] theorem synRep_var {τ : S.Srt} (x : α τ) :
    synRep ρ (Term.var x : Term S α τ) = Term.var x :=
  (eq_synRep_of_synReplaces (Replaces.var x)).symm

theorem synRep_app_of_not_matches {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hm : ¬ ρ.Matches (∅ : Rules S α) (Term.app f hf ts)) :
    synRep ρ (Term.app f hf ts) = Term.app f hf fun i => synRep ρ (ts i) :=
  (eq_synRep_of_synReplaces
    (Replaces.miss hm fun i => synReplaces_synRep ρ (ts i))).symm

theorem synRep_of_matches {τ : S.Srt} {t : Term S α τ} (hτ : S.resSort ρ.head = τ)
    (hm : ρ.Matches (∅ : Rules S α) t) : synRep ρ t = hτ ▸ ρ.target :=
  (eq_synRep_of_synReplaces (Replaces.hit hτ hm)).symm

/-- **Transporting a term along an equality of sorts does not change its nodes**, the dag's
elements carrying their own sort. -/
theorem subterms_cast {τ υ : S.Srt} (h : τ = υ) (t : Term S α τ) :
    (h ▸ t : Term S α υ).subterms = t.subterms := by cases h; rfl

/-- **A term the replacement moves has a subterm that matches the redex.** -/
theorem exists_matches_of_synRep_ne :
    ∀ {τ : S.Srt} (t : Term S α τ), synRep ρ t ≠ t →
      ∃ w ∈ t.subterms, ρ.Matches (∅ : Rules S α) w.2
  | _, .var x, hne => absurd (synRep_var x) hne
  | τ, .app f hf ts, hne => by
    classical
    by_cases hm : ρ.Matches (∅ : Rules S α) (Term.app f hf ts)
    · exact ⟨⟨τ, Term.app f hf ts⟩, Term.self_mem_subterms _, hm⟩
    · rw [synRep_app_of_not_matches hm] at hne
      have hex : ∃ i, synRep ρ (ts i) ≠ ts i := by
        by_contra hc
        push Not at hc
        exact hne (by simp only [funext fun i => hc i])
      obtain ⟨i, hi⟩ := hex
      obtain ⟨w, hw, hmw⟩ := exists_matches_of_synRep_ne (ts i) hi
      refine ⟨w, ?_, hmw⟩
      rw [Term.subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hw⟩)

/-- **And a term that matches the redex *is* the redex**, the arguments being matched syntactically
here (`conv_empty_iff`). Read at a node of the dag, so that no sort cast is left. -/
theorem eq_redex_of_matches {w : STerm S α} (hm : ρ.Matches (∅ : Rules S α) w.2) :
    w = (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) := by
  obtain ⟨hτ, ts, heq, hconv⟩ := hm
  obtain rfl : ts = ρ.args := funext fun i => conv_empty_iff.mp (hconv i)
  cases w with
  | mk τ t =>
    cases hτ
    simp only at heq
    rw [heq]

/-- **So a term the replacement moves contains the redex.** This is the count the `Narrowing` case
turns on: the secrets whose image is not simply their instance are the ones the replacement moves,
each of them contains `t₀`, and a node containing `t₀` is narrowable
(`mem_xNarrSet_of_mem_subterms`) — so there are at most `narr(Σ)` of them. -/
theorem mem_subterms_of_synRep_ne {τ : S.Srt} (t : Term S α τ)
    (hne : synRep ρ t ≠ t) :
    (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ t.subterms := by
  obtain ⟨w, hw, hmw⟩ := exists_matches_of_synRep_ne t hne
  rw [← eq_redex_of_matches hmw]
  exact hw

/-- **And a node of a replaced term is the image of a node, or a node of the reduct.** -/
theorem subterms_synRep_cases :
    ∀ {τ : S.Srt} (t : Term S α τ) {w : STerm S α}, w ∈ (synRep ρ t).subterms →
      (∃ v ∈ t.subterms, w = (⟨v.1, synRep ρ v.2⟩ : STerm S α)) ∨ w ∈ ρ.target.subterms
  | τ, .var x, w, hw => by
    rw [synRep_var, Term.subterms_var, Set.mem_singleton_iff] at hw
    exact Or.inl ⟨⟨τ, Term.var x⟩, Term.self_mem_subterms _, by rw [hw, synRep_var]⟩
  | τ, .app f hf ts, w, hw => by
    classical
    by_cases hm : ρ.Matches (∅ : Rules S α) (Term.app f hf ts)
    · obtain ⟨hτ, us, heq, hconv⟩ := id hm
      rw [synRep_of_matches hτ hm, subterms_cast] at hw
      exact Or.inr hw
    · rw [synRep_app_of_not_matches hm, Term.subterms_app, Set.mem_insert_iff] at hw
      rcases hw with rfl | hw
      · exact Or.inl ⟨⟨τ, Term.app f hf ts⟩, Term.self_mem_subterms _,
          by rw [synRep_app_of_not_matches hm]⟩
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
        rcases subterms_synRep_cases (ts i) hi with ⟨v, hv, rfl⟩ | hc
        · refine Or.inl ⟨v, ?_, rfl⟩
          rw [Term.subterms_app]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hv⟩)
        · exact Or.inr hc

/-- **The variables of a replaced term are the term's and the reduct's.** -/
theorem varFinset_synRep_subset [DecidableEq (Sigma α)] :
    ∀ {τ : S.Srt} (t : Term S α τ),
      (synRep e t).varFinset ⊆ t.varFinset ∪ e.target.varFinset
  | _, .var x => by
    rw [synRep_var]
    exact Finset.subset_union_left
  | τ, .app f hf ts => by
    classical
    by_cases hm : e.Matches (∅ : Rules S α) (Term.app f hf ts)
    · obtain ⟨hτ, us, heq, hconv⟩ := id hm
      rw [synRep_of_matches hτ hm]
      refine le_trans (le_of_eq ?_) Finset.subset_union_right
      cases hτ
      rfl
    · rw [synRep_app_of_not_matches hm, Term.varFinset_app]
      refine Finset.biUnion_subset.mpr fun k _ => (varFinset_synRep_subset (ts k)).trans ?_
      refine Finset.union_subset_union (fun p hp => ?_) (le_refl _)
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hp⟩

/-- **A term with no occurrence of the redex.** The replacement fixes such a term, and so does every
one of its nodes — which is what the `Narrowing` case needs of the secrets it does *not* pay for:
their derivations are built from facts whose values are their own nodes, so the whole derivation
replays with the same recipe, and the level does not rise. -/
def RedexFree (ρ : ElemRepl S α) {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∀ w ∈ t.subterms, ¬ ρ.Matches (∅ : Rules S α) w.2

/-- **It is inherited by the nodes**, the dag being closed under subterms. -/
theorem RedexFree.mem_subterms {τ : S.Srt} {t : Term S α τ} (h : RedexFree ρ t)
    {w : STerm S α} (hw : w ∈ t.subterms) : RedexFree ρ w.2 :=
  fun v hv => h v (Term.subterms_subset hw hv)

/-- **And the replacement fixes it.** -/
theorem synRep_eq_of_redexFree :
    ∀ {τ : S.Srt} {t : Term S α τ}, RedexFree ρ t → synRep ρ t = t
  | _, .var x, _ => synRep_var x
  | τ, .app f hf ts, h => by
    rw [synRep_app_of_not_matches (h ⟨τ, Term.app f hf ts⟩ (Term.self_mem_subterms _))]
    congr 1
    funext i
    refine synRep_eq_of_redexFree (fun w hw => h w ?_)
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hw⟩)

/-- **A term that is not redex-free contains the redex**, so the secrets the `Narrowing` has to pay
for are narrowable nodes (`mem_xNarrSet_of_mem_subterms`) and there are at most `narr(Σ)` of
them. -/
theorem mem_subterms_of_not_redexFree {τ : S.Srt} {t : Term S α τ}
    (h : ¬ RedexFree ρ t) :
    (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ t.subterms := by
  rw [RedexFree] at h
  push Not at h
  obtain ⟨w, hw, hmw⟩ := h
  rw [← eq_redex_of_matches hmw]
  exact hw

end SynRep


/-- **A node that contains a narrowable node is itself narrowable.** This is what bounds the
secrets one `Narrowing` can disturb. The step rewrites its redex `t₀` wherever it occurs, so the
secrets it does not simply instantiate are those that **contain** `t₀`; and each of them is a node
of the system that is no subterm of a normality condition — `t₀` would be one, the set being closed
under subterms — and not closed and reduced either, since `t₀`'s own variables and redex sit inside
it. So they are among the `narr(Σ)` narrowable nodes, a number the first component reads at the
input. -/
theorem mem_xNarrSet_of_mem_subterms [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ : XSystem S α ι} {i : ι} {q w : STerm S α}
    (hq : q ∈ xSt Γ i) (hw : w ∈ xNarrSet R Γ i) (hsub : w ∈ q.2.subterms) :
    q ∈ xNarrSet R Γ i := by
  obtain ⟨-, hnorm, hcr⟩ := hw
  refine ⟨hq, fun hc => hnorm (mem_xStNorm_of_mem_subterms hc hsub), fun hcq => hcr ⟨?_, ?_⟩⟩
  · refine Finset.subset_empty.mp ?_
    rw [← hcq.1]
    exact Term.varFinset_subset_of_mem_subterms hsub
  · rcases eq_or_isProperSubterm_of_mem_subterms hsub with heq | hp
    · subst heq
      exact hcq.2
    · exact Normal.of_isProperSubterm hcq.2 hp

/-- **A node of the redex's instance other than the whole of it is a node of what the rule puts
into `𝒩`**: the arguments are what `Narrowing` adds there, so a proper node of `t₀μ` is a term of
`st(𝒩₁)`. -/
theorem mem_xStNorm_of_mem_subterms_app {Γ₁ : XSystem S α ι} {e : ElemRepl S α}
    {μ : Subst S α α} {xs : List (Sigma α)} (i : ι) {q : STerm S α}
    (hq : q ∈ ((Term.app e.head rfl e.args).subst μ).subterms)
    (hlt : q.2.size < ((Term.app e.head rfl e.args).subst μ).size) :
    q ∈ xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i := by
  rw [Term.subst_app, Term.subterms_app, Set.mem_insert_iff] at hq
  rcases hq with rfl | hq
  · rw [Term.subst_app] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_biUnion
      (show (⟨S.argSort e.head k, fun _ : ι => (e.args k).subst μ⟩ : XVal S α ι)
          ∈ xNormVals (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) from ?_) hk
    refine List.mem_append_left _ ?_
    rw [xSubstFo]
    exact List.mem_map_of_mem (f := XItem.substFo μ)
      (show XItem.norm (fun _ : ι => e.args k) ∈ Γ₁ ++ xNorms e from
        List.mem_append_right _ (List.mem_ofFn.mpr ⟨k, rfl⟩))

/-- **And the same reading at `Constrain`**, where it is shorter: the rule adds the value it
unifies to `𝒩`, so an image of the unifier need only be a node of *that* value's instance, strict
or not. The two sides have the same instance, so `MguClosed` gives it outright. -/
theorem mem_xStNorm_of_mgu_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} (i : ι)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hmgu : Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i := by
  intro x hx
  have hu : (u i).subst μ = (v i).subst μ := by
    have h := congrFun hunif i
    rwa [isubst_diag_apply, isubst_diag_apply] at h
  refine Set.mem_biUnion
    (show (⟨τ, Val.isubst (diag μ) u⟩ : XVal S α ι)
        ∈ xNormVals (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) from ?_) ?_
  · refine List.mem_append_left _ ?_
    rw [xSubstFo]
    exact List.mem_map_of_mem (f := XItem.substFo μ)
      (show XItem.norm u ∈ Γ₁ ++ Γ₂ ++ [XItem.norm u] from
        List.mem_append_right _ (List.mem_singleton_self _))
  · dsimp only
    rw [isubst_diag_apply]
    exact mem_subterms_of_mgu hmgu hu hx

variable [DecidableEq (Sigma α)]

/-- **A variable's image is smaller than the instance of a term it occurs in**, when that term is
an application: the image is a node of one argument's instance, and that is a proper part. -/
theorem size_lt_of_mem_varFinset_app {υ : S.Srt} {f : S.Op} {hf : S.resSort f = υ}
    {ts : (k : Fin (S.arity f)) → Term S α (S.argSort f k)} (μ : Subst S α α) {x : Sigma α}
    (hx : x ∈ (Term.app f hf ts).varFinset) :
    (μ x.1 x.2).size < ((Term.app f hf ts).subst μ).size := by
  rw [Term.varFinset_app] at hx
  obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp hx
  have h1 : (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ ((ts k).subst μ).subterms := by
    have h := Term.mem_subterms_subst μ (Term.var_mem_subterms hk)
    simpa using h
  have h2 := Term.size_le_of_mem_subterms h1
  dsimp only at h2
  have h3 : ((ts k).subst μ).size ≤ ∑ j, ((ts j).subst μ).size :=
    Finset.single_le_sum (f := fun j => ((ts j).subst μ).size) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ k)
  have h4 : ((Term.app f hf ts).subst μ).size = 1 + ∑ j, ((ts j).subst μ).size := by
    rw [Term.subst_app, Term.size_app]
  omega

/-- **The first of §4.5's two readings of `Narrowing`'s unifier is a theorem**: every image of the
unifier is a strict node of the redex's instance — the thesis' "car `l ∉ 𝒳`"
(procedure.tex:6940) — and so a term of `st(𝒩₁)`. The variable it moves is a variable of the redex
or of the rule's left-hand side; either way it sits *properly* inside an application, so its image
is smaller than the instance of the whole and cannot be that instance. -/
theorem mem_xStNorm_of_mgu_narrowing {Γ₁ : XSystem S α ι} {e : ElemRepl S α}
    {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)} (i : ι)
    (hl : ∀ y : α (S.resSort e.head), l ≠ Term.var y)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset) :
    ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i := by
  intro x hx
  have hxmem : x ∈ xs := by
    by_contra hc
    exact hx (hsupp x hc)
  have hlt : (μ x.1 x.2).size < ((Term.app e.head rfl e.args).subst μ).size := by
    rcases Finset.mem_union.mp (hxs x hxmem) with hc | hc
    · exact size_lt_of_mem_varFinset_app μ hc
    · cases l with
      | var y => exact absurd rfl (hl y)
      | app g hg ls =>
        rw [hunif]
        exact size_lt_of_mem_varFinset_app μ hc
  exact mem_xStNorm_of_mem_subterms_app i (mem_subterms_of_mgu hmgu hunif hx) hlt

/-- **And the second**: the rule's right-hand side lands in `st(𝒩₁)` or is a closed reduced term.
That is the **subterm property** and nothing else — `r ∈ sst(l) ∪ 𝓕[∅]↓_R` — which the thesis uses
here without naming it (procedure.tex:6947). -/
theorem mem_xStNorm_target_of_subtermProperty [∀ τ : S.Srt, Infinite (α τ)]
    {Γ₁ : XSystem S α ι} {e : ElemRepl S α} {l : Term S α (S.resSort e.head)}
    {μ : Subst S α α} {xs : List (Sigma α)} (i : ι) (hsubt : SubtermProperty R)
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ) :
    (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
      ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) := by
  have hps := hsubt _ hR
  refine Or.inl (mem_xStNorm_of_mem_subterms_app i ?_ ?_)
  · rw [hunif]
    exact mem_subterms_of_isProperSubterm (hps.subst μ)
  · rw [hunif]
    exact Term.size_lt_of_isProperSubterm (hps.subst μ)

end MguImages

/-! ## `lem:term_princ`'s size clause: `|Σ₁|¹_st ≤ |Σ|¹_st + |ℛ|_st`

The lemma's second and third conclusions are about the **size** of the systems, not about the seven
components. The third is the one every main rule satisfies: a rule inserting a block of the rewrite
rule's own terms adds at most `st(ℛ)`-many terms, because the old items' terms are the old ones
substituted (§4.1's convention on the unifiers again) and the block's own are the rule's.
-/

section StBound

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The records a step appends carry no terms.** -/
@[simp] theorem xSt_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) (i : ι) :
    xSt (xRecordsFo (ι := ι) xs μ) i = ∅ :=
  xSt_eq_empty _ i fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

/-- **So a step that inserts a block adds at most the block's own terms**, substituted — and a
substitution adds none of its own, by §4.1's convention on the unifiers. -/
theorem ncard_xSt_le_of_block [Finite ι] {Γ₁ Γ₂ B : XSystem S α ι} {i : ι}
    {T : Set (STerm S α)}
    (hcl : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) ''
        (xSt (Γ₁ ++ Γ₂) i ∪ T))
    (hT : T.Finite) (hB : xSt B i ⊆ T) :
    (xSt (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i).ncard
      ≤ (xSt (Γ₁ ++ Γ₂) i).ncard + T.ncard := by
  have hsplit : xSt (Γ₁ ++ B ++ Γ₂) i ⊆ xSt (Γ₁ ++ Γ₂) i ∪ T := by
    rw [xSt_append, xSt_append]
    rintro q (hq | hq)
    · rcases hq with hq | hq
      · exact Or.inl (by rw [xSt_append]; exact Or.inl hq)
      · exact Or.inr (hB hq)
    · exact Or.inl (by rw [xSt_append]; exact Or.inr hq)
  have h1 : xSt (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) i
      ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) ''
        (xSt (Γ₁ ++ Γ₂) i ∪ T) := by
    rw [xSt_append, xSt_xRecordsFo, Set.union_empty]
    exact xSt_substFo_subset_image_of_mem hsplit hcl
  refine le_trans (Set.ncard_le_ncard h1 (((xSt_finite (Γ₁ ++ Γ₂) i).union hT).image _)) ?_
  exact le_trans (Set.ncard_image_le ((xSt_finite (Γ₁ ++ Γ₂) i).union hT))
    (Set.ncard_union_le _ _)

/-! ### Which terms a phase can add

`lem:term_princ`'s **second** conclusion says the size does not rise at all once the measure's five
first components coincide. At the two `Context` rules the step is then a pure insertion — its
unifier fixes everything the system had — so the only term it can add is the value of the one rule
`Context-1` derives, and the question is whether that rule is still there at the phase's end. So the
invariant to carry along the phase is **"every value's terms are old, bar the one this rule
publishes"**. -/

section StBut

/-- **Every value the system carries has all its terms in `F`, bar one value a `know` item
carries.** The exception is tracked as a *value*, not as an item, because the phase's records move
the recipe and leave the value alone. -/
def XStBut (F : Set (STerm S α)) {τ₀ : S.Srt} (v₀ : Val S α ι τ₀) (i : ι)
    (Γ : XSystem S α ι) : Prop :=
  ∀ it ∈ Γ, (∀ q ∈ XItem.measVals it, Term.subterms (q.2 i) ⊆ F) ∨
    ∃ M : Term S α τ₀, it = XItem.know M v₀

/-- **With the exception gone, the terms of the system are old.** -/
theorem xSt_subset_of_xStBut {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ : XSystem S α ι} (hB : XStBut F v₀ i Γ)
    (hno : ∀ M : Term S α τ₀, XItem.know M v₀ ∉ Γ) : xSt Γ i ⊆ F := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
  rcases hB it hit with hc | ⟨M, rfl⟩
  · exact hc q hqit hwq
  · exact absurd hit (hno M)

/-- **And with the exception itself old, so are they.** -/
theorem xSt_subset_of_xStBut_of_old {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀}
    {i : ι} {Γ : XSystem S α ι} (hB : XStBut F v₀ i Γ)
    (hv₀ : Term.subterms (v₀ i) ⊆ F) : xSt Γ i ⊆ F := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
  rcases hB it hit with hc | ⟨M, rfl⟩
  · exact hc q hqit hwq
  · obtain rfl : q = (⟨τ₀, v₀⟩ : XVal S α ι) := by
      simpa [XItem.measVals] using hqit
    exact hv₀ hwq

/-- **It is read off the items, so a system whose items are the system's own keeps it.** -/
theorem XStBut.mono {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ Δ : XSystem S α ι} (hB : XStBut F v₀ i Γ)
    (h : ∀ it ∈ Δ, it ∈ Γ ∨ XItem.measVals it = ([] : List (XVal S α ι))) :
    XStBut F v₀ i Δ := by
  intro it hit
  rcases h it hit with hc | hc
  · exact hB it hc
  · exact Or.inl fun q hq => absurd (hc ▸ hq) (by simp)

/-- **A second-order substitution keeps it**: it moves the recipes and leaves the values — and the
exception is tracked at the value. -/
theorem XStBut.xSubstSo {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ : XSystem S α ι} (hB : XStBut F v₀ i Γ) (θ : Subst S α α) :
    XStBut F v₀ i (xSubstSo θ Γ) := by
  intro it hit
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rcases hB jt hjt with hc | ⟨M, rfl⟩
  · refine Or.inl fun q hq => hc q ?_
    rwa [XItem.measVals_substSo] at hq
  · exact Or.inr ⟨M.subst θ, rfl⟩

section StButDiscard

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **And a `Discard` phase keeps it**: it removes a rule and records an equation, which carries no
value. -/
theorem XStBut.discardStar {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ Δ : XSystem S α ι} (hB : XStBut F v₀ i Γ) (h : XDiscardStar Γ Δ) :
    XStBut F v₀ i Δ := by
  refine hB.mono fun it hit => ?_
  rcases mem_or_eqn_of_discardStar h hit with hc | ⟨Zs, τ, A, B, rfl⟩
  · exact Or.inl hc
  · exact Or.inr rfl

end StButDiscard

end StBut

end StBound

/-! ### Read under a renaming

The convention `XPhaseConv` carries — that every unifier the phase applies is closed in the sense
above — is read at the system the step fired on, so replaying a phase under a renaming needs it
equivariant. It is, and with no condition on the renaming beyond invertibility: the dag of the
renamed system is the renamed dag (`xSt_xRen`), and the assignment the renamed step applies is the
old one conjugated (`rcRen`).
-/

section MguClosedRen

/-- **Closedness replays under a renaming.** -/
theorem xMguClosed_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {i : ι}
    {μ : Subst S α α} (h : XMguClosed Γ i μ) : XMguClosed (xRen ρ Γ) i (rcRen ρ σ μ) := by
  intro y hne q hq
  have hx : rcRen ρ σ μ y.1 y.2 = (μ y.1 (σ y.1 y.2)).subst ρ.toSubst := rfl
  have hne' : μ y.1 (σ y.1 y.2) ≠ Term.var (σ y.1 y.2) := by
    intro hc
    rw [hx, hc, Term.subst_var, Ren.toSubst_apply, hinv.right] at hne
    exact hne rfl
  rw [hx, Term.subterms_subst_ren, Set.mem_image] at hq
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨w, hw, rfl⟩ := h ⟨y.1, σ y.1 y.2⟩ hne' v hv
  refine ⟨⟨w.1, w.2.subst ρ.toSubst⟩, ?_, ?_⟩
  · rw [xSt_xRen]
    exact ⟨w, hw, rfl⟩
  · dsimp only
    rw [subst_rcRen hinv.left]

end MguClosedRen

/-! ### The sets the measure is read over, renamed

The first and the fourth components are read over `xNarrSet` and the normalised terms, and both are
the renamed sets. The one case to look at is `ClosedRed`: a renaming does not change whether a term
is a *closed* reduced term, and for the simplest reason — a term with no variables is unchanged by
it.
-/

section MeasSetsRen

variable {ρ σ : Ren S α} {R : Rules S α}

/-- **A renaming is injective on the measure's terms**, sort and term at once. -/
theorem STerm.subst_ren_injective (hinv : RenInv ρ σ) {v q : STerm S α}
    (h : (⟨v.1, v.2.subst ρ.toSubst⟩ : STerm S α) = ⟨q.1, q.2.subst ρ.toSubst⟩) : v = q := by
  rw [Sigma.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨υ, u⟩ := v
  obtain ⟨υ', t⟩ := q
  dsimp only at h1 h2
  subst h1
  rw [Term.subst_ren_injective hinv.left (eq_of_heq h2)]

/-- **The normalised terms of a renamed system are the renamed normalised terms.** -/
theorem xStNorm_xRen (ρ : Ren S α) (Γ : XSystem S α ι) (i : ι) :
    xStNorm (xRen ρ Γ) i
      = (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) '' xStNorm Γ i := by
  ext w
  simp only [xStNorm, xNormVals_xRen, valImg, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hw⟩
    dsimp only at hw
    rw [isubst_diag_apply, Term.subterms_subst_ren, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨r, hr, hv⟩, rfl⟩
  · rintro ⟨v, ⟨r, hr, hv⟩, rfl⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    dsimp only
    rw [isubst_diag_apply, Term.subterms_subst_ren]
    exact ⟨v, hv, rfl⟩

/-- **And a term that is not one has a renaming that is not one**, which is the side condition
`Narrowing` and `Constrain` read. -/
theorem not_mem_xStNorm_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {i : ι} {q : STerm S α}
    (h : q ∉ xStNorm Γ i) :
    (⟨q.1, q.2.subst ρ.toSubst⟩ : STerm S α) ∉ xStNorm (xRen ρ Γ) i := by
  rw [xStNorm_xRen]
  rintro ⟨v, hv, hve⟩
  exact h (STerm.subst_ren_injective hinv hve ▸ hv)

/-- **The clause `Narrowing` and `Constrain` carry about their unifier's images replays**: every
image not a variable is a subterm of a normalised term of the system the step produces. Read at the
renamed step the unifier is the conjugate, so the image at `ρ x` is the renamed image at `x`. -/
theorem xSuppNorm_ren (hinv : RenInv ρ σ) {Θ : XSystem S α ι} {i : ι} {μ : Subst S α α}
    (h : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Θ i) :
    ∀ x : Sigma α, rcRen ρ σ μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, rcRen ρ σ μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xRen ρ Θ) i := by
  intro x hne
  have hx : rcRen ρ σ μ x.1 x.2 = (μ x.1 (σ x.1 x.2)).subst ρ.toSubst := rfl
  have hne' : μ x.1 (σ x.1 x.2) ≠ Term.var (σ x.1 x.2) := by
    intro hc
    rw [hx, hc, Term.subst_var, Ren.toSubst_apply, hinv.right] at hne
    exact hne rfl
  rw [hx, xStNorm_xRen]
  exact ⟨⟨x.1, μ x.1 (σ x.1 x.2)⟩, h ⟨x.1, σ x.1 x.2⟩ hne', rfl⟩

variable [DecidableEq (Sigma α)]

/-- **A renaming does not change whether a term is a closed reduced term**: if it has no variables
the renaming leaves it alone, and if it has one then neither side is closed. -/
theorem closedRed_ren_iff (ρ : Ren S α) {q : STerm S α} :
    ClosedRed R (⟨q.1, q.2.subst ρ.toSubst⟩ : STerm S α) ↔ ClosedRed R q := by
  constructor
  · rintro ⟨hv, hn⟩
    have hq : q.2.varFinset = ∅ := by
      rw [Term.varFinset_ren'] at hv
      exact Finset.image_eq_empty.mp hv
    rw [Term.subst_eq_self_of_eq_var_empty hq] at hn
    exact ⟨hq, hn⟩
  · rintro ⟨hv, hn⟩
    rw [Term.subst_eq_self_of_eq_var_empty hv]
    exact ⟨hv, hn⟩

/-- **So the narrowable terms of a renamed system are the renamed narrowable terms**, which is what
the first component reads. -/
theorem xNarrSet_xRen (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (i : ι) :
    xNarrSet R (xRen ρ Γ) i
      = (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) '' xNarrSet R Γ i := by
  ext w
  constructor
  · rintro ⟨hst, hnorm, hred⟩
    rw [xSt_xRen] at hst
    obtain ⟨v, hv, rfl⟩ := hst
    refine ⟨v, ⟨hv, fun hc => hnorm ?_, fun hc => hred ((closedRed_ren_iff ρ).mpr hc)⟩, rfl⟩
    rw [xStNorm_xRen]
    exact ⟨v, hc, rfl⟩
  · rintro ⟨v, ⟨hv, hnorm, hred⟩, rfl⟩
    refine ⟨?_, not_mem_xStNorm_ren hinv hnorm, fun hc => hred ((closedRed_ren_iff ρ).mp hc)⟩
    rw [xSt_xRen]
    exact ⟨v, hv, rfl⟩

end MeasSetsRen

/-! ### The components the renaming leaves alone

`exists_finite_cover_of_measure` counts the classes by a measure the equivalence does not see, so
what it asks of `𝔪_t` is **invariance under a renaming**. Four of the seven are immediate once the
sets they count are known to be the renamed sets, the renaming being injective: the narrowable
terms, the equality constraints, the unresolved variables and — already proved, for the endgame —
the sum of the arities (`xSar_ren`).
-/

section MeasInvariant

variable {ρ σ : Ren S α} {R : Rules S α}

/-- **A renaming is injective on the measure's terms.** -/
theorem subst_ren_injective_sterm (hinv : RenInv ρ σ) :
    Function.Injective fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α) :=
  fun _ _ h => STerm.subst_ren_injective hinv h

/-- **A renaming does not turn an equality constraint into anything else**, so the second component
is unchanged. -/
theorem XItem.isEq_ren_eq (ρ : Ren S α) (it : XItem S α ι) :
    XItem.isEq (XItem.ren ρ it) = XItem.isEq it := by
  cases it <;> rfl

theorem cCount_ren (ρ : Ren S α) (Γ : XSystem S α ι) : cCount (xRen ρ Γ) = cCount Γ := by
  rw [cCount, cCount, xRen, List.countP_map]
  exact List.countP_congr fun it _ => by rw [Function.comp_apply, XItem.isEq_ren_eq]

variable [DecidableEq (Sigma α)]

/-- **The unresolved variables of a renamed system are the renamed ones.** -/
theorem xNresSet_xRen (ρ : Ren S α) (Γ : XSystem S α ι) :
    xNresSet (xRen ρ Γ) = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xNresSet Γ := by
  have hfl := flatMap_measVals_xRen (ι := ι) ρ Γ
  ext w
  simp only [xNresSet, hfl, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, hw⟩
    dsimp only at hw
    rw [Val.vars_ren] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, ⟨r, hr, hv⟩, rfl⟩
  · rintro ⟨v, ⟨r, hr, hv⟩, rfl⟩
    refine ⟨_, ⟨r, hr, rfl⟩, ?_⟩
    dsimp only
    rw [Val.vars_ren]
    exact ⟨v, hv, rfl⟩

/-- **So the fifth component is unchanged by a renaming.** -/
theorem xNres_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) : xNres (xRen ρ Γ) = xNres Γ := by
  rw [xNres, xNres, xNresSet_xRen,
    Set.ncard_image_of_injective _ (Ren.sigma_injective hinv.injective)]

/-- **The first component is unchanged by a renaming.** -/
theorem xNarr_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (i : ι) :
    xNarr R (xRen ρ Γ) i = xNarr R Γ i := by
  rw [xNarr, xNarr, xNarrSet_xRen hinv,
    Set.ncard_image_of_injective _ (subst_ren_injective_sterm hinv)]

/-- **`Φ^𝒩` keeps the renamed value exactly when it keeps the value.** Both readings invert: being
a subterm of a normalised one, because the dag of a renamed term is the renamed dag; and being
closed and reduced, because a closed value is unchanged by a renaming altogether. -/
theorem xNormBased_ren_iff (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ : S.Srt}
    {t : Val S α ι τ} :
    XNormBased R (xRen ρ Γ) (Val.isubst (diag ρ.toSubst) t) ↔ XNormBased R Γ t := by
  constructor
  · rintro (h | ⟨hcl, hn⟩)
    · refine Or.inl fun p hp j => ?_
      obtain rfl := Set.mem_singleton_iff.mp hp
      obtain ⟨v, hv, k, hk⟩ := h ⟨τ, Val.isubst (diag ρ.toSubst) t⟩ rfl j
      rw [xNormVals_xRen] at hv
      obtain ⟨v₀, hv₀, rfl⟩ := hv
      dsimp only at hk
      rw [isubst_diag_apply, Term.subterms_subst_ren, Set.mem_image] at hk
      obtain ⟨u, hu, hue⟩ := hk
      exact ⟨v₀, hv₀, k, STerm.subst_ren_injective hinv (v := u) (q := ⟨τ, t j⟩) hue ▸ hu⟩
    · refine Or.inr ⟨fun j => ?_, fun j => ?_⟩
      · have h1 := hcl j
        rw [isubst_diag_apply, Term.varFinset_ren'] at h1
        exact Finset.image_eq_empty.mp h1
      · exact normal_of_normal_subst (hn j)
  · rintro (h | ⟨hcl, hn⟩)
    · refine Or.inl fun p hp j => ?_
      obtain rfl := Set.mem_singleton_iff.mp hp
      obtain ⟨v₀, hv₀, k, hk⟩ := h ⟨τ, t⟩ rfl j
      refine ⟨⟨v₀.1, Val.isubst (diag ρ.toSubst) v₀.2⟩, ?_, k, ?_⟩
      · rw [xNormVals_xRen]
        exact ⟨v₀, hv₀, rfl⟩
      · dsimp only
        rw [isubst_diag_apply, Term.subterms_subst_ren]
        exact ⟨_, hk, rfl⟩
    · refine Or.inr ⟨fun j => ?_, fun j => ?_⟩
      · rw [isubst_diag_apply, Term.varFinset_ren', hcl j, Finset.image_empty]
      · rw [isubst_diag_apply]
        exact normal_ren hinv.left (hn j)

/-- **The matches a `Context` rule has still to try at a renamed system are the renamed matches.**
Only the *first* component of a pair moves: the second is a strict subterm of a rewrite rule, and
the two clauses about it — that it is one, and that no substitution carries it onto the value — do
not mention the system at all. The second of those is where the inverse is read: a substitution
matching the renamed value gives one matching the value, by composing with `ρ⁻¹`. -/
theorem xNmatchSet_xRen (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (i : ι) :
    xNmatchSet R (xRen ρ Γ) i
      = (fun q : STerm S α × STerm S α =>
          ((⟨q.1.1, q.1.2.subst ρ.toSubst⟩ : STerm S α), q.2)) '' xNmatchSet R Γ i := by
  ext q
  constructor
  · rintro ⟨⟨M, t, hrule, hnb, hti⟩, hsub, hne⟩
    obtain ⟨M₀, t₀, hit, -, rfl⟩ := exists_know_of_mem_xRen hrule
    rw [isubst_diag_apply] at hti
    refine ⟨(⟨q.1.1, t₀ i⟩, q.2),
      ⟨⟨M₀, t₀, hit, (xNormBased_ren_iff hinv).mp hnb, rfl⟩, hsub, fun μ hc => ?_⟩, ?_⟩
    · refine hne (fun υ y => (μ υ y).subst ρ.toSubst) ?_
      have h := congrArg
        (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) hc
      dsimp only at h
      rw [Term.subst_subst, hti] at h
      exact h
    · dsimp only
      rw [hti]
  · rintro ⟨⟨w, l'⟩, ⟨⟨M₀, t₀, hit, hnb, hti⟩, hsub, hne⟩, rfl⟩
    refine ⟨⟨M₀.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) t₀, xRule_ren ρ hit,
      (xNormBased_ren_iff hinv).mpr hnb, ?_⟩, hsub, fun μ hc => ?_⟩
    · dsimp only
      rw [isubst_diag_apply, hti]
    · refine hne (fun υ y => (μ υ y).subst σ.toSubst) ?_
      have h := congrArg
        (fun v : STerm S α => (⟨v.1, v.2.subst σ.toSubst⟩ : STerm S α)) hc
      dsimp only at h
      rw [Term.subst_subst, Term.subst_ren_ren hinv.left] at h
      exact h

/-- **So the fourth component is unchanged by a renaming.** -/
theorem xNmatch_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (i : ι) :
    xNmatch R (xRen ρ Γ) i = xNmatch R Γ i := by
  have hinj : Function.Injective fun q : STerm S α × STerm S α =>
      ((⟨q.1.1, q.1.2.subst ρ.toSubst⟩ : STerm S α), q.2) := by
    rintro ⟨w, l⟩ ⟨w', l'⟩ h
    rw [Prod.mk.injEq] at h
    rw [Prod.mk.injEq]
    exact ⟨STerm.subst_ren_injective hinv h.1, h.2⟩
  rw [xNmatch, xNmatch, xNmatchSet_xRen hinv, Set.ncard_image_of_injective _ hinj]

/-- **A fact of `Φ^𝒩, 𝒞` renames.** -/
theorem mem_xFactsNorm_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {F : XFact S α ι}
    (hmem : F ∈ xFactsNorm R Γ) :
    (⟨F.1, F.2.1.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) F.2.2⟩ : XFact S α ι)
      ∈ xFactsNorm R (xRen ρ Γ) := by
  rcases hmem with ⟨X, hM, hit⟩ | ⟨hrule, hnb⟩
  · refine Or.inl ⟨ρ F.1 X, ?_, mem_xRen_of_mem hit⟩
    dsimp only
    rw [hM, Term.subst_var, Ren.toSubst_apply]
  · exact Or.inr ⟨xRule_ren ρ hrule, (xNormBased_ren_iff hinv).mpr hnb⟩

variable [Kinds S]

/-- **And a derivation over them.** -/
theorem xDedNorm_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (hd : XDed (xFactsNorm R Γ) M t) :
    XDed (xFactsNorm R (xRen ρ Γ)) (M.subst ρ.toSubst) (Val.isubst (diag ρ.toSubst) t) :=
  XDed.substBoth (fun _ _ _ hm => .fact (mem_xFactsNorm_ren hinv hm)) hd

/-- **So visibility at a level survives a renaming**, the recipe that witnesses it renaming with
the term and the two arity readings being unchanged. -/
theorem xVisibleAt_ren (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {q : STerm S α} {k : ℕ}
    (h : XVisibleAt R Γ q k) :
    XVisibleAt R (xRen ρ Γ) (⟨q.1, q.2.subst ρ.toSubst⟩ : STerm S α) k := by
  obtain ⟨N, hd, har, hpar⟩ := h
  refine ⟨N.subst ρ.toSubst, ?_, ?_, ?_⟩
  · have hv : Val.isubst (diag ρ.toSubst) (fun _ : ι => q.2)
        = (fun _ : ι => q.2.subst ρ.toSubst) := funext fun j => by rw [isubst_diag_apply]
    have h' := xDedNorm_ren hinv hd
    rwa [hv] at h'
  · rw [maxar_ren hinv.injective]
    exact har
  · rw [maxpar_ren hinv.injective]
    exact hpar

/-- **And the level itself is unchanged.** One direction is the inclusion above read at the `sInf`;
the other is the same inclusion read for `ρ⁻¹`, which is why invertibility is what makes the level
a reading of the class and not merely of the system. -/
theorem xLevel_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (q : STerm S α) :
    xLevel R (xRen ρ Γ) (⟨q.1, q.2.subst ρ.toSubst⟩ : STerm S α) = xLevel R Γ q := by
  have hle : ∀ (ρ' σ' : Ren S α), RenInv ρ' σ' → ∀ (Δ : XSystem S α ι) (w : STerm S α),
      xLevel R (xRen ρ' Δ) (⟨w.1, w.2.subst ρ'.toSubst⟩ : STerm S α) ≤ xLevel R Δ w := by
    intro ρ' σ' h' Δ w
    rw [xLevel, xLevel]
    refine Nat.sInf_le ?_
    rcases Nat.sInf_mem (⟨nPars Δ + 1, Or.inr rfl⟩ :
        ({k | XVisibleAt R Δ w k} ∪ {nPars Δ + 1}).Nonempty) with hc | hc
    · exact Or.inl (xVisibleAt_ren h' hc)
    · rw [Set.mem_singleton_iff] at hc
      exact Or.inr (by rw [Set.mem_singleton_iff, nPars_xRen, hc])
  refine le_antisymm (hle ρ σ hinv Γ q) ?_
  have h := hle σ ρ hinv.symm (xRen ρ Γ) (⟨q.1, q.2.subst ρ.toSubst⟩ : STerm S α)
  rw [xRen_xRen hinv.left] at h
  rwa [Term.subst_ren_ren hinv.left] at h

/-- **The secrets of a renamed system are among the renamed secrets.** The two positive clauses
travel forwards; the two negative ones are where the *inverse* is read — a constraint of the
renamed system is a renamed constraint, a recipe of the renamed system is a renamed recipe, and
both the order `⪯` and being a strict subterm are read back through it. -/
theorem xSecrSet_subset_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) '' xSecrSet R Γ
      ⊆ xSecrSet R (xRen ρ Γ) := by
  rintro w ⟨q, hq, rfl⟩
  obtain ⟨τ₀, M₀, t₀, hrule, ⟨j, hj⟩, hno, hnd⟩ := hq
  · refine ⟨τ₀, M₀.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) t₀,
      xRule_ren ρ hrule, ⟨j, ?_⟩, ?_, ?_⟩
    · rw [isubst_diag_apply]
      exact hj.subst ρ.toSubst
    · intro υ X' s' hmem hprec k
      obtain ⟨X₀, s₀, hit, rfl, rfl⟩ := exists_ded_of_mem_xRen hmem
      rw [isubst_diag_apply, isProperSubterm_ren_iff hinv]
      exact hno υ X₀ s₀ hit ((xPrec_ren_iff hinv).mp hprec) k
    · intro N' hprec hded
      refine hnd (N'.subst σ.toSubst) ?_ ?_
      · have h := (xPrec_ren_iff hinv.symm (Γ := xRen ρ Γ) (M := N')
          (N := M₀.subst ρ.toSubst)).mpr hprec
        rwa [xRen_xRen hinv.left, Term.subst_ren_ren hinv.left] at h
      · have hv : Val.isubst (diag σ.toSubst) (fun _ : ι => q.2.subst ρ.toSubst)
            = (fun _ : ι => q.2) :=
          funext fun j => by rw [isubst_diag_apply, Term.subst_ren_ren hinv.left]
        have h := xDedNorm_ren hinv.symm hded
        rwa [xRen_xRen hinv.left, hv] at h

/-- **And so they are exactly the renamed secrets**, the inclusion for `ρ⁻¹` giving the other
half. -/
theorem xSecrSet_xRen (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xSecrSet R (xRen ρ Γ)
      = (fun w : STerm S α => (⟨w.1, w.2.subst ρ.toSubst⟩ : STerm S α)) '' xSecrSet R Γ := by
  refine Set.Subset.antisymm (fun w hw => ?_) (xSecrSet_subset_ren hinv Γ)
  have h := xSecrSet_subset_ren hinv.symm (xRen ρ Γ) ⟨w, hw, rfl⟩
  rw [xRen_xRen hinv.left] at h
  refine ⟨⟨w.1, w.2.subst σ.toSubst⟩, h, ?_⟩
  dsimp only
  rw [Term.subst_ren_ren hinv.right]

/-- **So the third component is unchanged by a renaming.** -/
theorem xLevelSum_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xLevelSum R (xRen ρ Γ) = xLevelSum R Γ := by
  rw [xLevelSum, xLevelSum, xSecrSet_xRen hinv,
    finsum_mem_image (f := xLevel R (xRen ρ Γ))
      (subst_ren_injective_sterm hinv).injOn]
  exact finsum_mem_congr rfl fun q _ => xLevel_ren hinv Γ q

end MeasInvariant

end SubstSt

/-! ## `lem:subst_phiN`: the narrowable terms under a substitution -/

section SubstNarr

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`lem:subst_phiN`** (procedure.tex:6276–6310), the half the per-rule lemmas use: `Narr(Σ₁) ⊆
Narr(Σ)μ`. The hypotheses are the thesis': the terms of `Σ₁` are those of `Σμ`, the conditions of
`𝒩` survive the substitution into `𝒩₁`, and whatever `μ` moves it moves into `st(𝒩₁)`. -/
theorem xNarrSet_substFo_subset {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hst : ∀ q ∈ xSt Δ i,
      q ∈ xSt (xSubstFo μ Γ) i ∨ q ∈ xStNorm Δ i ∨ ClosedRed R q)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarrSet R Δ i ⊆ (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i := by
  intro q hq
  obtain ⟨hqst, hqN, hqcr⟩ := hq
  rcases hst q hqst with hqst' | hc | hc
  on_goal 2 => exact absurd hc hqN
  on_goal 2 => exact absurd hc hqcr
  rcases mem_xSt_substFo hqst' with ⟨p, hp, rfl⟩ | ⟨x, hx, hc⟩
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

/-- **`lem:subst_phiN` at a unifier that adds no normality condition.** The thesis' hypothesis
`supp(μ)μ ⊆ st(𝒩₁)` holds of `Narrowing` and of `Constrain`, which mark the unifier's support normal
as they go, but **not** of `Project`, which adds no normality condition at all — and
`lem:term_preres` cites the lemma for `Project` too. What carries the inclusion there is
`XMguClosed`: a subterm of an image is a substituted term of the system, so it is already in the
image of the terms the component is read over. -/
theorem xNarrSet_substFo_subset_of_mgu {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hst : ∀ q ∈ xSt Δ i,
      q ∈ xSt (xSubstFo μ Γ) i ∨ q ∈ xStNorm Δ i ∨ ClosedRed R q)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hcl : XMguClosed Γ i μ) :
    xNarrSet R Δ i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i := by
  intro q hq
  obtain ⟨hqst, hqN, hqcr⟩ := hq
  rcases hst q hqst with hqst' | hc | hc
  on_goal 2 => exact absurd hc hqN
  on_goal 2 => exact absurd hc hqcr
  obtain ⟨p, hp, rfl⟩ := xSt_substFo_subset_image hcl hqst'
  refine ⟨p, ⟨hp, fun hcc => hqN (hNμ p hcc), fun hcc => hqcr ?_⟩, rfl⟩
  have hfix : p.2.subst μ = p.2 := Term.subst_eq_self_of_closed hcc.1 μ
  refine ⟨?_, ?_⟩
  · change (p.2.subst μ).varFinset = ∅
    rw [hfix]
    exact hcc.1
  · change Normal R (p.2.subst μ)
    rw [hfix]
    exact hcc.2

/-- **So the first component does not rise**, which is how `Narrowing` and `Constrain` enter
`lem:term_princ`. -/
theorem xNarr_le_of_substFo [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hst : ∀ q ∈ xSt Δ i,
      q ∈ xSt (xSubstFo μ Γ) i ∨ q ∈ xStNorm Δ i ∨ ClosedRed R q)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarr R Δ i ≤ xNarr R Γ i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_substFo_subset hst hNμ hsupp)
      ((xNarrSet_finite Γ i).image _))
    (Set.ncard_image_le (xNarrSet_finite Γ i))

/-- **A rule that inserts a block does not raise the first component either**, as soon as every
term the block carries is one the step has just marked normal or one that is closed and reduced.
That is the shape the two `Context` rules come in: the `lᵢ` of the decomposition **are** the new
normality conditions, the `yᵢ` are variables of them — so their images under the unifier are
subterms of theirs — and `r` is a strict subterm of one of them, which is `R`'s subterm
property. -/
theorem xNarrSet_subset_of_block {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hflat : ∀ q ∈ Δ.flatMap XItem.measVals,
      q ∈ (xSubstFo μ Γ).flatMap XItem.measVals ∨
        ∀ w ∈ (q.2 i).subterms, w ∈ xStNorm Δ i ∨ ClosedRed R w)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarrSet R Δ i ⊆ (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) ''
      xNarrSet R Γ i := by
  refine xNarrSet_substFo_subset (fun q hq => ?_) hNμ hsupp
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  rcases hflat w hw with hc | hc
  · exact Or.inl (Set.mem_biUnion hc hqw)
  · exact Or.inr (hc q hqw)

/-- **So the first component does not rise at such a step.** -/
theorem xNarr_le_of_block [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hflat : ∀ q ∈ Δ.flatMap XItem.measVals,
      q ∈ (xSubstFo μ Γ).flatMap XItem.measVals ∨
        ∀ w ∈ (q.2 i).subterms, w ∈ xStNorm Δ i ∨ ClosedRed R w)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm Δ i) :
    xNarr R Δ i ≤ xNarr R Γ i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_subset_of_block hflat hNμ hsupp)
      ((xNarrSet_finite Γ i).image _)) (Set.ncard_image_le (xNarrSet_finite Γ i))

/-! ### `lem:subst_phiN`'s second half

"De plus, si `narr(Σ₁) = narr(Σ)`, alors `(Φ^𝒩)μ = (Φμ)^{𝒩₁}`." The inclusion of the narrowable
terms is then an **equality**, since the image can be no bigger than the set it is the image of; and
read contrapositively that equality says what the fourth component's bound needs: a term of
`Φ, 𝒞` whose substituted form is marked normal or closed and reduced was already so.
-/

/-- **If the first component did not move, what the substitution sends into `st(𝒩₁)` was already in
`st(𝒩)`.** -/
theorem mem_xStNorm_of_subst_of_xNarr_eq [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι}
    {i : ι}
    (hsub : xNarrSet R Δ i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i)
    (heq : xNarr R Δ i = xNarr R Γ i) {q : STerm S α} (hq : q ∈ xSt Γ i)
    (hc : (⟨q.1, q.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i ∨
      ClosedRed R (⟨q.1, q.2.subst μ⟩ : STerm S α)) :
    q ∈ xStNorm Γ i ∨ ClosedRed R q := by
  by_contra hcon
  push Not at hcon
  have hle : ((fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) ''
      xNarrSet R Γ i).ncard ≤ (xNarrSet R Δ i).ncard := by
    rw [show (xNarrSet R Δ i).ncard = xNarr R Δ i from rfl, heq]
    exact Set.ncard_image_le (xNarrSet_finite Γ i)
  have heqset : xNarrSet R Δ i =
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i :=
    Set.eq_of_subset_of_ncard_le hsub hle ((xNarrSet_finite Γ i).image _)
  have hmem : (⟨q.1, q.2.subst μ⟩ : STerm S α) ∈ xNarrSet R Δ i := by
    rw [heqset]
    exact ⟨q, ⟨hq, hcon.1, hcon.2⟩, rfl⟩
  rcases hc with hc | hc
  · exact hmem.2.1 hc
  · exact hmem.2.2 hc

end SubstNarr

/-! ### `lem:subst_phiN`'s second half, read at the values `Φ^𝒩` keeps

Hypothesis (4) of `lem:secrets` and the fourth component's bound ask the same thing of a step that
substitutes: **`Φ'^𝒩' ⊆ (Φ^𝒩)μ`** — every rule the output keeps is a rule of the input, substituted
("étant donné la définition de la règle, on a `Φ'^𝒩' ⊆ (Φ^𝒩)μ`", procedure.tex:6679–6682). For `Σ' =
Σμ` the rules themselves come back by inverting the map; what needs an argument is the **normality**
side — that a value `Σμ` keeps was already kept by `Σ` — and that is exactly `lem:subst_phiN`'s
second half, available once `narr` is known not to have moved.
-/

section SubstNormBased

variable [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **What keeps a value inside `Φ^𝒩`, read at one index.** `XNormBased` quantifies over the
indices, as `ValsIn` and `Val.Closed` do; at a single index — which is where `xSt` and `xStNorm`
read everything — it says exactly "a node of `st(𝒩)`, or closed and reduced", which is the form
`lem:subst_phiN`'s second half speaks in. -/
theorem xNormBased_iff {Γ : XSystem S α ι} (i : ι) {τ : S.Srt} {t : Val S α ι τ} :
    XNormBased R Γ t ↔
      ((⟨τ, t i⟩ : STerm S α) ∈ xStNorm Γ i ∨ ClosedRed R (⟨τ, t i⟩ : STerm S α)) := by
  constructor
  · rintro (h | ⟨hcl, hnf⟩)
    · obtain ⟨p, hp, j, hj⟩ := h ⟨τ, t⟩ rfl i
      rw [Subsingleton.elim j i] at hj
      exact Or.inl (Set.mem_biUnion hp hj)
    · exact Or.inr ⟨hcl i, hnf i⟩
  · rintro (h | ⟨hcl, hnf⟩)
    · refine Or.inl fun p hp j => ?_
      rw [Set.mem_singleton_iff] at hp
      subst hp
      obtain ⟨q, hq, hqs⟩ := Set.mem_iUnion₂.mp h
      rw [Subsingleton.elim j i]
      exact ⟨q, hq, i, hqs⟩
    · exact Or.inr ⟨fun j => by rw [Subsingleton.elim j i]; exact hcl,
        fun j => by rw [Subsingleton.elim j i]; exact hnf⟩

/-- **`lem:subst_phiN`'s second half at a value of `Φ^𝒩`**: if the first component did not move, a
value the substituted system keeps was already kept. -/
theorem xNormBased_of_substFo_of_xNarr_eq {μ : Subst S α α} {Γ Δ : XSystem S α ι} (i : ι)
    (hsub : xNarrSet R Δ i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i)
    (heq : xNarr R Δ i = xNarr R Γ i) {τ : S.Srt} {t : Val S α ι τ}
    (hst : (⟨τ, t i⟩ : STerm S α) ∈ xSt Γ i)
    (h : XNormBased R Δ (Val.isubst (diag μ) t)) : XNormBased R Γ t := by
  have : Finite ι := Finite.of_subsingleton
  rw [xNormBased_iff i] at h ⊢
  rw [isubst_diag_apply] at h
  exact mem_xStNorm_of_subst_of_xNarr_eq hsub heq hst h

/-- **Hypothesis (4) of `lem:secrets` at `Σ' = Σμ`**: every rule of `(Φμ)^{𝒩μ}` is a rule of `Φ^𝒩`
substituted, once `narr` is known not to have moved. -/
theorem exists_xRule_of_substFo_of_xNarr_eq [Kinds S] {μ : Subst S α α} {Γ : XSystem S α ι}
    (i : ι)
    (hsub : xNarrSet R (xSubstFo μ Γ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i)
    (heq : xNarr R (xSubstFo μ Γ) i = xNarr R Γ i) (τ : S.Srt) (M : Term S α τ)
    (t : Val S α ι τ) (hr : XRule (xSubstFo μ Γ) M t) (hnb : XNormBased R (xSubstFo μ Γ) t) :
    ∃ t₀ : Val S α ι τ, XRule Γ M t₀ ∧ XNormBased R Γ t₀ ∧ t = Val.isubst (diag μ) t₀ := by
  obtain ⟨t₀, hr₀, rfl⟩ := mem_know_of_mem_xSubstFo hr
  refine ⟨t₀, hr₀, xNormBased_of_substFo_of_xNarr_eq i hsub heq ?_ hnb, rfl⟩
  exact mem_xSt_of_mem_measVals hr₀ (by rw [XItem.measVals]; exact List.mem_singleton_self _) i

end SubstNormBased

/-! ## The replay across a `Narrowing`, for the terms its redex does not reach

What the third component needs at a `Narrowing` is that the secrets the step does **not** move keep
their level. Such a secret is redex-free, and so is every value in a derivation of it — the facts'
values are its own nodes — so the replacement fixes them all and the derivation replays under the
step's unifier with the *same* recipe. The levels themselves do not move either
(`xLevelsOk_narrowing`), so the recipe is still within the same bounds.
-/

section NarrowReplay

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α} {e : ElemRepl S α}
  {μ : Subst S α α} {xs : List (Sigma α)} {Γ Γ₁ : XSystem S α ι}

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **An item of the source has its image in the narrowed system.** -/
theorem exists_mem_of_forall₂_narrows :
    ∀ {Γ Γ₁ : XSystem S α ι}, List.Forall₂ (XItem.Narrows e) Γ Γ₁ →
      ∀ {it : XItem S α ι}, it ∈ Γ → ∃ jt ∈ Γ₁, XItem.Narrows e it jt
  | [], [], _, it, hit => absurd hit (by simp)
  | a :: as, b :: bs, h, it, hit => by
    obtain ⟨hab, habs⟩ := List.forall₂_cons.mp h
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact ⟨b, List.mem_cons_self .., hab⟩
    · obtain ⟨jt, hjt, hnar⟩ := exists_mem_of_forall₂_narrows habs hit'
      exact ⟨jt, List.mem_cons_of_mem _ hjt, hnar⟩

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **So the normal terms of the source stay normal in the target**, under the step's unifier: the
replacement fixes the normality conditions, and substituting them is what the step does. -/
theorem mem_xStNorm_narrowing (i : ι) (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    {q : STerm S α} (hq : q ∈ xStNorm Γ i) :
    (⟨q.1, q.2.subst μ⟩ : STerm S α)
      ∈ xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i := by
  obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.mp hq
  obtain ⟨jt, hjt, hnjt⟩ := exists_mem_of_forall₂_narrows hnar (it := XItem.norm p.2) hp
  obtain ⟨rfl⟩ : jt = XItem.norm p.2 := by
    cases hnjt with
    | norm t => rfl
  have hmem : (⟨p.1, Val.isubst (diag μ) p.2⟩ : XVal S α ι)
      ∈ xNormVals (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo (ι := ι) xs μ) :=
    List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.norm p.2, List.mem_append_left _ hjt, rfl⟩)
  refine Set.mem_biUnion hmem ?_
  change (⟨q.1, q.2.subst μ⟩ : STerm S α) ∈ ((p.2 i).subst μ).subterms
  exact Term.mem_subterms_subst μ hqp

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **And `Narrowing`'s replacement keeps every item's selector where it was**, so it keeps the
count (`XItem.par_narrows`). -/
theorem nPars_of_narrows {e : ElemRepl S α} : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows e) Γ Γ' → nPars Γ' = nPars Γ
  | [], [], _ => rfl
  | it :: rest, jt :: rest', h => by
    obtain ⟨hh, ht⟩ := List.forall₂_cons.mp h
    have hrec := nPars_of_narrows ht
    rw [nPars, nPars, List.filter_cons, List.filter_cons, XItem.par_narrows hh]
    split
    · rw [List.length_cons, List.length_cons, ← nPars, ← nPars, hrec]
    · rw [← nPars, ← nPars, hrec]

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **And a `Narrowing` publishes none**: the replacement keeps every selector, the normality
conditions and the records bind no parameter. -/
theorem nPars_narrowing (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁) :
    nPars (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) = nPars Γ := by
  rw [nPars_append, nPars_substFo, nPars_append,
    nPars_eq_zero_of_par_none (Γ := xNorms (ι := ι) e) (fun it hit => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hit
      rfl),
    nPars_eq_zero_of_par_none (Γ := xRecordsFo (ι := ι) xs μ) (fun it hit => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
      rfl),
    nPars_of_narrows hnar]
  omega

omit [Kinds S] in
/-- **The normality conditions are the only items `Narrowing` leaves alone**, so a value the source
knows normal stays normal in the target, substituted. -/
theorem xNormBased_narrowing (i : ι) (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    {τ : S.Srt} {t : Val S α ι τ} (h : XNormBased R Γ t) :
    XNormBased R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) (Val.isubst (diag μ) t) := by
  rw [xNormBased_iff i] at h ⊢
  rw [isubst_diag_apply]
  rcases h with h | ⟨hcl, hnf⟩
  · exact Or.inl (mem_xStNorm_narrowing i hnar h)
  · refine Or.inr ⟨?_, ?_⟩
    · rw [Term.subst_eq_self_of_eq_var_empty hcl]
      exact hcl
    · rw [Term.subst_eq_self_of_eq_var_empty hcl]
      exact hnf

/-- **A derivation of a redex-free value replays across the `Narrowing` with the same recipe.** The
facts' values are nodes of what is derived, so they are redex-free too, the replacement fixes them,
and what the step does to them is to substitute — which is what `xSubstFo` does to the items the
derivation reads. -/
theorem xDed_narrowing_of_redexFree (i : ι) (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁) :
    ∀ {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}, XDed (xFactsNorm R Γ) N t →
      RedexFree e (t i) →
      XDed (xFactsNorm R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)) N
        (Val.isubst (diag μ) t) := by
  intro τ N t hded
  induction hded with
  | @fact τ' M t' hF =>
    intro hrf
    have hfix : ∀ t'' : Val S α ι τ', (∀ j, SynReplaces e (t' j) (t'' j)) → t'' = t' := by
      intro t'' hrep
      funext j
      rw [Subsingleton.elim j i]
      rw [eq_synRep_of_synReplaces (hrep i), synRep_eq_of_redexFree hrf]
    refine XDed.fact ?_
    rcases hF with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
    · obtain ⟨jt, hjt, hnjt⟩ := exists_mem_of_forall₂_narrows hnar hXmem
      obtain ⟨t'', hjteq, hrep⟩ := hnjt.ded_fwd
      rw [hjteq, hfix t'' hrep] at hjt
      refine Or.inl ⟨X, by rw [hXe], ?_⟩
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.ded X t', List.mem_append_left _ hjt, rfl⟩)
    · obtain ⟨jt, hjt, hnjt⟩ := exists_mem_of_forall₂_narrows hnar hrule
      obtain ⟨t'', hjteq, hrep⟩ := hnjt.know_fwd
      rw [hjteq, hfix t'' hrep] at hjt
      refine Or.inr ⟨?_, xNormBased_narrowing i hnar hnb⟩
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨XItem.know M t', List.mem_append_left _ hjt, rfl⟩)
  | @app τ' f hf hpub Ms ts h ih =>
    intro hrf
    have himg : Val.isubst (diag μ) (fun j => Term.app f hf fun k => ts k j)
        = fun j => Term.app f hf fun k => Val.isubst (diag μ) (ts k) j := by
      funext j
      simp only [isubst_diag_apply, Term.subst_app]
    rw [himg]
    refine XDed.app hf hpub Ms (fun k => Val.isubst (diag μ) (ts k)) fun k => ih k ?_
    refine hrf.mem_subterms (w := ⟨_, ts k i⟩) ?_
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)


end NarrowReplay

/-! ## `lem:nres_idempot`: the unresolved variables under an idempotent unifier

The fifth component counts the first-order variables of `Φ` and `𝒞`. A unifier the procedure applies
is **idempotent** and creates no variables — its support and its images' variables are already among
those it is read over — and that is exactly what makes the count drop: the variables it puts there
are outside its own support, so the support's variables are gone and nothing new has come in. The
thesis' second half is what `lem:term_preres` turns into "if the fifth component did not move, the
unifier was the identity", and with it `Project` either resolves something or changes nothing at
all.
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

/-- **And if it does not drop, the unifier fixes every variable the system's own values mention.**
`nres` cannot stay equal while one of `Nres(Σ)`'s variables moves: it would leave the set and
nothing replaces it, the images being fixed. This is the half of the case split the endgame's first
branch rests on — where the thesis reads the same conclusion off §2.2's orientation convention,
which does not apply to the simultaneous problem a `Context` step unifies. -/
theorem fix_of_mem_xNresSet_of_xNres_eq [Finite ι] {μ : Subst S α α} {Γ : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2)
    (heq : xNres (xSubstFo μ Γ) = xNres Γ) {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ xNresSet Γ) : μ τ x = Term.var x := by
  by_contra hfix
  have hlt : xNres (xSubstFo μ Γ) < xNres Γ := by
    refine Set.ncard_lt_ncard ⟨fun _ hp => ((xNresSet_substFo_subset himg) hp).1, ?_⟩
      (xNresSet_finite Γ)
    intro hc
    exact hfix (((xNresSet_substFo_subset himg) (hc hx)).2)
  exact absurd heq (by omega)

/-- **And if its support is there too, it was the identity** — the thesis' second half, which is
what makes `Project` either resolve a variable or leave `σ` alone. -/
theorem substFo_eq_id_of_xNres_eq [Finite ι] {μ : Subst S α α} {Γ : XSystem S α ι}
    (hsupp : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ xNresSet Γ)
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2)
    (heq : xNres (xSubstFo μ Γ) = xNres Γ) (τ : S.Srt) (x : α τ) : μ τ x = Term.var x := by
  by_cases hfix : μ τ x = Term.var x
  · exact hfix
  · exact fix_of_mem_xNresSet_of_xNres_eq himg heq (hsupp ⟨τ, x⟩ hfix)

/-- **A variable of one of the system's terms is one of `Nres(Σ)`** — the two components are read
over the same values. -/
theorem mem_xNresSet_of_mem_varFinset_xSt {Γ : XSystem S α ι} {i : ι} {q : STerm S α}
    (hq : q ∈ xSt Γ i) {p : Sigma α} (hp : p ∈ q.2.varFinset) : p ∈ xNresSet Γ := by
  obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq
  refine Set.mem_biUnion hw ?_
  exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hqw hp)⟩

end Nres

/-! ## What the pre-resolution rules do to four of the components

`lem:term_preres` (procedure.tex:6633–6690) lists six conclusions for a derivation by pre-resolution
rules. Four of them are read off the system's own terms and need nothing else: the number of those
terms, the narrowable ones among them, the equality constraints, and the unresolved variables.
`XTermPre` bundles them, and the two general lemmas below cover the two shapes a pre-resolution step
comes in — one that only loses values (`Coalesce`, `Imitate`) and one that also applies a unifier
(`Project`).

The two remaining conclusions, on `ℓ` and `nmatch`, hold *conditionally on the first component not
moving* and read the secrets, so they wait for `lem:secrets`.
-/

section Pre

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The four unconditional conclusions of `lem:term_preres`**, for one step. -/
structure XTermPre (R : Rules S α) (i : ι) (Γ Δ : XSystem S α ι) : Prop where
  /-- `|Σ'|¹_st ≤ |Σ|¹_st`. -/
  st : (xSt Δ i).ncard ≤ (xSt Γ i).ncard
  /-- `narr(Σ') ≤ narr(Σ)`. -/
  narr : xNarr R Δ i ≤ xNarr R Γ i
  /-- `c(Σ') = c(Σ)`. -/
  c : cCount Δ = cCount Γ
  /-- `nres(Σ') ≤ nres(Σ)`. -/
  nres : xNres Δ ≤ xNres Γ

theorem XTermPre.rfl' [Finite ι] (R : Rules S α) (i : ι) (Γ : XSystem S α ι) :
    XTermPre R i Γ Γ := ⟨le_rfl, le_rfl, rfl, le_rfl⟩

theorem XTermPre.trans [Finite ι] {i : ι} {Γ Δ Θ : XSystem S α ι} (h₁ : XTermPre R i Γ Δ)
    (h₂ : XTermPre R i Δ Θ) : XTermPre R i Γ Θ :=
  ⟨h₂.st.trans h₁.st, h₂.narr.trans h₁.narr, h₂.c.trans h₁.c, h₂.nres.trans h₁.nres⟩

/-- **And so are their variables.** -/
theorem xNresSet_mono_of_mem {L Γ : XSystem S α ι}
    (h : ∀ q ∈ L.flatMap XItem.measVals, Val.vars q.2 ⊆ xNresSet Γ) :
    xNresSet L ⊆ xNresSet Γ := by
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
  exact h q hq hpq

theorem vars_subset_xNresSet_of_mem_flatMap {Γ : XSystem S α ι} {q : XVal S α ι}
    (hq : q ∈ Γ.flatMap XItem.measVals) : Val.vars q.2 ⊆ xNresSet Γ :=
  fun _ hp => Set.mem_biUnion hq hp

/-- **And an old item's value is fixed by the step's unifier**, so its terms are old too. -/
theorem subterms_substFo_old {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) {it : XItem S α ι}
    (hit : it ∈ Γ₁ ++ Γ₂) :
    ∀ q ∈ XItem.measVals (XItem.substFo μ it), Term.subterms (q.2 i) ⊆ xSt (Γ₁ ++ Γ₂) i := by
  intro q hq
  rw [XItem.measVals_substFo] at hq
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
  have hvmem : (v : XVal S α ι) ∈ (Γ₁ ++ Γ₂).flatMap XItem.measVals :=
    List.mem_flatMap.mpr ⟨it, hit, hv⟩
  have hfix : Val.isubst (diag μ) v.2 = v.2 :=
    Val.isubst_diag_eq_self fun z hz => hμ z
      (mem_xVars_of_mem_xValVars
        (xNresSet_subset_xValVars _ (vars_subset_xNresSet_of_mem_flatMap hvmem hz)))
  intro w hw
  refine mem_xSt_of_mem_subterms (mem_xSt_of_mem_flatMap hvmem i) ?_
  rw [hfix] at hw
  exact hw

/-- **A value whose variables the component already counts keeps them under the unifier**, the
unifier creating no variables outside what it is read over. -/
theorem vars_isubst_subset_xNresSet {μ : Subst S α α} {Γ : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2)
    {τ : S.Srt} {v : Val S α ι τ} (hv : Val.vars v ⊆ xNresSet Γ) :
    Val.vars (Val.isubst (diag μ) v) ⊆ xNresSet Γ := by
  intro p' hp'
  rw [Val.vars_isubst_diag] at hp'
  obtain ⟨x, hx, hp'x⟩ := Set.mem_iUnion₂.mp hp'
  by_cases hfix : μ x.1 x.2 = Term.var x.2
  · rw [hfix, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hp'x
    subst hp'x
    exact hv hx
  · exact (himg x hfix p' (Finset.mem_coe.mp hp'x)).1

/-- **The fifth component at a block step**: the block's own values contribute nothing new. -/
theorem xNresSet_block_subset {μ : Subst S α α} {xs : List (Sigma α)}
    {Γ₁ Γ₂ B : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hblock : ∀ v ∈ B.flatMap XItem.measVals,
      Val.vars (Val.isubst (diag μ) v.2) ⊆ xNresSet (Γ₁ ++ Γ₂)) :
    xNresSet (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      ⊆ xNresSet (Γ₁ ++ Γ₂) := by
  intro p' hp'
  obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp'
  rw [List.flatMap_append] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.measVals_substFo] at hwit
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwit
    rcases List.mem_append.mp hjt with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · refine vars_isubst_subset_xNresSet himg ?_ hpw
        exact vars_subset_xNresSet_of_mem_flatMap
          (List.mem_flatMap.mpr ⟨jt, List.mem_append_left _ hc', hv⟩)
      · exact hblock v (List.mem_flatMap.mpr ⟨jt, hc', hv⟩) hpw
    · refine vars_isubst_subset_xNresSet himg ?_ hpw
      exact vars_subset_xNresSet_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨jt, List.mem_append_right _ hc, hv⟩)
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    rw [measVals_xRecordsFo xs μ it hit] at hwit
    exact absurd hwit (by simp)

/-- **So the fifth component does not rise at such a step.** -/
theorem xNres_le_of_block [Finite ι] {μ : Subst S α α} {xs : List (Sigma α)}
    {Γ₁ Γ₂ B : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hblock : ∀ v ∈ B.flatMap XItem.measVals,
      Val.vars (Val.isubst (diag μ) v.2) ⊆ xNresSet (Γ₁ ++ Γ₂)) :
    xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) ≤ xNres (Γ₁ ++ Γ₂) :=
  xNres_le_of_subset (xNresSet_block_subset himg hblock)

/-! ### The same component, counted

The bound above asks the step's unifier to **fix** the system's first-order variables, which is what
`himg` says and what the thesis gets from a convention on the unifier's support. That convention
cannot be adopted: once two of a decomposition's `lᵢ` share a variable, every unifier of the
simultaneous problem moves a variable of the system.

What is true is the orientation read at the **images** — the unifier carries no variable of the
rewrite rule into the system — and it holds of the mgu `exists_mgu_imgIn` builds, not of every mgu.
So the component is bounded by *counting* instead: the step's system has only variables of images of
old ones, and `ncard_varImg_le_of_mgu_oriented` counts those against `Nres(Σ)` by comparing the
step's unifier with the oriented one.
-/

/-- **The fifth component's set at a block step, read as an image.** With nothing asked of the
unifier, every first-order variable of the step's system is a variable of an image of one the old
system or the block had. -/
theorem xNresSet_subset_imgVars {μ : Subst S α α} {xs : List (Sigma α)}
    {Γ₁ Γ₂ B : XSystem S α ι} :
    xNresSet (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      ⊆ imgVars μ (xNresSet (Γ₁ ++ Γ₂) ∪ xNresSet B) := by
  intro p' hp'
  obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp'
  rw [List.flatMap_append] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.measVals_substFo] at hwit
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hwit
    rw [Val.vars_isubst_diag] at hpw
    refine imgVars_mono ?_ hpw
    rcases List.mem_append.mp hjt with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · exact (vars_subset_xNresSet_of_mem_flatMap
          (List.mem_flatMap.mpr ⟨jt, List.mem_append_left _ hc', hv⟩)).trans Set.subset_union_left
      · exact (vars_subset_xNresSet_of_mem_flatMap
          (List.mem_flatMap.mpr ⟨jt, hc', hv⟩)).trans Set.subset_union_right
    · exact (vars_subset_xNresSet_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨jt, List.mem_append_right _ hc, hv⟩)).trans Set.subset_union_left
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    rw [measVals_xRecordsFo xs μ it hit] at hwit
    exact absurd hwit (by simp)

/-- **So the fifth component does not rise at a block step whose problem has an oriented most
general unifier.** `σ` is that one: where it moves a variable, the image's variables are the
system's own. The step's own unifier `μ` is any most general unifier of the same problem, and the
block is asked only that its values' variables be ones `σ` moves — at the two `Context` rules they
are the variables of the `lᵢ`, which `σ` moves because the rule's variables are fresh. -/
theorem xNres_le_of_block_mgu [Finite ι] {μ σ : Subst S α α} {eqs : List (Rule S α)}
    {xs : List (Sigma α)} {Γ₁ Γ₂ B : XSystem S α ι} (hμ : Mgu μ eqs) (hσ : Mgu σ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ xNresSet (Γ₁ ++ Γ₂))
    (hblock : ∀ p ∈ xNresSet B, σ p.1 p.2 ≠ Term.var p.2) :
    xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) ≤ xNres (Γ₁ ++ Γ₂) := by
  refine le_trans (Set.ncard_le_ncard xNresSet_subset_imgVars
    (imgVars_finite ((xNresSet_finite _).union (xNresSet_finite _)))) ?_
  refine ncard_varImg_le_of_mgu_oriented hμ hσ himg (fun p hp => ?_) (xNresSet_finite _)
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (hblock p h)

/-- **And it drops as soon as the oriented unifier moves a variable of the system** — the other
branch of the repair, and the one the thesis' convention hides: when the problem forces two of the
system's variables together, the component is strictly smaller and the case closes there. -/
theorem xNres_lt_of_block_mgu [Finite ι] {μ σ : Subst S α α} {eqs : List (Rule S α)}
    {xs : List (Sigma α)} {Γ₁ Γ₂ B : XSystem S α ι} (hμ : Mgu μ eqs) (hσ : Mgu σ eqs)
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ xNresSet (Γ₁ ++ Γ₂))
    (hblock : ∀ p ∈ xNresSet B, σ p.1 p.2 ≠ Term.var p.2)
    {p₀ : Sigma α} (hp₀ : p₀ ∈ xNresSet (Γ₁ ++ Γ₂)) (hmv : σ p₀.1 p₀.2 ≠ Term.var p₀.2) :
    xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) < xNres (Γ₁ ++ Γ₂) := by
  refine lt_of_le_of_lt (Set.ncard_le_ncard xNresSet_subset_imgVars
    (imgVars_finite ((xNresSet_finite _).union (xNresSet_finite _)))) ?_
  refine ncard_varImg_lt_of_mgu_oriented hμ hσ himg (fun p hp => ?_) (xNresSet_finite _) hp₀ hmv
  rcases hp with h | h
  · exact Or.inl h
  · exact Or.inr (hblock p h)

/-- **Half of the `Context` rules' convention on their unifier comes free from the rule.** The
hypothesis `himg` the fifth component is proved from is a conjunction: that an image's variables are
variables the system's own values already had — §2.2's orientation convention — and that they are
**fixed** by the unifier. The second half is a consequence of the rule's own premises: the support
is `xs` and the images' variables avoid `xs`, so an image's variable is outside the support and the
unifier fixes it. -/
theorem fix_of_mem_varFinset_of_supp {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) {p : Sigma α}
    (hp : μ p.1 p.2 ≠ Term.var p.2) {q : Sigma α} (hq : q ∈ (μ p.1 p.2).varFinset) :
    μ q.1 q.2 = Term.var q.2 := by
  have hpxs : p ∈ xs := by
    by_contra hc
    exact hp (hsupp p hc)
  exact hsupp q (hμimg p hpxs q hq)

/-- **Every variable of a substituted value is one the unifier fixes.** All this needs is §4.1's
convention read as **idempotence** — the images' variables are fixed, which is the half of `himg`
that `fix_of_mem_varFinset_of_supp` reads off the rule: a variable of `vμ` is either one `μ` left
alone, and then it is itself, or one of an image, and then it is fixed. Nothing is asked of `v`, and
nothing of where the images' variables live. -/
theorem fix_of_mem_vars_isubst {μ : Subst S α α}
    (hμfix : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      μ q.1 q.2 = Term.var q.2)
    {τ : S.Srt} {v : Val S α ι τ} {z : Sigma α}
    (hz : z ∈ Val.vars (Val.isubst (diag μ) v)) : μ z.1 z.2 = Term.var z.2 := by
  rw [Val.vars_isubst_diag] at hz
  obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp hz
  by_cases hfix : μ x.1 x.2 = Term.var x.2
  · rw [hfix, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hzx
    subst hzx
    exact hfix
  · exact hμfix x hfix z (Finset.mem_coe.mp hzx)

/-- **So every variable the fifth component counts at a substituted system is fixed**: the values of
such a system are substituted ones, the records it appends carrying none. -/
theorem fix_of_mem_xNresSet_substFo {μ : Subst S α α} {Γ L : XSystem S α ι}
    {xs : List (Sigma α)}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ ∧ μ q.1 q.2 = Term.var q.2)
    {z : Sigma α} (hz : z ∈ xNresSet (xSubstFo μ L ++ xRecordsFo (ι := ι) xs μ)) :
    μ z.1 z.2 = Term.var z.2 := by
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp hz
  rw [List.flatMap_append] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    obtain ⟨jt, -, rfl⟩ := List.mem_map.mp hit
    rw [XItem.measVals_substFo] at hwit
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hwit
    exact fix_of_mem_vars_isubst (fun p hp q hq => (himg p hp q hq).2) hzw
  · obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
    rw [measVals_xRecordsFo xs μ it hit] at hwit
    exact absurd hwit (by simp)

/-- **And if the fifth component has not dropped at a block step, the unifier fixes every variable
the system's own values mention.** This is the `hμnres` reading, and the branch is where it comes
from: were one of those variables moved, it would leave `Nres` for good — nothing replaces it, every
variable of the new system being fixed — so the component would have dropped. -/
theorem fix_of_xNres_le_of_block [Finite ι] {μ : Subst S α α} {xs : List (Sigma α)}
    {Γ₁ Γ₂ B : XSystem S α ι}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hblock : ∀ v ∈ B.flatMap XItem.measVals,
      Val.vars (Val.isubst (diag μ) v.2) ⊆ xNresSet (Γ₁ ++ Γ₂))
    (hle : xNres (Γ₁ ++ Γ₂)
      ≤ xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ))
    {p : Sigma α} (hp : p ∈ xNresSet (Γ₁ ++ Γ₂)) : μ p.1 p.2 = Term.var p.2 := by
  by_contra hfix
  have hlt : xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      < xNres (Γ₁ ++ Γ₂) := by
    refine Set.ncard_lt_ncard ⟨xNresSet_block_subset himg hblock, fun hc => ?_⟩
      (xNresSet_finite (Γ₁ ++ Γ₂))
    exact hfix (fix_of_mem_xNresSet_substFo himg (hc hp))
  omega

/-- **The same, read item by item.** -/
theorem xNresSet_mono_of_items {L Γ : XSystem S α ι}
    (h : ∀ it ∈ L, it ∈ Γ ∨ XItem.measVals it = ([] : List (XVal S α ι))) :
    xNresSet L ⊆ xNresSet Γ := by
  refine xNresSet_mono_of_mem fun q hq => ?_
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  rcases h it hit with hc | hc
  · exact vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hc, hqit⟩)
  · rw [hc] at hqit
    exact absurd hqit (by simp)

/-- **A step that only loses values**: `Coalesce` and `Imitate`. -/
theorem xTermPre_of_subset [Finite ι] {i : ι} {Γ Δ : XSystem S α ι}
    (hst : xSt Δ i ⊆ xSt Γ i) (hnorm : xStNorm Γ i ⊆ xStNorm Δ i)
    (hnres : xNresSet Δ ⊆ xNresSet Γ) (hc : cCount Δ = cCount Γ) : XTermPre R i Γ Δ :=
  ⟨Set.ncard_le_ncard hst (xSt_finite Γ i), xNarr_le_of_subset hst hnorm, hc,
    xNres_le_of_subset hnres⟩

/-- **The narrowable terms a unifying step leaves are the narrowed ones**: `lem:subst_phiN`'s
inclusion, named rather than used in passing, because the `ℓ` and `nmatch` bounds take it as a
hypothesis. -/
theorem xNarrSet_subset_of_substFo [Finite ι] {i : ι} {Γ Δ : XSystem S α ι}
    {μ : Subst S α α}
    (hflat : ∀ q ∈ Δ.flatMap XItem.measVals, q ∈ (xSubstFo μ Γ).flatMap XItem.measVals)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hcl : XMguClosed Γ i μ) :
    xNarrSet R Δ i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i :=
  xNarrSet_substFo_subset_of_mgu
    (fun _ hq => Or.inl (xSt_mono_of_mem (fun w hw => mem_xSt_of_mem_flatMap (hflat w hw) i) hq))
    hNμ hcl

/-- **A step that also applies a unifier**: `Project`. The unifier is idempotent and puts only
terms of the system at its support — §4.1's convention. -/
theorem xTermPre_of_substFo [Finite ι] {i : ι} {Γ Δ : XSystem S α ι} {μ : Subst S α α}
    (hflat : ∀ q ∈ Δ.flatMap XItem.measVals, q ∈ (xSubstFo μ Γ).flatMap XItem.measVals)
    (hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i)
    (hcl : XMguClosed Γ i μ)
    (hvars : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet Γ)
    (hidem : ∀ p q : Sigma α, q ∈ (μ p.1 p.2).varFinset → μ q.1 q.2 = Term.var q.2)
    (hc : cCount Δ = cCount Γ) : XTermPre R i Γ Δ := by
  have hst : xSt Δ i ⊆ xSt (xSubstFo μ Γ) i :=
    xSt_mono_of_mem fun q hq => mem_xSt_of_mem_flatMap (hflat q hq) i
  have hnres : xNresSet Δ ⊆ xNresSet (xSubstFo μ Γ) :=
    xNresSet_mono_of_mem fun q hq => vars_subset_xNresSet_of_mem_flatMap (hflat q hq)
  refine ⟨le_trans (Set.ncard_le_ncard hst (xSt_finite _ i)) (ncard_xSt_substFo_le hcl),
    le_trans (Set.ncard_le_ncard (xNarrSet_subset_of_substFo hflat hNμ hcl)
        ((xNarrSet_finite Γ i).image _))
      (Set.ncard_image_le (xNarrSet_finite Γ i)),
    hc, xNres_le_of_subset (hnres.trans fun p hp => ?_)⟩
  exact (xNresSet_substFo_subset (μ := μ) (Γ := Γ) (fun p' hne q hq =>
    ⟨hvars p' hne q hq, hidem p' q hq⟩) hp).1

/-! ### The three rules -/

section PreShapesProj

variable {i : ι}

/-- **The terms `Project` leaves are substituted terms of the system**: the constraint it resolves
becomes a record, which carries no term, and its own records carry none either. -/
theorem flatMap_measVals_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} :
    ∀ q ∈ (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ).flatMap XItem.measVals,
      q ∈ (xSubstFo μ (Γ₁ ++ XItem.ded X v :: Γ₂)).flatMap XItem.measVals := by
  have hitem : ∀ it ∈ Γ₁ ++ XItem.solSo X M :: Γ₂,
      it ∈ Γ₁ ++ XItem.ded X v :: Γ₂ ∨ XItem.measVals it = ([] : List (XVal S α ι)) := by
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hc | rfl | hc
    · exact Or.inl (List.mem_append_left _ hc)
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
  intro q hq
  rw [List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · rw [flatMap_measVals_xSubstFo, flatMap_measVals_xSubstSo] at hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
    rw [flatMap_measVals_xSubstFo]
    exact List.mem_map_of_mem (flatMap_measVals_mono_of_items hitem w hw)
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    rw [measVals_xRecordsFo xs μ it hit] at hqit
    exact absurd hqit (by simp)

/-- **And its normality conditions are the old ones, substituted.** -/
theorem xStNorm_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} :
    ∀ p ∈ xStNorm (Γ₁ ++ XItem.ded X v :: Γ₂) i,
      (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ) i := by
  intro p hp
  obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp
  have hmem : (⟨w.1, Val.isubst (diag μ) w.2⟩ : XVal S α ι) ∈
      xNormVals (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) := by
    refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm w.2, ?_, rfl⟩)
    refine List.mem_map.mpr ⟨XItem.norm w.2, ?_, rfl⟩
    rw [mem_xNormVals] at hw
    simp only [List.mem_append, List.mem_cons, reduceCtorEq] at hw ⊢
    tauto
  exact Set.mem_biUnion hmem (mem_subterms_subst_of_mem μ hpw)

end PreShapesProj

section PreRules

variable [Finite ι] {i : ι}

/-- **`Coalesce` moves none of the four**: it keeps the constraint of smaller arity and records the
other, and a record carries no value. -/
theorem xTermPre_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} :
    XTermPre R i (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hitem : ∀ it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃),
      it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∨
        XItem.measVals it = ([] : List (XVal S α ι)) := by
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hc | rfl | hc | rfl | hc
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr rfl
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  refine xTermPre_of_subset ?_ ?_ ?_ ?_
  · rw [xSt_xSubstSo]
    exact xSt_mono_of_items hitem
  · rw [xStNorm_xSubstSo]
    refine xStNorm_mono_of_mem fun p hp => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq] at hp ⊢
    tauto
  · rw [xNresSet_xSubstSo]
    exact xNresSet_mono_of_items hitem
  · simp only [cCount_xSubstSo, cCount_append,
      cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.ded X₁ t) = false),
      cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.ded X₂ t) = false),
      cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.solSo X₂ (Term.var X₁)) = false)]

/-- **`Imitate` moves none of the four either.** Its fresh constraints carry the arguments of the
term it takes apart, and those are subterms of what the constraint asked for — so the terms of the
system can only go. -/
theorem xTermPre_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) (Xs : (j : Fin (S.arity f)) → α (S.argSort f j))
    (ts : (j : Fin (S.arity f)) → Val S α ι (S.argSort f j)) :
    XTermPre R i (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun k => Term.var (Xs k)))
        (Γ₁ ++ (List.ofFn fun k => XItem.ded (Xs k) (ts k)) ++
          XItem.solSo X (Term.app f hf fun k => Term.var (Xs k)) :: Γ₂)) := by
  set Γ : XSystem S α ι :=
    Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂ with hΓ
  have hded : XItem.ded X (fun j => Term.app f hf fun k => ts k j) ∈ Γ := by
    rw [hΓ]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hroot : ∀ j : ι,
      (⟨τ, Term.app f hf fun k => ts k j⟩ : STerm S α) ∈ xSt Γ j :=
    fun j => mem_xSt_of_mem_flatMap
      (List.mem_flatMap.mpr ⟨_, hded, List.mem_singleton_self _⟩) j
  have hargs : ∀ (k : Fin (S.arity f)) (j : ι),
      (⟨S.argSort f k, ts k j⟩ : STerm S α) ∈ xSt Γ j := by
    intro k j
    refine mem_xSt_of_mem_subterms (hroot j) ?_
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)
  have hvars : ∀ k : Fin (S.arity f), Val.vars (ts k) ⊆ xNresSet Γ := by
    intro k p hp
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
    exact mem_xNresSet_of_mem_varFinset_xSt (hargs k j) (Finset.mem_coe.mp hpj)
  refine xTermPre_of_subset ?_ ?_ ?_ ?_
  · rw [xSt_xSubstSo]
    refine xSt_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hit
    rcases hit with (hc | ⟨k, rfl⟩) | rfl | hc
    · exact mem_xSt_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_left _ hc, hqit⟩) i
    · obtain rfl : q = ⟨S.argSort f k, ts k⟩ := by simpa [XItem.measVals] using hqit
      exact hargs k i
    · exact absurd hqit (by simp [XItem.measVals])
    · exact mem_xSt_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc), hqit⟩) i
  · rw [xStNorm_xSubstSo]
    refine xStNorm_mono_of_mem fun p hp => ?_
    rw [hΓ] at hp
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn, reduceCtorEq] at hp ⊢
    tauto
  · rw [xNresSet_xSubstSo]
    refine xNresSet_mono_of_mem fun q hq => ?_
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hit
    rcases hit with (hc | ⟨k, rfl⟩) | rfl | hc
    · exact vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_left _ hc, hqit⟩)
    · obtain rfl : q = ⟨S.argSort f k, ts k⟩ := by simpa [XItem.measVals] using hqit
      exact hvars k
    · exact absurd hqit (by simp [XItem.measVals])
    · exact vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr ⟨it,
        by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc), hqit⟩)
  · have hofFn : cCount (List.ofFn fun k => XItem.ded (Xs k) (ts k) : XSystem S α ι) = 0 := by
      rw [cCount, List.countP_eq_zero]
      intro it hit
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hit
      simp [XItem.isEq]
    rw [hΓ]
    simp only [cCount_xSubstSo, cCount_append, hofFn,
      cCount_cons_of_not_isEq
        (rfl : XItem.isEq (XItem.ded X (fun j => Term.app f hf fun k => ts k j)) = false),
      cCount_cons_of_not_isEq
        (rfl : XItem.isEq (XItem.solSo X (Term.app f hf fun k => Term.var (Xs k))) = false)]
    omega



/-- **So the narrowable terms `Project` leaves are the narrowed ones**, which is what its `ℓ` and
`nmatch` bounds take as a hypothesis. -/
theorem xNarrSet_subset_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hcl : XMguClosed (Γ₁ ++ XItem.ded X v :: Γ₂) i μ) :
    xNarrSet R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) ''
        xNarrSet R (Γ₁ ++ XItem.ded X v :: Γ₂) i :=
  xNarrSet_subset_of_substFo flatMap_measVals_project xStNorm_project hcl

/-- **The last clause of `lem:term_preres`**: if the fifth component did not move, the unifier
`Project` computed is the **identity** — "si `nres(Σ) = nres(Σ')`, alors … tous les `mgu` calculés
par la règle `Project` lors de la dérivation valent l'identité" (procedure.tex:6650–6653). It is
`lem:nres_idempot` read through the step's own shape: the component drops from the system to the
substituted system and again to what the step leaves, so equality of the ends pins the middle. -/
theorem substFo_eq_id_of_project {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {X : α τ₀}
    {M : Term S α τ₀} {v : Val S α ι τ₀} {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 →
      p ∈ xNresSet (Γ₁ ++ XItem.ded X v :: Γ₂))
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ XItem.ded X v :: Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (heq : xNres (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) = xNres (Γ₁ ++ XItem.ded X v :: Γ₂))
    (τ : S.Srt) (x : α τ) : μ τ x = Term.var x := by
  refine substFo_eq_id_of_xNres_eq hsupp himg ?_ τ x
  have hle1 : xNres (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) ≤ xNres (xSubstFo μ (Γ₁ ++ XItem.ded X v :: Γ₂)) :=
    xNres_le_of_subset (xNresSet_mono_of_mem fun q hq =>
      vars_subset_xNresSet_of_mem_flatMap (flatMap_measVals_project (v := v) q hq))
  have hle2 : xNres (xSubstFo μ (Γ₁ ++ XItem.ded X v :: Γ₂))
      ≤ xNres (Γ₁ ++ XItem.ded X v :: Γ₂) :=
    xNres_le_of_subset
      (fun p hp => (xNresSet_substFo_subset (Γ := Γ₁ ++ XItem.ded X v :: Γ₂) himg hp).1)
  omega

/-- **`Project` moves none of the four either**, given `XMguClosed` of its unifier. Its other inputs
are the rule's own premises: the support lies inside the two values it unifies, the images create no
variables outside them, and the unifier is therefore idempotent. -/
theorem xTermPre_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (k : Fin (S.arity f)) → Val S α ι (S.argSort f k)) {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hcl : XMguClosed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) i μ)
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun k => ts k j : Val S α ι τ)) :
    XTermPre R i (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) := by
  refine xTermPre_of_substFo flatMap_measVals_project xStNorm_project hcl ?_ ?_ ?_
  · intro p hne q hq
    have hpxs : p ∈ xs := by
      by_contra hc
      exact hne (hsupp p hc)
    rcases hμvars p hpxs q hq with hc | hc
    · exact vars_subset_xNresSet_of_mem_flatMap
        (List.mem_flatMap.mpr ⟨XItem.know M t, hrule, List.mem_singleton_self _⟩) hc
    · refine vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr
        ⟨XItem.ded X (fun j => Term.app f hf fun k => ts k j), ?_,
          List.mem_singleton_self _⟩) hc
      exact List.mem_append_right _ (List.mem_cons_self ..)
  · intro p q hq
    by_cases hfix : μ p.1 p.2 = Term.var p.2
    · rw [hfix, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact hfix
    · have hpxs : p ∈ xs := by
        by_contra hc
        exact hfix (hsupp p hc)
      exact hsupp q (hμimg p hpxs q hq)
  · simp only [cCount_append, cCount_xRecordsFo, cCount_xSubstFo, cCount_xSubstSo,
      cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.solSo X M) = false),
      cCount_cons_of_not_isEq
        (rfl : XItem.isEq (XItem.ded X (fun j => Term.app f hf fun k => ts k j)) = false)]
    omega

/-- **`lem:term_discard`, for the same four components** (procedure.tex:6691–6717). `Discard` turns
a rule of `Φ` into an equation of `Ψ`, and an equation carries no value at all: the terms of the
system can only go. The thesis says as much — "la seule propriété non évidente au vu des définitions
est `ℓ(Σ) ≥ ℓ(Σ')`" — and that one is `lem:comp_ell`. -/
theorem xTermPre_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    XTermPre R i (Γ₁ ++ XItem.know M t :: Γ₂)
      (Γ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Γ₂) := by
  have hitem : ∀ it ∈ Γ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Γ₂,
      it ∈ Γ₁ ++ XItem.know M t :: Γ₂ ∨ XItem.measVals it = ([] : List (XVal S α ι)) := by
    intro it hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hc | rfl | hc
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr rfl
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  refine xTermPre_of_subset (xSt_mono_of_items hitem) ?_ (xNresSet_mono_of_items hitem) ?_
  · refine xStNorm_mono_of_mem fun p hp => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq] at hp ⊢
    tauto
  · exact cCount_replace rfl

/-- **`lem:term_preres` for its four unconditional conclusions, one step.** The hypothesis is
`XMguClosed` of whatever unifier the step applies — the one thing §4.5 takes from the unification
algorithm rather than from the system; it is vacuous for `Coalesce` and `Imitate`, which apply none.
-/
theorem xTermPre_of_xStep [Kinds S] {Γ Δ : XSystem S α ι} {i : ι}
    (hstep : XStep Γ (some Δ)) : XTermPre R i Γ Δ := by
  cases hstep with
  | coalesce hne => exact xTermPre_coalesce
  | imitate hf hpub Xs ts hXs hXsnd => exact xTermPre_imitate hf Xs ts
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xTermPre_project hf ts (xMguClosed_of_project hrule hmgu) hrule hsupp
      (fun p hp q hq => (hμimg p hp q hq).1) hμvars

/-! ### Two of the main rules

`Relate` moves none of the four either, and `Constrain` is the rule that **drops** the second: it
solves an equality constraint, and there is one fewer of them. Those are the two cases of
`lem:term_princ` that need nothing of the secrets.
-/

/-- **`Relate` keeps the four.** The constraint it adds asks for the value of a rule the frame
already has, and the equation it records carries no value at all. -/
theorem xTermPre_relate [Kinds S] {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ)
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) :
    XTermPre R i Γ
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
        XItem.norm t₀]) := by
  have hflat := measVals_subset_relate (X₀ := X₀) hrule
  refine xTermPre_of_subset
    (xSt_mono_of_mem fun q hq => mem_xSt_of_mem_flatMap (hflat q hq) i) ?_
    (xNresSet_mono_of_mem fun q hq => vars_subset_xNresSet_of_mem_flatMap (hflat q hq)) ?_
  · refine xStNorm_mono_of_mem fun p hp => ?_
    exact List.mem_append_left _ hp
  · have h3 : cCount ([XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
        XItem.norm t₀] : XSystem S α ι) = 0 := by
      rw [cCount, List.countP_eq_zero]
      intro it hit
      simp only [List.mem_cons] at hit
      rcases hit with rfl | rfl | rfl | hc
      · simp [XItem.isEq]
      · simp [XItem.isEq]
      · simp [XItem.isEq]
      · exact absurd hc (by simp)
    simp only [cCount_append, h3]
    omega

end PreRules

end Pre

section Constrain

/-- **`Constrain` drops the second component**: it solves an equality constraint of `𝒞`, and the
system it leaves has one fewer. -/
theorem cCount_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (μ : Subst S α α) (xs : List (Sigma α)) :
    cCount (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      < cCount (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  have hnorm : cCount ([XItem.norm u] : XSystem S α ι) = 0 := by
    rw [cCount, List.countP_eq_zero]
    intro it hit
    rw [List.mem_singleton] at hit
    subst hit
    simp [XItem.isEq]
  have heq : cCount (XItem.eq u v :: Γ₂) = cCount Γ₂ + 1 := by
    rw [cCount, List.countP_cons, cCount]
    simp [XItem.isEq]
  simp only [cCount_append, cCount_xRecordsFo, cCount_xSubstFo, hnorm, heq]
  omega

/-- **`Constrain` does not raise the size either**: the list it substitutes has lost the equality it
solved and gained a normality condition, which carries no term, so its terms are the old ones — and
a substitution adds none of its own. -/
theorem ncard_xSt_le_constrain [Finite ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hcl : XMguClosed (Γ₁ ++ XItem.eq u v :: Γ₂) i μ) :
    (xSt (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i).ncard
      ≤ (xSt (Γ₁ ++ XItem.eq u v :: Γ₂) i).ncard := by
  have hsub : xSt (Γ₁ ++ Γ₂ ++ [XItem.norm u]) i ⊆ xSt (Γ₁ ++ XItem.eq u v :: Γ₂) i := by
    refine xSt_mono_of_items fun it hit => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with (hc | hc) | rfl
    · exact Or.inl (List.mem_append_left _ hc)
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
    · exact Or.inr rfl
  rw [xSt_append, xSt_xRecordsFo, Set.union_empty]
  exact le_trans (Set.ncard_le_ncard (xSt_substFo_subset_image_of_subset hcl hsub)
      ((xSt_finite _ i).image _))
    (Set.ncard_image_le (xSt_finite _ i))

/-- **So `Narrowing` leaves the second component where it is.** -/
theorem cCount_narrowing {e : ElemRepl S α} {Γ Γ' : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ') :
    cCount (xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ) = cCount Γ := by
  have hnorms : cCount (xNorms (ι := ι) e) = 0 := by
    rw [cCount, List.countP_eq_zero]
    intro it hit
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hit
    simp [XItem.isEq]
  simp only [cCount_append, cCount_xRecordsFo, cCount_xSubstFo, cCount_append, hnorms,
    cCount_forall₂_narrows hnar, Nat.add_zero]

/-- **And it does not raise the first component**, which with the drop above is all
`lem:term_princ`'s `Constrain` case needs of `𝔪_t`: the measure is lexicographic, so a step that
leaves the first component alone and drops the second drops the measure. -/
theorem xNarr_le_of_constrain [Finite ι] [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α}
    {xs : List (Sigma α)} {i : ι}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i) :
    xNarr R (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i
      ≤ xNarr R (Γ₁ ++ XItem.eq u v :: Γ₂) i := by
  set Γ : XSystem S α ι := Γ₁ ++ XItem.eq u v :: Γ₂ with hΓ
  set L : XSystem S α ι := Γ₁ ++ Γ₂ ++ [XItem.norm u] with hL
  have hitem : ∀ it ∈ L, it ∈ Γ ∨ XItem.measVals it = ([] : List (XVal S α ι)) := by
    intro it hit
    rw [hL] at hit
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with (hc | hc) | rfl | hc
    · exact Or.inl (by rw [hΓ]; exact List.mem_append_left _ hc)
    · exact Or.inl (by rw [hΓ]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc))
    · exact Or.inr rfl
    · exact absurd hc (by simp)
  refine xNarr_le_of_block (fun q hq => Or.inl ?_) (fun p hp => ?_) hsupp
  · rw [List.flatMap_append] at hq
    rcases List.mem_append.mp hq with hc | hc
    · rw [flatMap_measVals_xSubstFo] at hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      rw [flatMap_measVals_xSubstFo]
      exact List.mem_map_of_mem (flatMap_measVals_mono_of_items hitem w hw)
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
      rw [measVals_xRecordsFo xs μ it hit] at hqit
      exact absurd hqit (by simp)
  · obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp
    have hw' : XItem.norm w.2 ∈ Γ₁ ∨ XItem.norm w.2 ∈ Γ₂ := by
      have hwΓ : XItem.norm w.2 ∈ Γ := mem_xNormVals.mp hw
      rw [hΓ] at hwΓ
      rcases List.mem_append.mp hwΓ with hc | hc
      · exact Or.inl hc
      · rcases List.mem_cons.mp hc with hc' | hc'
        · exact absurd hc' (by simp)
        · exact Or.inr hc'
    have hmem : (⟨w.1, Val.isubst (diag μ) w.2⟩ : XVal S α ι) ∈
        xNormVals (xSubstFo μ L ++ xRecordsFo xs μ) := by
      refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm w.2, ?_, rfl⟩)
      rw [hL]
      refine List.mem_append_left _ ?_
      rcases hw' with hc | hc
      · exact List.mem_append_left _ hc
      · exact List.mem_append_right _ hc
    exact Set.mem_biUnion hmem (mem_subterms_subst_of_mem μ hpw)

end Constrain

/-! ## What `Narrowing` does to the first component

The thesis' `Narrowing` case (procedure.tex:6903–6945) is where the measure's first component
actually **drops**, and the drop is the reason `narr` comes first. The step replaces `t₀` by `r`
throughout `Φ` and `𝒞` and applies the unifier, so the narrowable terms of what comes out are
among the replaced narrowable terms of what went in — and `t₀` itself, which *was* narrowable, is
not: it has become `rμ`, which the step has just marked normal.

Two facts about the replacement go into it, and neither is in §2.5's layer: the subterms of a
replaced term are the replacements of subterms together with the subterms of what was put there,
and a closed `R`-reduced term has closed `R`-reduced subterms.
-/

section Narrowing

/-- **The subterms of a replaced term.** Each is either the replacement of a subterm of the term,
or a subterm of what the replacement puts in. -/
theorem mem_subterms_of_replaces {E : Rules S α} {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} {t u : Term S α τ}, Replaces E ρ t u →
      ∀ q ∈ u.subterms,
        (∃ p ∈ t.subterms, ∃ p' : Term S α p.1, Replaces E ρ p.2 p' ∧ q = ⟨p.1, p'⟩) ∨
          q ∈ ρ.target.subterms := by
  intro τ t u h
  induction h with
  | var x =>
    intro q hq
    rw [Term.subterms_var, Set.mem_singleton_iff] at hq
    subst hq
    exact Or.inl ⟨⟨_, Term.var x⟩, Term.self_mem_subterms _, Term.var x, Replaces.var x, rfl⟩
  | @hit υ t hτ hm =>
    cases hτ
    exact fun q hq => Or.inr hq
  | @miss υ g hg vs ws hnm hall ih =>
    intro q hq
    rw [Term.subterms_app] at hq
    rcases hq with rfl | hq
    · exact Or.inl ⟨⟨_, Term.app g hg vs⟩, Term.self_mem_subterms _, Term.app g hg ws,
        Replaces.miss hnm hall, rfl⟩
    · rw [Set.mem_iUnion] at hq
      obtain ⟨k, hk⟩ := hq
      rcases ih k q hk with ⟨p, hp, p', hrep, rfl⟩ | hc
      · refine Or.inl ⟨p, ?_, p', hrep, rfl⟩
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, hp⟩)
      · exact Or.inr hc

/-- **A replacement whose redex matches nowhere is the identity.** -/
theorem replaces_self_of_not_hasMatch {E : Rules S α} {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} (t : Term S α τ), ¬ HasMatch E ρ t → Replaces E ρ t t := by
  intro τ t
  induction t with
  | var x => exact fun _ => Replaces.var x
  | app f hf ts ih =>
    intro hnm
    refine Replaces.miss (fun hc => hnm ?_) fun k => ih k fun hc => hnm (HasMatch.inArg hf ts k hc)
    obtain ⟨hτ, ws, hwe, hall⟩ := hc
    rw [hwe]
    exact HasMatch.here hτ ws hall

/-- **And the redex of a syntactic replacement that matches somewhere is a subterm.** -/
theorem mem_subterms_of_hasMatch {ρ : ElemRepl S α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, HasMatch (∅ : Rules S α) ρ t →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ t.subterms := by
  intro τ t h
  induction h with
  | here hτ ts hall =>
    cases hτ
    obtain rfl : ts = ρ.args := funext fun k => conv_empty_iff.mp (hall k)
    exact Term.self_mem_subterms _
  | inArg hf ts k _ ih =>
    rw [Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, ih⟩)

/-- **So a term the redex is not a subterm of is left alone.** -/
theorem synReplaces_self_of_not_mem_subterms {ρ : ElemRepl S α} {τ : S.Srt} {t : Term S α τ}
    (h : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∉ t.subterms) :
    SynReplaces ρ t t :=
  replaces_self_of_not_hasMatch t fun hc => h (mem_subterms_of_hasMatch hc)

/-- **The normality conditions a `Narrowing` step appends carry no term.** -/
@[simp] theorem xSt_xNorms (e : ElemRepl S α) (i : ι) : xSt (xNorms (ι := ι) e) i = ∅ :=
  xSt_eq_empty _ i fun it hit => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hit
    rfl

/-- **The values a narrowed item carries are the narrowings of the values the item carries.** -/
theorem measVals_narrows {e : ElemRepl S α} {it it' : XItem S α ι}
    (h : XItem.Narrows e it it') (w' : XVal S α ι) (hw' : w' ∈ XItem.measVals it') :
    ∃ w : Val S α ι w'.1, (⟨w'.1, w⟩ : XVal S α ι) ∈ XItem.measVals it ∧
      ∀ j : ι, SynReplaces e (w j) (w'.2 j) := by
  cases h with
  | pub w => exact absurd hw' (by simp [XItem.measVals])
  | @ded τ X t t' hr =>
    obtain rfl : w' = ⟨τ, t'⟩ := List.mem_singleton.mp hw'
    exact ⟨t, List.mem_singleton_self _, hr⟩
  | @eq τ u u' v v' hu hv =>
    rcases (by simpa [XItem.measVals] using hw' : w' = ⟨τ, u'⟩ ∨ w' = ⟨τ, v'⟩) with rfl | rfl
    · exact ⟨u, by simp [XItem.measVals], hu⟩
    · exact ⟨v, by simp [XItem.measVals], hv⟩
  | @neq τ u u' v v' hu hv =>
    rcases (by simpa [XItem.measVals] using hw' : w' = ⟨τ, u'⟩ ∨ w' = ⟨τ, v'⟩) with rfl | rfl
    · exact ⟨u, by simp [XItem.measVals], hu⟩
    · exact ⟨v, by simp [XItem.measVals], hv⟩
  | @know τ M t t' hr =>
    obtain rfl : w' = ⟨τ, t'⟩ := List.mem_singleton.mp hw'
    exact ⟨t, List.mem_singleton_self _, hr⟩
  | eqn Zs M N => exact absurd hw' (by simp [XItem.measVals])
  | norm t => exact absurd hw' (by simp [XItem.measVals])
  | solFo x t => exact absurd hw' (by simp [XItem.measVals])
  | solSo X M => exact absurd hw' (by simp [XItem.measVals])

/-- **And so for the whole system.** -/
theorem exists_measVals_of_forall₂_narrows {e : ElemRepl S α} :
    ∀ {Γ Γ' : XSystem S α ι}, List.Forall₂ (XItem.Narrows e) Γ Γ' →
      ∀ w' ∈ Γ'.flatMap XItem.measVals, ∃ w : Val S α ι w'.1,
        (⟨w'.1, w⟩ : XVal S α ι) ∈ Γ.flatMap XItem.measVals ∧
          ∀ j : ι, SynReplaces e (w j) (w'.2 j) := by
  intro Γ Γ' h w' hw'
  obtain ⟨it', hit', hw'it⟩ := List.mem_flatMap.mp hw'
  obtain ⟨it, hit, hrel⟩ := exists_mem_of_forall₂_right h hit'
  obtain ⟨w, hw, hall⟩ := measVals_narrows hrel w' hw'it
  exact ⟨w, List.mem_flatMap.mpr ⟨it, hit, hw⟩, hall⟩

/-- **`Narrowing` adds at most `st(ℛ)`-many terms**, which is `lem:term_princ`'s third conclusion at
that rule: a node of a replaced term is either the replacement of a node of the old term — and the
replacement is a *function*, `SynReplaces` being total and deterministic — or a node of what the
replacement puts in, which is the rewrite rule's right-hand side; and the unifier adds only nodes of
the rule's **left**-hand side, substituted.

The hypothesis is *not* `XMguClosed` of the narrowed system. The unifier here is taken of the redex
against a rule's left-hand side, whose variables are **fresh**, so its images mention variables the
system never had and `XMguClosed` is false at perfectly legitimate steps — unify `f(x)` with
`f(g(y))` and the node `g(y)` of the image is an instance of no term of the system. What is true is
`MguClosed` at the pair the step unifies: every node of an image is an instance of a node of the
**redex** or of the **rule**, and both are paid for, the redex's nodes being the system's own and
the rule's being `st(ℛ)`. The redex itself is the one node of it that the narrowing removes, and it
is absorbed: `t₀μ = lμ`, so it is an instance of `l`. -/
theorem ncard_xSt_le_narrowing [Finite ι] {R : Rules S α}
    {e : ElemRepl S α} {l : Term S α (S.resSort e.head)} {Γ Γ₁ : XSystem S α ι}
    {μ : Subst S α α} {xs : List (Sigma α)} {i : ι} (hR : R.Finite)
    (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)]) :
    (xSt (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i).ncard
      ≤ (xSt Γ i).ncard + (xStRules R).ncard := by
  classical
  choose nar hnarf using fun w : STerm S α => Replaces.total (E := (∅ : Rules S α)) e w.2
  have hsub : xSt (Γ₁ ++ xNorms e) i ⊆
      ((fun w : STerm S α => (⟨w.1, nar w⟩ : STerm S α)) '' xSt Γ i) ∪ xStRules R := by
    rw [xSt_append, xSt_xNorms, Set.union_empty]
    intro q hq
    obtain ⟨w', hw', hqw⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨w, hw, hall⟩ := exists_measVals_of_forall₂_narrows hnar w' (by simpa using hw')
    rcases mem_subterms_of_replaces (hall i) q hqw with ⟨p, hp, p', hrep, rfl⟩ | hc
    · refine Or.inl ⟨p, mem_xSt_of_mem_subterms (mem_xSt_of_mem_flatMap hw i) hp, ?_⟩
      change (⟨p.1, nar p⟩ : STerm S α) = ⟨p.1, p'⟩
      rw [Replaces.unique (hnarf p) hrep]
    · exact Or.inr (Set.mem_biUnion hRmem (Or.inr hc))
  -- a node of the redex is one of the system's, bar the redex itself, which the unifier identifies
  -- with the rule's left-hand side
  have hredex : ∀ w ∈ (Term.app e.head rfl e.args : Term S α (S.resSort e.head)).subterms,
      w ∈ ((fun w : STerm S α => (⟨w.1, nar w⟩ : STerm S α)) '' xSt Γ i) ∪ xStRules R ∨
        (⟨w.1, w.2.subst μ⟩ : STerm S α) = ⟨S.resSort e.head, l.subst μ⟩ := by
    rintro ⟨υ, t⟩ hw
    rcases subOrSelf_of_mem_subterms hw with _ | hprop
    · exact Or.inr (congrArg (fun t' => (⟨S.resSort e.head, t'⟩ : STerm S α))
        (hmgu.unifies _ (List.mem_cons_self ..)))
    · refine Or.inl (Or.inl ⟨⟨υ, t⟩, mem_xSt_of_mem_subterms ht₀ hw, ?_⟩)
      have hnm : ¬ HasMatch (∅ : Rules S α) e t := by
        intro hc
        have h1 := Term.size_le_of_mem_subterms (mem_subterms_of_hasMatch hc)
        have h2 := Term.size_lt_of_isProperSubterm hprop
        dsimp only at h1 h2
        omega
      change (⟨υ, nar ⟨υ, t⟩⟩ : STerm S α) = ⟨υ, t⟩
      rw [Replaces.unique (hnarf ⟨υ, t⟩) (replaces_self_of_not_hasMatch t hnm)]
  have hfin : (((fun w : STerm S α => (⟨w.1, nar w⟩ : STerm S α)) '' xSt Γ i)
      ∪ xStRules R).Finite := ((xSt_finite Γ i).image _).union (xStRules_finite hR)
  rw [xSt_append, xSt_xRecordsFo, Set.union_empty]
  refine le_trans (Set.ncard_le_ncard (xSt_substFo_subset_image_of_mem hsub ?_) (hfin.image _)) ?_
  · intro x hx q hq
    obtain ⟨w, hw, rfl⟩ := MguClosed.of_mgu hmgu x hx q hq
    obtain ⟨e', he, hwe⟩ := Set.mem_iUnion₂.mp hw
    obtain rfl := List.mem_singleton.mp he
    rcases hwe with hc | hc
    · rcases hredex w hc with hc' | hc'
      · exact ⟨w, hc', rfl⟩
      · exact ⟨⟨S.resSort e.head, l⟩, Or.inr (Set.mem_biUnion hRmem
          (Or.inl (Term.self_mem_subterms _))), hc'.symm⟩
    · exact ⟨w, Or.inr (Set.mem_biUnion hRmem (Or.inl hc)), rfl⟩
  refine le_trans (Set.ncard_image_le hfin) (le_trans (Set.ncard_union_le _ _) ?_)
  exact Nat.add_le_add_right (Set.ncard_image_le (xSt_finite Γ i)) _

/-- **A normality condition survives a narrowing**, since the narrowing leaves `𝒩` alone. -/
theorem mem_norm_of_forall₂_narrows {e : ElemRepl S α} : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows e) Γ Γ' → ∀ {τ : S.Srt} {t : Val S α ι τ},
      XItem.norm t ∈ Γ → XItem.norm t ∈ Γ' := by
  intro Γ Γ' h
  induction h with
  | nil =>
    intro τ t hc
    cases hc
  | @cons a b l l' hhd htl ih =>
    intro τ t hmem
    rcases List.mem_cons.mp hmem with rfl | hc
    · cases hhd with
      | norm t' => exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hc)

/-- **`Narrowing` drops the first component** (procedure.tex:6903–6945), which is why `narr` comes
first in `𝔪_t` and why the rule needs no other component to pay for it.

The narrowable terms of the system the step leaves are among the *narrowed* narrowable terms of the
system it left — a term of `Φ₁, 𝒞₁` is the narrowing of a term of `Φ, 𝒞`, and if that term was a
subterm of a normality condition or closed and reduced then so is its narrowing, so it was not
narrowable to begin with. And the redex `t₀` itself, which **was** narrowable, is not in the image:
its narrowing is `rμ`, which the step has just put into `st(𝒩₁)` — or which is closed and reduced
outright. So the image has lost at least that one element.

Three of the hypotheses are the side conditions the rule does not state, because soundness does not
need them: that the redex is a term of `Φ, 𝒞` and narrowable (`ht₀`), that the unifier moves things
only into `st(𝒩₁)` (`hsupp`, the thesis' `supp(μ)μ ⊆ sst(t₀)μ ⊆ 𝒩₁`, which holds because `l` is not
a variable), and that `rμ` lands there too (`hr`, the thesis' `r ∈ sst(l) ∪ 𝓡cst`, which is `R`'s
subterm property). -/
theorem xNarr_lt_of_narrowing [Finite ι] [DecidableEq (Sigma α)] {R : Rules S α}
    {e : ElemRepl S α}
    {Γ Γ' : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ')
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ) i)
    (hr : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ) i ∨
      ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α)) :
    xNarr R (xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ) i < xNarr R Γ i := by
  classical
  set Δ : XSystem S α ι := xSubstFo μ (Γ' ++ xNorms e) ++ xRecordsFo xs μ with hΔ
  choose nar hnarf using fun w : STerm S α => Replaces.total (E := (∅ : Rules S α)) e w.2
  set g : STerm S α → STerm S α := fun w => (⟨w.1, (nar w).subst μ⟩ : STerm S α) with hg
  -- the normality conditions of `Σ` are those of `Σ₁`, substituted
  have hNμ : ∀ p ∈ xStNorm Γ i, (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ xStNorm Δ i := by
    intro p hp
    obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp
    have hmem : (⟨w.1, Val.isubst (diag μ) w.2⟩ : XVal S α ι) ∈ xNormVals Δ := by
      rw [hΔ]
      refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm w.2, ?_, rfl⟩)
      exact List.mem_append_left _ (mem_norm_of_forall₂_narrows hnar hw)
    exact Set.mem_biUnion hmem (mem_subterms_subst_of_mem μ hpw)
  -- the redex narrows to the rule's right-hand side
  have hgt₀ : g (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α)
      = (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) := by
    have hhit : SynReplaces e (Term.app e.head rfl e.args) e.target :=
      Replaces.hit rfl (ElemRepl.matches_app rfl fun k => Relation.EqvGen.refl _)
    rw [hg]
    exact congrArg (fun t : Term S α (S.resSort e.head) => (⟨S.resSort e.head, t.subst μ⟩ :
      STerm S α)) (Replaces.unique (hnarf _) hhit)
  have hsub : xNarrSet R Δ i ⊆
      g '' xNarrSet R Γ i \ {(⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α)} := by
    intro q hq
    obtain ⟨hqst, hqN, hqcr⟩ := hq
    have hqne : q ≠ (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) := by
      rintro rfl
      rcases hr with hc | hc
      · exact hqN hc
      · exact hqcr hc
    refine ⟨?_, hqne⟩
    have key : ∀ p : STerm S α, p ∈ xSt (Γ' ++ xNorms (ι := ι) e) i →
        q = (⟨p.1, p.2.subst μ⟩ : STerm S α) → q ∈ g '' xNarrSet R Γ i := by
      intro p hp hqp
      rw [xSt_append, xSt_eq_empty _ i (measVals_xNorms e), Set.union_empty] at hp
      obtain ⟨w', hw', hpw'⟩ := Set.mem_iUnion₂.mp hp
      obtain ⟨w, hw, hall⟩ := exists_measVals_of_forall₂_narrows hnar w' hw'
      have hwst : (⟨w'.1, w i⟩ : STerm S α) ∈ xSt Γ i := mem_xSt_of_mem_flatMap hw i
      rcases mem_subterms_of_replaces (hall i) p hpw' with ⟨p₀, hp₀, p₀', hrep, hpe⟩ | hc
      · have hq2 : q = (⟨p₀.1, p₀'.subst μ⟩ : STerm S α) := by rw [hqp, hpe]
        have hp₀st : p₀ ∈ xSt Γ i := mem_xSt_of_mem_subterms hwst hp₀
        have hnarp₀ : nar p₀ = p₀' := Replaces.unique (hnarf p₀) hrep
        -- a term the redex does not reach is left alone by the narrowing
        have hfixed : ∀ _ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α)
            ∉ p₀.2.subterms, p₀' = p₀.2 := fun hno =>
          Replaces.unique hrep (synReplaces_self_of_not_mem_subterms hno)
        refine ⟨p₀, ⟨hp₀st, fun hcc => ?_, fun hcc => ?_⟩, ?_⟩
        · -- a subterm of a normality condition narrows to one
          have hno : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α)
              ∉ p₀.2.subterms := fun hc' =>
            ht₀.2.1 (mem_xStNorm_of_mem_subterms hcc hc')
          refine hqN ?_
          rw [hq2, hfixed hno]
          exact hNμ p₀ hcc
        · -- and a closed reduced term narrows to itself
          have hno : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α)
              ∉ p₀.2.subterms := fun hc' => ht₀.2.2 (ClosedRed.subterm hcc hc')
          refine hqcr ?_
          rw [hq2, hfixed hno]
          exact ⟨by rw [Term.subst_eq_self_of_closed hcc.1 μ]; exact hcc.1, by
            rw [Term.subst_eq_self_of_closed hcc.1 μ]
            exact hcc.2⟩
        · change (⟨p₀.1, (nar p₀).subst μ⟩ : STerm S α) = q
          rw [hnarp₀, hq2]
      · -- or the term comes from the rule's right-hand side, which is not narrowable
        exfalso
        have hmem : (⟨p.1, p.2.subst μ⟩ : STerm S α) ∈ (e.target.subst μ).subterms :=
          mem_subterms_subst_of_mem μ hc
        rcases hr with hc' | hc'
        · exact hqN (by rw [hqp]; exact mem_xStNorm_of_mem_subterms hc' hmem)
        · exact hqcr (by rw [hqp]; exact ClosedRed.subterm hc' hmem)
    rw [hΔ, xSt_append, xSt_eq_empty _ i (measVals_xRecordsFo xs μ), Set.union_empty] at hqst
    rcases mem_xSt_substFo hqst with ⟨p, hp, hqp⟩ | ⟨x, hx, hc⟩
    · exact key p hp hqp
    · by_cases hfix : μ x.1 x.2 = Term.var x.2
      · rw [hfix, Term.subterms_var, Set.mem_singleton_iff] at hc
        subst hc
        refine key (⟨x.1, Term.var x.2⟩ : STerm S α) hx ?_
        change (⟨x.1, Term.var x.2⟩ : STerm S α) = ⟨x.1, (Term.var x.2).subst μ⟩
        rw [Term.subst_var, hfix]
      · exact absurd (mem_xStNorm_of_mem_subterms (hsupp x hfix) hc) hqN
  -- and so the count drops, the image having lost the redex's own narrowing
  have hfinΓ := xNarrSet_finite (R := R) Γ i
  have hrmem : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈ g '' xNarrSet R Γ i :=
    ⟨_, ht₀, hgt₀⟩
  have h1 : xNarr R Δ i ≤ (g '' xNarrSet R Γ i).ncard - 1 := by
    rw [xNarr]
    refine le_trans (Set.ncard_le_ncard hsub ((hfinΓ.image g).sdiff)) ?_
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hrmem), Set.ncard_singleton]
  have h2 : 0 < (g '' xNarrSet R Γ i).ncard :=
    (Set.ncard_pos (hfinΓ.image g)).mpr ⟨_, hrmem⟩
  have h3 : (g '' xNarrSet R Γ i).ncard ≤ xNarr R Γ i := Set.ncard_image_le hfinΓ
  omega

end Narrowing

/-! ## What the `Context` rules do to the first component

Their output is the system with a block inserted and the unifier applied, and the block carries
almost no term: its normality conditions carry none at all (a `norm` item has no `measVals`, which
is the coincidence `xSt` rests on) and its equation carries none either. What is left is the
constraints `Yᵢ ▷? yᵢ` it invents — and each `yᵢ` is a *variable of one of the `lᵢ`*, so `yᵢμ` is
a subterm of `lᵢμ`, which the step has just marked normal. `Context-1` adds the rule `M' ▷ r`, and
there `r` is a strict subterm of one of the `lᵢ`, which is `R`'s subterm property.
-/

section Insert

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A rule that inserts a block in the middle of the system does not raise the first
component**, as soon as every value the block carries has all its subterms marked normal by the
step or closed and reduced. This is the list surgery the two `Context` rules share. -/
theorem xNarrSet_subset_of_insert {Γ₁ Γ₂ B : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {i : ι}
    (hblock : ∀ q ∈ B.flatMap XItem.measVals, ∀ w ∈ ((q.2 i).subst μ).subterms,
      w ∈ xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ∨ ClosedRed R w)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarrSet R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i := by
  refine xNarrSet_subset_of_block (fun q hq => ?_) (fun p hp => ?_) hsupp
  · rw [List.flatMap_append] at hq
    rcases List.mem_append.mp hq with hc | hc
    · rw [flatMap_measVals_xSubstFo] at hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      rw [List.flatMap_append, List.flatMap_append] at hw
      rcases List.mem_append.mp hw with hw' | hw'
      · rcases List.mem_append.mp hw' with hw'' | hw''
        · refine Or.inl ?_
          rw [flatMap_measVals_xSubstFo, List.flatMap_append]
          exact List.mem_map_of_mem (List.mem_append_left _ hw'')
        · exact Or.inr (hblock w hw'')
      · refine Or.inl ?_
        rw [flatMap_measVals_xSubstFo, List.flatMap_append]
        exact List.mem_map_of_mem (List.mem_append_right _ hw')
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
      rw [measVals_xRecordsFo xs μ it hit] at hqit
      exact absurd hqit (by simp)
  · obtain ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp
    have hwΓ : XItem.norm w.2 ∈ Γ₁ ++ Γ₂ := mem_xNormVals.mp hw
    have hmem : (⟨w.1, Val.isubst (diag μ) w.2⟩ : XVal S α ι) ∈
        xNormVals (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) := by
      refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm w.2, ?_, rfl⟩)
      rcases List.mem_append.mp hwΓ with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ hc
    exact Set.mem_biUnion hmem (mem_subterms_subst_of_mem μ hpw)

/-- **So the first component does not rise**, which is the form the two `Context` rules use. -/
theorem xNarr_le_of_insert [Finite ι] {Γ₁ Γ₂ B : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {i : ι}
    (hblock : ∀ q ∈ B.flatMap XItem.measVals, ∀ w ∈ ((q.2 i).subst μ).subterms,
      w ∈ xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ∨ ClosedRed R w)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarr R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ≤ xNarr R (Γ₁ ++ Γ₂) i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_subset_of_insert hblock hsupp)
      ((xNarrSet_finite (Γ₁ ++ Γ₂) i).image _))
    (Set.ncard_image_le (xNarrSet_finite (Γ₁ ++ Γ₂) i))

end Insert

section Context

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **The constraints a `Context` rule invents carry the holes' own terms.** -/
theorem mem_flatMap_measVals_constraints (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) :
    ∀ q ∈ (d.constraints (ι := ι) Ys).flatMap XItem.measVals,
      ∃ p ∈ d.ys, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι) := by
  intro q hq
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
  exact ⟨p, hp, List.mem_singleton.mp hqit⟩

/-- **And the normality conditions it adds carry none**, nor does its equation. -/
theorem measVals_norms (d : Decomp l) :
    ∀ it ∈ d.norms (ι := ι), XItem.measVals it = ([] : List (XVal S α ι)) := by
  intro it hit
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  rfl

/-- **So the rule-free part of either block carries the holes' terms and nothing else**: the
constraints, the normality conditions and the equation. `Context-2`'s block has that shape
outright, and `Context-1`'s is it with the environment rule inserted. -/
theorem mem_flatMap_measVals_blockFree (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (Zs : List (Sigma α)) {υ : S.Srt}
    (A B : Term S α υ) :
    ∀ q ∈ (d.constraints (ι := ι) Ys ++ d.norms ++
        [XItem.eqn Zs A B]).flatMap XItem.measVals,
      ∃ p ∈ d.ys, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι) := by
  intro q hq
  rw [List.flatMap_append, List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · rcases List.mem_append.mp hc with hc' | hc'
    · exact mem_flatMap_measVals_constraints d Ys q hc'
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      rw [measVals_norms d it hit] at hqit
      exact absurd hqit (by simp)
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    rw [List.mem_singleton] at hit
    subst hit
    exact absurd hqit (by simp [XItem.measVals])

/-- `Context-2`'s block is that shape. -/
theorem mem_flatMap_measVals_block₂ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) :
    ∀ q ∈ (d.block₂ (ι := ι) Ys rcp ctx').flatMap XItem.measVals,
      ∃ p ∈ d.ys, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι) :=
  mem_flatMap_measVals_blockFree d Ys _ _ _

/-- **And the block of `Context-1` carries those and the rule's right-hand side.** -/
theorem mem_flatMap_measVals_block₁ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (r : Term S α τ₀) :
    ∀ q ∈ (d.block₁ (ι := ι) Ys rcp rcp' r).flatMap XItem.measVals,
      (∃ p ∈ d.ys, q = (⟨p.1, fun _ => p.2⟩ : XVal S α ι)) ∨
        q = (⟨τ₀, fun _ => r⟩ : XVal S α ι) := by
  intro q hq
  rw [Decomp.block₁, List.flatMap_append, List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · rcases List.mem_append.mp hc with hc' | hc'
    · exact Or.inl (mem_flatMap_measVals_constraints d Ys q hc')
    · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc'
      rw [measVals_norms d it hit] at hqit
      exact absurd hqit (by simp)
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons] at hit
    rcases hit with rfl | rfl | hc'
    · exact Or.inr (List.mem_singleton.mp hqit)
    · exact absurd hqit (by simp [XItem.measVals])
    · exact absurd hc' (by simp)

/-- **A term the decomposition's holes stand for is marked normal by the step**, the `lᵢ` being the
normality conditions it adds. -/
theorem mem_xStNorm_of_mem_ls {d : Decomp l} {Γ₁ Γ₂ B : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {i : ι} {p : Sigma (Hole S α)} (hp : p ∈ d.ls)
    (hB : ∀ it ∈ d.norms (ι := ι), it ∈ B) :
    (⟨p.1, (p.2).subst μ⟩ : STerm S α) ∈
      xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i := by
  have hmem : (⟨p.1, Val.isubst (diag μ) (fun _ : ι => p.2)⟩ : XVal S α ι) ∈
      xNormVals (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) := by
    refine List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.norm (fun _ : ι => p.2), ?_, rfl⟩)
    exact List.mem_append_left _ (List.mem_append_right _
      (hB _ (List.mem_map_of_mem hp)))
  exact mem_xStNorm_of_mem_xNormVals hmem i

/-- **The unifier's images are marked normal by the step** — the support reading the first, third
and fourth components all take as a hypothesis, at either `Context` rule and at the block cut at its
rule. The step's own premises put the support inside the variables of the `tᵢ` and the `lᵢ`, and the
unifier identifies `tᵢμ` with `lᵢμ`, which the block asks to be normal: so an image is a subterm of
one of the block's own normality conditions. -/
theorem xStNorm_image_of_block [Subsingleton ι] {d : Decomp l} {Γ₁ Γ₂ B : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {i : ι} {xs : List (Sigma α)}
    (hB : ∀ it ∈ d.norms (ι := ι), it ∈ B)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i := by
  intro x hx
  have hxmem : x ∈ xs := by
    by_contra hc
    exact hx (hsupp x hc)
  obtain ⟨q, hq, hxq⟩ := hxs x hxmem
  refine mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_ls hq hB) ?_
  rcases hxq with hv | hv
  · -- a variable of `tᵢ`, whose image the unifier puts inside `lᵢμ`
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    have h1 : (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ ((tv q.1 q.2 j).subst μ).subterms :=
      mem_subterms_subst_of_mem_varFinset μ (by simpa using hj)
    have h2 : (tv q.1 q.2 j).subst μ = (q.2).subst μ := by
      have h3 := congrArg (fun w : Val S α ι q.1 => w j) (hunif q hq)
      simpa [isubst_diag_apply] using h3
    rwa [h2] at h1
  · exact mem_subterms_subst_of_mem_varFinset μ (Finset.mem_coe.mp hv)

/-- **`Context-2` does not raise the first component.** The block it inserts carries only the
holes' own terms, and each of those is a variable of one of the `lᵢ` — which the step has just
marked normal, so the unifier's image of it is a subterm of a normality condition. -/
theorem xNarrSet_subset_of_blockFree (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (Zs : List (Sigma α)) {υ : S.Srt}
    (A B : Term S α υ) {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
          [XItem.eqn Zs A B]) ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarrSet R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
        [XItem.eqn Zs A B]) ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i := by
  have hB : ∀ it ∈ d.norms (ι := ι),
      it ∈ d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B] :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  refine xNarrSet_subset_of_insert (fun q hq w hw => Or.inl ?_) hsupp
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_measVals_blockFree d Ys Zs A B q hq
  obtain ⟨p', hp', y, hy, hymem⟩ := d.ysVar p hp
  have hsub : (⟨p.1, μ p.1 y⟩ : STerm S α) ∈ ((p'.2).subst μ).subterms :=
    mem_subterms_subst_of_mem_varFinset μ hymem
  have hw' : w ∈ ((p'.2).subst μ).subterms := by
    refine Term.subterms_subset hsub ?_
    have hq2 : ((fun _ : ι => p.2) i).subst μ = μ p.1 y := by rw [hy, Term.subst_var]
    rwa [hq2] at hw
  exact mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_ls hp' hB) hw'

/-- `Context-2`'s block is that shape. -/
theorem xNarrSet_subset_of_context₂ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i :=
  xNarrSet_subset_of_blockFree d Ys _ _ _ hsupp

/-- **So the first component does not rise.** -/
theorem xNarr_le_of_context₂ [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      ≤ xNarr R (Γ₁ ++ Γ₂) i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_subset_of_context₂ d Ys rcp ctx' hsupp)
      ((xNarrSet_finite (Γ₁ ++ Γ₂) i).image _))
    (Set.ncard_image_le (xNarrSet_finite (Γ₁ ++ Γ₂) i))

/-- **And neither does `Context-1`.** Its block carries, besides the holes' terms, the rule's
right-hand side `r` — and `r` is a strict subterm of one of the `lᵢ`, which is `R`'s subterm
property read at the rule. -/
theorem xNarrSet_subset_of_context₁ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    {r : Term S α τ₀} {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩))
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i := by
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₁ (ι := ι) Ys rcp rcp' r :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  refine xNarrSet_subset_of_insert (fun q hq w hw => ?_) hsupp
  rcases mem_flatMap_measVals_block₁ d Ys rcp rcp' r q hq with ⟨p, hp, rfl⟩ | rfl
  · refine Or.inl ?_
    obtain ⟨p', hp', y, hy, hymem⟩ := d.ysVar p hp
    have hsub : (⟨p.1, μ p.1 y⟩ : STerm S α) ∈ ((p'.2).subst μ).subterms :=
      mem_subterms_subst_of_mem_varFinset μ hymem
    have hw' : w ∈ ((p'.2).subst μ).subterms := by
      refine Term.subterms_subset hsub ?_
      have hq2 : ((fun _ : ι => p.2) i).subst μ = μ p.1 y := by rw [hy, Term.subst_var]
      rwa [hq2] at hw
    exact mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_ls hp' hB) hw'
  · obtain ⟨p', hp', hrsub, -⟩ := hr
    refine Or.inl ?_
    have hsub : (⟨τ₀, r.subst μ⟩ : STerm S α) ∈ ((p'.2).subst μ).subterms :=
      mem_subterms_subst_of_mem μ hrsub
    exact mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_ls hp' hB)
      (Term.subterms_subset hsub hw)

/-- **So the first component does not rise.** -/
theorem xNarr_le_of_context₁ [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    {r : Term S α τ₀} {μ : Subst S α α} {xs : List (Sigma α)} {i : ι}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩))
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i) :
    xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i
      ≤ xNarr R (Γ₁ ++ Γ₂) i :=
  le_trans (Set.ncard_le_ncard (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hsupp)
      ((xNarrSet_finite (Γ₁ ++ Γ₂) i).image _))
    (Set.ncard_image_le (xNarrSet_finite (Γ₁ ++ Γ₂) i))

/-- **The rule-free part of a `Context` block holds no environment rule**, which is what makes it
the case `lem:secrets` applies to on the nose. -/
theorem not_know_mem_blockFree (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {Zs : List (Sigma α)} {ω : S.Srt} {A B : Term S α ω} {υ : S.Srt}
    (N : Term S α υ) (u : Val S α ι υ) :
    XItem.know N u ∉ d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B] := fun hjt => by
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · simp at hj

/-- `Context-2`'s block is that shape. -/
theorem not_know_mem_block₂ (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀} {υ : S.Srt}
    (N : Term S α υ) (u : Val S α ι υ) : XItem.know N u ∉ d.block₂ Ys rcp ctx' :=
  not_know_mem_blockFree d N u

/-- **`Context-1`'s block, cut at the environment rule it adds**: the rest is the rule-free shape
`Context-2` has outright, which is what the thesis' detour through `Σ₁'` takes apart. -/
theorem block₁_cut (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) :
    d.block₁ (ι := ι) Ys rcp rcp' r
      = (d.constraints Ys ++ d.norms) ++ XItem.know (d.ctx.subst rcp') (fun _ => r) ::
          [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] := rfl

/-! ### The fifth component at the two `Context` rules

`Nres(Σ)` counts the first-order variables of `Φ` and `𝒞`, and the block adds the holes' terms
`yⱼμ` and — for `Context-1` — the rule's right-hand side `rμ`. Both land inside `lᵢμ = tᵢμ`, and
the `tᵢ` are values of rules the system already has, so neither contributes a new variable
(procedure.tex:7216).

What the bound asks for is `himg`, `lem:nres_idempot`'s hypothesis read here: the unifier's images
mention only variables the component already counts, and the unifier fixes those. That is **not**
free from the rule's own premises — `hμvars` puts the images inside `var(tᵢ) ∪ var(lᵢ)` and the
`var(lᵢ)` are fresh for the system — which is exactly why the thesis derives the bound in the branch
where `tᵢ` is an instance of `lᵢ` and the convention gives `supp(μ) ⊆ var(l₁,…,lₙ)`
(procedure.tex:7206–7212). So it stays a hypothesis here.
-/

/-- **And `himg` itself, where the thesis derives it** (procedure.tex:7206–7212): it is not a
convention of its own but a consequence of the one the thesis states, that in the branch where each
`tᵢ` is an instance of `lᵢ` the unifier's support lies in `var(l₁,…,lₙ)`.

For then the unifier **fixes every variable the system has**, the `lᵢ`'s variables being fresh for
it, so `tᵢμ = tᵢ`; and `lᵢμ = tᵢμ` puts every variable an image mentions inside `var(tᵢ)`, a
variable of the value of a rule the system already has. Both halves of `himg` come out at once: such
a variable is one the component counts, and being the system's own it is fixed. -/
theorem himg_of_supp_lsVars {μ : Subst S α α} (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} (i : ι)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hsuppl : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2 := by
  -- the support is inside the `lᵢ`, whose variables the system does not have
  have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    by_contra hc
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (hsuppl p hc)
    exact hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
      (Finset.mem_coe.mp hpq) hp
  -- and the `tᵢ` are values of the system's own rules
  have hvals : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xNresSet (Γ₁ ++ Γ₂) := by
    intro q hq z hz
    refine vars_subset_xNresSet_of_mem_flatMap (q := ⟨q.1, tv q.1 q.2⟩)
      (List.mem_flatMap.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, ?_⟩) hz
    rw [XItem.measVals]
    exact List.mem_singleton_self _
  -- so the unifier leaves them alone
  have hfixv : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = tv q.1 q.2 := by
    intro q hq
    funext j
    rw [isubst_diag_apply]
    refine Term.subst_eq_self_of_eq_var fun z hz => hfix z ?_
    exact Or.inl (Or.inl (xNresSet_subset_xValVars _
      (hvals q hq (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hz⟩))))
  intro p hp z hz
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (hsuppl p hp)
  have h1 : z ∈ Val.vars (Val.isubst (diag μ) (fun _ : ι => q.2)) := by
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [Finset.mem_coe, isubst_diag_apply, Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_coe.mp hpq, hz⟩
  rw [← hunif q hq, hfixv q hq] at h1
  exact ⟨hvals q hq h1,
    hfix z (Or.inl (Or.inl (xNresSet_subset_xValVars _ (hvals q hq h1))))⟩

/-- **The values of the rules a `Context` step reuses contribute nothing new**: they are values of
rules the system already has, and the unifier creates no variable outside what the component is
read over. -/
theorem vars_tv_subset_xNresSet {μ : Subst S α α} (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    Val.vars (Val.isubst (diag μ) (tv q.1 q.2)) ⊆ xNresSet (Γ₁ ++ Γ₂) := by
  refine vars_isubst_subset_xNresSet himg ?_
  intro p hp
  refine vars_subset_xNresSet_of_mem_flatMap (q := ⟨q.1, tv q.1 q.2⟩)
    (List.mem_flatMap.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, ?_⟩) hp
  rw [XItem.measVals]
  exact List.mem_singleton_self _

/-- **And neither do the holes' own terms**, each being a variable of one of the `lᵢ`, which the
unifier identifies with the value of the rule the step reuses there. -/
theorem vars_ys_subset_xNresSet {μ : Subst S α α} (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    {p : Sigma (Hole S α)} (hp : p ∈ d.ys) :
    Val.vars (Val.isubst (diag μ) (fun _ : ι => p.2)) ⊆ xNresSet (Γ₁ ++ Γ₂) := by
  obtain ⟨p', hp', y, hy, hymem⟩ := d.ysVar p hp
  intro z hz
  have hzmem : z ∈ Val.vars (Val.isubst (diag μ) (fun _ : ι => p'.2)) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [isubst_diag_apply] at hj ⊢
    have hq2 : ((fun _ : ι => p.2) j).subst μ = μ p.1 y := by rw [hy, Term.subst_var]
    rw [hq2] at hj
    refine Term.varFinset_subset_of_mem_subterms
      (mem_subterms_subst_of_mem_varFinset μ hymem) ?_
    exact hj
  rw [← hunif p' hp'] at hzmem
  exact vars_tv_subset_xNresSet d himg hrules hp' hzmem

/-- **And neither does `Context-1`'s right-hand side**, being a subterm of one of the `lᵢ` — or
closed, when it has no variable at all. -/
theorem vars_r_subset_xNresSet {μ : Subst S α α} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {r : Term S α τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩)) :
    Val.vars (Val.isubst (diag μ) (fun _ : ι => r)) ⊆ xNresSet (Γ₁ ++ Γ₂) := by
  obtain ⟨q, hq, hsub, -⟩ := hr
  intro z hz
  have hzmem : z ∈ Val.vars (Val.isubst (diag μ) (fun _ : ι => q.2)) := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [isubst_diag_apply] at hj ⊢
    exact Term.varFinset_subset_of_mem_subterms (mem_subterms_subst_of_mem μ hsub) hj
  rw [← hunif q hq] at hzmem
  exact vars_tv_subset_xNresSet d himg hrules hq hzmem

/-- **`Context-2` does not raise the fifth component.** -/
theorem xNres_le_context₂ [Finite ι] (d : Decomp l) {μ : Subst S α α}
    {xs : List (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xNres (Γ₁ ++ Γ₂) := by
  refine xNres_le_of_block himg fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_measVals_block₂ d Ys rcp ctx' v hv
  exact vars_ys_subset_xNresSet d himg hrules hunif hp

/-- **And neither does `Context-1`**, its one extra value being the rule's right-hand side. -/
theorem xNres_le_context₁ [Finite ι] (d : Decomp l) {μ : Subst S α α}
    {xs : List (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι} {r : Term S α τ₀}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩)) :
    xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xNres (Γ₁ ++ Γ₂) := by
  refine xNres_le_of_block himg fun v hv => ?_
  rcases mem_flatMap_measVals_block₁ d Ys rcp rcp' r v hv with ⟨p, hp, rfl⟩ | rfl
  · exact vars_ys_subset_xNresSet d himg hrules hunif hp
  · exact vars_r_subset_xNresSet d himg hrules hunif hr

/-- **So in the branch where the fifth component has not moved, a `Context-2` step's unifier fixes
every variable the system's own values mention** — the `hμnres` reading, which the endgame's branch
supplies. The hypothesis is the component read at the *end* of the phase, which is where the branch
states it; the step's own reading follows because neither the phase nor the `Discard` tail can raise
it. -/
theorem fix_of_xNres_le_context₂ [Finite ι] (d : Decomp l) {μ : Subst S α α}
    {xs : List (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hle : xNres (Γ₁ ++ Γ₂)
      ≤ xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    {p : Sigma α} (hp : p ∈ xNresSet (Γ₁ ++ Γ₂)) : μ p.1 p.2 = Term.var p.2 := by
  refine fix_of_xNres_le_of_block himg (fun v hv => ?_) hle hp
  obtain ⟨q, hq, rfl⟩ := mem_flatMap_measVals_block₂ d Ys rcp ctx' v hv
  exact vars_ys_subset_xNresSet d himg hrules hunif hq

/-- **And a `Context-1` step's**, its one extra value being the rule's right-hand side. -/
theorem fix_of_xNres_le_context₁ [Finite ι] (d : Decomp l) {μ : Subst S α α}
    {xs : List (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι} {r : Term S α τ₀}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hle : xNres (Γ₁ ++ Γ₂)
      ≤ xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    {p : Sigma α} (hp : p ∈ xNresSet (Γ₁ ++ Γ₂)) : μ p.1 p.2 = Term.var p.2 := by
  refine fix_of_xNres_le_of_block himg (fun v hv => ?_) hle hp
  rcases mem_flatMap_measVals_block₁ d Ys rcp rcp' r v hv with ⟨q, hq, rfl⟩ | rfl
  · exact vars_ys_subset_xNresSet d himg hrules hunif hq
  · exact vars_r_subset_xNresSet d himg hrules hunif hr

/-! ### The convention, replaced by a dichotomy

What the two `Context` cases read off their unifier is `himg` and, in the branch where the fifth
component has not moved, that the unifier **fixes** every first-order variable of `Φ;𝒞`. The thesis
gets both from a convention on the unifier's support that cannot be adopted. What replaces it is a
dichotomy, and the pieces are: the problem's **oriented** most general unifier, whose images carry
no variable of the rewrite rule into the system (`exists_mgu_imgIn`); the fact that such a unifier
moves every variable of the `lᵢ`, the rule's variables being fresh; and the count, which drops
strictly as soon as the oriented unifier moves a variable of the system.

So the oriented unifier either fixes the system — and then it is a **matcher**, which is the
sentence the endgame spends — or the fifth component drops and the case closes there. That is the
premise a `Context` step should record in place of the thesis' convention, and this is what makes
it one the construction can meet.
-/

section Oriented

variable {μ σ : Subst S α α} {xs : List (Sigma α)}

/-- **The values of the rules a `Context` step reuses are the system's own** — the plain reading,
with nothing asked of the unifier. -/
theorem vals_subset_xNresSet (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    Val.vars (tv q.1 q.2) ⊆ xNresSet (Γ₁ ++ Γ₂) :=
  fun _ hz => vars_subset_xNresSet_of_mem_flatMap (q := ⟨q.1, tv q.1 q.2⟩)
    (List.mem_flatMap.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq, by
      rw [XItem.measVals]
      exact List.mem_singleton_self _⟩) hz

/-- **The oriented most general unifier of a `Context` step's problem.** In the branch where each
`tᵢ` is an instance of `lᵢ`, §2.2's orientation convention read at the images (`exists_mgu_imgIn`)
gives a most general unifier of the step's own problem whose images mention only variables the
system's values already had — which is `himg`'s first half — the half that is not free, and the one
the thesis derives from a convention on the support instead. -/
theorem exists_mgu_oriented_context (i : ι) (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hinst : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) :
    ∃ σ : Subst S α α, Mgu σ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)) ∧
      σ.SuppIn (eqnVars (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) ∧
      ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
        ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ xNresSet (Γ₁ ++ Γ₂) := by
  classical
  have hmem : ∀ e ∈ d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α),
      ∃ q ∈ d.ls, (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α) = e :=
    fun e he => List.mem_map.mp he
  refine exists_mgu_imgIn_mem ⟨μ, fun e he => ?_⟩ (fun e he => ?_) (fun e he q hq => ?_)
  · obtain ⟨q, hq, rfl⟩ := hmem e he
    have h := congrFun (hunif q hq) i
    rw [isubst_diag_apply, isubst_diag_apply] at h
    exact h
  · obtain ⟨q, hq, rfl⟩ := hmem e he
    exact hinst q hq
  · obtain ⟨q', hq', rfl⟩ := hmem e he
    exact vals_subset_xNresSet d hrules hq' (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩)

/-- **An oriented unifier moves every variable of the `lᵢ`.** Were one fixed, it would still be
there in `lᵢσ`, which is `tᵢσ` — a term over the system's own variables — and the rewrite rule's
variables are fresh for the system. -/
theorem ne_var_of_mem_lsVars (d : Decomp l) (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hσ : Mgu σ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (himg : ∀ p : Sigma α, σ p.1 p.2 ≠ Term.var p.2 →
      ∀ q ∈ (σ p.1 p.2).varFinset, q ∈ xNresSet (Γ₁ ++ Γ₂))
    (hvals : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xNresSet (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    {p : Sigma α} (hp : p ∈ d.lsVars) : σ p.1 p.2 ≠ Term.var p.2 := by
  intro hfix
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
  -- the variable survives in `lᵢσ`
  have hmem : p ∈ ((q.2).subst σ).varFinset := by
    rw [Term.varFinset_subst]
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_coe.mp hpq, ?_⟩
    rw [hfix, Term.varFinset_var, Finset.mem_singleton]
  -- and `lᵢσ` is `tᵢσ`, whose variables are the system's own
  have heq : (q.2).subst σ = (tv q.1 q.2 i).subst σ :=
    (hσ.unifies _ (List.mem_map.mpr ⟨q, hq, rfl⟩)).symm
  rw [heq, Term.varFinset_subst] at hmem
  obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp hmem
  have hzN : z ∈ xNresSet (Γ₁ ++ Γ₂) :=
    hvals q hq (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hz⟩)
  have hpN : p ∈ xNresSet (Γ₁ ++ Γ₂) := by
    by_cases hzf : σ z.1 z.2 = Term.var z.2
    · rw [hzf, Term.varFinset_var, Finset.mem_singleton] at hpz
      rw [hpz]
      exact hzN
    · exact himg z hzf p hpz
  exact hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p (Finset.mem_coe.mp hpq)
    (Or.inl (Or.inl (xNresSet_subset_xValVars _ hpN)))

/-- **And a block's own values are variables of the `lᵢ`**, at `Context-2`: its constraints ask for
the holes the decomposition's `ȳ` stand for. -/
theorem mem_lsVars_of_mem_xNresSet_block₂ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) {p : Sigma α}
    (hp : p ∈ xNresSet (d.block₂ (ι := ι) Ys rcp ctx')) : p ∈ d.lsVars := by
  obtain ⟨v, hv, hpv⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨q, hq, rfl⟩ := mem_flatMap_measVals_block₂ d Ys rcp ctx' v hv
  obtain ⟨q', hq', y, hy, hymem⟩ := d.ysVar q hq
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpv
  rw [Finset.mem_coe, hy, Term.varFinset_var, Finset.mem_singleton] at hj
  rw [hj]
  exact Set.mem_iUnion₂.mpr ⟨q', hq', Finset.mem_coe.mpr hymem⟩

/-- **An oriented unifier that fixes the system is a *matcher***: it sends each `lᵢ` to `tᵢ` on the
nose. This is the sentence §4.5's endgame spends, and with the dichotomy below it is where the
thesis' convention is really true. -/
theorem subst_eq_of_mgu_fix (d : Decomp l) (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hσ : Mgu σ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hvals : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xNresSet (Γ₁ ++ Γ₂))
    (hfix : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), σ p.1 p.2 = Term.var p.2)
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) : (q.2).subst σ = tv q.1 q.2 i := by
  have heq : (tv q.1 q.2 i).subst σ = (q.2).subst σ :=
    hσ.unifies _ (List.mem_map.mpr ⟨q, hq, rfl⟩)
  rw [← heq]
  refine Term.subst_eq_self_of_eq_var fun z hz => hfix z ?_
  exact hvals q hq (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hz⟩)

/-- **And at `Context-1`**, whose block carries the rule's right-hand side besides: it too has no
variable outside the `lᵢ`. -/
theorem mem_lsVars_of_mem_xNresSet_block₁ (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    {r : Term S α τ₀}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    {p : Sigma α} (hp : p ∈ xNresSet (d.block₁ (ι := ι) Ys rcp rcp' r)) : p ∈ d.lsVars := by
  obtain ⟨v, hv, hpv⟩ := Set.mem_iUnion₂.mp hp
  rcases mem_flatMap_measVals_block₁ d Ys rcp rcp' r v hv with ⟨q, hq, rfl⟩ | rfl
  · obtain ⟨q', hq', y, hy, hymem⟩ := d.ysVar q hq
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpv
    rw [Finset.mem_coe, hy, Term.varFinset_var, Finset.mem_singleton] at hj
    rw [hj]
    exact Set.mem_iUnion₂.mpr ⟨q', hq', Finset.mem_coe.mpr hymem⟩
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpv
    obtain ⟨q, hq, hsub, -⟩ := hr
    exact d.varFinset_subset_lsVars ⟨q, hq, hsub⟩ hj

/-- **The convention in the form the component's proof uses.** If the unifier fixes every variable
the system has, its support is inside the `lᵢ`: a variable it moves is one of `xs`, hence a variable
of one of the `tᵢ` — which the system has — or of one of the `lᵢ`, and the first is excluded. So the
thesis' `supp(μ) ⊆ var(l₁,…,lₙ)` **follows** from "the unifier fixes the system", given the rule's
own premises on its support, and the two readings of the convention are the same one. -/
theorem suppl_of_fix_xVars (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    {p : Sigma α} (hp : μ p.1 p.2 ≠ Term.var p.2) : p ∈ d.lsVars := by
  by_cases hpxs : p ∈ xs
  · obtain ⟨q, hq, hcase⟩ := hxs p hpxs
    rcases hcase with h | h
    · exact absurd (hfix p (mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules q hq) h))) hp
    · exact Set.mem_iUnion₂.mpr ⟨q, hq, h⟩
  · exact absurd (hsupp p hpxs) hp

/-- **The dichotomy, at `Context-2`**: in the branch where each `tᵢ` is an instance of `lᵢ`, either
the step's unifier has its support inside the `lᵢ` — the thesis' convention, which the rule records
in the form it can, *if the problem has a common matcher then the unifier applied fixes the system*
— or the step drops the fifth component and the case of `lem:term_princ` closes there.

The second branch is a **theorem**, and this is what replaces the convention §4.5 applies where it
does not hold: with no common matcher the problem's oriented most general unifier cannot fix the
system, since it would be one (`subst_eq_of_mgu_fix`); so it moves a variable the component counts,
and the count drops (`xNres_lt_of_block_mgu`). -/
theorem suppl_or_xNres_lt_context₂ [Finite ι] (i : ι) (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμfix : (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hinst : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) :
    (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
      xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
        < xNres (Γ₁ ++ Γ₂) := by
  by_cases hcm : ∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i
  · exact Or.inl fun p hp => suppl_of_fix_xVars d (hμfix hcm) hsupp hxs hrules hp
  obtain ⟨σ, hσ, -, himgσ⟩ := exists_mgu_oriented_context (μ := μ) i d hrules hunif hinst
  have hmv : ∃ p ∈ xNresSet (Γ₁ ++ Γ₂), σ p.1 p.2 ≠ Term.var p.2 := by
    by_contra hc
    push Not at hc
    exact hcm ⟨σ, fun q hq => subst_eq_of_mgu_fix d i hσ
      (fun q' hq' => vals_subset_xNresSet d hrules hq') hc hq⟩
  obtain ⟨p₀, hp₀, hmv₀⟩ := hmv
  refine Or.inr (xNres_lt_of_block_mgu hmgu hσ himgσ (fun p hp => ?_) hp₀ hmv₀)
  exact ne_var_of_mem_lsVars d i hσ himgσ (fun q hq => vals_subset_xNresSet d hrules hq) hqfresh
    (mem_lsVars_of_mem_xNresSet_block₂ d Ys rcp ctx' hp)

/-- **And at `Context-1`**, whose block carries the rule's right-hand side besides. -/
theorem suppl_or_xNres_lt_context₁ [Finite ι] (i : ι) (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {r : Term S α τ₀} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hμfix : (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hinst : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) :
    (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
      xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
        < xNres (Γ₁ ++ Γ₂) := by
  by_cases hcm : ∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i
  · exact Or.inl fun p hp => suppl_of_fix_xVars d (hμfix hcm) hsupp hxs hrules hp
  obtain ⟨σ, hσ, -, himgσ⟩ := exists_mgu_oriented_context (μ := μ) i d hrules hunif hinst
  have hmv : ∃ p ∈ xNresSet (Γ₁ ++ Γ₂), σ p.1 p.2 ≠ Term.var p.2 := by
    by_contra hc
    push Not at hc
    exact hcm ⟨σ, fun q hq => subst_eq_of_mgu_fix d i hσ
      (fun q' hq' => vals_subset_xNresSet d hrules hq') hc hq⟩
  obtain ⟨p₀, hp₀, hmv₀⟩ := hmv
  refine Or.inr (xNres_lt_of_block_mgu hmgu hσ himgσ (fun p hp => ?_) hp₀ hmv₀)
  exact ne_var_of_mem_lsVars d i hσ himgσ (fun q hq => vals_subset_xNresSet d hrules hq) hqfresh
    (mem_lsVars_of_mem_xNresSet_block₁ d Ys rcp rcp' hr hp)

end Oriented

/-! ### And `lem:term_princ`'s **second** conclusion at the two `Context` rules

Once the step's unifier fixes everything the system had — which is what the branch the second
conclusion lives in gives — a `Context` step adds no term at all, bar the value of the one rule
`Context-1` derives. -/

section StBlock

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **A block's constraints ask for terms the system already has**, under the step's unifier: the
holes they stand for are variables of the `lᵢ`, and the unifier identifies `lᵢμ` with the value of
the rule the step reused — which the unifier fixes. -/
theorem subterms_ys_subset_xSt (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    {p : Sigma (Hole S α)} (hp : p ∈ d.ys) :
    Term.subterms ((Val.isubst (diag μ) (fun _ : ι => p.2)) i) ⊆ xSt (Γ₁ ++ Γ₂) i := by
  obtain ⟨p', hp', y, hy, hymem⟩ := d.ysVar p hp
  -- the value of the rule the step reused is fixed by the unifier
  have hfix : Val.isubst (diag μ) (tv p'.1 p'.2) = tv p'.1 p'.2 :=
    Val.isubst_diag_eq_self fun q hq => hμ q
      (mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules p' hp') hq))
  have hval : ((fun _ : ι => p'.2) i).subst μ = tv p'.1 p'.2 i := by
    have h1 := congrArg (fun w : Val S α ι p'.1 => w i) ((hunif p' hp').symm.trans hfix)
    simpa [isubst_diag_apply] using h1
  intro w hw
  rw [isubst_diag_apply, hy, Term.subst_var] at hw
  -- a variable of `lᵢ` has its image a node of `lᵢμ`, which is that value
  have hsub : (⟨p.1, μ p.1 y⟩ : STerm S α) ∈ (((fun _ : ι => p'.2) i).subst μ).subterms :=
    mem_subterms_subst_of_mem_varFinset μ hymem
  rw [hval] at hsub
  have hmem : (⟨p'.1, tv p'.1 p'.2 i⟩ : STerm S α) ∈ xSt (Γ₁ ++ Γ₂) i :=
    mem_xSt_of_mem_measVals (hrules p' hp')
      (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
  exact mem_xSt_of_mem_subterms hmem (Term.subterms_subset hsub hw)

/-- **So a `Context-2` step adds no term at all** in that branch. -/
theorem xSt_subset_of_block₂ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    xSt (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      ⊆ xSt (Γ₁ ++ Γ₂) i := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  rw [List.flatMap_append] at hq
  rcases List.mem_append.mp hq with hc | hc
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rcases List.mem_append.mp hjt with hd | hd
    · rcases List.mem_append.mp hd with he | he
      · exact subterms_substFo_old hμ (List.mem_append_left _ he) q hqit hwq
      · rw [XItem.measVals_substFo] at hqit
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hqit
        obtain ⟨pq, hpq, rfl⟩ := mem_flatMap_measVals_block₂ d Ys rcp ctx' v
          (List.mem_flatMap.mpr ⟨jt, he, hv⟩)
        exact subterms_ys_subset_xSt d hμ hrules hunif hpq hwq
    · exact subterms_substFo_old hμ (List.mem_append_right _ hd) q hqit hwq
  · obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hc
    rw [measVals_xRecordsFo xs μ it hit] at hqit
    exact absurd hqit (by simp)

/-- **And a `Context-1` step adds only the value of the rule it derives.** -/
theorem xStBut_of_block₁ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι} {r : Term S α τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp rcp' : Subst S (Hole S α) α}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    XStBut (xSt (Γ₁ ++ Γ₂) i) (Val.isubst (diag μ) (fun _ : ι => r)) i
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  intro it hit
  rcases List.mem_append.mp hit with hc | hc
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hjt with hd | hd
    · rcases List.mem_append.mp hd with he | he
      · exact Or.inl (subterms_substFo_old hμ (List.mem_append_left _ he))
      · -- the block's own items
        rw [Decomp.block₁] at he
        rcases List.mem_append.mp he with hf | hf
        · rcases List.mem_append.mp hf with hg | hg
          · rw [Decomp.constraints] at hg
            obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hg
            refine Or.inl fun q hq => ?_
            obtain rfl : q = (⟨pq.1, Val.isubst (diag μ) (fun _ : ι => pq.2)⟩ : XVal S α ι) := by
              simpa [XItem.substFo, XItem.measVals] using hq
            exact subterms_ys_subset_xSt d hμ hrules hunif hpq
          · rw [Decomp.norms] at hg
            obtain ⟨pq, -, rfl⟩ := List.mem_map.mp hg
            exact Or.inl fun q hq => absurd hq (by simp [XItem.substFo, XItem.measVals])
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact Or.inr ⟨d.ctx.subst rcp', rfl⟩
          · exact Or.inl fun q hq => absurd hq (by simp [XItem.substFo, XItem.measVals])
    · exact Or.inl (subterms_substFo_old hμ (List.mem_append_right _ hd))
  · obtain ⟨pq, -, rfl⟩ := List.mem_map.mp hc
    exact Or.inl fun q hq => absurd hq (by simp [XItem.measVals])

end StBlock

/-! ### And `lem:term_princ`'s size clause at the two `Context` rules -/

/-- **A `Context-2` block's own terms are the rewrite rule's**: its constraints ask for the holes'
terms, which are subterms of `l`; its normality conditions and its equation carry none. -/
theorem xSt_block₂_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) {r : Term S α τ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (i : ι) :
    xSt (d.block₂ (ι := ι) Ys rcp ctx') i ⊆ xStRules R := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨p, hp, rfl⟩ := mem_flatMap_measVals_block₂ d Ys rcp ctx' q hq
  refine Set.mem_biUnion hRmem (Or.inl (Term.subterms_subset ?_ hwq))
  exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_right _ hp))

/-- **And a `Context-1` block's are those and the rule's right-hand side.** -/
theorem xSt_block₁_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) {r : Term S α τ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (i : ι) :
    xSt (d.block₁ (ι := ι) Ys rcp rcp' r) i ⊆ xStRules R := by
  intro w hw
  obtain ⟨q, hq, hwq⟩ := Set.mem_iUnion₂.mp hw
  rcases mem_flatMap_measVals_block₁ d Ys rcp rcp' r q hq with ⟨p, hp, rfl⟩ | rfl
  · refine Set.mem_biUnion hRmem (Or.inl (Term.subterms_subset ?_ hwq))
    exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_right _ hp))
  · exact Set.mem_biUnion hRmem (Or.inr hwq)

/-- **What a `Context` step's unifier puts there**: the two `Context` rules unify the values `tᵢ` of
rules the system has against the decomposition's `lᵢ`, which are nodes of a rewrite rule, so —
exactly as at `Narrowing` — `XMguClosed` is the wrong reading and `MguClosed` at the step's own
problem is the right one. A node of an image is then an instance of a node of some `tᵢ`, which is a
term of the system, or of some `lᵢ`, which is a node of `ℛ`. -/
theorem mem_image_of_mgu_context [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {r : Term S α τ₀} {μ : Subst S α α} (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 → ∀ q ∈ (μ x.1 x.2).subterms,
      q ∈ (fun w : STerm S α => (⟨w.1, w.2.subst μ⟩ : STerm S α)) ''
        (xSt (Γ₁ ++ Γ₂) i ∪ xStRules R) := by
  intro x hx q hq
  obtain ⟨w, hw, rfl⟩ := MguClosed.of_mgu hmgu x hx q hq
  obtain ⟨e, he, hwe⟩ := Set.mem_iUnion₂.mp hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  refine ⟨w, ?_, rfl⟩
  rcases hwe with hc | hc
  · refine Or.inl (mem_xSt_of_mem_subterms
      (q := (⟨p.1, tv p.1 p.2 i⟩ : STerm S α)) ?_ hc)
    exact mem_xSt_of_mem_measVals (q := ⟨p.1, tv p.1 p.2⟩) (hrules p hp)
      (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
  · refine Or.inr (Set.mem_biUnion hRmem (Or.inl (Term.subterms_subset
      (q := (⟨p.1, p.2⟩ : STerm S α)) ?_ hc)))
    exact d.mem_subterms_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hp))

/-- **So a `Context-2` step adds at most `st(ℛ)`-many terms.** -/
theorem ncard_xSt_le_context₂ [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {r : Term S α τ₀} {μ : Subst S α α}
    {xs : List (Sigma α)} (hR : R.Finite) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    (xSt (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xSt (Γ₁ ++ Γ₂) i).ncard + (xStRules R).ncard :=
  ncard_xSt_le_of_block (mem_image_of_mgu_context d hRmem hrules hmgu) (xStRules_finite hR)
    (xSt_block₂_subset d Ys rcp ctx' hRmem i)

/-- **And so does a `Context-1` step.** -/
theorem ncard_xSt_le_context₁ [Finite ι] (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} {i : ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {r : Term S α τ₀} {μ : Subst S α α} {xs : List (Sigma α)} (hR : R.Finite)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    (xSt (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i).ncard
      ≤ (xSt (Γ₁ ++ Γ₂) i).ncard + (xStRules R).ncard :=
  ncard_xSt_le_of_block (mem_image_of_mgu_context d hRmem hrules hmgu) (xStRules_finite hR)
    (xSt_block₁_subset d Ys rcp rcp' hRmem i)

end Context

/-! ## And what they do to the second

Nothing: a `Context` block holds constraints, normality conditions, an equation and — for
`Context-1` — an environment rule, and **no equality constraint**. So `c` is unmoved, which is the
one line `lem:term_princ`'s `Context` cases open with ("on a naturellement `cfun(Σ₁) = cfun(Σ)`",
procedure.tex:7062).
-/

section ContextC

variable [DecidableEq (Sigma α)] [Kinds S] {τ₀ : S.Srt} {l : Term S α τ₀}

@[simp] theorem cCount_constraints (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1) :
    cCount (d.constraints (ι := ι) Ys) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isEq]

@[simp] theorem cCount_norms (d : Decomp l) : cCount (d.norms (ι := ι)) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isEq]

@[simp] theorem cCount_block₁ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) :
    cCount (d.block₁ (ι := ι) Ys rcp rcp' r) = 0 := by
  rw [Decomp.block₁, cCount_append, cCount_append, cCount_constraints, cCount_norms]
  simp [cCount, XItem.isEq]

@[simp] theorem cCount_block₂ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) :
    cCount (d.block₂ (ι := ι) Ys rcp ctx') = 0 := by
  rw [Decomp.block₂, cCount_append, cCount_append, cCount_constraints, cCount_norms]
  simp [cCount, XItem.isEq]

/-- **`Context-1` leaves the second component alone.** -/
theorem cCount_context₁ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    (r : Term S α τ₀) (μ : Subst S α α) (xs : List (Sigma α)) :
    cCount (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = cCount (Γ₁ ++ Γ₂) := by
  simp

/-- **And so does `Context-2`.** -/
theorem cCount_context₂ (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp : Subst S (Hole S α) α)
    (ctx' : Term S (Hole S α) τ₀) (μ : Subst S α α) (xs : List (Sigma α)) :
    cCount (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = cCount (Γ₁ ++ Γ₂) := by
  simp

end ContextC

/-! ## What a substituting rule does to the fourth component

`Nmatch(Σ)` pairs the value of a rule of `Φ^𝒩` with a strict subterm of a left-hand side of `R`
that the value is not an instance of — the matches a `Context` rule might still have to try. The
thesis bounds it from `(Φμ)^{𝒩₁} ⊆ (Φ^𝒩)μ` (procedure.tex:6678–6684): each pair of `Σ'` is a pair
of `Σ` with its first component substituted, and the non-instance condition travels backwards
because an instance of an instance is an instance.
-/

section Nmatch

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The pairs of `Σ'` are the pairs of `Σ`, substituted**, as soon as every rule of `Φ'^𝒩'` is a
substituted rule of `Φ^𝒩` — which is what `lem:subst_phiN`'s second half gives. -/
theorem xNmatchSet_subset_of_rules {μ : Subst S α α} {Γ Δ : XSystem S α ι} {i : ι}
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t →
      XNormBased R Δ t → ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        XNormBased R Γ t₀ ∧ t i = (t₀ i).subst μ) :
    xNmatchSet R Δ i ⊆
      (fun p : STerm S α × STerm S α => ((⟨p.1.1, p.1.2.subst μ⟩ : STerm S α), p.2)) ''
        xNmatchSet R Γ i := by
  rintro ⟨⟨τ₁, u₁⟩, ⟨τ₂, u₂⟩⟩ ⟨⟨M, t, hrule, hnb, ht⟩, hRq, hni⟩
  obtain ⟨M₀, t₀, hrule₀, hnb₀, ht₀⟩ := hrules _ M t hrule hnb
  have he : (t₀ i).subst μ = u₁ := by rw [← ht₀, ht]
  refine ⟨((⟨τ₁, t₀ i⟩ : STerm S α), (⟨τ₂, u₂⟩ : STerm S α)),
    ⟨⟨M₀, t₀, hrule₀, hnb₀, rfl⟩, hRq, ?_⟩, ?_⟩
  · intro ν hc
    refine hni (Subst.comp ν μ) ?_
    simp only [Sigma.mk.injEq] at hc ⊢
    obtain ⟨rfl, hh⟩ := hc
    exact ⟨rfl, heq_of_eq (by rw [Term.subst_comp, eq_of_heq hh, he])⟩
  · change ((⟨τ₁, (t₀ i).subst μ⟩ : STerm S α), (⟨τ₂, u₂⟩ : STerm S α)) = _
    rw [he]

/-- **So the fourth component does not rise.** -/
theorem xNmatch_le_of_rules [Finite ι] (hR : R.Finite) {μ : Subst S α α}
    {Γ Δ : XSystem S α ι} {i : ι}
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t →
      XNormBased R Δ t → ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        XNormBased R Γ t₀ ∧ t i = (t₀ i).subst μ) :
    xNmatch R Δ i ≤ xNmatch R Γ i :=
  le_trans (Set.ncard_le_ncard (xNmatchSet_subset_of_rules hrules)
      ((xNmatchSet_finite hR Γ i).image _))
    (Set.ncard_image_le (xNmatchSet_finite hR Γ i))

end Nmatch

section NmatchSubst

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}
  {Γ : XSystem S α ι} {μ : Subst S α α}

/-- **And the fourth component does not rise at `Σ' = Σμ`** once the first has not moved: the pairs
are read through the same inclusion `(Φμ)^{𝒩μ} ⊆ (Φ^𝒩)μ` that `lem:secrets` wanted, so one discharge
serves both. -/
theorem xNmatch_le_substFo_of_xNarr_eq (i : ι) (hR : R.Finite)
    (hsub : xNarrSet R (xSubstFo μ Γ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R Γ i)
    (heq : xNarr R (xSubstFo μ Γ) i = xNarr R Γ i) :
    xNmatch R (xSubstFo μ Γ) i ≤ xNmatch R Γ i := by
  have : Finite ι := Finite.of_subsingleton
  refine xNmatch_le_of_rules (μ := μ) hR fun τ M t hr hnb => ?_
  obtain ⟨t₀, hr₀, hnb₀, rfl⟩ := exists_xRule_of_substFo_of_xNarr_eq i hsub heq τ M t hr hnb
  exact ⟨M, t₀, hr₀, hnb₀, rfl⟩

end NmatchSubst

/-! ## What the first and the fourth components say about a `Context` step's own rules

The thesis' `Nmatch(Σ)` is read over the **overreduced** frame `Φ^ℱ` (procedure.tex:6150–6153) while
the two `Context` rules take their `Mᵢ ▷ tᵢ` from plain `Φ` (`tab:proc_rules2`), so the step on its
own says nothing about where its `tᵢ` sit — and the sentence the fifth component's convention is
conditional on, "étant donné la définition de `μ`, cela signifie que pour tout `i`, `tᵢ` est une
instance `lᵢ`" (procedure.tex:7262–7264), does not follow from the fourth component's equality
alone.

The two components together do give it. The **first**'s equality puts each `tᵢ` in `Φ^ℱ`: the step
marks `lᵢμ = tᵢμ` normal, and `lem:subst_phiN`'s second half carries that back
(`mem_xStNorm_of_subst_of_xNarr_eq`). The **fourth**'s then makes `tᵢ` an instance of `lᵢ`, by the
counting the thesis itself gives: the inclusion `Nmatch(Σ') ⊆ {(tμ, l') | (t,l') ∈ Nmatch(Σ)}` lands
in the *image* of `Nmatch(Σ)`, so equal cardinals make it an equality, and a non-instance `tᵢ` would
put a pair into `Nmatch(Σ)` whose image cannot be in `Nmatch(Σ')`, `lᵢμ` being an instance of `lᵢ`.
-/

section ContextNmatch

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {τ₀ : S.Srt} {l : Term S α τ₀}
  {μ : Subst S α α} {xs : List (Sigma α)}

/-- **What a hole of a *proper* decomposition holds is a strict subterm of `l`** — which is what
`Nmatch`'s second clause asks for, "`l' ∈ sst(l)` est sous-terme **strict** de membre gauche d'une
règle de `ℛ`". Properness is what makes it strict: a bare-hole context would make `lᵢ` the whole of
`l`, and then the pair `(tᵢ, lᵢ)` would not be one of the matches the component counts. -/
theorem Decomp.isProperSubterm_of_mem_pars {d : Decomp l} (hproper : d.Proper)
    {q : Sigma (Hole S α)} (hq : q ∈ d.pars) : IsProperSubterm q.2 l := by
  have hne : (⟨τ₀, l⟩ : STerm S α) ∉ (q.2).subterms := by
    have h := d.not_mem_subterms_inst (σ := fun _ (m : Hole S α _) => m) hproper
      (d.holeIn_of_mem_pars hq)
    rwa [d.inst] at h
  cases subOrSelf_of_mem_subterms (d.mem_subterms_of_mem_pars hq) with
  | refl => exact absurd (Term.self_mem_subterms _) hne
  | proper h => exact h

/-- **The step's unifier identifies `tᵢ` with `lᵢ` at the index everything is read at.** -/
theorem subst_val_eq_of_mem_ls [Subsingleton ι] {d : Decomp l} {i : ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    (tv q.1 q.2 i).subst μ = (q.2).subst μ := by
  have h := congrArg (fun w : Val S α ι q.1 => w i) (hunif q hq)
  simpa [isubst_diag_apply] using h

/-- **A `Context` step's own rules are rules of `Φ^ℱ`, once the first component has not moved.** -/
theorem xNormBased_of_mem_ls [Subsingleton ι] (i : ι) {d : Decomp l}
    {Γ₁ Γ₂ B : XSystem S α ι}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hB : ∀ it ∈ d.norms (ι := ι), it ∈ B)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    {q : Sigma (Hole S α)} (hq : q ∈ d.ls) : XNormBased R (Γ₁ ++ Γ₂) (tv q.1 q.2) := by
  have : Finite ι := Finite.of_subsingleton
  have hst : (⟨q.1, tv q.1 q.2 i⟩ : STerm S α) ∈ xSt (Γ₁ ++ Γ₂) i :=
    mem_xSt_of_mem_measVals (hrules q hq)
      (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
  rw [xNormBased_iff i]
  refine mem_xStNorm_of_subst_of_xNarr_eq hsub heq hst (Or.inl ?_)
  rw [subst_val_eq_of_mem_ls hunif hq]
  exact mem_xStNorm_of_mem_ls hq hB

end ContextNmatch

section ContextMatch

variable [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α}

/-- **And then the fourth component's equality makes the value an instance of the term the step
unified it with**, which is the one sentence that convention is conditional on. Stated of whatever
pullback the case has — `Context-2`'s is at the step's target, `Context-1`'s at its phase's end —
and of whatever rule of `R` and strict subterm of its left-hand side the step used. -/
theorem exists_matcher_of_nmatch_eq [Finite ι] (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι}
    (hpull : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Δ M t →
      XNormBased R Δ t → ∃ (M₀ : Term S α υ) (t₀ : Val S α ι υ), XRule Γ M₀ t₀ ∧
        XNormBased R Γ t₀ ∧ t i = (t₀ i).subst μ)
    (hnm : xNmatch R Δ i = xNmatch R Γ i)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (hr : XRule Γ M t)
    (hnb : XNormBased R Γ t)
    {l' : Term S α τ} (hsub : ∃ p ∈ R, IsProperSubterm l' p.lhs)
    (hval : ∃ ν : Subst S α α, l'.subst ν = (t i).subst μ) :
    ∃ ν : Subst S α α, l'.subst ν = t i := by
  by_contra hc
  push Not at hc
  -- the pair the step unifies is one of the matches the fourth component counts
  have hni : ∀ ν : Subst S α α, (⟨τ, l'.subst ν⟩ : STerm S α) ≠ ⟨τ, t i⟩ := by
    intro ν hco
    exact hc ν (eq_of_heq (Sigma.mk.injEq .. ▸ hco).2)
  have hpair : ((⟨τ, t i⟩ : STerm S α), (⟨τ, l'⟩ : STerm S α)) ∈ xNmatchSet R Γ i :=
    ⟨⟨M, t, hr, hnb, rfl⟩, hsub, hni⟩
  -- and the inclusion the fourth component's bound goes through is then an equality
  have hle : ((fun p : STerm S α × STerm S α =>
      ((⟨p.1.1, p.1.2.subst μ⟩ : STerm S α), p.2)) '' xNmatchSet R Γ i).ncard
      ≤ (xNmatchSet R Δ i).ncard := by
    rw [show (xNmatchSet R Δ i).ncard = xNmatch R Δ i from rfl, hnm]
    exact Set.ncard_image_le (xNmatchSet_finite hR Γ i)
  have heqset := Set.eq_of_subset_of_ncard_le (xNmatchSet_subset_of_rules hpull) hle
    ((xNmatchSet_finite hR Γ i).image _)
  have hmem : ((⟨τ, (t i).subst μ⟩ : STerm S α), (⟨τ, l'⟩ : STerm S α)) ∈ xNmatchSet R Δ i := by
    rw [heqset]
    exact ⟨_, hpair, rfl⟩
  obtain ⟨ν₀, hν₀⟩ := hval
  exact hmem.2.2 ν₀ (by rw [hν₀])

/-- **And the same with the step's rule taken from the closure, the count staying at `ℛ` itself.**
This is finding 144's fourth-component half. The step fires at a *fresh copy* of a rule of `ℛ`, so
the proper subterm it matched is a renaming `s₀ρ` of one of `ℛ`'s own
(`exists_isProperSubterm_of_ren`) and the pair the count must see is `(t i, s₀)`. Both ends then
cross the renaming: an instance of `s₀ρ` is an instance of `s₀` by composition, and an instance of
`s₀` is one of `s₀ρ` through the left inverse `ρ` has on `s₀`'s variables
(`exists_subst_subst_eq_self`) — which is where `renClosureInj`'s injectivity is spent. -/
theorem exists_matcher_of_nmatch_eq_renClosureInj [Finite ι] (i : ι) (hR : R.Finite)
    {Γ Δ : XSystem S α ι}
    (hpull : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Δ M t →
      XNormBased R Δ t → ∃ (M₀ : Term S α υ) (t₀ : Val S α ι υ), XRule Γ M₀ t₀ ∧
        XNormBased R Γ t₀ ∧ t i = (t₀ i).subst μ)
    (hnm : xNmatch R Δ i = xNmatch R Γ i)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (hr : XRule Γ M t)
    (hnb : XNormBased R Γ t)
    {l' : Term S α τ} (hsub : ∃ p ∈ renClosureInj R, IsProperSubterm l' p.lhs)
    (hval : ∃ ν : Subst S α α, l'.subst ν = (t i).subst μ) :
    ∃ ν : Subst S α α, l'.subst ν = t i := by
  obtain ⟨p, hp, hprop⟩ := hsub
  obtain ⟨l₀, r₀, ρ, hR₀, hren, hinj, hl, -⟩ := hp
  rw [hl] at hprop
  obtain ⟨s₀, hs₀, rfl⟩ := exists_isProperSubterm_of_ren hren hprop
  -- the pair the count sees is the rule's own subterm, and an instance of the copy is one of it
  have hval₀ : ∃ ν : Subst S α α, s₀.subst ν = (t i).subst μ := by
    obtain ⟨ν, hν⟩ := hval
    exact ⟨fun υ z => (ρ υ z).subst ν, by rw [← Term.subst_subst]; exact hν⟩
  obtain ⟨ν, hν⟩ := exists_matcher_of_nmatch_eq i hR hpull hnm hr hnb ⟨_, hR₀, hs₀⟩ hval₀
  -- and the left inverse carries the matcher back to the copy
  obtain ⟨σ, hσ⟩ := exists_subst_subst_eq_self hren
    (fun υ x y hx hy => hinj υ x y (varFinset_subset_of_isProperSubterm hs₀ hx)
      (varFinset_subset_of_isProperSubterm hs₀ hy))
  refine ⟨fun υ z => (σ υ z).subst ν, ?_⟩
  rw [← Term.subst_subst, hσ]
  exact hν

end ContextMatch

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
theorem xLevelSum_le [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι}
    (hsecr : xSecrSet R Δ ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ)
    (hlev : ∀ q ∈ xSecrSet R Γ,
      xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q) :
    xLevelSum R Δ ≤ xLevelSum R Γ := by
  classical
  have hfinΓ := xSecrSet_finite (R := R) Γ
  have hfinΔ := xSecrSet_finite (R := R) Δ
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

/-- **`lem:comp_ell` with a remainder.** The lemma asks that the secrets do not grow; a phase that
creates nodes gives instead that they grow by a set `T` — the nodes it creates — and then the third
component rises by at most `card(T)·(k₀+1)`, a new secret having only that many levels to lose. This
is the shape §4.6's last count needs: `ℓ` is spent by the phases that drop it and replenished only
at the frontiers, by the secrets one phase can add (`levelDrops_le_of_termRunS`). -/
theorem xLevelSum_le_add [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι}
    {T : Set (STerm S α)} (hT : T.Finite)
    (hsecr : xSecrSet R Δ ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ ∪ T)
    (hlev : ∀ q ∈ xSecrSet R Γ,
      xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q) :
    xLevelSum R Δ ≤ xLevelSum R Γ + T.ncard * (nPars Δ + 1) := by
  classical
  have hfinΓ := xSecrSet_finite (R := R) Γ
  have hfinΔ := xSecrSet_finite (R := R) Δ
  rw [xLevelSum, xLevelSum, finsum_mem_eq_finite_toFinset_sum _ hfinΔ,
    finsum_mem_eq_finite_toFinset_sum _ hfinΓ, Set.ncard_eq_toFinset_card _ hT]
  have hsub : hfinΔ.toFinset ⊆
      Finset.image (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) hfinΓ.toFinset
        ∪ hT.toFinset := by
    intro q hq
    rcases hsecr (Set.Finite.mem_toFinset _ |>.mp hq) with ⟨p, hp, rfl⟩ | hqT
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr hp))
    · exact Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hqT)
  have hun : ∑ q ∈ Finset.image (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α))
        hfinΓ.toFinset ∪ hT.toFinset, xLevel R Δ q
      ≤ (∑ q ∈ Finset.image (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α))
            hfinΓ.toFinset, xLevel R Δ q) + ∑ q ∈ hT.toFinset, xLevel R Δ q := by
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  have h1 : ∑ q ∈ Finset.image (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α))
        hfinΓ.toFinset, xLevel R Δ q ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Γ q :=
    le_trans (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _)
      (Finset.sum_le_sum fun q hq => hlev q (Set.Finite.mem_toFinset _ |>.mp hq))
  have h2 : ∑ q ∈ hT.toFinset, xLevel R Δ q ≤ hT.toFinset.card * (nPars Δ + 1) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (nPars Δ + 1) fun q _ => xLevel_le Δ q) ?_
    rw [smul_eq_mul]
  exact le_trans (Finset.sum_le_sum_of_subset hsub) (le_trans hun (Nat.add_le_add h1 h2))

/-- **`lem:comp_ell` with a remainder and an exception set, along an arbitrary map.** `Narrowing`
does not carry the secrets across by substitution — it *rewrites* the values it substitutes — so the
map is the step's own, and two sets are paid for: `T`, the secrets of the target that are no image
at all, and `U`, the secrets of the source whose level the step may raise. Each costs `k₀+1`. -/
theorem xLevelSum_le_add_of_map [Finite ι] {Γ Δ : XSystem S α ι}
    {g : STerm S α → STerm S α} {T U : Set (STerm S α)} (hT : T.Finite) (hU : U.Finite)
    (hsecr : xSecrSet R Δ ⊆ g '' xSecrSet R Γ ∪ T)
    (hlev : ∀ q ∈ xSecrSet R Γ, q ∉ U → xLevel R Δ (g q) ≤ xLevel R Γ q) :
    xLevelSum R Δ ≤ xLevelSum R Γ + (T.ncard + U.ncard) * (nPars Δ + 1) := by
  classical
  have hfinΓ := xSecrSet_finite (R := R) Γ
  have hfinΔ := xSecrSet_finite (R := R) Δ
  rw [xLevelSum, xLevelSum, finsum_mem_eq_finite_toFinset_sum _ hfinΔ,
    finsum_mem_eq_finite_toFinset_sum _ hfinΓ, Set.ncard_eq_toFinset_card _ hT,
    Set.ncard_eq_toFinset_card _ hU]
  have hsub : hfinΔ.toFinset ⊆ Finset.image g hfinΓ.toFinset ∪ hT.toFinset := by
    intro q hq
    rcases hsecr (Set.Finite.mem_toFinset _ |>.mp hq) with ⟨p, hp, rfl⟩ | hqT
    · exact Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr hp))
    · exact Finset.mem_union_right _ (Set.Finite.mem_toFinset _ |>.mpr hqT)
  have hun : ∑ q ∈ Finset.image g hfinΓ.toFinset ∪ hT.toFinset, xLevel R Δ q
      ≤ (∑ q ∈ Finset.image g hfinΓ.toFinset, xLevel R Δ q) + ∑ q ∈ hT.toFinset, xLevel R Δ q := by
    rw [← Finset.sum_union_inter]
    exact Nat.le_add_right _ _
  have hT' : ∑ q ∈ hT.toFinset, xLevel R Δ q ≤ hT.toFinset.card * (nPars Δ + 1) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (nPars Δ + 1) fun q _ => xLevel_le Δ q) ?_
    rw [smul_eq_mul]
  have himg : ∑ q ∈ Finset.image g hfinΓ.toFinset, xLevel R Δ q
      ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (g q) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have hsplit : ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (g q)
      ≤ (∑ q ∈ hfinΓ.toFinset, xLevel R Γ q) + hU.toFinset.card * (nPars Δ + 1) := by
    have hsp := Finset.sum_sdiff (f := fun q => xLevel R Δ (g q))
      (Finset.inter_subset_left (s₁ := hfinΓ.toFinset) (s₂ := hU.toFinset))
    have hin : ∑ q ∈ hfinΓ.toFinset ∩ hU.toFinset, xLevel R Δ (g q)
        ≤ hU.toFinset.card * (nPars Δ + 1) := by
      refine le_trans (Finset.sum_le_card_nsmul _ _ (nPars Δ + 1) fun q _ => xLevel_le Δ _) ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.inter_subset_right)
    have hout : ∑ q ∈ hfinΓ.toFinset \ (hfinΓ.toFinset ∩ hU.toFinset), xLevel R Δ (g q)
        ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Γ q := by
      refine le_trans (Finset.sum_le_sum (g := fun q => xLevel R Γ q) fun q hq => ?_)
        (Finset.sum_le_sum_of_subset (Finset.sdiff_subset))
      rw [Finset.mem_sdiff, Finset.mem_inter] at hq
      exact hlev q (Set.Finite.mem_toFinset _ |>.mp hq.1)
        fun hc => hq.2 ⟨hq.1, Set.Finite.mem_toFinset _ |>.mpr hc⟩
    omega
  refine le_trans (Finset.sum_le_sum_of_subset hsub) (le_trans hun ?_)
  refine le_trans (Nat.add_le_add (le_trans himg hsplit) hT') ?_
  rw [Nat.add_mul]
  omega

/-- **`lem:comp_ell`'s last clause** (procedure.tex:6615–6617), and one thing more: when the third
component has not moved, every secret keeps its level **and no secret is lost**. The sum over the
new secrets is at most the sum over the image of the old ones, which is at most the sum over the old
ones of their new levels, which is at most the old sum; equality of the two ends makes each step an
equality — pointwise for the last (`Finset.sum_eq_sum_iff_of_le`), and for the first because a level
is never `0` (`xLevel_pos`), so a term dropped from the sum would lower it. The second conclusion is
what repairs the thesis' `Context-1` case (`PLAN-CH4.md`, finding 162). -/
theorem xLevel_eq_of_xLevelSum_eq [Finite ι] {μ : Subst S α α} {Γ Δ : XSystem S α ι}
    (hsecr : xSecrSet R Δ ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ)
    (hlev : ∀ q ∈ xSecrSet R Γ,
      xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q)
    (heq : xLevelSum R Δ = xLevelSum R Γ) :
    (∀ q ∈ xSecrSet R Γ, xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) = xLevel R Γ q) ∧
      ∀ q ∈ xSecrSet R Γ, (⟨q.1, q.2.subst μ⟩ : STerm S α) ∈ xSecrSet R Δ := by
  classical
  have hfinΓ := xSecrSet_finite (R := R) Γ
  have hfinΔ := xSecrSet_finite (R := R) Δ
  rw [xLevelSum, xLevelSum, finsum_mem_eq_finite_toFinset_sum _ hfinΔ,
    finsum_mem_eq_finite_toFinset_sum _ hfinΓ] at heq
  have hsub : hfinΔ.toFinset ⊆
      hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := hsecr (Set.Finite.mem_toFinset _ |>.mp hq)
    exact Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr hp)
  have h1 : ∑ q ∈ hfinΔ.toFinset, xLevel R Δ q
      ≤ ∑ q ∈ hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α),
          xLevel R Δ q := Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ q ∈ hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α),
        xLevel R Δ q
      ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have h3 : ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α)
      ≤ ∑ q ∈ hfinΓ.toFinset, xLevel R Γ q :=
    Finset.sum_le_sum fun q hq => hlev q (Set.Finite.mem_toFinset _ |>.mp hq)
  have h3eq : ∑ q ∈ hfinΓ.toFinset, xLevel R Δ (⟨q.1, q.2.subst μ⟩ : STerm S α)
      = ∑ q ∈ hfinΓ.toFinset, xLevel R Γ q := by omega
  refine ⟨fun q hq => (Finset.sum_eq_sum_iff_of_le fun q hq =>
    hlev q (Set.Finite.mem_toFinset _ |>.mp hq)).mp h3eq q
      (Set.Finite.mem_toFinset _ |>.mpr hq), fun q hq => ?_⟩
  -- a secret lost would lower the first sum, every level being positive
  by_contra hc
  have hmem : (⟨q.1, q.2.subst μ⟩ : STerm S α)
      ∈ hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α) :=
    Finset.mem_image_of_mem _ (Set.Finite.mem_toFinset _ |>.mpr hq)
  have hnot : (⟨q.1, q.2.subst μ⟩ : STerm S α) ∉ hfinΔ.toFinset :=
    fun h => hc (Set.Finite.mem_toFinset _ |>.mp h)
  have hlt : ∑ q ∈ hfinΔ.toFinset, xLevel R Δ q
      < ∑ q ∈ hfinΓ.toFinset.image fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α),
          xLevel R Δ q :=
    Finset.sum_lt_sum_of_subset hsub hmem hnot (xLevel_pos Δ _) fun _ _ _ => Nat.zero_le _
  omega

end Level

/-! ## The sixth component under a renaming

`lem:term_princ`'s endgame reads `qadd(Σρ) ≤ qadd(Σ)` off "`ρ|var(Σ)` est un renommage". Clause (a)
— `Discard`'s equation, which binds nothing — transports under any renaming, and that is what
follows: the rule of the frame comes back by the inverse renaming, and so does the recipe that
derives its value, the derivation relation being carried by `xDedSyn_ren`.

Clauses (b) and (c) go through the premise the two share, which pulls back along the renaming under
two side conditions — see `XQaddCtxOk.ren` below for where each comes from. What has to be said
about the binders a renaming moves out of the fixed family naming them is this: nothing about the
family, one reservation of the names.

The clauses themselves ask one reservation more — that the renaming fix the variables of the rules
of `R` — and it is forced by that same family. The binders are named **by the hole**, so renaming
the decomposition along with the rule would change the equation's own binder list, and an item of
`Qadd(Σρ)` would be the renaming of nothing; the transport therefore keeps the rule and the
decomposition and moves only the recipes, which leaves the rule's own variables to be reserved. That
is one of the two reservations; the other is the names the binders are drawn from, and §4.1's
freshness convention supplies both.
-/

section QaddRen

variable [Kinds S] {ρ σ : Ren S α}

/-- **Clause (a) of `Qadd` transports under a renaming.** -/
theorem xQaddDiscardSet_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xQaddDiscardSet (xRen ρ Γ) ⊆ XItem.ren ρ '' xQaddDiscardSet Γ := by
  classical
  rintro e ⟨τ, M, N, t, rfl, hrule, hded⟩
  obtain ⟨M₀, t₀, hmem, rfl, rfl⟩ := exists_know_of_mem_xRen hrule
  have hded' := xDedSyn_ren hinv.symm hded
  rw [xRen_xRen hinv.left, Val.isubst_ren_ren hinv.left] at hded'
  refine ⟨XItem.eqn [] M₀ (N.subst σ.toSubst),
    ⟨τ, M₀, N.subst σ.toSubst, t₀, rfl, hmem, hded'⟩, ?_⟩
  simp only [XItem.ren, List.map_nil]
  rw [Term.subst_ren_ren hinv.right]

/-- **And clause (a) travels forwards too**, reading nothing but a rule and a derivation. -/
theorem xQaddDiscardSet_renFwd (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {e : XItem S α ι}
    (h : e ∈ xQaddDiscardSet Γ) : XItem.ren ρ e ∈ xQaddDiscardSet (xRen ρ Γ) := by
  obtain ⟨τ, M, N, t, rfl, hrule, hded⟩ := h
  exact ⟨τ, M.subst ρ.toSubst, N.subst ρ.toSubst, Val.isubst (diag ρ.toSubst) t,
    by simp [XItem.ren], xRule_ren ρ hrule, xDedSyn_ren hinv hded⟩

/-- **So it cannot grow.** -/
theorem ncard_xQaddDiscardSet_ren [Subsingleton ι] (i₀ : ι) (hinv : RenInv ρ σ)
    (Γ : XSystem S α ι) :
    (xQaddDiscardSet (xRen ρ Γ)).ncard ≤ (xQaddDiscardSet Γ).ncard := by
  classical
  exact le_trans (Set.ncard_le_ncard (xQaddDiscardSet_ren hinv Γ)
      ((xQaddDiscardSet_finite i₀ Γ).image _))
    (Set.ncard_image_le (xQaddDiscardSet_finite i₀ Γ))

end QaddRen

section QaddRenAux

variable {ρ σ : Ren S α}

/-- A renaming whose inverse fixes a variable fixes it. -/
theorem Ren.fix_of_inv_fix (hinv : RenInv ρ σ) {τ : S.Srt} {x : α τ} (h : σ τ x = x) :
    ρ τ x = x := by
  have h2 := hinv.right τ x
  rwa [h] at h2

end QaddRenAux

section QaddRenCtx

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {ρ σ : Ren S α}

/-- **The binder list is untouched by a renaming that fixes the names it draws the binders
from** — which is what makes the two `Context` clauses' equations come back as themselves. -/
theorem binders_map_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Z : (q : Sigma (Hole S α)) → α q.1} (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q) :
    (d.binders Z).map (fun p => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = d.binders Z := by
  rw [Decomp.binders, List.map_map]
  exact List.map_congr_left fun q _ => by simp [Ren.fix_of_inv_fix hinv (hZ q)]

/-- **The premise of the two `Context` clauses pulls back along a renaming** — the mirror of
`XQaddCtxOk.mono`, with the renaming undone on the recipe assignment, and what clauses (b) and (c)
of `qadd(Σρ) ≤ qadd(Σ)` rest on. Two side conditions carry it, and the next two paragraphs say where
each comes from.

`hfo`, that the renaming fixes the variables the *values* mention, is free at the renaming
`lem:preres_nounif` produces: that one moves nothing but the `ded` variables, which are second-order
(`fix_xValVars_of_noUnifOk`). This is the conjunct the pullback cannot do without — `var({l̄, ȳ}μ) ⊆
var(Σ)` is a statement about `Σ` and a renaming moves its variables — and reading it at
`xValVarsFinset` rather than at `xVars` is what makes it go through.

`hZ`, that the inverse fixes the names the binders are drawn from, is the thesis' reservation of
`𝒴`; `supp_subset_xVars_of_noUnifStar` reduces it to the side condition `⟨q.1, Z q⟩ ∉ var*(Σ)`. -/
theorem XQaddCtxOk.ren {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l} {μ : Subst S α α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (h : XQaddCtxOk (xRen ρ Γ) d μ Z rcp) :
    XQaddCtxOk Γ d μ Z (fun υ m => (rcp υ m).subst σ.toSubst) := by
  obtain ⟨hprop, hsupp, hvar, hZinj, hls, hys, hzs⟩ := h
  -- the variables of the `lᵢμ` and the `yⱼμ` are the system's own, the renaming fixing them
  have hvar' : ∀ q ∈ d.ls ++ d.ys, ∀ p ∈ (q.2.subst μ).varFinset, p ∈ xValVarsFinset Γ := by
    intro q hq p hp
    have h1 := hvar q hq p hp
    rw [mem_xValVarsFinset_iff, xValVars_xRen] at h1
    obtain ⟨p₀, hp₀, heq⟩ := h1
    rw [mem_xValVarsFinset_iff]
    have hfix : ρ p₀.1 p₀.2 = p₀.2 := hfo p₀ (mem_xValVarsFinset_iff.mpr hp₀)
    dsimp only at heq
    rw [hfix] at heq
    rw [← heq]
    exact hp₀
  -- so the inverse fixes them too, and the values are unchanged by it
  have hfo' : ∀ p ∈ xValVarsFinset Γ, σ p.1 p.2 = p.2 := by
    intro p hp
    have h1 := hinv.left p.1 p.2
    rwa [hfo p hp] at h1
  have hself : ∀ q ∈ d.ls ++ d.ys, (q.2.subst μ).subst σ.toSubst = q.2.subst μ := by
    intro q hq
    refine Term.subst_eq_self_of_eq_var fun p hp => ?_
    rw [Ren.toSubst, hfo' p (hvar' q hq p hp)]
  refine ⟨hprop, hsupp, hvar', hZinj, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨M₀, t₀, hmem, hM, ht⟩ := exists_know_of_mem_xRen (hls q hq)
    have hM' : (rcp q.1 q.2).subst σ.toSubst = M₀ := by
      rw [hM, Term.subst_ren_ren hinv.left]
    have ht' : (fun _ : ι => q.2.subst μ) = t₀ := by
      have h1 : Val.isubst (diag σ.toSubst) (fun _ : ι => q.2.subst μ) = t₀ := by
        rw [ht, Val.isubst_ren_ren hinv.left]
      refine Eq.trans ?_ h1
      funext j
      rw [isubst_diag_apply, hself q (List.mem_append_left _ hq)]
    change XRule Γ ((rcp q.1 q.2).subst σ.toSubst) (fun _ => q.2.subst μ)
    rw [hM', ht']
    exact hmem
  · intro q hq
    have h1 := xDedSyn_ren hinv.symm (hys q hq)
    rw [xRen_xRen hinv.left] at h1
    have h2 : Val.isubst (diag σ.toSubst) (fun _ : ι => q.2.subst μ)
        = fun _ : ι => q.2.subst μ := by
      funext j
      rw [isubst_diag_apply, hself q (List.mem_append_right _ hq)]
    rw [h2] at h1
    exact h1
  · intro q hq
    change (rcp q.1 q.2).subst σ.toSubst = Term.var (Z q)
    rw [hzs q hq, Term.subst_var, Ren.toSubst, hZ q]

/-- **The renaming fixes the variables `μ` puts at the variables of `l`**, given that it fixes the
rule's own variables and the variables the system's values mention: a variable of `l` sits at a
hole of the decomposition, and the premise of the two `Context` clauses says where `μ` sends it —
into the values' variables at a hole of the `l̄` or the `ȳ`, and nowhere at all at a `z̄`. -/
theorem fix_imgVars_of_qaddCtx {Γ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {μ : Subst S α α}
    (hfo : ∀ p ∈ xValVarsFinset Γ, σ p.1 p.2 = p.2)
    (hl : ∀ p ∈ l.varFinset, σ p.1 p.2 = p.2)
    (hsupp : ∀ p : Sigma α, (p ∉ l.varFinset ∨
        ∃ q ∈ d.zs, (⟨q.1, q.2⟩ : STerm S α) = ⟨p.1, Term.var p.2⟩) → μ p.1 p.2 = Term.var p.2)
    (hvar : ∀ q ∈ d.ls ++ d.ys, ∀ p ∈ (q.2.subst μ).varFinset, p ∈ xValVarsFinset Γ)
    {p : Sigma α} (hp : p ∈ l.varFinset) {p' : Sigma α} (hp' : p' ∈ (μ p.1 p.2).varFinset) :
    σ p'.1 p'.2 = p'.2 := by
  have hp₀ : p ∈ (d.ctx.subst (fun _ m => m)).varFinset := by rw [d.inst]; exact hp
  obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp₀
  rcases List.mem_append.mp (d.mem_pars_of_holeIn hq) with hq' | hq'
  · refine hfo p' (hvar q hq' p' ?_)
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨p, hpq, hp'⟩
  · obtain ⟨y, hy⟩ := (d.zsVar q hq').1
    rw [hy, Term.varFinset_var, Finset.mem_singleton] at hpq
    have hid : μ p.1 p.2 = Term.var p.2 := by
      refine hsupp p (Or.inr ⟨q, hq', ?_⟩)
      rw [hy, hpq]
    rw [hid, Term.varFinset_var, Finset.mem_singleton] at hp'
    rw [hp']
    exact hl p hp

/-- **So an instance of the rule stays fixed**: at a variable of `l` the previous lemma applies,
and elsewhere `μ` is the identity, where the hypothesis on `t` applies. -/
theorem subst_fix_of_qaddCtx {Γ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {μ : Subst S α α}
    (hfo : ∀ p ∈ xValVarsFinset Γ, σ p.1 p.2 = p.2)
    (hl : ∀ p ∈ l.varFinset, σ p.1 p.2 = p.2)
    (hsupp : ∀ p : Sigma α, (p ∉ l.varFinset ∨
        ∃ q ∈ d.zs, (⟨q.1, q.2⟩ : STerm S α) = ⟨p.1, Term.var p.2⟩) → μ p.1 p.2 = Term.var p.2)
    (hvar : ∀ q ∈ d.ls ++ d.ys, ∀ p ∈ (q.2.subst μ).varFinset, p ∈ xValVarsFinset Γ)
    {υ : S.Srt} {t : Term S α υ}
    (ht : ∀ p ∈ t.varFinset, p ∉ l.varFinset → σ p.1 p.2 = p.2) :
    (t.subst μ).subst σ.toSubst = t.subst μ := by
  refine Term.subst_eq_self_of_eq_var fun p hp => ?_
  rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
  obtain ⟨p₀, hp₀, hp⟩ := hp
  rw [Ren.toSubst]
  by_cases hc : p₀ ∈ l.varFinset
  · rw [fix_imgVars_of_qaddCtx hfo hl hsupp hvar hc hp]
  · rw [hsupp p₀ (Or.inl hc), Term.varFinset_var, Finset.mem_singleton] at hp
    rw [hp, ht p₀ hp₀ hc]

/-- **Clause (b) of `Qadd` transports under a renaming.** The equation comes back as itself: the
premise pulls back (`XQaddCtxOk.ren`), the derivation of `rμ` is replayed through the inverse
renaming — which fixes `rμ`, the binders' names and the terms they stand for — and the recipe for
`l` is the context over the recipes read back. -/
theorem xQaddContext₂_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {Γ : XSystem S α ι}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, σ p.1 p.2 = p.2)
    {e : XItem S α ι} (h : XQaddContext₂ R Z (xRen ρ Γ) e) :
    ∃ e₀, XQaddContext₂ R Z Γ e₀ ∧ XItem.ren ρ e₀ = e := by
  obtain ⟨τ₀, l, r, hR, d, μ, rcp, N, hok, hd, rfl⟩ := h
  have hok' := hok.ren hinv hfo hZ
  have hsupp := hok'.2.1
  have hvar := hok'.2.2.1
  have hfo' : ∀ p ∈ xValVarsFinset Γ, σ p.1 p.2 = p.2 := by
    intro p hp
    have h1 := hinv.left p.1 p.2
    rwa [hfo p hp] at h1
  have hrl : ∀ p ∈ l.varFinset, σ p.1 p.2 = p.2 :=
    fun p hp => hrul ⟨τ₀, l, r⟩ hR p (Finset.mem_union_left _ hp)
  have hrfix : (r.subst μ).subst σ.toSubst = r.subst μ :=
    subst_fix_of_qaddCtx hfo' hrl hsupp hvar
      (fun p hp _ => hrul ⟨τ₀, l, r⟩ hR p (Finset.mem_union_right _ hp))
  -- the binders' names and the terms the binders stand for are fixed, so their facts come back
  have hzfix : ∀ q ∈ d.zs, (q.2 : Term S α q.1).subst σ.toSubst = q.2 := by
    intro q hq
    refine Term.subst_eq_self_of_eq_var fun p hp => ?_
    refine congrArg Term.var (hrl p (Finset.mem_coe.mp ?_))
    exact d.varFinset_subset_of_mem_pars (List.mem_append_right _ hq) (Finset.mem_coe.mpr hp)
  have hZfix : ∀ F ∈ xZFacts (ι := ι) d Z, XDed (xFactsSyn Γ ∪ xZFacts d Z)
      (F.2.1.subst σ.toSubst) (Val.isubst (diag σ.toSubst) F.2.2) := by
    rintro F ⟨q, hq, rfl⟩
    refine XDed.fact (Or.inr ⟨q, hq, ?_⟩)
    have h1 : (Term.var (Z q)).subst σ.toSubst = Term.var (Z q) := by
      rw [Term.subst_var, Ren.toSubst, hZ q]
    have h2 : Val.isubst (diag σ.toSubst) (fun _ : ι => (q.2 : Term S α q.1))
        = fun _ => q.2 := by
      funext j
      rw [isubst_diag_apply, hzfix q hq]
    rw [h1, h2]
  have hd' : XDed (xFactsSyn Γ ∪ xZFacts d Z) (N.subst σ.toSubst) (fun _ => r.subst μ) := by
    have h0 : XDed (xFactsSyn Γ ∪ xZFacts d Z) (N.subst σ.toSubst)
        (Val.isubst (diag σ.toSubst) (fun _ : ι => r.subst μ)) := by
      refine XDed.substBoth (fun υ M₀ t₀ hm => ?_) hd
      rcases hm with hm | hm
      · have h1 := xDedSyn_ren hinv.symm (XDed.fact hm)
        rw [xRen_xRen hinv.left] at h1
        exact h1.mono Set.subset_union_left
      · exact hZfix _ hm
    have h2 : Val.isubst (diag σ.toSubst) (fun _ : ι => r.subst μ) = fun _ => r.subst μ := by
      funext j
      rw [isubst_diag_apply, hrfix]
    rwa [h2] at h0
  refine ⟨XItem.eqn (d.binders Z) (d.ctx.subst fun υ m => (rcp υ m).subst σ.toSubst)
    (N.subst σ.toSubst), ⟨τ₀, l, r, hR, d, μ, _, _, hok', hd', rfl⟩, ?_⟩
  have hrcp : (fun υ (m : Hole S α υ) => ((rcp υ m).subst σ.toSubst).subst ρ.toSubst) = rcp := by
    funext υ m
    exact Term.subst_ren_ren hinv.right (rcp υ m)
  rw [XItem.ren, binders_map_ren hinv d hZ, Term.subst_subst, hrcp,
    Term.subst_ren_ren hinv.right]

/-- **And so does clause (c)**, more easily: its other side is a function of the first, and the
substitution closing the binders commutes with the renaming — it is the identity off the binders,
whose names the renaming does not reach, and the constants it puts there are closed. -/
theorem xQaddContext₁_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {e : XItem S α ι} (h : XQaddContext₁ R Z C (xRen ρ Γ) e) :
    ∃ e₀, XQaddContext₁ R Z C Γ e₀ ∧ XItem.ren ρ e₀ = e := by
  obtain ⟨τ₀, l, r, hR, d, μ, rcp, hok, hr, rfl⟩ := h
  have hok' := hok.ren hinv hfo hZ
  refine ⟨XItem.eqn (d.binders Z) ((d.ctx.subst rcp).subst σ.toSubst)
    (((d.ctx.subst rcp).subst σ.toSubst).subst (cstOf d Z C)),
    ⟨τ₀, l, r, hR, d, μ, fun υ m => (rcp υ m).subst σ.toSubst, hok', hr, ?_⟩, ?_⟩
  · rw [Term.subst_subst]
  · have hcst : ∀ (υ : S.Srt) (y : α υ),
        (cstOf d Z C υ (σ υ y)).subst ρ.toSubst = cstOf d Z C υ y := by
      intro υ y
      by_cases hy : ∃ q ∈ d.zs, (⟨q.1, Z q⟩ : Sigma α) = ⟨υ, y⟩
      · obtain ⟨q, hq, hqe⟩ := id hy
        have hy2 : σ υ y = y := by
          obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hqe
          rw [← eq_of_heq h2, hZ q]
        rw [hy2]
        simp only [cstOf, hy, ite_true]
        exact Term.subst_eq_self_of_eq_var (by simp [hC υ])
      · have hy' : ¬ ∃ q ∈ d.zs, (⟨q.1, Z q⟩ : Sigma α) = ⟨υ, σ υ y⟩ := by
          rintro ⟨q, hq, hqe⟩
          refine hy ⟨q, hq, ?_⟩
          have h3 := congrArg (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) hqe
          dsimp only at h3
          rwa [Ren.fix_of_inv_fix hinv (hZ q), hinv.right] at h3
        simp only [cstOf, hy, hy', ite_false, Term.subst_var, Ren.toSubst, hinv.right]
    have hN : (((d.ctx.subst rcp).subst σ.toSubst).subst (cstOf d Z C)).subst ρ.toSubst
        = (d.ctx.subst rcp).subst (cstOf d Z C) := by
      rw [Term.subst_subst, Term.subst_subst]
      congr 1
      funext υ y
      exact hcst υ y
    rw [XItem.ren, binders_map_ren hinv d hZ, Term.subst_ren_ren hinv.right, hN]

/-- **`Qadd(Σρ)` is the renaming of a part of `Qadd(Σ)`**: the three clauses transport one by one,
and an equation the renamed system does not carry is the renaming of one the system does not
carry. -/
theorem xQaddSet_ren (hinv : RenInv ρ σ) {R : Rules S α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, σ p.1 p.2 = p.2)
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅) :
    xQaddSet R Z C (xRen ρ Γ) ⊆ XItem.ren ρ '' xQaddSet R Z C Γ := by
  rintro e ⟨hne, h⟩
  obtain ⟨e₀, h₀, rfl⟩ : ∃ e₀, (e₀ ∈ xQaddDiscardSet Γ ∨ XQaddContext₂ R Z Γ e₀ ∨
      XQaddContext₁ R Z C Γ e₀) ∧ XItem.ren ρ e₀ = e := by
    rcases h with h | h | h
    · obtain ⟨e₀, h₀, he⟩ := xQaddDiscardSet_ren hinv Γ h
      exact ⟨e₀, Or.inl h₀, he⟩
    · obtain ⟨e₀, h₀, he⟩ := xQaddContext₂_ren hinv hfo hZ hrul h
      exact ⟨e₀, Or.inr (Or.inl h₀), he⟩
    · obtain ⟨e₀, h₀, he⟩ := xQaddContext₁_ren hinv hfo hZ hC h
      exact ⟨e₀, Or.inr (Or.inr h₀), he⟩
  exact ⟨e₀, ⟨fun hc => hne (mem_xRen_of_mem hc), h₀⟩, rfl⟩

/-- **So the sixth component does not rise under a renaming**, which is what `lem:term_princ`'s
endgame reads off "`ρ|var(Σ)` est un renommage" — with the two reservations the thesis' convention
hides: the renaming moves neither the rules' variables nor the names the binders are drawn from. -/
theorem xQadd_le_of_ren [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    (hinv : RenInv ρ σ) {R : Rules S α} (hR : R.Finite) (hsub : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, σ p.1 p.2 = p.2)
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅) :
    xQadd R Z C (xRen ρ Γ) ≤ xQadd R Z C Γ :=
  le_trans (Set.ncard_le_ncard (xQaddSet_ren hinv hfo hZ hrul hC)
      ((xQaddSet_finite i₀ hR hsub Z C Γ).image _))
    (Set.ncard_image_le (xQaddSet_finite i₀ hR hsub Z C Γ))

/-- **The sixth component does not rise at a system the renaming relates to `Σ`**, in the form
`lem:term_princ`'s endgame uses it. There the system reached is not `Σρ` on the nose: the thesis has
`Σ₂' = Φ₂'; Ψ₂'; 𝒞ρ; 𝒩 ∪ {l̄μ}ρ; σρ` with `Φ₂' ⊆ Φρ` and `Ψρ ⊆ Ψ₂'` (procedure.tex:7221–7236), and
says only inequalities on the measure's components will be used of it. This is that reading: the
four hypotheses are `xQaddSet_mono`'s, taken between the system reached and `Σρ`, and what carries
the rest is the transport (`xQaddSet_ren`) and the two reservations. -/
theorem xQadd_le_of_ren_mono [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    (hinv : RenInv ρ σ) {R : Rules S α} (hR : R.Finite) (hsub : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ}
    {Γ Δ : XSystem S α ι}
    (hfo : ∀ p ∈ xValVarsFinset Γ, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, σ p.1 p.2 = p.2)
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    (hvar : xValVarsFinset Δ ⊆ xValVarsFinset (xRen ρ Γ))
    (hrule : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t → XRule (xRen ρ Γ) M t)
    (hfacts : xFactsSyn Δ ⊆ xFactsSyn (xRen ρ Γ))
    (hmem : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (A B : Term S α τ),
      XItem.eqn Zs A B ∉ Δ → XItem.eqn (ι := ι) Zs A B ∉ xRen ρ Γ) :
    xQadd R Z C Δ ≤ xQadd R Z C Γ := by
  have hsubq : xQaddSet R Z C Δ ⊆ XItem.ren ρ '' xQaddSet R Z C Γ :=
    (xQaddSet_mono hvar hrule hfacts hmem).trans (xQaddSet_ren hinv hfo hZ hrul hC)
  exact le_trans (Set.ncard_le_ncard hsubq ((xQaddSet_finite i₀ hR hsub Z C Γ).image _))
    (Set.ncard_image_le (xQaddSet_finite i₀ hR hsub Z C Γ))

end QaddRenCtx

/-! ### The sixth component, forwards

What the *counting* needs of `qadd` is not what the endgame needed. `xQaddSet_ren` pulls the set
back along a renaming that fixes the system's **own** value variables, which is what
`lem:preres_nounif` produces and what the thesis' `Σ₂'` carries; a renaming comparing two successors
moves them freely. So the clause is proved **forwards** here, under the two reservations alone — and
then the inclusion read at `ρ⁻¹` gives its own converse, as everywhere in this layer.

The reservations are what makes it go: `ρ` fixing the rule's variables fixes what sits at every
hole of a proper decomposition of its left-hand side, so the decomposition is *untouched* and the
equation's binders are the same `Z`-names on both sides. Only the unifier and the recipes are
conjugated.
-/

section QaddFwd

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {ρ σ : Ren S α}

/-- **A renaming fixing a rule's variables fixes what sits at a hole of a proper decomposition of
its left-hand side**, the holes being strict subterms of it. -/
theorem hole_subst_ren_eq_self {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    (hproper : d.Proper) (hl : ∀ p ∈ l.varFinset, ρ p.1 p.2 = p.2)
    {q : Sigma (Hole S α)} (hq : q ∈ d.pars) : (q.2).subst ρ.toSubst = q.2 :=
  Term.subst_ren_eq_self fun p hp => hl p
    (Term.varFinset_subset_of_mem_subterms
      (mem_subterms_of_isProperSubterm (d.isProperSubterm_of_mem_pars hproper hq)) hp)

/-- **And so it fixes the context**, whose holes are all of them. -/
theorem ctx_subst_holeRen_eq_self {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    (hproper : d.Proper) (hl : ∀ p ∈ l.varFinset, ρ p.1 p.2 = p.2) :
    d.ctx.subst (holeRen ρ).toSubst = d.ctx := by
  have h : d.ctx.subst (holeRen ρ).toSubst = d.ctx.subst Term.idSubst :=
    Term.subst_congr_holes (allHoles_iff.mpr fun q hq =>
      congrArg Term.var (hole_subst_ren_eq_self hproper hl ((d.mem_pars q).mp hq)))
  rw [h, Term.subst_id]

/-- **The premise of the two `Context` clauses travels forwards along a renaming** fixing the
rule's variables and the names the binders are drawn from. -/
theorem XQaddCtxOk.renFwd {Γ : XSystem S α ι} (hinv : RenInv ρ σ) {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {μ : Subst S α α}
    {Z : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    (hl : ∀ p ∈ l.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q)
    (h : XQaddCtxOk Γ d μ Z rcp) :
    XQaddCtxOk (xRen ρ Γ) d (rcRen ρ σ μ) Z (rcpRen ρ σ rcp) := by
  obtain ⟨hprop, hsupp, hvar, hZinj, hls, hys, hzs⟩ := h
  have hlσ : ∀ p ∈ l.varFinset, σ p.1 p.2 = p.2 := fun p hp =>
    Ren.fix_of_inv_fix hinv.symm (hl p hp)
  have hkey : ∀ q ∈ d.pars, rcpRen ρ σ rcp q.1 q.2 = (rcp q.1 q.2).subst ρ.toSubst := by
    intro q hq
    rw [rcpRen, hole_subst_ren_eq_self hprop hlσ hq]
  have hval : ∀ q ∈ d.pars, (q.2).subst (rcRen ρ σ μ) = (q.2.subst μ).subst ρ.toSubst := by
    intro q hq
    have h1 := subst_rcRen hinv.left μ (q.2)
    rwa [hole_subst_ren_eq_self hprop hl hq] at h1
  have hdiag : ∀ {υ : S.Srt} (M : Term S α υ),
      Val.isubst (diag ρ.toSubst) (fun _ : ι => M) = fun _ : ι => M.subst ρ.toSubst :=
    fun M => funext fun j => by rw [isubst_diag_apply]
  refine ⟨hprop, fun p hp => ?_, fun q hq p hp => ?_, hZinj, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [rcRen]
    rcases hp with hp | ⟨⟨υ, m⟩, hq, hqe⟩
    · have hnot : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ l.varFinset := by
        intro hc
        refine hp ?_
        have h1 : σ p.1 p.2 = p.2 := by
          have h2 : ρ p.1 (σ p.1 p.2) = σ p.1 p.2 := hl ⟨p.1, σ p.1 p.2⟩ hc
          rw [hinv.right] at h2
          exact h2.symm
        rwa [h1] at hc
      rw [hsupp ⟨p.1, σ p.1 p.2⟩ (Or.inl hnot), Term.subst_var, Ren.toSubst_apply, hinv.right]
    · rw [Sigma.mk.injEq] at hqe
      obtain ⟨rfl, hh⟩ := hqe
      obtain rfl : m = Term.var p.2 := eq_of_heq hh
      have hq2 : (Term.var p.2 : Term S α p.1).subst σ.toSubst = Term.var p.2 :=
        hole_subst_ren_eq_self hprop hlσ (List.mem_append_right _ hq)
      have hq2' : (Term.var p.2 : Term S α p.1).subst ρ.toSubst = Term.var p.2 :=
        hole_subst_ren_eq_self hprop hl (List.mem_append_right _ hq)
      rw [Term.subst_var, Ren.toSubst_apply] at hq2 hq2'
      have hfixσ : σ p.1 p.2 = p.2 := by injection hq2
      have hfixρ : ρ p.1 p.2 = p.2 := by injection hq2'
      rw [hfixσ, hsupp p (Or.inr ⟨⟨p.1, Term.var p.2⟩, hq, rfl⟩), Term.subst_var,
        Ren.toSubst_apply, hfixρ]
  · rw [hval q (by
      rcases List.mem_append.mp hq with h' | h'
      · exact List.mem_append_left _ (List.mem_append_left _ h')
      · exact List.mem_append_left _ (List.mem_append_right _ h')),
      ← Finset.mem_coe, Term.varFinset_ren] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    exact mem_xValVarsFinset_iff.mpr (by
      rw [xValVars_xRen]
      exact ⟨w, mem_xValVarsFinset_iff.mp (hvar q hq w (Finset.mem_coe.mp hw)), rfl⟩)
  · rw [hkey q (List.mem_append_left _ (List.mem_append_left _ hq)),
      hval q (List.mem_append_left _ (List.mem_append_left _ hq)), ← hdiag]
    exact xRule_ren ρ (hls q hq)
  · rw [hkey q (List.mem_append_left _ (List.mem_append_right _ hq)),
      hval q (List.mem_append_left _ (List.mem_append_right _ hq)), ← hdiag]
    exact xDedSyn_ren hinv (hys q hq)
  · rw [hkey q (List.mem_append_right _ hq), hzs q hq, Term.subst_var, Ren.toSubst_apply, hZ q]

/-- **Clause (b) travels forwards.** The decomposition, the rule and the binders are untouched;
the unifier and the recipes are conjugated; and the facts the equation is derived from map to
themselves at the binders — a `Z`-name and the term at a hole being fixed. -/
theorem XQaddContext₂_renFwd {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) {e : XItem S α ι}
    (h : XQaddContext₂ R Z Γ e) : XQaddContext₂ R Z (xRen ρ Γ) (XItem.ren ρ e) := by
  obtain ⟨τ₀, l, r, hRmem, d, μ, rcp, N, hok, hded, rfl⟩ := h
  have hl : ∀ p ∈ l.varFinset, ρ p.1 p.2 = p.2 := fun p hp =>
    hrul _ hRmem p (Finset.mem_union_left _ hp)
  have hr : ∀ p ∈ r.varFinset, ρ p.1 p.2 = p.2 := fun p hp =>
    hrul _ hRmem p (Finset.mem_union_right _ hp)
  have hprop := hok.1
  refine ⟨τ₀, l, r, hRmem, d, rcRen ρ σ μ, rcpRen ρ σ rcp, N.subst ρ.toSubst,
    hok.renFwd hinv hl hZ, ?_, ?_⟩
  · have hv : Val.isubst (diag ρ.toSubst) (fun _ : ι => r.subst μ)
        = (fun _ : ι => r.subst (rcRen ρ σ μ)) := by
      funext j
      have h1 := subst_rcRen hinv.left μ r
      rw [Term.subst_ren_eq_self hr] at h1
      rw [isubst_diag_apply, h1]
    rw [← hv]
    refine XDed.substBoth (θ := ρ.toSubst) (fun υ M t hm => .fact ?_) hded
    rcases hm with hm | ⟨⟨υ', m⟩, hq, hqe⟩
    · refine Or.inl ?_
      have hc := mem_xFactsC_ren hinv.left (rc := Term.idSubst)
        (lv := dsubstVars S α ι) hm
      rwa [rcRen_idSubst hinv, lvRen_dsubstVars hinv] at hc
    · refine Or.inr ⟨⟨υ', m⟩, hq, ?_⟩
      rw [Sigma.mk.injEq] at hqe
      obtain ⟨rfl, hh⟩ := hqe
      have hMt := eq_of_heq hh
      rw [Prod.mk.injEq] at hMt
      obtain ⟨rfl, rfl⟩ := hMt
      have hA : (Term.var (Z (⟨υ, m⟩ : Sigma (Hole S α))) : Term S α υ).subst ρ.toSubst
          = Term.var (Z ⟨υ, m⟩) := by
        rw [Term.subst_var, Ren.toSubst_apply, hZ ⟨υ, m⟩]
      have hB : Val.isubst (diag ρ.toSubst) (fun _ : ι => m) = (fun _ : ι => m) := by
        funext j
        rw [isubst_diag_apply,
          hole_subst_ren_eq_self hprop hl (List.mem_append_right _ hq)]
      rw [hA, hB]
  · have hb : (d.binders Z).map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
        = d.binders Z := binders_map_ren hinv d fun q => Ren.fix_of_inv_fix hinv.symm (hZ q)
    have hctx : d.ctx.subst (rcpRen ρ σ rcp) = (d.ctx.subst rcp).subst ρ.toSubst := by
      have h1 := subst_rcpRen hinv rcp d.ctx
      rwa [ctx_subst_holeRen_eq_self hprop hl] at h1
    rw [XItem.ren, hb, hctx]

/-- **Closing the binders off commutes with a renaming that fixes their names**: the constants are
closed, so the renaming does not touch them, and it carries a name that is not a binder to another
that is not one. -/
theorem subst_cstOf_ren (hinv : RenInv ρ σ) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ}
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {υ : S.Srt} (M : Term S α υ) :
    (M.subst (cstOf d Z C)).subst ρ.toSubst = (M.subst ρ.toSubst).subst (cstOf d Z C) := by
  classical
  rw [Term.subst_subst, Term.subst_subst]
  refine congrArg (fun θ : Subst S α α => M.subst θ) (funext fun υ' => funext fun y => ?_)
  change (cstOf d Z C υ' y).subst ρ.toSubst = cstOf d Z C υ' (ρ υ' y)
  rw [cstOf, cstOf]
  split_ifs with h1 h2 h2
  · exact Term.subst_eq_self_of_eq_var_empty (hC υ') _
  · obtain ⟨q, hq, hqe⟩ := h1
    rw [Sigma.mk.injEq] at hqe
    obtain ⟨rfl, hh⟩ := hqe
    obtain rfl : Z q = y := eq_of_heq hh
    exact absurd ⟨q, hq, by rw [hZ q]⟩ h2
  · obtain ⟨q, hq, hqe⟩ := h2
    rw [Sigma.mk.injEq] at hqe
    obtain ⟨rfl, hh⟩ := hqe
    have hZy : Z q = ρ q.1 y := eq_of_heq hh
    have hfix : σ q.1 (Z q) = Z q := Ren.fix_of_inv_fix hinv.symm (hZ q)
    rw [hZy, hinv.left] at hfix
    exact absurd ⟨q, hq, by rw [hZy.trans hfix.symm]⟩ h1
  · rw [Term.subst_var, Ren.toSubst_apply]

/-- **And clause (c) travels forwards too**, with the closing substitution commuted past the
renaming and the clause about `r` untouched — it mentions neither the system nor the renaming. -/
theorem XQaddContext₁_renFwd {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {e : XItem S α ι} (h : XQaddContext₁ R Z C Γ e) :
    XQaddContext₁ R Z C (xRen ρ Γ) (XItem.ren ρ e) := by
  obtain ⟨τ₀, l, r, hRmem, d, μ, rcp, hok, hrcl, rfl⟩ := h
  have hl : ∀ p ∈ l.varFinset, ρ p.1 p.2 = p.2 := fun p hp =>
    hrul _ hRmem p (Finset.mem_union_left _ hp)
  have hprop := hok.1
  refine ⟨τ₀, l, r, hRmem, d, rcRen ρ σ μ, rcpRen ρ σ rcp, hok.renFwd hinv hl hZ, hrcl, ?_⟩
  have hb : (d.binders Z).map (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
      = d.binders Z := binders_map_ren hinv d fun q => Ren.fix_of_inv_fix hinv.symm (hZ q)
  have hctx : d.ctx.subst (rcpRen ρ σ rcp) = (d.ctx.subst rcp).subst ρ.toSubst := by
    have h1 := subst_rcpRen hinv rcp d.ctx
    rwa [ctx_subst_holeRen_eq_self hprop hl] at h1
  rw [XItem.ren, hb, hctx, subst_cstOf_ren hinv d hZ hC]

/-- **So `Qadd` travels forwards whole.** -/
theorem xQaddSet_subset_renFwd {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅) :
    XItem.ren ρ '' xQaddSet R Z C Γ ⊆ xQaddSet R Z C (xRen ρ Γ) := by
  rintro e' ⟨e, ⟨hne, h⟩, rfl⟩
  refine ⟨fun hc => hne ?_, ?_⟩
  · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
    have hjeq : jt = e := by
      have h1 := congrArg (XItem.ren σ) hje
      rwa [XItem.ren_ren hinv.left, XItem.ren_ren hinv.left] at h1
    exact hjeq ▸ hjt
  · rcases h with h | h | h
    · exact Or.inl (xQaddDiscardSet_renFwd hinv h)
    · exact Or.inr (Or.inl (XQaddContext₂_renFwd hinv hrul hZ h))
    · exact Or.inr (Or.inr (XQaddContext₁_renFwd hinv hrul hZ hC h))

/-- **And so `Qadd` is exactly the renamed `Qadd`**, the inclusion read at `ρ⁻¹` giving the other
half — both reservations being stable under passing to the inverse. -/
theorem xQaddSet_xRen {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅) :
    xQaddSet R Z C (xRen ρ Γ) = XItem.ren ρ '' xQaddSet R Z C Γ := by
  refine Set.Subset.antisymm (fun e he => ?_) (xQaddSet_subset_renFwd hinv hrul hZ hC)
  have hrulσ : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, σ p.1 p.2 = p.2 :=
    fun rule hmem p hp => Ren.fix_of_inv_fix hinv.symm (hrul rule hmem p hp)
  have hZσ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q :=
    fun q => Ren.fix_of_inv_fix hinv.symm (hZ q)
  have h := xQaddSet_subset_renFwd (Γ := xRen ρ Γ) hinv.symm hrulσ hZσ hC ⟨e, he, rfl⟩
  rw [xRen_xRen hinv.left] at h
  exact ⟨XItem.ren σ e, h, XItem.ren_ren hinv.right e⟩

/-- **So the sixth component is unchanged by a renaming** too. -/
theorem xQadd_ren {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {C : (τ : S.Srt) → Term S α τ} {Γ : XSystem S α ι} (hinv : RenInv ρ σ)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q) (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅) :
    xQadd R Z C (xRen ρ Γ) = xQadd R Z C Γ := by
  have hinj : Function.Injective (XItem.ren ρ : XItem S α ι → XItem S α ι) := by
    intro a b h
    have h1 := congrArg (XItem.ren σ) h
    rwa [XItem.ren_ren hinv.left, XItem.ren_ren hinv.left] at h1
  rw [xQadd, xQadd, xQaddSet_xRen hinv hrul hZ hC, Set.ncard_image_of_injective _ hinj]

end QaddFwd

/-! ## The seventh component under a renaming

`sar(Σ) = ∑_{Y ∈ var*(Σ)} ar(Y)` is **invariant** under a renaming: the variables it sums over are
renamed and the arities are positional, so they do not move (`parLevel_xRen`, `dedLevel_xRen`).

That is the "no drop" half of `lem:term_princ`'s endgame, and it says where the drop the thesis
finds there must come from: not from a renaming at all, but from the case where `ρ` is **not** one —
"sinon, il existe `Y ∈ var*(Σ)` tel que `ar(Yρ) < ar(Y)`" — a second-order substitution sending a
variable to a recipe of smaller arity. That is the thesis' "renommage bien formé" written out at an
encoding where arity is positional.
-/

section SarRen

variable [DecidableEq (Sigma α)] [Fintype ι] {ρ : Ren S α}

/-- **The variables of a renamed value are the renamed variables**, as a `Finset`. -/
theorem Val.varsFinset_ren (ρ : Ren S α) {τ : S.Srt} (t : Val S α ι τ) :
    Val.varsFinset (Val.isubst (diag ρ.toSubst) t)
      = (Val.varsFinset t).image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  ext q
  simp only [Val.varsFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    isubst_diag_apply, Term.varFinset_ren']
  constructor
  · rintro ⟨i, p, hp, rfl⟩
    exact ⟨p, ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, ⟨i, hp⟩, rfl⟩
    exact ⟨i, p, hp, rfl⟩

/-- **And so for an item**, and for the star-reading the last component sums over. -/
theorem XItem.varsFinset_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.varsFinset (XItem.ren ρ it)
      = (XItem.varsFinset it).image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it <;>
    simp [XItem.ren, XItem.varsFinset, Val.varsFinset_ren, Term.varFinset_ren',
      Finset.image_union, Finset.image_insert]

theorem XItem.varsStarFinset_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.varsStarFinset (XItem.ren ρ it)
      = (XItem.varsStarFinset it).image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  cases it with
  | pub w => exact XItem.varsFinset_ren ρ (XItem.pub w : XItem S α ι)
  | ded X t => exact XItem.varsFinset_ren ρ (XItem.ded X t : XItem S α ι)
  | eq u v => exact XItem.varsFinset_ren ρ (XItem.eq u v : XItem S α ι)
  | neq u v => exact XItem.varsFinset_ren ρ (XItem.neq u v : XItem S α ι)
  | know M t => exact XItem.varsFinset_ren ρ (XItem.know M t : XItem S α ι)
  | eqn Zs M N => exact XItem.varsFinset_ren ρ (XItem.eqn Zs M N : XItem S α ι)
  | norm t => exact XItem.varsFinset_ren ρ (XItem.norm t : XItem S α ι)
  | solFo x t => simp [XItem.ren, XItem.varsStarFinset]
  | solSo X M => exact XItem.varsFinset_ren ρ (XItem.solSo X M : XItem S α ι)

theorem xVarStarFinset_ren (ρ : Ren S α) (Γ : XSystem S α ι) :
    xVarStarFinset (xRen ρ Γ)
      = (xVarStarFinset Γ).image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := by
  induction Γ with
  | nil => simp [xVarStarFinset]
  | cons it rest ih =>
    have h1 : xVarStarFinset (xRen ρ (it :: rest))
        = XItem.varsStarFinset (XItem.ren ρ it) ∪ xVarStarFinset (xRen ρ rest) := rfl
    have h2 : xVarStarFinset (it :: rest)
        = XItem.varsStarFinset it ∪ xVarStarFinset rest := rfl
    rw [h1, h2, ih, XItem.varsStarFinset_ren, Finset.image_union]

/-- **The last component is unchanged by a renaming.** -/
theorem xSar_ren (hρ : ρ.Injective) (Γ : XSystem S α ι) : xSar (xRen ρ Γ) = xSar Γ := by
  rw [xSar, xSar, xVarStarFinset_ren,
    Finset.sum_image fun p _ q _ h => Ren.sigma_injective hρ h]
  exact Finset.sum_congr rfl fun p _ => dedLevel_xRen hρ Γ p

end SarRen

/-! ## The measure, invariant

With all seven components in hand, §4.5's measure is a reading of the **class** of a system modulo
a renaming that fixes §4.1's reservations — which is what lets the classes be counted by it.
-/

section MeasRen

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {ρ σ : Ren S α}

/-- **§4.5's measure is invariant under a renaming** fixing the rewrite rules' variables and the
names the sixth component's binders are drawn from — §4.1's two reservations, and nothing else.
This is what counting the classes by the measure asks of it
(`exists_finite_cover_of_measure`). -/
theorem measT_ren {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {Cst : (τ : S.Srt) → Term S α τ} (hinv : RenInv ρ σ) (Γ : XSystem S α ι) (i : ι)
    (hrul : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    (hZ : ∀ q : Sigma (Hole S α), ρ q.1 (Z q) = Z q)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) :
    measT R Z Cst (xRen ρ Γ) i = measT R Z Cst Γ i := by
  rw [measT, measT, xNarr_ren hinv, cCount_ren, xLevelSum_ren hinv, xNmatch_ren hinv,
    xNres_ren hinv, xQadd_ren hinv hrul hZ hC, xSar_ren hinv.injective]

end MeasRen

/-! ## The priority rules' measure, invariant

§4.1.3's measure for the priority rules is invariant under a renaming too, and this one needs no
reservation at all: it counts unresolved variables, the size of what the constraints ask for, and
the number of environment rules, and a renaming moves none of the three. That is what lets the
*runs* a phase is made of be counted modulo renaming by the same induction as the phases.
-/

section PrioMeasRen

variable {ρ σ : Ren S α}

/-- **A renaming does not turn an environment rule into anything else.** -/
theorem XItem.isKnow_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.isKnow (XItem.ren ρ it) = XItem.isKnow it := by
  cases it <;> rfl

theorem xKnowSize_ren (ρ : Ren S α) (Γ : XSystem S α ι) :
    xKnowSize (xRen ρ Γ) = xKnowSize Γ := by
  rw [xKnowSize, xKnowSize, xRen, List.countP_map]
  exact List.countP_congr fun it _ => by rw [Function.comp_apply, XItem.isKnow_ren]

variable [Fintype ι]

/-- **A renamed item asks a recipe for a term of the same size.** -/
theorem XItem.dedSize_ren (ρ : Ren S α) (it : XItem S α ι) :
    XItem.dedSize (XItem.ren ρ it) = XItem.dedSize it := by
  cases it with
  | ded X t =>
    rw [XItem.ren, XItem.dedSize, XItem.dedSize]
    exact Finset.sum_congr rfl fun j _ => by
      rw [isubst_diag_apply, Term.size_subst_ren]
  | _ => rfl

theorem xDedSize_ren (ρ : Ren S α) (Γ : XSystem S α ι) : xDedSize (xRen ρ Γ) = xDedSize Γ := by
  rw [xDedSize, xDedSize, xRen, List.map_map]
  exact congrArg List.sum
    (List.map_congr_left fun it _ => by rw [Function.comp_apply, XItem.dedSize_ren])

end PrioMeasRen

section PrioMeasRenDec

variable [DecidableEq (Sigma α)] {ρ σ : Ren S α}

/-- **And the variables it leaves unresolved are the renamed ones.** -/
theorem xUnsolvedFo_xRen (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xUnsolvedFo (xRen ρ Γ)
      = (fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) '' xUnsolvedFo Γ := by
  rw [xUnsolvedFo, xUnsolvedFo, xValVars_xRen, xSolved_xRen,
    Set.image_sdiff (Ren.sigma_injective hinv.injective)]

variable [Fintype ι]

/-- **So §4.1.3's measure is invariant under a renaming**, and so is `Discard`'s line in front of
it. -/
theorem preMeas_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    preMeas (xRen ρ Γ) = preMeas Γ := by
  rw [preMeas, preMeas, xDedSize_ren, xUnsolvedFo_xRen hinv,
    Set.ncard_image_of_injective _ (Ren.sigma_injective hinv.injective)]

theorem prioMeas_ren (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    prioMeas (xRen ρ Γ) = prioMeas Γ := by
  rw [prioMeas, prioMeas, xKnowSize_ren, preMeas_ren hinv]

end PrioMeasRenDec


/-! ## The order `lem:secrets` inducts on

`lem:secrets` (procedure.tex:6363–6580) is proved by induction on the **recipe**, under the
pre-order `M ≺ N` ⟺ `M ∈ sst(N)` or `max(maxpar(M), maxar(M)) < maxpar(N)`
(procedure.tex:6399–6402). The thesis notes that it is transitive and inside `⪯`; what the induction
needs of it is that it is **well founded**, and it is, by the lexicographic measure `(maxpar(N),
|N|)`: a strict subterm cannot raise `maxpar` and drops the size, and the second clause drops
`maxpar` outright.
-/

section PrecS

variable [DecidableEq (Sigma α)]

/-- **The pre-order `lem:secrets` inducts on**, read at a system because the arities are. -/
def XPrecS (Γ : XSystem S α ι) (M N : STerm S α) : Prop :=
  IsProperSubterm M.2 N.2 ∨ max (maxpar Γ M.2) (maxar Γ M.2) < maxpar Γ N.2

/-- **A subterm cannot raise `maxpar`**, its variables being the term's. -/
theorem maxpar_le_of_isProperSubterm {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (h : IsProperSubterm M N) : maxpar Γ M ≤ maxpar Γ N :=
  Finset.sup_mono fun _ hp =>
    Term.varFinset_subset_of_mem_subterms (mem_subterms_of_isProperSubterm h) hp

/-- **Nor can it raise `maxar`**, for the same reason. -/
theorem maxar_le_of_isProperSubterm {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (h : IsProperSubterm M N) : maxar Γ M ≤ maxar Γ N :=
  Finset.sup_mono fun _ hp =>
    Term.varFinset_subset_of_mem_subterms (mem_subterms_of_isProperSubterm h) hp

/-- **`≺` is transitive**, which is the thesis' other remark about it (procedure.tex:6401). The
mixed cases are where the two clauses meet: a subterm raises neither `maxpar` nor `maxar`, and the
arity clause's own right-hand side is below its left. -/
theorem XPrecS.trans {Γ : XSystem S α ι} {M N P : STerm S α} (h : XPrecS Γ M N)
    (h' : XPrecS Γ N P) : XPrecS Γ M P := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · refine Or.inr (lt_of_le_of_lt ?_ h')
    exact max_le_max (maxpar_le_of_isProperSubterm h) (maxar_le_of_isProperSubterm h)
  · exact Or.inr (lt_of_lt_of_le h (maxpar_le_of_isProperSubterm h'))
  · refine Or.inr (lt_trans (lt_of_lt_of_le h ?_) h')
    exact le_max_left _ _

/-- **A proper subterm is `≺`**, the first clause read as an introduction rule. -/
theorem xPrecS_of_isProperSubterm {Γ : XSystem S α ι} {M N : STerm S α}
    (h : IsProperSubterm M.2 N.2) : XPrecS Γ M N := Or.inl h

/-- **The reflexive closure of `≺`.** Property (P′) of `lem:secrets` (procedure.tex:6427–6441)
states its clause (a) as "`M₁σ'` `(≺ ∪ =)` `st(M₀σ')`" — `M₁σ'` is `≺`-or-equal to some
*subterm* of `M₀σ'`. That is exactly this relation: a proper subterm is already `≺`, and `≺` is
transitive, so composing with `st` on the right adds nothing. Reading (P′) this way is what makes
its clause (a) usable twice over — the thesis needs the **strict** step to contradict the
minimality of `M₁σ'`, which `⪯` would not give. -/
def XPrecSEq (Γ : XSystem S α ι) (M N : STerm S α) : Prop := M = N ∨ XPrecS Γ M N

theorem XPrecSEq.rfl' {Γ : XSystem S α ι} (M : STerm S α) : XPrecSEq Γ M M := Or.inl rfl

theorem XPrecS.toEq {Γ : XSystem S α ι} {M N : STerm S α} (h : XPrecS Γ M N) :
    XPrecSEq Γ M N := Or.inr h

/-- **The composite the thesis takes for granted**: `(≺ ∪ =)` followed by `≺` is `≺`. This is the
step "comme `Xσ' ≺ M₁σ'`, on obtient `M₂σ' ≺ M₁σ'`" that closes the minimality contradiction. -/
theorem XPrecSEq.trans_xPrecS {Γ : XSystem S α ι} {M N P : STerm S α} (h : XPrecSEq Γ M N)
    (h' : XPrecS Γ N P) : XPrecS Γ M P := by
  rcases h with rfl | h
  · exact h'
  · exact h.trans h'

theorem XPrecSEq.trans {Γ : XSystem S α ι} {M N P : STerm S α} (h : XPrecSEq Γ M N)
    (h' : XPrecSEq Γ N P) : XPrecSEq Γ M P := by
  rcases h' with rfl | h'
  · exact h
  · exact (h.trans_xPrecS h').toEq

/-- **And `≺` followed by `(≺ ∪ =)` is `≺`**, which is how (P′)'s clause (a) composes with the
strict step stratification buys. -/
theorem XPrecS.trans_xPrecSEq {Γ : XSystem S α ι} {M N P : STerm S α} (h : XPrecS Γ M N)
    (h' : XPrecSEq Γ N P) : XPrecS Γ M P := by
  rcases h' with rfl | h'
  · exact h
  · exact h.trans h'

/-- **And `≺` is inside `⪯`**, which is the thesis' own remark: both clauses give `def:ordering`'s
order. -/
theorem xPrec_of_xPrecS {Γ : XSystem S α ι} {M N : STerm S α} (h : XPrecS Γ M N) :
    XPrec Γ M.2 N.2 := by
  rcases h with h | h
  · refine ⟨maxpar_le_of_isProperSubterm h, fun p hp => ?_⟩
    exact Or.inl (Term.varFinset_subset_of_mem_subterms
      (mem_subterms_of_isProperSubterm h) hp)
  · refine ⟨le_of_lt (lt_of_le_of_lt (le_max_left _ _) h), fun _ hp => ?_⟩
    refine Or.inr (lt_of_le_of_lt ?_ h)
    exact le_trans (Finset.le_sup hp) (le_max_right _ _)

/-- **And so is its reflexive closure**, so (P′)'s clause (a) implies (P)'s. -/
theorem xPrec_of_xPrecSEq {Γ : XSystem S α ι} {M N : STerm S α} (h : XPrecSEq Γ M N) :
    XPrec Γ M.2 N.2 := by
  rcases h with rfl | h
  · exact XPrec.refl _
  · exact xPrec_of_xPrecS h

/-- **`≺` is well founded**, which is what the induction of `lem:secrets` runs on. -/
theorem wellFounded_xPrecS (Γ : XSystem S α ι) : WellFounded (XPrecS Γ) := by
  refine Subrelation.wf (r := InvImage (fun m m' : ℕ ×ₗ ℕ => m < m')
      fun q : STerm S α => ((maxpar Γ q.2, q.2.size) : ℕ ×ₗ ℕ)) ?_
    (InvImage.wf _ inferInstance)
  rintro M N (h | h)
  · refine Prod.Lex.toLex_lt_toLex.mpr ?_
    rcases lt_or_eq_of_le (maxpar_le_of_isProperSubterm (Γ := Γ) h) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Term.size_lt_of_isProperSubterm h⟩
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (lt_of_le_of_lt (le_max_left _ _) h))

/-- **A subterm comes before the term it sits in**, for `def:ordering`'s order. -/
theorem XPrec.of_mem_subterms {Γ : XSystem S α ι} {τ : S.Srt} {t : Term S α τ}
    {q : STerm S α} (hq : q ∈ t.subterms) : XPrec Γ q.2 t :=
  ⟨maxpar_le_of_mem_subterms hq,
    fun _ hp => Or.inl (Term.varFinset_subset_of_mem_subterms hq hp)⟩

/-- **The order does not move when the values are substituted**, the arities being positions the
substitution does not touch. -/
theorem xPrecS_substFo (μ : Subst S α α) (Γ : XSystem S α ι) {M N : STerm S α} :
    XPrecS (xSubstFo μ Γ) M N ↔ XPrecS Γ M N := by
  rw [XPrecS, XPrecS, maxpar_substFo, maxpar_substFo, maxar_substFo]

end PrecS

/-! ## What a well-formed second-order substitution does to the order

`lem:secrets`' transport step needs exactly one thing of `σ'`: that it does not raise `≺`
(procedure.tex:6480–6486). The thesis gets it from "`σ'` est bien formée", and at this encoding the
conditions that say so are already in the development — they are **`lem:ordering`(3)'s** `XLevelsOk`
and `XRecordOk`, the pair every pre-resolution step is proved to satisfy (`xLevelsOk_imitate`,
`xRecordOk_coalesce`, `xRecordOk_imitate`, `xRecordOk_project`):

* `XLevelsOk Γ Γ'` — no parameter moves, and no constraint the system already had gains arity;
* `XRecordOk Γ Γ' ρ` — the record fixes the parameters, and the recipe it puts at a constraint's
  variable needs no more parameters, and mentions no variable of greater arity, than that
  variable's own arity.

What has to be said on top is that the recipes compared are **legal in `Σ`** — their variables are
among its parameters and the variables its constraints introduce. The thesis has that for free,
`≺` there comparing recipes of the system; here it is a hypothesis, and the one place it bites is
`Imitate`, whose record introduces fresh constraints of the *old* variable's arity: a recipe
mentioning one of those is not legal in `Σ` and the transport fails for it, correctly.
-/

section PrecSubstPlain

variable [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι} {ρ : Subst S α α}

/-- **A record raises `maxpar` no higher than the recipe's own two numbers.** The parameters it
fixes contribute their own level; at a constraint's variable the record's own condition caps the
contribution by that variable's arity, which is below `maxar`. -/
theorem maxpar_subst_le (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {τ : S.Srt}
    {M : Term S α τ} (hM : ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ) :
    maxpar Γ' (M.subst ρ) ≤ max (maxpar Γ M) (maxar Γ M) := by
  rw [maxpar, Term.varFinset_subst]
  refine Finset.sup_le fun q hq => ?_
  rw [Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hq⟩ := hq
  rcases hM (Finset.mem_coe.mpr hp) with hpar | hded
  · rw [hrec.1 p hpar, Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    exact le_trans (le_of_eq (hlev.1 p)) (le_trans (parLevel_le_maxpar hp) (le_max_left _ _))
  · refine le_trans (parLevel_le_maxpar hq) (le_trans (hrec.2 p hded).1 ?_)
    exact le_trans (dedLevel_le_maxar hp) (le_max_right _ _)

/-- **And, fixing the parameters, it lowers `maxpar` not at all.** -/
theorem le_maxpar_subst (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {τ : S.Srt}
    {M : Term S α τ} : maxpar Γ M ≤ maxpar Γ' (M.subst ρ) := by
  refine Finset.sup_le fun p hp => ?_
  rcases Nat.eq_zero_or_pos (parLevel Γ p) with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · have hmem : p ∈ (M.subst ρ).varFinset :=
      mem_varFinset_subst_of_mem hp (by simp [hrec.1 p ((parLevel_pos_iff Γ p).mp h0)])
    rw [← hlev.1 p]
    exact parLevel_le_maxpar hmem

end PrecSubstPlain

section PrecSubst

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι} {ρ : Subst S α α}

/-- **And it raises `maxar` not at all.** A parameter is not a constraint's variable in either
system, so the parameters contribute nothing here. -/
theorem maxar_subst_le (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    {τ : S.Srt} {M : Term S α τ} (hM : ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ) :
    maxar Γ' (M.subst ρ) ≤ maxar Γ M := by
  rw [maxar, Term.varFinset_subst]
  refine Finset.sup_le fun q hq => ?_
  rw [Finset.mem_biUnion] at hq
  obtain ⟨p, hp, hq⟩ := hq
  rcases hM (Finset.mem_coe.mpr hp) with hpar | hded
  · rw [hrec.1 p hpar, Term.varFinset_var, Finset.mem_singleton] at hq
    subst hq
    have hp' : p ∈ xPars Γ' := by
      refine (parLevel_pos_iff Γ' p).mp ?_
      rw [hlev.1 p]
      exact (parLevel_pos_iff Γ p).mpr hpar
    rw [dedLevel_eq_zero_of_not_mem (hwf'.not_mem_xDed hp')]
    exact Nat.zero_le _
  · exact le_trans (dedLevel_le_maxar hq)
      (le_trans (hrec.2 p hded).2 (dedLevel_le_maxar hp))


/-- **So a record does not raise `≺`**, which is the hypothesis `lem:secrets`' transport step is
stated with. -/
theorem xPrecS_subst (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    {M N : STerm S α} (hM : ↑M.2.varFinset ⊆ xPars Γ ∪ xDed Γ)
    (h : XPrecS Γ M N) :
    XPrecS Γ' (⟨M.1, M.2.subst ρ⟩ : STerm S α) ⟨N.1, N.2.subst ρ⟩ := by
  rcases h with h | h
  · exact Or.inl (h.subst ρ)
  · refine Or.inr (lt_of_le_of_lt ?_ (lt_of_lt_of_le h (le_maxpar_subst hlev hrec)))
    refine max_le (maxpar_subst_le hlev hrec hM) ?_
    exact le_trans (maxar_subst_le hwf' hlev hrec hM) (le_max_right _ _)

/-- **Nor `⪯`**, which is the companion the endgame uses. -/
theorem xPrec_subst (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    {τ τ' : S.Srt} {M : Term S α τ} {N : Term S α τ'}
    (hM : ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ) (h : XPrec Γ M N) :
    XPrec Γ' (M.subst ρ) (N.subst ρ) := by
  refine ⟨?_, fun q hq => ?_⟩
  · rw [maxpar, Term.varFinset_subst]
    refine Finset.sup_le fun q hq => ?_
    rw [Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rcases hM (Finset.mem_coe.mpr hp) with hpar | hded
    · rw [hrec.1 p hpar, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      refine le_trans (le_of_eq (hlev.1 p)) ?_
      exact le_trans (le_trans (parLevel_le_maxpar hp) h.1) (le_maxpar_subst hlev hrec)
    · rcases h.2 p hp with hc | hc
      · exact parLevel_le_maxpar (mem_varFinset_subst_of_mem hc hq)
      · refine le_trans (parLevel_le_maxpar hq) (le_trans (hrec.2 p hded).1 ?_)
        exact le_trans (le_of_lt hc) (le_maxpar_subst hlev hrec)
  · rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    rcases h.2 p hp with hc | hc
    · exact Or.inl (mem_varFinset_subst_of_mem hc hq)
    · refine Or.inr (lt_of_le_of_lt ?_ (lt_of_lt_of_le hc (le_maxpar_subst hlev hrec)))
      rcases hM (Finset.mem_coe.mpr hp) with hpar | hded
      · rw [hrec.1 p hpar, Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        have hp' : p ∈ xPars Γ' := by
          refine (parLevel_pos_iff Γ' p).mp ?_
          rw [hlev.1 p]
          exact (parLevel_pos_iff Γ p).mpr hpar
        rw [dedLevel_eq_zero_of_not_mem (hwf'.not_mem_xDed hp')]
        exact Nat.zero_le _
      · exact le_trans (dedLevel_le_maxar hq) (hrec.2 p hded).2

end PrecSubst

/-! ## The strictness stratification buys

Twice over, `lem:secrets` turns the stratification condition on an environment rule `M ▷ t` into a
**strict** step of `≺`: once as "comme `Σ` est stratifié, `Mᵢ` n'est pas une variable, et il existe
une contrainte `X₀ ▷? s₀` dans `𝒞` telle que `x ∈ var(s₀)` et `X₀ ⪯ Mᵢ`", read on the next line as
"`X₀ ∈ sst(Mᵢ)` ou `ar(X₀) < maxpar(Mᵢ)`"; once again at the end as "c'est-à-dire `X ≺ M₁` car
`M₁` n'est pas une variable par stratification de `Σ`".

The strictness is what stratification's **first** clause buys. `xPrec_of_xRuleOk` already reads the
condition back as `⪯`; the sharpening below notes that the covering variable, being a constraint's
and so not a parameter, cannot be the recipe itself — a rule whose recipe *is* a second-order
variable has a parameter there.
-/

section Strat

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A covering constraint's variable is strictly below the rule's recipe.** -/
theorem xPrecS_of_xRuleOk {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (h : XRuleOk Γ M t) {x : Sigma α}
    (hx : x ∈ Val.vars t) :
    ∃ p, XCovers Γ p x ∧ XPrecS Γ (⟨p.1, Term.var p.2⟩ : STerm S α) ⟨τ, M⟩ := by
  obtain ⟨⟨υ, X⟩, hcov, hp⟩ := h.2 x hx
  have hnp : (⟨υ, X⟩ : Sigma α) ∉ xPars Γ :=
    fun hc => hwf.not_mem_xDed hc (mem_xDed_of_xCovers hcov)
  refine ⟨⟨υ, X⟩, hcov, ?_⟩
  rcases hp with hp | hp
  · refine Or.inl ?_
    rcases eq_or_isProperSubterm_of_mem_subterms (Term.var_mem_subterms hp) with heq | hprop
    · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp heq
      exact absurd (h.1 X (eq_of_heq hq).symm) hnp
    · exact hprop
  · refine Or.inr ?_
    have h0 : parLevel Γ (⟨υ, X⟩ : Sigma α) = 0 := by
      by_contra hc
      exact hnp ((parLevel_pos_iff Γ _).mp (by omega))
    simp only [maxpar_var, maxar_var, h0, Nat.zero_le, max_eq_right]
    exact hp

/-- **The same, read off the system's own stratification invariant.** -/
theorem xPrecS_of_xRule {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (hr : XRule Γ M t) {x : Sigma α}
    (hx : x ∈ Val.vars t) :
    ∃ p, XCovers Γ p x ∧ XPrecS Γ (⟨p.1, Term.var p.2⟩ : STerm S α) ⟨τ, M⟩ :=
  xPrecS_of_xRuleOk hwf (xRuleOk_of_xRule hstrat hr) hx

/-- **A recipe that derives from `Φ^𝒩, 𝒞` is legal in the system**: its variables are the parameters
and the variables the constraints introduce. The leaves are a constraint's own variable or a rule's
recipe, which well-formedness makes legal; the nodes are public symbols. This is what `lem:secrets`'
order transport needs of the recipes it compares, and what the thesis has for free, its `≺`
comparing recipes of the system. -/
theorem varFinset_subset_of_xDedNorm {R : Rules S α} {Γ : XSystem S α ι} (hwf : XSysWF Γ) :
    ∀ {τ : S.Srt} {N : Term S α τ} {w : Val S α ι τ}, XDed (xFactsNorm R Γ) N w →
      ↑N.varFinset ⊆ xPars Γ ∪ xDed Γ := by
  intro τ N w h
  induction h with
  | @fact τ' M t hmem =>
    rcases hmem with ⟨X, hXe, hXmem⟩ | ⟨hrule, -⟩
    · dsimp only at hXe hXmem
      rw [hXe, Term.varFinset_var]
      intro z hz
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      subst hz
      exact Or.inr (mem_xDed_of_mem hXmem)
    · exact (hwf.xRecipeOpen_of_xRule hrule).2
  | @app τ' f hf hpub Ms ts _ ih =>
    rw [Term.varFinset_app]
    intro z hz
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion] at hz
    obtain ⟨k, -, hk⟩ := hz
    exact ih k hk

/-- **And any `⪯` from a constraint's variable to a rule's recipe is already strict.** This is the
thesis' "c'est-à-dire `X ≺ M₁` car `M₁` n'est pas une variable par stratification de `Σ`"
(procedure.tex:6557): the only way `⪯` could fail to be strict is `M₁ = X`, and a rule whose recipe
is a second-order variable has a **parameter** there, which a constraint's variable is not. -/
theorem xPrecS_of_xPrec_ded {Γ : XSystem S α ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    {υ : S.Srt} {X : α υ} {s : Val S α ι υ} (hit : XItem.ded X s ∈ Γ) {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} (hr : XRule Γ M t)
    (h : XPrec Γ (Term.var X : Term S α υ) M) :
    XPrecS Γ (⟨υ, Term.var X⟩ : STerm S α) ⟨τ, M⟩ := by
  have hded : (⟨υ, X⟩ : Sigma α) ∈ xDed Γ := mem_xDed_of_mem hit
  have hnp : (⟨υ, X⟩ : Sigma α) ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hded
  have hmem : (⟨υ, X⟩ : Sigma α) ∈ (Term.var X : Term S α υ).varFinset := by
    rw [Term.varFinset_var]; exact Finset.mem_singleton_self _
  rcases h.2 _ hmem with hp | hp
  · refine Or.inl ?_
    rcases eq_or_isProperSubterm_of_mem_subterms (Term.var_mem_subterms hp) with heq | hprop
    · obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp heq
      exact absurd ((xRuleOk_of_xRule hstrat hr).1 X (eq_of_heq hq).symm) hnp
    · exact hprop
  · refine Or.inr ?_
    have h0 : parLevel Γ (⟨υ, X⟩ : Sigma α) = 0 := by
      by_contra hc
      exact hnp ((parLevel_pos_iff Γ _).mp (by omega))
    simp only [maxpar_var, maxar_var, h0, Nat.zero_le, max_eq_right]
    exact hp

end Strat

/-! ## The context decomposition at the heart of `lem:secrets`

Property (P) of `lem:secrets` (procedure.tex:6404–6424) rests on a decomposition: a derivation `N₀
⊢_{Φ^𝒩,𝒞} t₀` exhibits a **public context** `C` with rules of `Φ^𝒩` and constraints of `𝒞` at its
leaves, `N₀ = C[M̄, X̄]` and `t₀ = C[t̄, s̄]`, and the thesis then reads off where a subterm of `t₀`
can sit: in the context part, inside one of the `s̄`, or inside one of the `t̄`.

In this encoding the decomposition **is** the derivation: `XDed`'s `app` constructor builds the
context and its `fact` constructor sits at the leaves, so the case analysis the thesis performs on
`C` is an induction on the derivation. What comes out is the statement below, which is (P) with the
substitution taken out — the part of it that does not need the system to have moved:

**every subterm of a derived value is either derivable by a no-greater recipe, or a strict subterm
of the value of a fact whose recipe is no greater.**

The two disjuncts are (P)'s (c) and (P)'s (a)-or-(b): a fact of `Φ^𝒩, 𝒞` is a rule of the frame or
a constraint, which is exactly how the thesis splits those two cases.
-/

section Decompose

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **The decomposition, as an induction on the derivation.** The recipe each case hands back is a
**node of `N₀`**, not merely `⪯ N₀`: the thesis' sub-context `C' ∈ st(C)` filled with the same
leaves is literally a subterm of `C[M̄σ', X̄] = N₀`, and its third bullet says so outright
("`Mᵢσ' ∈ st(N₀)`"). Keeping the sharp form matters twice over: subterm-hood does not mention the
system, so it travels between `Σ` and `Σ'` for free, and property (P′) needs exactly the strict
step `≺` that a *proper* node gives and `⪯` does not. -/
theorem exists_xDed_or_fact_of_mem_subterms {Γ : XSystem S α ι} {i : ι} :
    ∀ {τ : S.Srt} {N₀ : Term S α τ} {v : Val S α ι τ}, XDed (xFactsNorm R Γ) N₀ v →
      ∀ w ∈ (v i).subterms,
        (∃ N : Term S α w.1, XDed (xFactsNorm R Γ) N (fun _ => w.2) ∧
          (⟨w.1, N⟩ : STerm S α) ∈ N₀.subterms) ∨
        (∃ F ∈ xFactsNorm R Γ, IsProperSubterm w.2 (F.2.2 i) ∧
          (⟨F.1, F.2.1⟩ : STerm S α) ∈ N₀.subterms) := by
  intro τ N₀ v hded
  induction hded with
  | @fact υ M t hmem =>
    intro w hw
    rcases eq_or_isProperSubterm_of_mem_subterms hw with rfl | hprop
    · refine Or.inl ⟨M, ?_, Term.self_mem_subterms _⟩
      have hval : (fun _ : ι => t i) = t := funext fun j => by rw [Subsingleton.elim j i]
      rw [hval]
      exact XDed.fact hmem
    · exact Or.inr ⟨⟨υ, M, t⟩, hmem, hprop, Term.self_mem_subterms _⟩
  | @app υ f hf hpub Ms ts hall ih =>
    intro w hw
    rw [Term.subterms_app] at hw
    rcases hw with rfl | hw
    · refine Or.inl ⟨Term.app f hf Ms, ?_, Term.self_mem_subterms _⟩
      have hval : (fun _ : ι => Term.app f hf fun k => ts k i)
          = fun j => Term.app f hf fun k => ts k j :=
        funext fun j => by rw [Subsingleton.elim j i]
      rw [hval]
      exact XDed.app hf hpub Ms ts hall
    · rw [Set.mem_iUnion] at hw
      obtain ⟨k, hk⟩ := hw
      have hsub : (⟨_, Ms k⟩ : STerm S α) ∈ (Term.app f hf Ms).subterms := by
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, Term.self_mem_subterms _⟩)
      rcases ih k w hk with ⟨N, hN, hmem⟩ | ⟨F, hF, hprop, hmem⟩
      · exact Or.inl ⟨N, hN, Term.subterms_subset hsub hmem⟩
      · exact Or.inr ⟨F, hF, hprop, Term.subterms_subset hsub hmem⟩

/-- **Property (P) read at a secret.** The thesis applies (P) to the rule a secret comes from and
rules out two of its three cases by the secret's own negative conditions: nothing `⪯ M₀` derives it
(iii), and no constraint `⪯ M₀` asks for something it sits strictly inside (ii). What is left is the
third — the secret is a strict subterm of the value of a **rule of `Φ^𝒩`** whose recipe is `⪯ M₀` —
and that is the case the thesis then takes minimal. -/
theorem exists_rule_of_secret_mem_subterms {Γ : XSystem S α ι} {i : ι} {q : STerm S α}
    {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hno₂ : ∀ (υ : S.Srt) (X : α υ) (s : Val S α ι υ), XItem.ded X s ∈ Γ →
      XPrec Γ (Term.var X : Term S α υ) M₀ → ∀ j : ι, ¬ IsProperSubterm q.2 (s j))
    (hno₃ : ∀ N : Term S α q.1, XPrec Γ N M₀ → ¬ XDed (xFactsNorm R Γ) N (fun _ => q.2))
    {υ : S.Srt} {N₀ : Term S α υ} {v : Val S α ι υ}
    (hded : XDed (xFactsNorm R Γ) N₀ v) (hprec : XPrec Γ N₀ M₀) (hmem : q ∈ (v i).subterms) :
    ∃ (τ₁ : S.Srt) (M₁ : Term S α τ₁) (t₁ : Val S α ι τ₁), XRule Γ M₁ t₁ ∧
      XNormBased R Γ t₁ ∧ IsProperSubterm q.2 (t₁ i) ∧ XPrec Γ M₁ M₀ := by
  rcases exists_xDed_or_fact_of_mem_subterms hded q hmem with ⟨N, hN, hmemN⟩ | ⟨F, hF, hprop, hmF⟩
  · exact absurd hN (hno₃ N ((XPrec.of_mem_subterms hmemN).trans hprec))
  · have hpF : XPrec Γ F.2.1 N₀ := XPrec.of_mem_subterms hmF
    rcases hF with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
    · refine absurd hprop (hno₂ F.1 X F.2.2 hXmem ?_ i)
      rw [← hXe]
      exact hpF.trans hprec
    · exact ⟨F.1, F.2.1, F.2.2, hrule, hnb, hprop, hpF.trans hprec⟩

end Decompose

section Minimal

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The rules of `Φ^𝒩` that put a node `u` of `t₀σ'` strictly inside a substituted value**, read
through the recipe `σ'` makes of theirs and ordered by `⪯ P₀` — the set clause (a) of property (P)
lands in, and the set `lem:secrets` then takes a `≺`-minimal element of. The minimality is at
`M₁σ'`, as the thesis takes it, so the index is the **image** recipe and the rule comes with it. -/
def XSecrWit (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) (i : ι) {υ : S.Srt}
    (u : Term S α υ) (P₀ P : STerm S α) : Prop :=
  ∃ (M₁ : Term S α P.1) (t₁ : Val S α ι P.1) (q : Term S α υ), XRule Γ M₁ t₁ ∧
    IsProperSubterm q (t₁ i) ∧ u = q.subst μ ∧ M₁.subst ρ = P.2 ∧
    XPrec Γ' P.2 P₀.2

/-- **And a minimal such rule exists**, `≺` being well founded — the thesis' "soit donc
`(M₁ ▷ t₁) ∈ Φ^𝒩` tel que `M₁σ'` est minimal pour le pré-ordre `≺`", which is where the
well-foundedness of `XPrecS` is spent. -/
theorem exists_minimal_xSecrWit {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α} {i : ι} {υ : S.Srt}
    {u : Term S α υ} {P₀ : STerm S α} (h : ∃ P, XSecrWit Γ Γ' ρ μ i u P₀ P) :
    ∃ P, XSecrWit Γ Γ' ρ μ i u P₀ P ∧
      ∀ P', XSecrWit Γ Γ' ρ μ i u P₀ P' → ¬ XPrecS Γ' P' P := by
  classical
  obtain ⟨Q, hQ⟩ := h
  obtain ⟨P, hP, hmin⟩ :=
    (wellFounded_xPrecS Γ').has_min {P : STerm S α | XSecrWit Γ Γ' ρ μ i u P₀ P} ⟨Q, hQ⟩
  exact ⟨P, hP, fun P' hP' => hmin P' hP'⟩

end Minimal

/-! ## Property (P′) of `lem:secrets`: the transport along the substitution

`lem:secrets` (procedure.tex:6404–6510) proves its property (P) — and under hypothesis (3a) the
sharper (P′) — by induction on `M₀σ'` under `≺`. With the context decomposition above in hand, the
proof is a case analysis whose three branches are exactly the thesis':

* the derivation branch gives (c) directly;
* a **constraint** of `𝒞'` at a leaf gives (b);
* a **rule** of `Φ'^𝒩'` at a leaf is, by hypothesis (4), a rule of `Φ^𝒩` substituted, and then
  `t ∈ sst(tᵢσ') ⊆ sst(tᵢ)σ' ∪ st(var(tᵢ)σ')` splits once more: the first half is (a), and the
  second half is the **transport along `σ'`** — the one place the lemma needs its induction
  hypothesis, and the one place it needs `Σ` to be stratified.

What stratification provides there is a constraint `X₀ ▷? s₀` of `𝒞` whose value mentions the
variable `x` whose image the node sits inside, with `X₀ ≺ Mᵢ`. Since `Mᵢ` is a node of `M₀`, that
gives `X₀ ≺ M₀`, and the induction hypothesis applies at `X₀ ▷ s₀` — whose value `s₀` mentions `x`,
so `st(xσ') ⊆ st(s₀σ')` carries the node across.

**This is the first-order half.** The thesis writes `M₀σ'` throughout because its `σ'` may also move
recipes (`Coalesce` and `Imitate` resolve second-order variables), and it then needs "`σ` est bien
formée" to know that the move does not raise arities. Here the substitution is first-order —
`xSubstFo` leaves every recipe untouched — so the whole `≺` bookkeeping happens in one system and no
arity hypothesis is needed — which is what the second-order case would have to assume.
-/

section SubstSplit

variable [DecidableEq (Sigma α)]

/-- **A node of a substituted term is a substituted node or a node of a substituted variable.**
This is `Term.subterms_subst` with the node named rather than given as an image, which is what lets
the properness of the node be read off on the left. -/
theorem subterms_subst_cases {τ υ : S.Srt} (t : Term S α τ) (μ : Subst S α α) {u : Term S α υ}
    (h : (⟨υ, u⟩ : STerm S α) ∈ (t.subst μ).subterms) :
    (∃ q : Term S α υ, (⟨υ, q⟩ : STerm S α) ∈ t.subterms ∧ u = q.subst μ) ∨
      (∃ z ∈ t.varFinset, (⟨υ, u⟩ : STerm S α) ∈ (μ z.1 z.2).subterms) := by
  rcases Term.subterms_subst t μ h with hc | hc
  · obtain ⟨⟨υ₀, q⟩, hq, heq⟩ := hc
    obtain ⟨rfl, hh⟩ := Sigma.ext_iff.mp heq
    exact Or.inl ⟨q, hq, (eq_of_heq hh).symm⟩
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨z, hz, hu⟩ := hc
    exact Or.inr ⟨z, by simpa using hz, hu⟩

end SubstSplit

section Covers

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **What covering means, read back**: the covering variable is a constraint's, and that
constraint asks for a value mentioning the covered variable. This is the thesis' "il existe une
contrainte `X₀ ▷? s₀` dans `𝒞` telle que `x ∈ var(s₀)`". -/
theorem exists_ded_of_xCovers {p x : Sigma α} (h : XCovers Γ p x) :
    ∃ s : Val S α ι p.1, XItem.ded p.2 s ∈ Γ ∧ x ∈ Val.vars s := by
  obtain ⟨it, hit, hdv, hx⟩ := h
  cases it with
  | ded X t =>
    rw [XItem.dedVar, Option.some.injEq] at hdv
    obtain rfl := hdv
    exact ⟨t, hit, hx⟩
  | _ => exact absurd hdv (by simp [XItem.dedVar])

end Covers

section SecrCases

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
  {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}


/-- **The three cases of property (P′)** (procedure.tex:6427–6441), read at a node `u` of `t₀σ'`
reached by the recipe `P = M₀σ'`: (a) the node is a **substituted strict node of a rule's value**,
by an image recipe `(≺ ∪ =) P`; (b) it is a strict node of what a **constraint of `𝒞'`** asks for,
by a recipe `⪯ P`; (c) it is **derivable in `Σ'`** by a recipe `⪯ P`.

The comparisons live in `Σ'`, between images of `σ'`: that is where the thesis puts them, and in
this encoding it matters, the arities being positions in the list rather than data carried by the
variables. `ρ` is `σ'`'s action on recipes and `μ` its action on values, kept apart because the two
halves do different work — `μ` moves the node, `ρ` moves the order.

Clause (a) carries the reflexive closure of `≺`, not `⪯`: that is the whole difference between (P)
and (P′), and it is what lets the lemma's endgame contradict the minimality of `M₁σ'`. -/
def XSecrCases (R : Rules S α) (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) (i : ι)
    (P : STerm S α) {υ : S.Srt} (u : Term S α υ) : Prop :=
  (∃ (τ₁ : S.Srt) (M₁ : Term S α τ₁) (t₁ : Val S α ι τ₁) (q : Term S α υ),
      XRule Γ M₁ t₁ ∧ IsProperSubterm q (t₁ i) ∧ u = q.subst μ ∧
        XPrecSEq Γ' ⟨τ₁, M₁.subst ρ⟩ P) ∨
  (∃ (τ₂ : S.Srt) (X : α τ₂) (s : Val S α ι τ₂), XItem.ded X s ∈ Γ' ∧
      IsProperSubterm u (s i) ∧ XPrec Γ' (Term.var X : Term S α τ₂) P.2) ∨
  (∃ N : Term S α υ, XDed (xFactsNorm R Γ') N (fun _ => u) ∧ XPrec Γ' N P.2)

/-- **The cases compose with a strict step of `≺` on the recipe**, which is how the induction
hypothesis of (P′) is carried back from `X₀σ'` to `M₀σ'`. -/
theorem XSecrCases.trans_xPrecS {i : ι} {P₀ P₁ : STerm S α} {υ : S.Srt} {u : Term S α υ}
    (h : XSecrCases R Γ Γ' ρ μ i P₁ u) (hlt : XPrecS Γ' P₁ P₀) :
    XSecrCases R Γ Γ' ρ μ i P₀ u := by
  have hp : XPrec Γ' P₁.2 P₀.2 := xPrec_of_xPrecS hlt
  rcases h with ⟨τ₁, M, t, q, hrule, hprop, hu, hpe⟩ | ⟨τ₂, X, s, hit, hprop, hpx⟩ |
      ⟨N, hN, hpN⟩
  · exact Or.inl ⟨τ₁, M, t, q, hrule, hprop, hu, (hpe.trans_xPrecS hlt).toEq⟩
  · exact Or.inr (Or.inl ⟨τ₂, X, s, hit, hprop, hpx.trans hp⟩)
  · exact Or.inr (Or.inr ⟨N, hN, hpN.trans hp⟩)

/-- **A derivation of `Σ` replays in `Σμ` on the substituted value**, which is `lem:secrets`'
hypothesis (3a) for the case `Σ' = Σμ`. The facts carry across one by one: a constraint `X ▷? s`
becomes `X ▷? sμ` on the nose, and a rule `M ▷ t` becomes `M ▷ tμ` because the normality conditions
travel with the substitution (`valImg_xNormVals_substFo`). -/
theorem xDed_substFo_of_xFactsNorm {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ)
    (h : XDed (xFactsNorm R Γ) M t) :
    XDed (xFactsNorm R (xSubstFo μ Γ)) M (Val.isubst (diag μ) t) := by
  refine XDed.substFo_of_facts (fun υ N v hv => ?_) h
  rcases hv with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
  · exact XDed.fact (Or.inl ⟨X, hXe, List.mem_map.mpr ⟨XItem.ded X v, hXmem, rfl⟩⟩)
  · exact XDed.fact (Or.inr ⟨List.mem_map.mpr ⟨XItem.know N v, hrule, rfl⟩,
      hnb.map (valImg_xNormVals_substFo μ Γ)⟩)

/-- **The visibility replay at `Σ' = Σμ`**: a recipe that made `t` visible at `k` makes `tμ` visible
at `k`. This is what `lem:comp_ell` takes from `lem:inv_deduc_local`, read for a step that
substitutes: the derivation replays and neither `maxar` nor `maxpar` moves, the arities being
positions the substitution does not touch. -/
theorem xVisibleAt_substFo {q : STerm S α} {k : ℕ} (h : XVisibleAt R Γ q k) :
    XVisibleAt R (xSubstFo μ Γ) (⟨q.1, q.2.subst μ⟩ : STerm S α) k := by
  obtain ⟨N, hN, har, hpar⟩ := h
  refine ⟨N, ?_, ?_, ?_⟩
  · have h1 := xDed_substFo_of_xFactsNorm (μ := μ) N (fun _ : ι => q.2) hN
    have h2 : Val.isubst (diag μ) (fun _ : ι => q.2) = fun _ : ι => q.2.subst μ := by
      funext j
      simp only [isubst_diag_apply]
    rwa [h2] at h1
  · rwa [maxar_substFo]
  · rwa [maxpar_substFo]

/-- **The visibility replay under a record**: a recipe that made `t` visible at `k` has its image
make `tμ` visible at `k`. This is what `lem:comp_ell` takes from `lem:inv_deduc_local`, read at a
rule that moves recipes: the derivation replays, `maxar` does not rise, and `maxpar` rises only to
the recipe's own two numbers, both of which the level already bounds. -/
theorem xVisibleAt_subst (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlv : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    {q : STerm S α} {k : ℕ} (h : XVisibleAt R Γ q k) :
    XVisibleAt R Γ' (⟨q.1, q.2.subst μ⟩ : STerm S α) k := by
  obtain ⟨N, hN, har, hpar⟩ := h
  have hleg := varFinset_subset_of_xDedNorm hwf hN
  refine ⟨N.subst ρ, ?_, ?_, ?_⟩
  · have h1 := hrep N (fun _ : ι => q.2) hN
    have h2 : Val.isubst (diag μ) (fun _ : ι => q.2) = fun _ : ι => q.2.subst μ := by
      funext j
      simp only [isubst_diag_apply]
    rwa [h2] at h1
  · exact lt_of_le_of_lt (maxar_subst_le hwf' hlv hrec hleg) har
  · exact le_trans (maxpar_subst_le hlv hrec hleg) (max_le hpar (le_of_lt har))

/-- **The same replay with the derivation supplied.** `xVisibleAt_subst` asks that *every*
derivation of the source replay; a `Narrowing` replays only those its redex does not reach, so the
hypothesis is read at the one derivation the level exhibits. -/
theorem xVisibleAt_subst_of_one (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlv : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) {q : STerm S α} {k : ℕ}
    (hone : ∀ N : Term S α q.1, XDed (xFactsNorm R Γ) N (fun _ => q.2) →
      XDed (xFactsNorm R Γ') (N.subst ρ) (fun _ => q.2.subst μ))
    (h : XVisibleAt R Γ q k) :
    XVisibleAt R Γ' (⟨q.1, q.2.subst μ⟩ : STerm S α) k := by
  obtain ⟨N, hN, har, hpar⟩ := h
  have hleg := varFinset_subset_of_xDedNorm hwf hN
  exact ⟨N.subst ρ, hone N hN, lt_of_le_of_lt (maxar_subst_le hwf' hlv hrec hleg) har,
    le_trans (maxpar_subst_le hlv hrec hleg) (max_le hpar (le_of_lt har))⟩

/-- **So a redex-free secret keeps its level across a `Narrowing`.** The recipe is the same one —
the step moves no recipe — the derivation replays because the replacement fixes every value in it,
and the two selectors the levels are read off do not move (`xLevelsOk_narrowing`,
`nPars_narrowing`). This is the half of §4.6's last case that pays nothing. -/
theorem xLevel_le_narrowing_of_redexFree [Subsingleton ι] {e : ElemRepl S α}
    {Γ₁ : XSystem S α ι} {xs : List (Sigma α)} (i : ι) (hwf : XSysWF Γ)
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    {q : STerm S α} (hrf : RedexFree e q.2) :
    xLevel R (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)
        (⟨q.1, q.2.subst μ⟩ : STerm S α) ≤ xLevel R Γ q := by
  have hlv : XLevelsOk Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) :=
    xLevelsOk_narrowing hnar
  refine xLevel_le_of_visible_mono (le_of_eq (nPars_narrowing hnar)) fun k hk => ?_
  refine xVisibleAt_subst_of_one (ρ := Term.idSubst) hwf hwf' hlv
    (xRecordOk_idSubst hwf hlv) (fun N hN => ?_) hk
  rw [Term.subst_id]
  have h := xDed_narrowing_of_redexFree (R := R) (μ := μ) (xs := xs) i hnar hN hrf
  have h2 : Val.isubst (diag μ) (fun _ : ι => q.2) = fun _ : ι => q.2.subst μ := by
    funext j
    simp only [isubst_diag_apply]
  rwa [h2] at h


end SecrCases

section Secrets

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}
  {Γ Γ' : XSystem S α ι} {μ : Subst S α α}

/-- **Property (P′).** The hypotheses are `lem:secrets`' own: `Σ` is stratified and well formed (1),
every derivation of `Σ` replays in `Σ'` through `σ'` (3a), every rule of `Φ'^𝒩'` is a rule of `Φ^𝒩`
through `σ'` (4), and `σ'` does not raise the order (which is condition (2) together with the
thesis' "`σ'` est bien formée"; for a first-order `σ'` it is free).

The induction is on the **image** recipe `M₀σ'` under `≺`, as the thesis takes it, which
`wellFounded_xPrecS` supplies; the derivation it carries is the one in `Σ`, so the induction
variable and its payload are tied by `M₀σ' = P`. -/
theorem xSecrCases_of_mem_subterms_subst {i : ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hprec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ (⟨τ, M⟩ : STerm S α) ⟨τ', N⟩ →
        XPrecS Γ' (⟨τ, M.subst ρ⟩ : STerm S α) ⟨τ', N.subst ρ⟩)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀) :
    ∀ (P : STerm S α) (M₀ : Term S α P.1), M₀.subst ρ = P.2 →
      ∀ t₀ : Val S α ι P.1, XDed (xFactsNorm R Γ) M₀ t₀ →
        ∀ (υ : S.Srt) (u : Term S α υ), (⟨υ, u⟩ : STerm S α) ∈ ((t₀ i).subst μ).subterms →
          XSecrCases R Γ Γ' ρ μ i P u := by
  intro P
  refine (wellFounded_xPrecS Γ').induction
    (C := fun P : STerm S α => ∀ M₀ : Term S α P.1, M₀.subst ρ = P.2 →
      ∀ t₀ : Val S α ι P.1, XDed (xFactsNorm R Γ) M₀ t₀ →
        ∀ (υ : S.Srt) (u : Term S α υ), (⟨υ, u⟩ : STerm S α) ∈ ((t₀ i).subst μ).subterms →
          XSecrCases R Γ Γ' ρ μ i P u) P ?_
  clear P
  intro P ih M₀ hPeq t₀ hded υ u hu
  have hu' : (⟨υ, u⟩ : STerm S α) ∈ ((Val.isubst (diag μ) t₀) i).subterms := by
    rwa [isubst_diag_apply]
  have hded' : XDed (xFactsNorm R Γ') P.2 (Val.isubst (diag μ) t₀) := by
    rw [← hPeq]
    exact hrep M₀ t₀ hded
  rcases exists_xDed_or_fact_of_mem_subterms hded' ⟨υ, u⟩ hu' with
    ⟨N, hN, hmemN⟩ | ⟨⟨τF, MF, tF⟩, hF, hprop, hmF⟩
  · exact Or.inr (Or.inr ⟨N, hN, XPrec.of_mem_subterms hmemN⟩)
  · dsimp only at hprop hmF
    rcases hF with ⟨X, hXe, hXmem⟩ | ⟨hrule, -⟩
    · refine Or.inr (Or.inl ⟨τF, X, tF, hXmem, hprop, ?_⟩)
      refine XPrec.of_mem_subterms (q := ⟨τF, Term.var X⟩) ?_
      rw [← hXe]
      exact hmF
    · dsimp only at hrule
      obtain ⟨M₁, t₁, hrule₁, hFM, hFt⟩ := hrules τF MF tF hrule
      have hpe : XPrecSEq Γ' ⟨τF, M₁.subst ρ⟩ P := by
        rw [← hFM]
        rcases eq_or_isProperSubterm_of_mem_subterms hmF with heq | hp
        · exact Or.inl heq
        · exact Or.inr (Or.inl hp)
      rw [hFt] at hprop
      rw [isubst_diag_apply] at hprop
      rcases subterms_subst_cases (t₁ i) μ (mem_subterms_of_isProperSubterm hprop) with
        ⟨q, hq, rfl⟩ | ⟨z, hz, huz⟩
      · -- (a): a substituted node of the rule's value, and a **strict** one.
        refine Or.inl ⟨τF, M₁, t₁, q, hrule₁, ?_, rfl, hpe⟩
        rcases eq_or_isProperSubterm_of_mem_subterms hq with heq | hqp
        · injection heq with h₁ h₂
          subst h₁
          rw [eq_of_heq h₂] at hprop
          exact absurd (Term.size_lt_of_isProperSubterm hprop) (lt_irrefl _)
        · exact hqp
      · -- The transport along the substitution: what stratification gives at `z`.
        have hzv : z ∈ Val.vars t₁ := by
          simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe]
          exact ⟨i, hz⟩
        obtain ⟨p, hcov, hltF⟩ := xPrecS_of_xRule hwf hstrat hrule₁ hzv
        obtain ⟨s₀, hit₀, hzs₀⟩ := exists_ded_of_xCovers hcov
        have hpleg : ↑(Term.var p.2 : Term S α p.1).varFinset ⊆ xPars Γ ∪ xDed Γ := by
          rw [Term.varFinset_var]
          intro z hz
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          subst hz
          exact Or.inr (mem_xDed_of_xCovers hcov)
        have hlt : XPrecS Γ' (⟨p.1, (Term.var p.2 : Term S α p.1).subst ρ⟩ : STerm S α) P :=
          (hprec _ _ hpleg hltF).trans_xPrecSEq hpe
        have hfact : (⟨p.1, Term.var p.2, s₀⟩ : XFact S α ι) ∈ xFactsNorm R Γ :=
          Or.inl ⟨p.2, rfl, hit₀⟩
        have hzi : z ∈ (s₀ i).varFinset := by
          simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe] at hzs₀
          obtain ⟨j, hj⟩ := hzs₀
          rwa [Subsingleton.elim j i] at hj
        have hsub : (⟨υ, u⟩ : STerm S α) ∈ ((s₀ i).subst μ).subterms :=
          Term.subterms_subset (mem_subterms_subst_of_mem_varFinset μ hzi) huz
        exact (ih ⟨p.1, (Term.var p.2 : Term S α p.1).subst ρ⟩ hlt (Term.var p.2) rfl s₀
          (XDed.fact hfact) υ u hsub).trans_xPrecS hlt

/-- **Property (P′) read at a rule of `Φ` that is not a fact.** The lemma above walks down inside a
value by *deducing* it, which only a rule of `Φ^𝒩` lets one do. Now that `Secr` is read over the
whole of `Φ` (`xSecrSet`), the witness rule need not be normality-based, and such a rule has to be
taken apart by hand — but the two cases are the same two the lemma above ends with: a node of the
substituted value is the image of a **strict** node of the value, which is clause (a) at the rule
itself; or it lies inside what the unifier puts at a variable of the value, and that variable is
covered by a constraint `X ▷? s` with `X ≺ M₀` (stratification, `xPrecS_of_xRule`), whose own value
*is* a fact — so the lemma above applies to it and `XSecrCases.trans_xPrecS` carries its three cases
back. This is what lets the filter `Φ^𝒩` be dropped from `Secr`, and with it `lem:subst_phiN` and
the condition that the first component has not moved. -/
theorem xSecrCases_of_isProperSubterm_rule {i : ι} (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hprec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ (⟨τ, M⟩ : STerm S α) ⟨τ', N⟩ →
        XPrecS Γ' (⟨τ, M.subst ρ⟩ : STerm S α) ⟨τ', N.subst ρ⟩)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀)
    {τ₀ : S.Srt} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀} (hrule : XRule Γ M₀ t₀)
    {υ : S.Srt} {u : Term S α υ} (hprop : IsProperSubterm u ((t₀ i).subst μ)) :
    XSecrCases R Γ Γ' ρ μ i ⟨τ₀, M₀.subst ρ⟩ u := by
  rcases subterms_subst_cases (t₀ i) μ (mem_subterms_of_isProperSubterm hprop) with
    ⟨q, hq, rfl⟩ | ⟨z, hz, huz⟩
  · -- (a) at the rule itself: the node of the value is strict, the whole value not being one
    refine Or.inl ⟨τ₀, M₀, t₀, q, hrule, ?_, rfl, XPrecSEq.rfl' _⟩
    rcases eq_or_isProperSubterm_of_mem_subterms hq with heq | hqp
    · injection heq with h₁ h₂
      subst h₁
      rw [eq_of_heq h₂] at hprop
      exact absurd (Term.size_lt_of_isProperSubterm hprop) (lt_irrefl _)
    · exact hqp
  · -- inside a record: the variable is covered by a constraint, and that one is a fact
    have hzv : z ∈ Val.vars t₀ := by
      simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe]
      exact ⟨i, hz⟩
    obtain ⟨p, hcov, hltF⟩ := xPrecS_of_xRule hwf hstrat hrule hzv
    obtain ⟨s₀, hit₀, hzs₀⟩ := exists_ded_of_xCovers hcov
    have hpleg : ↑(Term.var p.2 : Term S α p.1).varFinset ⊆ xPars Γ ∪ xDed Γ := by
      rw [Term.varFinset_var]
      intro w hw
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hw
      subst hw
      exact Or.inr (mem_xDed_of_xCovers hcov)
    have hlt : XPrecS Γ' (⟨p.1, (Term.var p.2 : Term S α p.1).subst ρ⟩ : STerm S α)
        ⟨τ₀, M₀.subst ρ⟩ := hprec _ _ hpleg hltF
    have hfact : (⟨p.1, Term.var p.2, s₀⟩ : XFact S α ι) ∈ xFactsNorm R Γ :=
      Or.inl ⟨p.2, rfl, hit₀⟩
    have hzi : z ∈ (s₀ i).varFinset := by
      simp only [Val.vars, Set.mem_iUnion, Finset.mem_coe] at hzs₀
      obtain ⟨j, hj⟩ := hzs₀
      rwa [Subsingleton.elim j i] at hj
    have hsub : (⟨υ, u⟩ : STerm S α) ∈ ((s₀ i).subst μ).subterms :=
      Term.subterms_subset (mem_subterms_subst_of_mem_varFinset μ hzi) huz
    exact (xSecrCases_of_mem_subterms_subst hwf hstrat hprec hrep hrules
      ⟨p.1, (Term.var p.2 : Term S α p.1).subst ρ⟩ (Term.var p.2) rfl s₀
      (XDed.fact hfact) υ u hsub).trans_xPrecS hlt

/-- **`lem:secrets`, the endgame** (procedure.tex:6510–6580): `Secr(Σ') ⊆ Secr(Σ)σ'`.

A secret of `Σ'` comes from a rule of `Φ'^𝒩'`, which
by (4) is a rule `M₀ ▷ t₀` of `Φ^𝒩` through `σ'`. Property (P) at that rule leaves only its clause
(a) — its (b) and (c) are the two things a secret says do not happen — so the secret is `qμ` for a
strict node `q` of the value of some rule `M₁ ▷ t₁` of `Φ^𝒩` with `M₁σ' ⪯ M₀σ'`. Take `M₁σ'`
minimal for `≺` among those, and `q` is a secret of `Σ`:

* no `N ⪯ M₁` derives `q` in `Σ`, or (3a) would carry that derivation to `qμ` in `Σ'`;
* no constraint `X ▷? s` of `𝒞` with `X ⪯ M₁` has `q` strictly inside `s` — here `⪯` is already
  **strict** (`xPrecS_of_xPrec_ded`), so property (P′) applies at `X ▷ s` and its three cases are
  all impossible: (b) and (c) again contradict the secret of `Σ'`, and (a) would produce a rule
  whose image is `≺ M₁σ'` in the same set, against the minimality.

The thesis states the lemma as `Secr(Σ') ⊆ Secr(Σ)σ` but proves — and its users need —
`Secr(Σ') ⊆ Secr(Σ)σ'`, which is a slip in the text. -/
theorem xSecrSet_subset_image_subst (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hprec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ (⟨τ, M⟩ : STerm S α) ⟨τ', N⟩ →
        XPrecS Γ' (⟨τ, M.subst ρ⟩ : STerm S α) ⟨τ', N.subst ρ⟩)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrec Γ M N →
        XPrec Γ' (M.subst ρ) (N.subst ρ))
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀) :
    xSecrSet R Γ' ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ := by
  rintro ⟨υ, u⟩ ⟨τ₀, MF, t₀', hrule', ⟨j₀, hsub'⟩, hno₂, hno₃⟩
  · dsimp only at hno₂ hno₃ hsub'
    obtain ⟨M₀, t₀, hrule, rfl, rfl⟩ := hrules τ₀ MF t₀' hrule'
    rw [Subsingleton.elim j₀ i, isubst_diag_apply] at hsub'
    rcases xSecrCases_of_isProperSubterm_rule hwf hstrat hprec hrep hrules hrule hsub' with
      ⟨τ₁, M₁, t₁, q, hrule₁, hprop₁, hueq, hpe⟩ | ⟨τ₂, X, s, hit, hprop, hpx⟩ |
        ⟨N, hN, hpN⟩
    · obtain ⟨P, ⟨MP, tP, qP, hruleP, hpropP, hueqP, hMPeq, hpMP⟩, hmin⟩ :=
        exists_minimal_xSecrWit (Γ := Γ) (Γ' := Γ') (ρ := ρ) (μ := μ) (i := i) (u := u)
          (P₀ := (⟨τ₀, M₀.subst ρ⟩ : STerm S α))
          ⟨⟨τ₁, M₁.subst ρ⟩, M₁, t₁, q, hrule₁, hprop₁, hueq, rfl,
            xPrec_of_xPrecSEq hpe⟩
      refine ⟨⟨υ, qP⟩, ⟨P.1, MP, tP, hruleP, ⟨i, hpropP⟩, ?_, ?_⟩, by rw [hueqP]⟩
      · intro τ₂ X s hit hpx j hps
        dsimp only at hps
        rw [Subsingleton.elim j i] at hps
        have hltΓ : XPrecS Γ (⟨τ₂, Term.var X⟩ : STerm S α) ⟨P.1, MP⟩ :=
          xPrecS_of_xPrec_ded hwf hstrat hit hruleP hpx
        have hXleg : ↑(Term.var X : Term S α τ₂).varFinset ⊆ xPars Γ ∪ xDed Γ := by
          rw [Term.varFinset_var]
          intro z hz
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hz
          subst hz
          exact Or.inr (mem_xDed_of_mem hit)
        have hlt : XPrecS Γ' (⟨τ₂, (Term.var X : Term S α τ₂).subst ρ⟩ : STerm S α) P := by
          have h0 : (⟨P.1, MP.subst ρ⟩ : STerm S α) = P := by rw [hMPeq]
          rw [← h0]
          exact hprec _ _ hXleg hltΓ
        have hfact : (⟨τ₂, Term.var X, s⟩ : XFact S α ι) ∈ xFactsNorm R Γ :=
          Or.inl ⟨X, rfl, hit⟩
        have hmemu : (⟨υ, u⟩ : STerm S α) ∈ ((s i).subst μ).subterms := by
          rw [hueqP]
          exact mem_subterms_subst_of_mem μ (mem_subterms_of_isProperSubterm hps)
        rcases xSecrCases_of_mem_subterms_subst hwf hstrat hprec hrep hrules
            ⟨τ₂, (Term.var X : Term S α τ₂).subst ρ⟩ (Term.var X) rfl s (XDed.fact hfact)
            υ u hmemu with
          ⟨τ₃, M₂, t₂, q₂, hrule₂, hprop₂, hueq₂, hpe₂⟩ |
            ⟨τ₄, X', s', hit', hprop', hpx'⟩ | ⟨N, hN, hpN⟩
        · have hlt₂ : XPrecS Γ' (⟨τ₃, M₂.subst ρ⟩ : STerm S α) P := hpe₂.trans_xPrecS hlt
          refine hmin ⟨τ₃, M₂.subst ρ⟩
            ⟨M₂, t₂, q₂, hrule₂, hprop₂, hueq₂, rfl, ?_⟩ hlt₂
          exact (xPrec_of_xPrecS hlt₂).trans hpMP
        · refine absurd hprop' (hno₂ τ₄ X' s' hit' ?_ i)
          exact (hpx'.trans (xPrec_of_xPrecS hlt)).trans hpMP
        · refine absurd hN (hno₃ N ?_)
          exact (hpN.trans (xPrec_of_xPrecS hlt)).trans hpMP
      · intro N hpN hN
        dsimp only at hN
        have h1 := hrep N (fun _ : ι => qP) hN
        have h2 : Val.isubst (diag μ) (fun _ : ι => qP) = fun _ : ι => u := by
          funext j
          simp only [isubst_diag_apply]
          exact hueqP.symm
        rw [h2] at h1
        refine hno₃ (N.subst ρ)
          ((hlev N MP (varFinset_subset_of_xDedNorm hwf hN) hpN).trans ?_) h1
        rw [hMPeq]
        exact hpMP
    · exact absurd hprop (hno₂ τ₂ X s hit hpx i)
    · exact absurd hN (hno₃ N hpN)

/-- **`lem:secrets` with `σ'`'s well-formedness supplied by the record conditions** (`xPrecS_subst`,
`xPrec_subst`), which is the form a rule that moves recipes uses: `XLevelsOk` and `XRecordOk` are
`lem:ordering`(3)'s pair, and every pre-resolution step is already proved to satisfy them. -/
theorem xSecrSet_subset_image_subst_of_record (i : ι) (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hlv : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀) :
    xSecrSet R Γ' ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ :=
  xSecrSet_subset_image_subst i hwf hstrat (fun _ _ hM h => xPrecS_subst hwf' hlv hrec hM h)
    (fun _ _ hM h => xPrec_subst hwf' hlv hrec hM h) hrep hrules

/-- **The third component does not rise**: `lem:secrets` and `lem:comp_ell` composed. This is the
conclusion the per-rule lemmas quote as "les lemmes `lem:secrets` et `lem:subst_phiN` s'appliquent
alors pour donner `ℓ(Σ') ≤ ℓ(Σ)`" (procedure.tex:6687). What is left to supply at each rule is the
visibility half — a recipe that made a secret visible at `k` still does — and the hypotheses
`lem:subst_phiN` is cited for. -/
theorem xLevelSum_le_of_subst (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hprec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ (⟨τ, M⟩ : STerm S α) ⟨τ', N⟩ →
        XPrecS Γ' (⟨τ, M.subst ρ⟩ : STerm S α) ⟨τ', N.subst ρ⟩)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrec Γ M N →
        XPrec Γ' (M.subst ρ) (N.subst ρ))
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀)
    (hpars : nPars Γ' ≤ nPars Γ)
    (hvis : ∀ (q : STerm S α) (k : ℕ), XVisibleAt R Γ q k →
      XVisibleAt R Γ' (⟨q.1, q.2.subst μ⟩ : STerm S α) k) :
    xLevelSum R Γ' ≤ xLevelSum R Γ := by
  have : Finite ι := Finite.of_subsingleton
  exact xLevelSum_le (xSecrSet_subset_image_subst i hwf hstrat hprec hlev hrep hrules)
    fun q _ => xLevel_le_of_visible_mono hpars (hvis q)

/-- **`lem:secrets` at `Σ' = Σμ`**, where `σ'` moves no recipe: the order's transport is then free,
so the hypotheses come down to the replay (3a) and the inclusion (4). -/
theorem xSecrSet_subset_image_substFo (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'), XPrec Γ M N → XPrec Γ' M N)
    (hprecS : ∀ {M N : STerm S α}, XPrecS Γ M N → XPrecS Γ' M N)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') M (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ t₀ : Val S α ι τ, XRule Γ M t₀ ∧ t = Val.isubst (diag μ) t₀) :
    xSecrSet R Γ' ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ := by
  refine xSecrSet_subset_image_subst (ρ := Term.idSubst) i hwf hstrat
    (fun M N _ h => by simpa using hprecS h) (fun M N _ h => by simpa using hlev M N h)
    (fun M t h => by simpa using hrep M t h) fun τ M t hr => ?_
  obtain ⟨t₀, hr₀, ht₀⟩ := hrules τ M t hr
  exact ⟨M, t₀, hr₀, (Term.subst_id M).symm, ht₀⟩

/-- **The third component at `Σ' = Σμ`.** -/
theorem xLevelSum_le_of_substFo (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'), XPrec Γ M N → XPrec Γ' M N)
    (hprecS : ∀ {M N : STerm S α}, XPrecS Γ M N → XPrecS Γ' M N)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') M (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ t₀ : Val S α ι τ, XRule Γ M t₀ ∧ t = Val.isubst (diag μ) t₀)
    (hpars : nPars Γ' ≤ nPars Γ)
    (hvis : ∀ (q : STerm S α) (k : ℕ), XVisibleAt R Γ q k →
      XVisibleAt R Γ' (⟨q.1, q.2.subst μ⟩ : STerm S α) k) :
    xLevelSum R Γ' ≤ xLevelSum R Γ := by
  have : Finite ι := Finite.of_subsingleton
  exact xLevelSum_le (xSecrSet_subset_image_substFo i hwf hstrat hlev hprecS hrep hrules)
    fun q _ => xLevel_le_of_visible_mono hpars (hvis q)


/-- **The third component at `Σ' = Σμ`**, with everything the encoding settles discharged: the
recipes and the levels do not move, so condition (2) and the pre-order's transport are free, the
replay is `xDed_substFo_of_xFactsNorm`, and hypothesis (4) is now trivial — `Secr` being read over
`Φ`, what has to come across is only that a rule of `Φμ` is a rule of `Φ` substituted
(`mem_know_of_mem_xSubstFo`), where the old reading over `Φ^𝒩` needed `lem:subst_phiN`'s second half
and with it the condition that `narr` had not moved. What is left to supply is the visibility replay
of `lem:inv_deduc_local`. -/
theorem xLevelSum_le_substFo_of_vis (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hvis : ∀ (q : STerm S α) (k : ℕ), XVisibleAt R Γ q k →
      XVisibleAt R (xSubstFo μ Γ) (⟨q.1, q.2.subst μ⟩ : STerm S α) k) :
    xLevelSum R (xSubstFo μ Γ) ≤ xLevelSum R Γ :=
  xLevelSum_le_of_substFo i hwf hstrat
    (fun M N h => (xPrec_substFo μ Γ).mpr h) (fun h => (xPrecS_substFo μ Γ).mpr h)
    (fun M t h => xDed_substFo_of_xFactsNorm M t h)
    (fun _ _ _ hr => mem_know_of_mem_xSubstFo hr) (by rw [nPars_substFo]) hvis

/-- **So the third component never rises at a substituting step** — unconditionally, which is the
first dividend of reading `Secr` over `Φ`: the thesis has this inequality only "supposons que
`narr(Σ')=narr(Σ)` … les lemmes `lem:secrets` et `lem:subst_phiN` s'appliquent alors"
(procedure.tex:6676–6688), and the condition is no longer needed. `Narrowing` is **not** an instance
of it: its target rewrites the values it substitutes, so a rule of it is not a rule of the source
substituted, and the nodes its reduct creates are exactly what the remaining count has to pay for.
-/
theorem xLevelSum_le_substFo (i : ι) (hwf : XSysWF Γ) (hstrat : XStrat Γ) :
    xLevelSum R (xSubstFo μ Γ) ≤ xLevelSum R Γ :=
  xLevelSum_le_substFo_of_vis i hwf hstrat fun _ _ hv => xVisibleAt_substFo hv

/-- **The third component does not rise at a rule that moves recipes**: `lem:secrets` and
`lem:comp_ell` composed, with the order's transport and the visibility replay both read off
`lem:ordering`(3)'s pair. What each rule supplies is its own `XLevelsOk`/`XRecordOk` (all three
pre-resolution rules have them), the replay, and the inclusion `Φ'^𝒩' ⊆ (Φ^𝒩)σ'`. -/
theorem xLevelSum_le_of_record (i : ι) (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hlv : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀)
    (hpars : nPars Γ' ≤ nPars Γ) :
    xLevelSum R Γ' ≤ xLevelSum R Γ := by
  have : Finite ι := Finite.of_subsingleton
  refine xLevelSum_le
    (xSecrSet_subset_image_subst_of_record i hwf hwf' hstrat hlv hrec hrep hrules) fun q _ => ?_
  exact xLevel_le_of_visible_mono hpars fun k hk => xVisibleAt_subst hwf hwf' hlv hrec hrep hk

end Secrets


/-! ## `lem:inv_deduc_local`(1) at the two rules that only move recipes

`Coalesce` and `Imitate` apply a record and no unifier, so what `lem:term_preres` needs of them is
`lem:secrets` with `μ` the identity and `ρ` the record. The replay is the thesis' `M ▷_{Φ^𝒩,𝒞} t ⟹
Mρ ▷_{Φ'^𝒩',𝒞'} t`, and `xDedNorm_resolve` reduces it to one check at the constraint the rule
resolves: `Coalesce` sends its variable to the one of smaller arity, which asks for the **same
value**, and `Imitate` sends it to a public symbol over its fresh constraints, which ask for the
arguments.
-/

section PreShapes


/-- **And back**: an item of the list `Coalesce` builds is one of the old system's unless it is the
record itself. -/
theorem mem_of_mem_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {it : XItem S α ι}
    (hit : it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
    (hne : it ≠ XItem.solSo X₂ (Term.var X₁)) :
    it ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) := by
  simp only [List.mem_append, List.mem_cons] at hit ⊢
  tauto

/-- **An item of the list `Imitate` builds is one of the old system's**, unless it is one of the
fresh constraints or the record. -/
theorem mem_of_mem_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {it : XItem S α ι}
    (hit : it ∈ (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)
    (hne : ∀ i, it ≠ XItem.ded (Xs i) (ts i))
    (hne' : it ≠ XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) :
    it ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
  simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hit ⊢
  rcases hit with (h | h) | h | h
  · exact Or.inl h
  · obtain ⟨i, hi⟩ := h
    exact absurd hi.symm (hne i)
  · exact absurd h hne'
  · exact Or.inr (Or.inr h)

end PreShapes

section PreShapesDec

variable [DecidableEq (Sigma α)]

/-- **`Coalesce` keeps the number of parameters**: it publishes nothing and withdraws nothing. -/
theorem nPars_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ} :
    nPars (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      = nPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [nPars_substSo]
  simp [nPars, XItem.par]

/-- **`Imitate` keeps the number of parameters**: its block publishes nothing. -/
theorem nPars_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    nPars (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      = nPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hz : nPars (List.ofFn fun i => XItem.ded (Xs i) (ts i)) = 0 := by
    refine nPars_eq_zero_of_par_none fun jt hjt => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    rfl
  rw [nPars_substSo, nPars_append, nPars_append, hz,
    nPars_cons_of_par_none (it := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) rfl,
    nPars_append,
    nPars_cons_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl]
  omega

end PreShapesDec

section PreRulesDec

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`Coalesce`'s rules come from the system's own**, their recipes substituted and their values
untouched — hypothesis (4) of `lem:secrets` at a rule that applies no unifier. -/
theorem xRules_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) M u)
    (hnb : XNormBased R (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) u) :
    ∃ (M₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) M₀ u₀ ∧
        XNormBased R (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) u₀ ∧
        M = M₀.subst (oneSubst X₂ (Term.var X₁)) ∧
        u = Val.isubst (diag (Term.idSubst : Subst S α α)) u₀ := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_know_of_mem_xSubstSo hr
  refine ⟨M₀, u, mem_of_mem_coalesce hM₀ (by simp), hnb.mono (fun q hq => ?_), rfl,
    (isubst_diag_id u).symm⟩
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hq
  have hit' : it = XItem.norm q.2 := by cases it <;> simp_all [XItem.substSo]
  subst hit'
  exact mem_of_mem_coalesce hit (by simp)

/-- **And the same with the normality dropped.** This is what the third component asks for now that
`Secr` is read over the whole of `Φ`: every rule of the target is the image of a rule of the source,
whatever its value. The normality-based half above is still what the **fourth** component needs. -/
theorem xRuleImg_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) M u) :
    ∃ (M₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) M₀ u₀ ∧
        M = M₀.subst (oneSubst X₂ (Term.var X₁)) ∧
        u = Val.isubst (diag (Term.idSubst : Subst S α α)) u₀ := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_know_of_mem_xSubstSo hr
  exact ⟨M₀, u, mem_of_mem_coalesce hM₀ (by simp), rfl, (isubst_diag_id u).symm⟩

/-- **`Imitate`'s rules come from the system's own**, their recipes substituted and their values
untouched. -/
theorem xRules_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) M u)
    (hnb : XNormBased R (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) u) :
    ∃ (M₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M₀ u₀ ∧
        XNormBased R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) u₀ ∧
        M = M₀.subst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) ∧
        u = Val.isubst (diag (Term.idSubst : Subst S α α)) u₀ := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_know_of_mem_xSubstSo hr
  refine ⟨M₀, u, mem_of_mem_imitate hM₀ (fun i => by simp) (by simp),
    hnb.mono (fun q hq => ?_), rfl, (isubst_diag_id u).symm⟩
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hq
  have hit' : it = XItem.norm q.2 := by cases it <;> simp_all [XItem.substSo]
  subst hit'
  exact mem_of_mem_imitate hit (fun i => by simp) (by simp)

/-- **And the same with the normality dropped.** -/
theorem xRuleImg_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (υ : S.Srt) (M : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) M u) :
    ∃ (M₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M₀ u₀ ∧
        M = M₀.subst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) ∧
        u = Val.isubst (diag (Term.idSubst : Subst S α α)) u₀ := by
  obtain ⟨M₀, hM₀, rfl⟩ := mem_know_of_mem_xSubstSo hr
  exact ⟨M₀, u, mem_of_mem_imitate hM₀ (fun i => by simp) (by simp), rfl,
    (isubst_diag_id u).symm⟩

/-- **And `Coalesce` does not raise the fourth component**: its rules are the old ones with the
values untouched, so the pairs it reads are the old pairs. -/
theorem xNmatch_le_coalesce [Finite ι] (i : ι) (hR : R.Finite) {Γ₁ Γ₂ Γ₃ : XSystem S α ι}
    {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ} :
    xNmatch R (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) i
      ≤ xNmatch R (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) i := by
  refine xNmatch_le_of_rules (μ := Term.idSubst) hR fun υ M u hr hnb => ?_
  obtain ⟨M₀, u₀, hr₀, hnb₀, -, rfl⟩ := xRules_coalesce υ M u hr hnb
  exact ⟨M₀, u₀, hr₀, hnb₀, by simp⟩

/-- **Nor does `Imitate`.** -/
theorem xNmatch_le_imitate [Finite ι] (i : ι) (hR : R.Finite) {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} :
    xNmatch R (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) i
      ≤ xNmatch R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i := by
  refine xNmatch_le_of_rules (μ := Term.idSubst) hR fun υ M u hr hnb => ?_
  obtain ⟨M₀, u₀, hr₀, hnb₀, -, rfl⟩ := xRules_imitate υ M u hr hnb
  exact ⟨M₀, u₀, hr₀, hnb₀, by simp⟩

/-- **`Project`'s rules come from the system's own**, their recipes substituted by the record and
their values by the unifier. The *normality* side is where `lem:subst_phiN`'s second half comes in,
so this is the one of the three that is conditional on the first component not having moved — which
is where the thesis puts the `ℓ` and `nmatch` clauses of `lem:term_preres` too. -/
theorem xRules_project [Subsingleton ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hsub : xNarrSet R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) ''
        xNarrSet R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i)
    (heq : xNarr R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i)
    (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) N u)
    (hnb : XNormBased R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) u) :
    ∃ (N₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) N₀ u₀ ∧
        XNormBased R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) u₀ ∧
        N = N₀.subst (oneSubst X M) ∧ u = Val.isubst (diag μ) u₀ := by
  rcases List.mem_append.mp hr with h1 | h1
  · obtain ⟨u₀, hu₀, rfl⟩ := mem_know_of_mem_xSubstFo h1
    obtain ⟨N₀, hN₀, rfl⟩ := mem_know_of_mem_xSubstSo hu₀
    have hmem : XItem.know N₀ u₀ ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
      simp only [List.mem_append, List.mem_cons] at hN₀ ⊢
      rcases hN₀ with h | h | h
      · exact Or.inl h
      · exact absurd h (by simp)
      · exact Or.inr (Or.inr h)
    refine ⟨N₀, u₀, hmem, ?_, rfl, rfl⟩
    refine xNormBased_of_substFo_of_xNarr_eq i hsub heq ?_ hnb
    exact mem_xSt_of_mem_measVals hmem (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
  · obtain ⟨q, -, heq'⟩ := List.mem_map.mp h1
    exact absurd heq' (by simp)

/-- **And the same with the normality dropped** — which is the one place the simplification pays
twice: the normality half above is what made `Project`'s case conditional on the first component not
having moved, and the third component no longer asks for it. -/
theorem xRuleImg_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ)
    (hr : XRule (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) N u) :
    ∃ (N₀ : Term S α υ) (u₀ : Val S α ι υ),
      XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) N₀ u₀ ∧
        N = N₀.subst (oneSubst X M) ∧ u = Val.isubst (diag μ) u₀ := by
  rcases List.mem_append.mp hr with h1 | h1
  · obtain ⟨u₀, hu₀, rfl⟩ := mem_know_of_mem_xSubstFo h1
    obtain ⟨N₀, hN₀, rfl⟩ := mem_know_of_mem_xSubstSo hu₀
    have hmem : XItem.know N₀ u₀ ∈
        Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
      simp only [List.mem_append, List.mem_cons] at hN₀ ⊢
      rcases hN₀ with h | h | h
      · exact Or.inl h
      · exact absurd h (by simp)
      · exact Or.inr (Or.inr h)
    exact ⟨N₀, u₀, hmem, rfl, rfl⟩
  · obtain ⟨q, -, heq'⟩ := List.mem_map.mp h1
    exact absurd heq' (by simp)

/-- **`Project` keeps the number of parameters**: neither the record nor the unifier publishes
anything. -/
theorem nPars_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} :
    nPars (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)
      = nPars (Γ₁ ++ XItem.ded X v :: Γ₂) := by
  have hz : nPars (xRecordsFo (ι := ι) xs μ) = 0 :=
    nPars_eq_zero_of_par_none par_eq_none_of_mem_records
  rw [nPars_append, hz, nPars_substFo, nPars_substSo, nPars_append, nPars_append,
    nPars_cons_of_par_none (it := XItem.solSo (ι := ι) X M) rfl,
    nPars_cons_of_par_none (it := XItem.ded X v) rfl]
  omega

/-- **And `Project` does not raise the fourth component** either, under the same condition. -/
theorem xNmatch_le_project [Finite ι] [Subsingleton ι] (i : ι) (hR : R.Finite)
    {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hsub : xNarrSet R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) ''
        xNarrSet R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i)
    (heq : xNarr R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i) :
    xNmatch R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) i
      ≤ xNmatch R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) i := by
  refine xNmatch_le_of_rules (μ := μ) hR fun υ N u hr hnb => ?_
  obtain ⟨N₀, u₀, hr₀, hnb₀, -, rfl⟩ := xRules_project i hsub heq υ N u hr hnb
  exact ⟨N₀, u₀, hr₀, hnb₀, rfl⟩

end PreRulesDec

section PreReplay

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}







/-- **`Coalesce` does not raise the third component**, which is `lem:term_preres`' one non-obvious
conclusion for it: "Le seul cas non évident pour ce qui concerne les règles `Imitate` et `Coalesce`
est la propriété `ℓ(Σ) ≥ ℓ(Σ')`: celle-ci découle du lemme `lem:comp_ell`"
(procedure.tex:6657–6661). -/
theorem xLevelSum_le_coalesce [Subsingleton ι] (i : ι)
    {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)))
    (hwf' : XSysWF (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    xLevelSum R (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      ≤ xLevelSum R (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  have hlv := xLevelsOk_coalesce hwf
  have hrec : XRecordOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      (oneSubst X₂ (Term.var X₁)) := by
    have h := xRecordOk_coalesce (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) (X₁ := X₁) (X₂ := X₂)
      (t := t) (by simpa using hwf) (by simpa using hlv)
    simpa using h
  refine xLevelSum_le_of_record (μ := Term.idSubst) i hwf hwf' hstrat hlv hrec
    (fun M u hd => ?_) xRuleImg_coalesce (le_of_eq nPars_coalesce)
  rw [isubst_diag_id]
  exact xDedNorm_coalesce hwf hd




/-- **`Imitate` does not raise the third component** either. -/
theorem xLevelSum_le_imitate [Subsingleton ι] (i₀ : ι)
    {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hpub : Kinds.Pub f)
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    xLevelSum R (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        ((Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      ≤ xLevelSum R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hlv := xLevelsOk_imitate hwf hXs
  refine xLevelSum_le_of_record (μ := Term.idSubst) i₀ hwf hwf' hstrat hlv
    (xRecordOk_imitate hwf hXs hlv) (fun M u hd => ?_) xRuleImg_imitate (le_of_eq nPars_imitate)
  rw [isubst_diag_id]
  exact xDedNorm_imitate hf hpub hwf hd



/-- **`Project` does not raise the third component** once the first has not moved, which is the
condition `lem:term_preres` puts its `ℓ` clause under. -/
theorem xLevelSum_le_project [Subsingleton ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hok : XNpsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hleg : XRecipeOpen Γ₁ M)
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) fun j => Term.app f hf fun i => ts i j) :
    xLevelSum R (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hlv := xLevelsOk_project (μ := μ) (M := M) (xs := xs) hwf
  exact xLevelSum_le_of_record i hwf hwf' hstrat hlv (xRecordOk_project hwf hwf' hleg hlv)
    (fun N u hd => xDedNorm_project hf hwf hok hrule hX hunif hd)
    xRuleImg_project (le_of_eq nPars_project)


end PreReplay

/-! ## What a rule that inserts a **rule-free** block does to the third component

Both `Context` rules insert a block and unify; `Context-2`'s block holds constraints, normality
conditions and an equation, and `Context-1`'s holds one environment rule besides. The rule-free case
is the one `lem:secrets` applies to on the nose: every rule of the new system is an old rule
substituted, which is `lem:subst_phiN`'s hypothesis (4), and the block's own items only *add* facts
and normality conditions. `Context-1` then reduces to it by `xLevelSum_le_of_rule_node`, which is
exactly the thesis' detour through `Σ₁'` (procedure.tex:7065–7108).
-/

section Block

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **A rule-free block publishes nothing and keeps the parameter count.** -/
theorem nPars_block {Γ₁ Γ₂ B : XSystem S α ι} (hpar : ∀ jt ∈ B, XItem.par jt = none) :
    nPars (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) = nPars (Γ₁ ++ Γ₂) := by
  have hz : nPars (xRecordsFo (ι := ι) xs μ) = 0 :=
    nPars_eq_zero_of_par_none par_eq_none_of_mem_records
  rw [nPars_append, hz, nPars_substFo, nPars_append, nPars_append,
    nPars_eq_zero_of_par_none hpar, nPars_append]
  omega

/-- The system a block with one environment rule in it leaves, cut at that rule. -/
theorem substFo_block_cut {Γ₁ Γ₂ B₁ B₂ : XSystem S α ι} (it : XItem S α ι) :
    xSubstFo μ (Γ₁ ++ (B₁ ++ it :: B₂) ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ
      = xSubstFo μ (Γ₁ ++ B₁) ++ XItem.substFo μ it ::
          (xSubstFo μ (B₂ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) := by
  simp [xSubstFo]

/-- And the same system with that rule removed. -/
theorem substFo_block_cut' {Γ₁ Γ₂ B₁ B₂ : XSystem S α ι} :
    xSubstFo μ (Γ₁ ++ B₁) ++ (xSubstFo μ (B₂ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      = xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ := by
  simp [xSubstFo]

/-- **And it stays well formed when the rule is removed** — the thesis' `Σ₁'`
(procedure.tex:7079–7083), which the third component's detour is read at. A `know` item introduces,
covers and offers nothing, so deleting it is safe (`xSysWF_replace` with the empty block). -/
theorem xSysWF_block_cut [Kinds S] [DecidableEq (Sigma α)] {Γ₁ Γ₂ B₁ B₂ : XSystem S α ι}
    {τ' : S.Srt} {M' : Term S α τ'} {v : Val S α ι τ'}
    (h : XSysWF (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂)
      ++ xRecordsFo xs μ)) :
    XSysWF (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) := by
  rw [substFo_block_cut (XItem.know M' v)] at h
  rw [← substFo_block_cut']
  have hrep := xSysWF_replace (Δ := ([] : XSystem S α ι)) (F := ∅) h ?_ ?_
    (fun p hp => absurd hp (Set.notMem_empty p)) ?_ ?_
  · simpa using hrep
  · intro Δ₁ jt Δ₂ hD
    exact absurd hD.symm (by simp)
  · simp
  · simp [XItem.substFo, XItem.covered]
  · simp [xPars, xDed, XItem.substFo, XItem.par, XItem.dedVar]

/-- **And its narrowable terms are the same**, as soon as the rule's own value carries none —
which at `Context-1` is the thesis' sentence about `r` (procedure.tex:7085–7093): the rule's value
is a strict subterm of one of the `lᵢ`, hence of one of the block's own normality conditions, or
closed and reduced. With this, the first component reads the same at `Σ₁` and at `Σ₁'`, which is the
last thing the third component's detour needs. -/
theorem xNarrSet_block_cut [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ₁ Γ₂ B₁ B₂ : XSystem S α ι} {τ' : S.Srt} {M' : Term S α τ'} {v : Val S α ι τ'}
    {i : ι}
    (hv : ∀ w ∈ ((v i).subst μ).subterms,
      w ∈ xStNorm (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂)
        ++ xRecordsFo xs μ) i ∨ ClosedRed R w) :
    xNarrSet R (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂)
        ++ xRecordsFo xs μ) i
      = xNarrSet R (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) i := by
  have hnorms : xNormVals (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂)
      ++ xRecordsFo xs μ)
      = xNormVals (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) := by
    rw [substFo_block_cut (XItem.know M' v), ← substFo_block_cut' (B₁ := B₁) (B₂ := B₂)
      (Γ₁ := Γ₁) (Γ₂ := Γ₂)]
    exact xNormVals_insert_of_ne fun q => by simp [XItem.substFo]
  have hstn : xStNorm (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂)
      ++ xRecordsFo xs μ) i
      = xStNorm (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) i := by
    rw [xStNorm, xStNorm, hnorms]
  refine Set.Subset.antisymm (fun q hq => ?_) fun q hq => ?_
  · refine ⟨?_, fun hc => hq.2.1 (by rw [hstn]; exact hc), hq.2.2⟩
    -- the terms the cut loses are the rule's value's, and those are not narrowable
    obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq.1
    rw [substFo_block_cut (XItem.know M' v), List.flatMap_append, List.flatMap_cons] at hw
    rcases List.mem_append.mp hw with hc | hc
    · refine Set.mem_biUnion ?_ hqw
      rw [← substFo_block_cut' (B₁ := B₁) (B₂ := B₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂), List.flatMap_append]
      exact List.mem_append_left _ hc
    · rcases List.mem_append.mp hc with hd | hd
      · -- the rule's own value
        obtain rfl : w = (⟨τ', Val.isubst (diag μ) v⟩ : XVal S α ι) := by
          simpa [XItem.substFo, XItem.measVals] using hd
        simp only [isubst_diag_apply] at hqw
        rcases hv q hqw with hc' | hc'
        · exact absurd hc' hq.2.1
        · exact absurd hc' hq.2.2
      · refine Set.mem_biUnion ?_ hqw
        rw [← substFo_block_cut' (B₁ := B₁) (B₂ := B₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂), List.flatMap_append]
        exact List.mem_append_right _ hd
  · refine ⟨?_, fun hc => hq.2.1 (by rw [← hstn]; exact hc), hq.2.2⟩
    obtain ⟨w, hw, hqw⟩ := Set.mem_iUnion₂.mp hq.1
    refine Set.mem_biUnion ?_ hqw
    rw [← substFo_block_cut' (B₁ := B₁) (B₂ := B₂) (Γ₁ := Γ₁) (Γ₂ := Γ₂),
      List.flatMap_append] at hw
    rw [substFo_block_cut (XItem.know M' v), List.flatMap_append, List.flatMap_cons]
    rcases List.mem_append.mp hw with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_append_right _ hc)

/-- **So `Context-1`'s detour reads the first component the same** — the last of the three
hypotheses its third component needs at `Σ₁'`. The rule's value is a strict subterm of one of the
`lᵢ`, hence of one of the block's own normality conditions, so it carries no narrowable term and
cutting the block at it changes nothing. -/
theorem xNarr_blockFree_of_context₁ [Finite ι] [Kinds S] [DecidableEq (Sigma α)]
    {R : Rules S α} {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α)
    {r : Term S α τ₀} {i : ι}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩)) :
    xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
        [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
        ++ xRecordsFo xs μ) i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i := by
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₁ (ι := ι) Ys rcp rcp' r :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  have hcut : d.block₁ (ι := ι) Ys rcp rcp' r
      = (d.constraints Ys ++ d.norms) ++ XItem.know (d.ctx.subst rcp') (fun _ : ι => r) ::
        [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] := by
    rfl
  have hfree : (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] : XSystem S α ι)
      = (d.constraints Ys ++ d.norms) ++
        [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')] := rfl
  rw [hcut, hfree, xNarr, xNarr]
  refine congrArg Set.ncard (xNarrSet_block_cut (R := R) fun w hw => ?_).symm
  rw [← hcut]
  obtain ⟨p', hp', hrsub, -⟩ := hr
  refine Or.inl ?_
  have hsub : (⟨τ₀, r.subst μ⟩ : STerm S α) ∈ ((p'.2).subst μ).subterms :=
    mem_subterms_subst_of_mem μ hrsub
  refine mem_xStNorm_of_mem_subterms (mem_xStNorm_of_mem_ls hp' hB)
    (Term.subterms_subset hsub ?_)
  simpa using hw

/-- **The rules of the system a rule-free block leaves are the old ones, substituted.** -/
theorem mem_know_of_mem_block {Γ₁ Γ₂ B : XSystem S α ι}
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRule (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) M t) :
    ∃ t₀ : Val S α ι τ, XRule (Γ₁ ++ Γ₂) M t₀ ∧ t = Val.isubst (diag μ) t₀ := by
  rcases List.mem_append.mp h with h1 | h1
  · obtain ⟨t₀, ht₀, rfl⟩ := mem_know_of_mem_xSubstFo h1
    refine ⟨t₀, ?_, rfl⟩
    rcases List.mem_append.mp ht₀ with h2 | h2
    · rcases List.mem_append.mp h2 with h3 | h3
      · exact List.mem_append_left _ h3
      · exact absurd h3 (hB _ _ _)
    · exact List.mem_append_right _ h2
  · obtain ⟨p, -, heq⟩ := List.mem_map.mp h1
    exact absurd heq (by simp)

/-- **And a rule of a `Context-1` step's target is an old rule, substituted, or the one the step
adds** — the block's only `know`. This is the exclusion `lem:term_princ`'s fourth component needs at
that rule, and it needs nothing of the unifier: the old part of the target is the old system's items
substituted, whatever the unifier does to them. -/
theorem mem_know_of_mem_block₁ [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {r : Term S α τ₀} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XRule (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) M t) :
    (∃ t₀ : Val S α ι τ, XRule (Γ₁ ++ Γ₂) M t₀ ∧ t = Val.isubst (diag μ) t₀) ∨
      XItem.know M t
        = XItem.substFo μ (XItem.know (d.ctx.subst rcp') (fun _ : ι => r)) := by
  rcases List.mem_append.mp h with h1 | h1
  · obtain ⟨t₀, ht₀, rfl⟩ := mem_know_of_mem_xSubstFo h1
    rcases List.mem_append.mp ht₀ with h2 | h2
    · rcases List.mem_append.mp h2 with h3 | h3
      · exact Or.inl ⟨t₀, List.mem_append_left _ h3, rfl⟩
      · simp only [Decomp.block₁] at h3
        rcases List.mem_append.mp h3 with h4 | h4
        · rcases List.mem_append.mp h4 with h5 | h5
          · rw [Decomp.constraints] at h5
            obtain ⟨q, -, heq⟩ := List.mem_map.mp h5
            exact absurd heq (by simp)
          · rw [Decomp.norms] at h5
            obtain ⟨q, -, heq⟩ := List.mem_map.mp h5
            exact absurd heq (by simp)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
          rcases h4 with heq | heq
          · exact Or.inr (by simpa [XItem.substFo] using congrArg (XItem.substFo μ) heq)
          · exact absurd heq (by simp)
    · exact Or.inl ⟨t₀, List.mem_append_right _ h2, rfl⟩
  · obtain ⟨p, -, heq⟩ := List.mem_map.mp h1
    exact absurd heq (by simp)

/-- **And the normality conditions grow.** -/
theorem valImg_xNormVals_block {Γ₁ Γ₂ B : XSystem S α ι} :
    valImg μ (xNormVals (Γ₁ ++ Γ₂))
      ⊆ xNormVals (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ) := by
  rintro q ⟨p, hp, rfl⟩
  rw [mem_xNormVals] at hp
  refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm p.2, ?_, rfl⟩)
  rcases List.mem_append.mp hp with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

end Block

section BlockRules

variable [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **Hypothesis (4) of `lem:subst_phiN` at a rule-free block step**: every rule of what the step
leaves is an old rule substituted. Both the third and the fourth component read it, so it is stated
once. -/
theorem exists_xRule_of_block (i : ι) {Γ₁ Γ₂ B : XSystem S α ι}
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hr : XRule (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) M t)
    (hnb : XNormBased R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) t) :
    ∃ t₀ : Val S α ι τ, XRule (Γ₁ ++ Γ₂) M t₀ ∧ XNormBased R (Γ₁ ++ Γ₂) t₀ ∧
      t = Val.isubst (diag μ) t₀ := by
  obtain ⟨t₀, hr₀, rfl⟩ := mem_know_of_mem_block hB hr
  refine ⟨t₀, hr₀, xNormBased_of_substFo_of_xNarr_eq i hsub heq ?_ hnb, rfl⟩
  exact mem_xSt_of_mem_measVals hr₀ (by rw [XItem.measVals]; exact List.mem_singleton_self _) i

omit [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **And the same with the normality dropped**, which is all the third component asks for. -/
theorem exists_xRuleImg_of_block {Γ₁ Γ₂ B : XSystem S α ι}
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B)
    {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hr : XRule (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) M t) :
    ∃ t₀ : Val S α ι τ, XRule (Γ₁ ++ Γ₂) M t₀ ∧ t = Val.isubst (diag μ) t₀ :=
  mem_know_of_mem_block hB hr

/-- **And so the fourth component does not rise at such a step**, the pairs being read through the
same inclusion (`xNmatch_le_of_rules`). -/
theorem xNmatch_le_of_block (i : ι) (hR : R.Finite) {Γ₁ Γ₂ B : XSystem S α ι}
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i) :
    xNmatch R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) i ≤ xNmatch R (Γ₁ ++ Γ₂) i := by
  have : Finite ι := Finite.of_subsingleton
  refine xNmatch_le_of_rules (μ := μ) hR fun τ M t hr hnb => ?_
  obtain ⟨t₀, hr₀, hnb₀, rfl⟩ := exists_xRule_of_block i hB hsub heq hr hnb
  exact ⟨M, t₀, hr₀, hnb₀, isubst_diag_apply μ t₀ i⟩

end BlockRules

section BlockLevel

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}
  {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The third component at a rule that inserts a rule-free block and unifies.** -/
theorem xLevelSum_le_of_block (i : ι) {Γ₁ Γ₂ B : XSystem S α ι}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hpar : ∀ jt ∈ B, XItem.par jt = none)
    (hfr : ∀ jt ∈ B, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) ≤ xLevelSum R (Γ₁ ++ Γ₂) := by
  have hmem : ∀ it ∈ Γ₁ ++ Γ₂,
      XItem.substFo μ it ∈ xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ := by
    intro it hit
    refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
    rcases List.mem_append.mp hit with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  have hlv : XLevelsOk (Γ₁ ++ Γ₂) (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) :=
    xLevelsOk_block hpar hfr
  refine xLevelSum_le_of_record (μ := μ) i hwf hwf' hstrat hlv (xRecordOk_idSubst hwf hlv)
    (fun N u hd => ?_) (fun υ N u hr => ?_) (le_of_eq (nPars_block hpar))
  · refine xDedNorm_subst_of_items (ρ := Term.idSubst) valImg_xNormVals_block
      (fun M t hm => ?_) (fun X t hm => ?_) hd
    · rw [Term.subst_id]
      exact hmem _ hm
    · exact XDed.fact (Or.inl ⟨X, by rw [Term.subst_id], hmem _ hm⟩)
  · obtain ⟨u₀, hr₀, rfl⟩ := exists_xRuleImg_of_block hB hr
    exact ⟨N, u₀, hr₀, (Term.subst_id N).symm, rfl⟩

/-- **The fourth component at a `Context` block with no environment rule in it.** For `Context-2`
that is the block itself; for `Context-1` it is the block cut at the rule it adds, and there the
bound genuinely needs the rule gone — unlike the third component, which the rule leaves alone. That
asymmetry is why the thesis' `Context-1` case reads `nmatch` only after the `Discard`. -/
theorem xNmatch_le_of_blockFree (i : ι) (hR : R.Finite) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} (Ys : (q : Sigma (Hole S α)) → α q.1)
    (Zs : List (Sigma α)) {υ : S.Srt} (A B : Term S α υ)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
          [XItem.eqn Zs A B]) ++ Γ₂) ++ xRecordsFo xs μ) i)
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
        [XItem.eqn Zs A B]) ++ Γ₂) ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i) :
    xNmatch R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
        [XItem.eqn Zs A B]) ++ Γ₂) ++ xRecordsFo xs μ) i ≤ xNmatch R (Γ₁ ++ Γ₂) i :=
  xNmatch_le_of_block i hR (fun _ N u => not_know_mem_blockFree d N u)
    (xNarrSet_subset_of_blockFree d Ys _ _ _ hsupp) heq

/-- `Context-2`'s block is that shape. -/
theorem xNmatch_le_context₂ (i : ι) (hR : R.Finite) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι} (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i)
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ Γ₂) i) :
    xNmatch R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      ≤ xNmatch R (Γ₁ ++ Γ₂) i :=
  xNmatch_le_of_blockFree i hR d Ys _ _ _ hsupp heq

/-- **`Context-2` does not raise the third component** once the first has not moved: its block holds
no environment rule, so every rule of what it leaves is an old rule substituted — which is
`lem:subst_phiN`'s hypothesis (4) — and `lem:secrets` applies with the record the identity. -/
theorem xLevelSum_le_context₂ (i : ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂)) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ Γ₂) :=
  xLevelSum_le_of_block i hwf hwf' hstrat (par_eq_none_of_mem_block₂ d)
    (fun jt hjt p hp => by
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hp
      exact hYnew q hq)
    (fun υ N u => not_know_mem_block₂ d N u)

/-- **`Context-2`'s branch data**: in the branch where the first *and* the fourth components have
not moved, each `tᵢ` is an instance of `lᵢ` — the sentence the convention is conditional on, got
from the two components together, which is the only place it can come from. -/
theorem exists_matcher_context₂ (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ Γ₂) i)
    (hnm : xNmatch R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNmatch R (Γ₁ ++ Γ₂) i) :
    ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i := by
  have : Finite ι := Finite.of_subsingleton
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₂ Ys rcp ctx' :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  have hsub := xNarrSet_subset_of_context₂ (R := R) d Ys rcp ctx' hsupp
  intro q hq
  refine exists_matcher_of_nmatch_eq i hR (fun υ M v hr hnb => ?_) hnm (hrules q hq)
    (xNormBased_of_mem_ls i hB hsub heq hrules hunif hq)
    ⟨⟨τ₀, l, r⟩, hRmem, d.isProperSubterm_of_mem_pars hproper
      (List.mem_append_left _ (List.mem_append_left _ hq))⟩
    ⟨μ, (subst_val_eq_of_mem_ls hunif hq).symm⟩
  obtain ⟨v₀, hr₀, hnb₀, rfl⟩ :=
    exists_xRule_of_block i (fun _ N u => not_know_mem_block₂ d N u) hsub heq hr hnb
  exact ⟨M, v₀, hr₀, hnb₀, isubst_diag_apply μ v₀ i⟩

/-- **`Context-2`'s branch data with the step's rule taken from the closure**, which is the form
finding 144's decoupling needs: the step has a fresh copy of a rule of `ℛ` while the fourth
component is counted at `ℛ` itself. The proof is the one above with the closure variant of the
matcher in its place; everything else about the branch is read off the block and the system. -/
theorem exists_matcher_context₂_renClosureInj (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (heq : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ Γ₂) i)
    (hnm : xNmatch R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNmatch R (Γ₁ ++ Γ₂) i) :
    ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i := by
  have : Finite ι := Finite.of_subsingleton
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₂ Ys rcp ctx' :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  have hsub := xNarrSet_subset_of_context₂ (R := R) d Ys rcp ctx' hsupp
  intro q hq
  refine exists_matcher_of_nmatch_eq_renClosureInj i hR (fun υ M v hr hnb => ?_) hnm (hrules q hq)
    (xNormBased_of_mem_ls i hB hsub heq hrules hunif hq)
    ⟨⟨τ₀, l, r⟩, hRmem, d.isProperSubterm_of_mem_pars hproper
      (List.mem_append_left _ (List.mem_append_left _ hq))⟩
    ⟨μ, (subst_val_eq_of_mem_ls hunif hq).symm⟩
  obtain ⟨v₀, hr₀, hnb₀, rfl⟩ :=
    exists_xRule_of_block i (fun _ N u => not_know_mem_block₂ d N u) hsub heq hr hnb
  exact ⟨M, v₀, hr₀, hnb₀, isubst_diag_apply μ v₀ i⟩

/-- **`Context-2`'s five main components with the step's rule taken from the closure**, the
components themselves still counted at `ℛ`. The rule's membership is used for one thing here, the
branch data, so this is the proof below at that lemma's closure variant. -/
theorem xTermMain_context₂_renClosureInj (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂))
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    XTermMain R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  refine ⟨xNarr_le_of_context₂ d Ys rcp ctx' hsupp, cCount_context₂ d Ys rcp ctx' μ xs,
    fun _ => xLevelSum_le_context₂ i d hwf hwf' hstrat hYnew,
    fun heq => xNmatch_le_context₂ i hR d Ys rcp ctx' hsupp heq, fun heq hnm => ?_⟩
  rcases hsuppl (exists_matcher_context₂_renClosureInj i hR d hproper hRmem
      hsupp hrules hunif heq hnm) with hs | hlt
  · exact xNres_le_context₂ d (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif
  · exact le_of_lt hlt


/-- **`Context-2`'s five**, bundled as the step side of its case of `lem:term_princ`: the first two
outright, the third and fourth once the first has not moved, and the fifth once the **fourth** has
not moved either — which is where the thesis takes the convention the fifth rests on, so what the
bound asks for here is that convention and nothing stronger: in the branch where the fourth
component is equal, the unifier's support lies in `var(l₁,…,lₙ)`. -/
theorem xTermMain_context₂ (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀}
    (d : Decomp l) (hproper : d.Proper) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂))
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2)) :
    XTermMain R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  refine ⟨xNarr_le_of_context₂ d Ys rcp ctx' hsupp, cCount_context₂ d Ys rcp ctx' μ xs,
    fun _ => xLevelSum_le_context₂ i d hwf hwf' hstrat hYnew,
    fun heq => xNmatch_le_context₂ i hR d Ys rcp ctx' hsupp heq, fun heq hnm => ?_⟩
  rcases hsuppl (exists_matcher_context₂ i hR d hproper hRmem hsupp hrules hunif heq hnm)
    with hs | hlt
  · exact xNres_le_context₂ d (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif
  · exact le_of_lt hlt

end BlockLevel

/-! ## `Relate`'s third and fourth components

`Relate` appends a constraint, an equation and a normality condition, and applies no unifier — so it
is a rule-free block step at `μ = id`, and the two bounds the `Context` rules get from the block
lemmas it gets from the same ones. The thesis reads these two off "clairement"
(procedure.tex:6982–6996), with `Σ₁` written *without* the normality condition the rule adds: with
it, the rule `M₀ ▷ t₀` may **enter** `Φ^𝒩`, and then `Nmatch` and the secrets can grow. What rules
that out is the hypothesis both bounds already carry — that the first component has not moved —
because a value that enters `Φ^𝒩` here does so by entering `st(𝒩)`, and it leaves `Narr` as it does.
-/

section RelateNmatch

variable [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **The fourth component at `Relate`**, once the first has not moved. -/
theorem xNmatch_le_relate (i : ι) (hR : R.Finite) {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (heq : xNarr R (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]) i = xNarr R Γ i) :
    xNmatch R (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]) i ≤ xNmatch R Γ i := by
  have hnil : Γ ++ ([] : XSystem S α ι) = Γ := List.append_nil Γ
  have hsub : xNarrSet R (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst (Term.idSubst : Subst S α α)⟩ : STerm S α)) ''
        xNarrSet R Γ i := fun q hq => ⟨q, xNarrSet_subset_relate hrule i hq, by simp⟩
  have h := xNmatch_le_of_block (R := R) (μ := Term.idSubst) (xs := ([] : List (Sigma α)))
    (Γ₁ := Γ) (Γ₂ := []) (B := [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) i hR
    (fun υ N u => by simp)
    (by rw [relate_eq_block, hnil]; exact hsub)
    (by rw [relate_eq_block, hnil]; exact heq)
  rwa [relate_eq_block, hnil] at h

end RelateNmatch

section RelateLevel

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **And the third**, by the same reading. -/
theorem xLevelSum_le_relate (i : ι) {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hstrat : XStrat Γ) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    xLevelSum R (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]) ≤ xLevelSum R Γ := by
  have hnil : Γ ++ ([] : XSystem S α ι) = Γ := List.append_nil Γ
  have hpar : ∀ jt ∈ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀],
      XItem.par jt = none := by
    intro jt hjt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
    rcases hjt with rfl | rfl | rfl <;> rfl
  have hfr : ∀ jt ∈ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀],
      ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed Γ := by
    intro jt hjt p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
    rcases hjt with rfl | rfl | rfl
    · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.dedVar] using hp.symm
      exact fun hc => hX₀ (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ hc)))
    · exact absurd hp (by simp [XItem.dedVar])
    · exact absurd hp (by simp [XItem.dedVar])
  have h := xLevelSum_le_of_block (R := R) (μ := Term.idSubst) (xs := ([] : List (Sigma α)))
    (Γ₁ := Γ) (Γ₂ := []) (B := [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) i
    (by rw [hnil]; exact hwf) (by rw [relate_eq_block]; exact hwf')
    (by rw [hnil]; exact hstrat) hpar (by rw [hnil]; exact hfr) (fun υ N u => by simp)
  rwa [relate_eq_block, hnil] at h

end RelateLevel



/-! ## `lem:term_preres`: the six conclusions of one pre-resolution step

`lem:term_preres` (procedure.tex:6633–6690) lists six conclusions, four unconditional and two under
"si `narr(Σ)=narr(Σ')`". `XTermPreStep` bundles them, and `xTermPreStep_of_xStep` proves the bundle
for one step of `Coalesce`, `Imitate` or `Project` — the three rules the lemma is about, `Fail`
producing no system.

The hypotheses are the invariants §4.3 maintains along a derivation: well-formedness of both
systems, stratification and `prop:inv_calN` of the first, and §4.1's convention on the unifier. The
thesis has all of them from "`Σ` accessible".
-/

section TermPreresDef

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The six conclusions of `lem:term_preres`, for one step.** -/
structure XTermPreStep (R : Rules S α) (i : ι) (Γ Δ : XSystem S α ι) : Prop where
  /-- The four read off the system's own terms. -/
  pre : XTermPre R i Γ Δ
  /-- `ℓ(Σ') ≤ ℓ(Σ)`, unconditionally: with `Secr` read over `Φ`, each of the four priority rules
  bounds the third component with no hypothesis on the first (`xLevelSum_le_coalesce`,
  `xLevelSum_le_imitate`, `xLevelSum_le_project`, `xLevelSum_le_discard`). -/
  level : xLevelSum R Δ ≤ xLevelSum R Γ
  /-- `nmatch(Σ') ≤ nmatch(Σ)`, under the same condition. -/
  nmatch : xNarr R Δ i = xNarr R Γ i → xNmatch R Δ i ≤ xNmatch R Γ i

theorem XTermPreStep.rfl' [Finite ι] (R : Rules S α) (i : ι) (Γ : XSystem S α ι) :
    XTermPreStep R i Γ Γ :=
  ⟨XTermPre.rfl' R i Γ, le_rfl, fun _ => le_rfl⟩

/-- **A priority step's bundle is one of these**, forgetting the count of terms. -/
theorem XTermPreStep.toMain {i : ι} {Γ Δ : XSystem S α ι} (h : XTermPreStep R i Γ Δ) :
    XTermMain R i Γ Δ :=
  ⟨h.pre.narr, h.pre.c, fun _ => h.level, h.nmatch, fun _ _ => h.pre.nres⟩


/-- **And the six compose along a derivation.** The conditional pair composes because the first
component never rises: if it has not moved from one end to the other, it has not moved at any
step — which is exactly how the thesis reduces the lemma to "une seule étape de règle". -/
theorem XTermPreStep.trans [Finite ι] {i : ι} {Γ Δ Θ : XSystem S α ι}
    (h₁ : XTermPreStep R i Γ Δ) (h₂ : XTermPreStep R i Δ Θ) : XTermPreStep R i Γ Θ := by
  have hmid : xNarr R Θ i = xNarr R Γ i →
      xNarr R Δ i = xNarr R Γ i ∧ xNarr R Θ i = xNarr R Δ i := by
    intro heq
    have h1 := h₁.pre.narr
    have h2 := h₂.pre.narr
    omega
  refine ⟨h₁.pre.trans h₂.pre, le_trans h₂.level h₁.level, fun heq => ?_⟩
  exact le_trans (h₂.nmatch (hmid heq).2) (h₁.nmatch (hmid heq).1)

/-- **`prop:inv_calN` along a priority step**, and along a run of them. -/
theorem xNpsOk_of_prioStep {Γ Δ : XSystem S α ι} (hok : XNpsOk Γ) (hstep : XPrioStep Γ Δ) :
    XNpsOk Δ := by
  cases hstep with
  | pre h => exact xNpsOk_of_step h hok
  | discard hdedN hN hprec => exact xNpsOk_discard hok

theorem xNpsOk_of_prioStar {Γ Γ' : XSystem S α ι} (hok : XNpsOk Γ) (hrun : XPrioStar Γ Γ') :
    XNpsOk Γ' := by
  induction hrun with
  | refl => exact hok
  | tail _ hstep ih => exact xNpsOk_of_prioStep ih hstep

/-- **And so along a run of pre-resolution rules**, which is one of those. -/
theorem xNpsOk_of_preStar {Γ Γ' : XSystem S α ι} (hok : XNpsOk Γ) (hrun : XPreStar Γ Γ') :
    XNpsOk Γ' := xNpsOk_of_prioStar hok hrun.toPrioStar

end TermPreresDef

section TermPreres

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

theorem xTermPreStep_of_xStep (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι}
    (hwf : XSysWF Γ) (hwf' : XSysWF Δ) (hstrat : XStrat Γ) (hok : XNpsOk Γ)
    (hstep : XStep Γ (some Δ)) : XTermPreStep R i Γ Δ := by
  have : Finite ι := Finite.of_subsingleton
  refine ⟨xTermPre_of_xStep hstep, ?_, ?_⟩
  · cases hstep with
    | coalesce hne => exact xLevelSum_le_coalesce i hwf hwf' hstrat
    | imitate hf hpub Xs ts hXs hXsnd =>
      exact xLevelSum_le_imitate i hwf hwf' hstrat hpub hXs
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
        hxsfresh hμimg hμvars hmgu =>
      exact xLevelSum_le_project i hf hwf hwf' hstrat hok hleg hrule hX hunif
  · cases hstep with
    | coalesce hne => exact fun _ => xNmatch_le_coalesce i hR
    | imitate hf hpub Xs ts hXs hXsnd => exact fun _ => xNmatch_le_imitate i hR
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
        hxsfresh hμimg hμvars hmgu =>
      exact fun heq => xNmatch_le_project i hR
        (xNarrSet_subset_project (xMguClosed_of_project hrule hmgu)) heq


/-- **`lem:term_preres`** (procedure.tex:6633–6690): all six conclusions, for a derivation by
pre-resolution rules. The thesis reduces it to one step — "Il suffit de montrer la propriété pour
une seule étape de règle" — and that is what `XTermPreStep.trans` does, the conditional pair
composing because the first component never rises.

The invariants travel by themselves (`xSysWF_of_preStar`, `xStrat_of_preStar`, `xNpsOk_of_preStar`);
what has to be supplied at each step is §4.1's convention on that step's unifier, which is
`XMguClosed`. -/
theorem xTermPreStep_of_preStar (i : ι) (hR : R.Finite) {Γ Γ' : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hok : XNpsOk Γ)
    (hrun : XPreStar Γ Γ') : XTermPreStep R i Γ Γ' := by
  have : Finite ι := Finite.of_subsingleton
  induction hrun with
  | refl => exact XTermPreStep.rfl' R i Γ
  | @tail Δ Θ hrun hstep ih =>
    have hwfΔ := xSysWF_of_preStar hwf hrun
    exact ih.trans (xTermPreStep_of_xStep i hR hwfΔ (xSysWF_of_step hwfΔ hstep)
      (xStrat_of_preStar hwf hstrat hrun) (xNpsOk_of_preStar hok hrun) hstep)

end TermPreres


/-! ## `lem:secrets` in the other case: a replay that lowers the recipe

Hypothesis (3b) of `lem:secrets` (procedure.tex:6376–6380) is the one `Discard` satisfies: the
system substitutes nothing (`𝒞' = 𝒞`, `σ' = σ`) but a derivation replays with its recipe
**lowered** — `M ⪰ N ▷_{Φ'^𝒩',𝒞'} t` — which is clause (3) of `lem:inv_deduc_local`, the rule
having turned a rule of `Φ` into an equation after checking that some `N ⪯ M` already derived its
value.

Two things get simpler and one gets weaker. The substitution being the identity, the **transport
branch vanishes**: a node of `t₁` is a node of `t₁`, so there is nothing for the induction to do and
property (P) needs no well-founded recursion at all. The endgame's `(ii)` step needs no minimality
either — `𝒞 = 𝒞'` settles it outright. What is weaker is clause (a): the decomposition is read at
`N₀ ⪯ M₀`, so the recipe it hands back is only `⪯ M₀`, which is (P) and not (P′). That is exactly
the distinction the thesis draws between its two hypotheses.
-/

section LevelsCongr

variable [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **The two arity numbers read in a system whose levels have not moved.** -/
theorem maxpar_congr_of_parLevel (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    {τ : S.Srt} (M : Term S α τ) : maxpar Γ' M = maxpar Γ M :=
  Finset.sup_congr rfl fun p _ => hpar p

theorem maxar_congr_of_dedLevel (hdedl : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q)
    {τ : S.Srt} (M : Term S α τ) : maxar Γ' M = maxar Γ M :=
  Finset.sup_congr rfl fun p _ => hdedl p

/-- **So the pre-order is the same relation.** -/
theorem xPrec_congr_of_levels (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hdedl : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q) {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (h : XPrec Γ M N) : XPrec Γ' M N := by
  refine ⟨?_, fun p hp => ?_⟩
  · rw [maxpar_congr_of_parLevel hpar M, maxpar_congr_of_parLevel hpar N]
    exact h.1
  · rcases h.2 p hp with hc | hc
    · exact Or.inl hc
    · rw [hdedl p, maxpar_congr_of_parLevel hpar N]
      exact Or.inr hc

end LevelsCongr

section ReplayVisible

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}

/-- **`lem:comp_ell`'s own computation** (procedure.tex:6604–6610): a recipe `⪯` another is visible
no higher. It needs no more parameters, and the second-order variables it brings in have their
constraints before that one's last parameter — so both numbers stay under `k`. This is the form
`lem:comp_ell` takes when the replay **lowers** the recipe rather than substituting it. -/
theorem xVisibleAt_of_replay (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hdedl : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N t)
    {q : STerm S α} {k : ℕ} (h : XVisibleAt R Γ q k) : XVisibleAt R Γ' q k := by
  obtain ⟨N, hN, har, hpk⟩ := h
  obtain ⟨N', hp, hd⟩ := hrep N (fun _ : ι => q.2) hN
  have hmaxpar : maxpar Γ' N = maxpar Γ N := maxpar_congr_of_parLevel hpar N
  have hmaxar : maxar Γ' N = maxar Γ N := maxar_congr_of_dedLevel hdedl N
  refine ⟨N', hd, ?_, le_trans hp.1 (by rw [hmaxpar]; exact hpk)⟩
  have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le _) har
  rw [maxar]
  refine (Finset.sup_lt_iff (by simpa using hk)).mpr fun p hp' => ?_
  rcases hp.2 p hp' with hc | hc
  · rw [hdedl p]
    exact lt_of_le_of_lt (dedLevel_le_maxar hc) har
  · omega

end ReplayVisible

/-! ### What `Discard` leaves

`Discard` replaces one rule of `Φ` by an equation of `Ψ`. An equation binds nothing and carries no
value, so the levels, the normalisation conditions, the constraints and the parameter count are all
untouched, and the rules are the old ones minus the one removed.
-/

section DiscardShapes

/-- **Nor any normalisation condition.** -/
theorem xNormVals_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    xNormVals (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)
      = xNormVals (Γ₁ ++ XItem.know M t :: Γ₂) := by
  ext q
  simp only [mem_xNormVals, List.mem_append, List.mem_cons, reduceCtorEq, false_or]

/-- **Nor the parameter count.** -/
theorem nPars_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    nPars (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)
      = nPars (Γ₁ ++ XItem.know M t :: Γ₂) := by
  rw [nPars_append, nPars_append,
    nPars_cons_of_par_none (it := XItem.eqn (ι := ι) [] N M) rfl,
    nPars_cons_of_par_none (it := XItem.know (ι := ι) M t) rfl]

/-- **And its constraints are the old ones.** -/
theorem mem_ded_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (υ : S.Srt) (X : α υ) (w : Val S α ι υ)
    (hw : XItem.ded X w ∈ Γ₁ ++ XItem.know M t :: Γ₂) :
    XItem.ded X w ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂ := by
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hw ⊢
  tauto

/-- **`Discard`'s rules are the old ones**, read as a plain membership. -/
theorem mem_know_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} {υ : S.Srt} (M₀ : Term S α υ) (t₀ : Val S α ι υ)
    (hr : XItem.know M₀ t₀ ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) :
    XItem.know M₀ t₀ ∈ Γ₁ ++ XItem.know M t :: Γ₂ := by
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hr ⊢
  tauto

/-- **And `Discard` offers no fact it did not have**: an equation is not a fact. -/
theorem xFactsSyn_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    xFactsSyn (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)
      ⊆ xFactsSyn (Γ₁ ++ XItem.know M t :: Γ₂) := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  refine List.mem_map.mpr ⟨it, ?_, hfact⟩
  by_cases hc : it = XItem.eqn (ι := ι) [] N M
  · subst hc
    exact absurd hfact (by simp [XItem.factC, XItem.fact])
  · simp only [List.mem_append, List.mem_cons] at hit ⊢
    tauto

end DiscardShapes

section DiscardShapesDec

variable [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`Discard` moves no level.** -/
theorem parLevel_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (q : Sigma α) :
    parLevel (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) q
      = parLevel (Γ₁ ++ XItem.know M t :: Γ₂) q :=
  parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1)
    (forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
      (it' := XItem.eqn (ι := ι) [] N M) rfl rfl)) q

theorem dedLevel_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (q : Sigma α) :
    dedLevel (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) q
      = dedLevel (Γ₁ ++ XItem.know M t :: Γ₂) q :=
  dedLevel_forall₂ (forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
    (it' := XItem.eqn (ι := ι) [] N M) rfl rfl) q





/-- **And `Discard` keeps the last component**, which is `lem:term_discard`'s `sar(Σ) = sar(Σ')`: it
moves no arity, and a first-order variable contributes `0` to the sum, so what `var*(Σ)` does with
the removed rule's value does not matter. -/
theorem xSar_discard [Fintype ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    xSar (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) = xSar (Γ₁ ++ XItem.know M t :: Γ₂) :=
  xSar_congr_of_dedLevel dedLevel_discard

/-- **And its rules are the old ones minus the one it removed.** -/
theorem xRules_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (υ : S.Srt) (M₀ : Term S α υ) (t₀ : Val S α ι υ)
    (hr : XRule (Γ₁ ++ XItem.eqn [] N M :: Γ₂) M₀ t₀)
    (hnb : XNormBased R (Γ₁ ++ XItem.eqn [] N M :: Γ₂) t₀) :
    XRule (Γ₁ ++ XItem.know M t :: Γ₂) M₀ t₀ ∧
      XNormBased R (Γ₁ ++ XItem.know M t :: Γ₂) t₀ := by
  refine ⟨?_, hnb.mono (le_of_eq xNormVals_discard)⟩
  have hr' : XItem.know M₀ t₀ ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂ := hr
  change XItem.know M₀ t₀ ∈ Γ₁ ++ XItem.know M t :: Γ₂
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hr' ⊢
  tauto

/-- **So `Discard` does not raise the fourth component** either. -/
theorem xNmatch_le_discard [Finite ι] (i : ι) (hR : R.Finite) {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ} :
    xNmatch R (Γ₁ ++ XItem.eqn [] N M :: Γ₂) i
      ≤ xNmatch R (Γ₁ ++ XItem.know M t :: Γ₂) i := by
  refine xNmatch_le_of_rules (μ := Term.idSubst) hR fun υ M₀ t₀ hr hnb => ?_
  obtain ⟨hr₀, hnb₀⟩ := xRules_discard (t := t) (N := N) υ M₀ t₀ hr hnb
  exact ⟨M₀, t₀, hr₀, hnb₀, by simp⟩

end DiscardShapesDec


section DiscardValVars

variable [DecidableEq (Sigma α)]



/-- **`Discard` loses a value and gains none**, so the variables the values mention only shrink.
This is the form the sixth component's monotonicity reads them in. -/
theorem xValVarsFinset_discard [Fintype ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} :
    xValVarsFinset (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)
      ⊆ xValVarsFinset (Γ₁ ++ XItem.know M t :: Γ₂) := by
  intro p hp
  rw [mem_xValVarsFinset_iff] at hp ⊢
  obtain ⟨it, hit, hpit⟩ := Set.mem_iUnion₂.mp hp
  rcases List.mem_append.mp hit with hc | hc
  · exact Set.mem_biUnion (List.mem_append_left _ hc) hpit
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact absurd hpit (by simp [XItem.valVars])
    · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hpit


end DiscardValVars

section DiscardQadd

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **And it mentions no variable it did not mention**: the equation it creates reads the removed
rule's recipe and the one that replaces it, and the replacing recipe is legal in the system. -/
theorem xVarFinset_discard [Fintype ι] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (hN : XRecipeOpen Γ₁ N) :
    xVarFinset (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂)
      ⊆ xVarFinset (Γ₁ ++ XItem.know M t :: Γ₂) := by
  intro p hp
  obtain ⟨it, hit, hpit⟩ := exists_mem_of_mem_xVarFinset hp
  by_cases hc : it = XItem.eqn (ι := ι) [] N M
  · subst hc
    rw [XItem.varsFinset, Finset.mem_union] at hpit
    rcases hpit with hpN | hpM
    · have hsub : Γ₁ ⊆ Γ₁ ++ XItem.know M t :: Γ₂ := fun jt hjt => List.mem_append_left _ hjt
      rcases hN.2 (Finset.mem_coe.mpr hpN) with hpar | hded
      · obtain ⟨jt, hjt, hj⟩ := List.mem_map.mp hpar
        exact mem_xVarFinset_of_mem_xPars (List.mem_map.mpr ⟨jt, hsub hjt, hj⟩)
      · obtain ⟨jt, hjt, hj⟩ := List.mem_map.mp hded
        exact mem_xVarFinset_of_mem_xDed (List.mem_map.mpr ⟨jt, hsub hjt, hj⟩)
    · refine mem_xVarFinset (List.mem_append_right _ (List.mem_cons_self ..)) ?_
      rw [XItem.varsFinset, Finset.mem_union]
      exact Or.inl hpM
  · refine mem_xVarFinset ?_ hpit
    simp only [List.mem_append, List.mem_cons] at hit ⊢
    tauto

/-- **So `Discard` does not raise the sixth component**: the only equation it could lose from
`Qadd` is the one it adds to the system. -/
theorem xQadd_le_discard [Fintype ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i₀ : ι)
    (hR : R.Finite) (hsub : SubtermProperty R) (Z : (q : Sigma (Hole S α)) → α q.1)
    (Cst : (τ : S.Srt) → Term S α τ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    xQadd R Z Cst (Γ₁ ++ XItem.eqn [] N M :: Γ₂)
      ≤ xQadd R Z Cst (Γ₁ ++ XItem.know M t :: Γ₂) := by
  refine Set.ncard_le_ncard (xQaddSet_mono (xValVarsFinset_discard (t := t))
    (fun M₀ t₀ hr => mem_know_discard M₀ t₀ hr) xFactsSyn_discard fun Zs υ A B hne hc => ?_)
    (xQaddSet_finite i₀ hR hsub Z Cst _)
  refine hne ?_
  simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hc ⊢
  tauto

end DiscardQadd

section SecretsB

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}
  {Γ Γ' : XSystem S α ι}

/-- **The three cases of property (P)** at a replay that lowers the recipe: the node is a strict
node of a rule's value, of what a constraint asks for, or derivable — each by a recipe `⪯ M₀`. -/
def XSecrCasesP (R : Rules S α) (Γ Γ' : XSystem S α ι) (i : ι) {τ₀ : S.Srt}
    (M₀ : Term S α τ₀) {υ : S.Srt} (u : Term S α υ) : Prop :=
  (∃ (τ₁ : S.Srt) (M₁ : Term S α τ₁) (t₁ : Val S α ι τ₁), XRule Γ M₁ t₁ ∧
      XNormBased R Γ t₁ ∧ IsProperSubterm u (t₁ i) ∧ XPrec Γ' M₁ M₀) ∨
  (∃ (τ₂ : S.Srt) (X : α τ₂) (s : Val S α ι τ₂), XItem.ded X s ∈ Γ' ∧
      IsProperSubterm u (s i) ∧ XPrec Γ' (Term.var X : Term S α τ₂) M₀) ∨
  (∃ N : Term S α υ, XDed (xFactsNorm R Γ') N (fun _ => u) ∧ XPrec Γ' N M₀)

/-- **Property (P) under hypothesis (3b)**, which is the decomposition read at the lowered recipe
and nothing more — no induction, the substitution being the identity. -/
theorem xSecrCasesP_of_mem_subterms {i : ι}
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N t)
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      XNormBased R Γ' t → XRule Γ M t ∧ XNormBased R Γ t)
    {τ₀ : S.Srt} {M₀ : Term S α τ₀} {t₀ : Val S α ι τ₀}
    (hded : XDed (xFactsNorm R Γ) M₀ t₀) {υ : S.Srt} {u : Term S α υ}
    (hu : (⟨υ, u⟩ : STerm S α) ∈ (t₀ i).subterms) :
    XSecrCasesP R Γ Γ' i M₀ u := by
  obtain ⟨N₀, hprec, hded'⟩ := hrep M₀ t₀ hded
  rcases exists_xDed_or_fact_of_mem_subterms hded' ⟨υ, u⟩ hu with
    ⟨N, hN, hmemN⟩ | ⟨⟨τF, MF, tF⟩, hF, hprop, hmF⟩
  · exact Or.inr (Or.inr ⟨N, hN, (XPrec.of_mem_subterms hmemN).trans hprec⟩)
  · dsimp only at hprop hmF
    have hpF : XPrec Γ' MF M₀ := (XPrec.of_mem_subterms hmF).trans hprec
    rcases hF with ⟨X, hXe, hXmem⟩ | ⟨hrule, hnb⟩
    · refine Or.inr (Or.inl ⟨τF, X, tF, hXmem, hprop, ?_⟩)
      rw [← hXe]
      exact hpF
    · dsimp only at hrule hnb
      obtain ⟨hr, hnbΓ⟩ := hrules τF MF tF hrule hnb
      exact Or.inl ⟨τF, MF, tF, hr, hnbΓ, hprop, hpF⟩

/-- **`lem:secrets` under hypothesis (3b)**: `Secr(Σ') ⊆ Secr(Σ)`. With `Secr` read over `Φ` there
is nothing to decompose at all: the witness rule of `Σ'` *is* a rule of `Σ`, and the secret's two
negative conditions carry back one by one — the constraints of `Σ` are constraints of `Σ'`, and a
derivation in `Σ` replays in `Σ'` with a smaller recipe. -/
theorem xSecrSet_subset_of_replay (i : ι)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'), XPrec Γ M N → XPrec Γ' M N)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N t)
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t → XRule Γ M t)
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XItem.ded X s ∈ Γ') :
    xSecrSet R Γ' ⊆ xSecrSet R Γ := by
  rintro ⟨υ, u⟩ ⟨τ₀, M₀, t₀, hrule', ⟨j₀, hsub'⟩, hno₂, hno₃⟩
  · dsimp only at hno₂ hno₃ hsub'
    rw [Subsingleton.elim j₀ i] at hsub'
    refine ⟨τ₀, M₀, t₀, hrules τ₀ M₀ t₀ hrule', ⟨i, hsub'⟩, ?_, ?_⟩
    · intro υ₂ Y w hw hpw j hps
      rw [Subsingleton.elim j i] at hps
      exact hno₂ υ₂ Y w (hded υ₂ Y w hw) (hlev _ _ hpw) i hps
    · intro N hpN hNd
      obtain ⟨N', hp', hd'⟩ := hrep N (fun _ : ι => u) hNd
      exact hno₃ N' (hp'.trans (hlev _ _ hpN)) hd'





/-- **The third component does not rise at a replay that lowers the recipe**: `lem:secrets` (3b) and
`lem:comp_ell` composed. This is `lem:term_discard`'s one non-obvious conclusion — "la seule
propriété non évidente au vu des définitions est `ℓ(Σ) ≥ ℓ(Σ')`" (procedure.tex:6700). -/
theorem xLevelSum_le_of_replay [Finite ι] (i : ι)
    (hpars : nPars Γ' ≤ nPars Γ)
    (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hdedl : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q)
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      ∃ N : Term S α τ, XPrec Γ' N M ∧ XDed (xFactsNorm R Γ') N t)
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t → XRule Γ M t)
    (hded : ∀ (τ : S.Srt) (X : α τ) (s : Val S α ι τ), XItem.ded X s ∈ Γ →
      XItem.ded X s ∈ Γ') :
    xLevelSum R Γ' ≤ xLevelSum R Γ := by
  refine xLevelSum_le (μ := Term.idSubst) (fun q hq => ?_) fun q _ => ?_
  · exact ⟨q, xSecrSet_subset_of_replay i (fun M N h => xPrec_congr_of_levels hpar hdedl h)
      hrep hrules hded hq, by simp⟩
  · refine le_trans (le_of_eq ?_) (xLevel_le_of_visible_mono (μ := Term.idSubst) hpars
      fun k hk => ?_)
    · rfl
    · simpa using xVisibleAt_of_replay hpar hdedl hrep hk









/-- **`Discard` does not raise the third component**, which is `lem:term_discard`'s one non-obvious
conclusion: "la seule propriété non évidente au vu des définitions est `ℓ(Σ) ≥ ℓ(Σ')`"
(procedure.tex:6700). The replay is clause (3) of `lem:inv_deduc_local`: the rule the step removes
replays by the recipe the step checked already derives its value, and that derivation lands in
`Φ'^𝒩'` because the value does (`xDedNorm_of_xDed`). -/
theorem xLevelSum_le_discard [Finite ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (hdedN : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
    xLevelSum R (Γ₁ ++ XItem.eqn [] N M :: Γ₂)
      ≤ xLevelSum R (Γ₁ ++ XItem.know M t :: Γ₂) := by
  have hknow : ∀ {υ : S.Srt} (M₀ : Term S α υ) (w : Val S α ι υ),
      XItem.know M₀ w ∈ Γ₁ ++ XItem.know M t :: Γ₂ →
        XNormBased R (Γ₁ ++ XItem.know M t :: Γ₂) w →
          ∃ N₀ : Term S α υ, XPrec (Γ₁ ++ XItem.eqn [] N M :: Γ₂) N₀ M₀ ∧
            XDed (xFactsNorm R (Γ₁ ++ XItem.eqn [] N M :: Γ₂)) N₀ w := by
    intro υ M₀ w hw hnb
    by_cases hc : XItem.know M₀ w = XItem.know (ι := ι) M t
    · injection hc with h₁ h₂ h₃
      subst h₁
      obtain rfl := eq_of_heq h₂
      obtain rfl := eq_of_heq h₃
      refine ⟨N, xPrec_congr_of_levels parLevel_discard dedLevel_discard hprec, ?_⟩
      refine xDedNorm_of_xDed (hdedN.mono (xFactsC_mono _ _ ?_))
        (hnb.mono (le_of_eq xNormVals_discard.symm))
      intro it hit
      simp only [List.mem_append, List.mem_cons] at hit ⊢
      tauto
    · refine ⟨M₀, XPrec.refl _,
        xDedNorm_of_xRule ?_ (hnb.mono (le_of_eq xNormVals_discard.symm))⟩
      change XItem.know M₀ w ∈ Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hw ⊢
      rcases hw with h | h | h
      · exact Or.inl h
      · exact absurd h hc
      · exact Or.inr h
  exact xLevelSum_le_of_replay i (le_of_eq nPars_discard) parLevel_discard dedLevel_discard
    (fun M₀ t₀ hd => xDedNorm_lower_of_items (R := R)
      (fun X w hw => ⟨Term.var X, XPrec.refl _,
        xDedNorm_of_ded (mem_ded_discard (N := N) _ X w hw)⟩) hknow hd)
    (fun _ M₀ t₀ hr => mem_know_discard (t := t) (N := N) M₀ t₀ hr)
    (fun υ X w hw => mem_ded_discard (N := N) υ X w hw)

end SecretsB


/-! ## `lem:term_discard`: the nine conclusions of one `Discard` step

`lem:term_discard` (procedure.tex:6691–6717) lists nine, all **unconditional** — `Discard` moves no
level, no normalisation condition, no constraint and no parameter, so the conditions the
pre-resolution lemma needs do not arise. Its `σ' = σ` clause is vacuous at this encoding: the
solution is carried by the `solFo` records and `Discard` creates none.
-/

section TermDiscard

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}

/-- **The conclusions of `lem:term_discard`, for one step.** -/
structure XTermDiscard (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (Cst : (τ : S.Srt) → Term S α τ) (i : ι) (Γ Δ : XSystem S α ι) : Prop where
  /-- The four read off the system's own terms. -/
  pre : XTermPre R i Γ Δ
  /-- `ℓ(Σ') ≤ ℓ(Σ)`. -/
  level : xLevelSum R Δ ≤ xLevelSum R Γ
  /-- `nmatch(Σ') ≤ nmatch(Σ)`. -/
  nmatch : xNmatch R Δ i ≤ xNmatch R Γ i
  /-- `qadd(Σ') ≤ qadd(Σ)`. -/
  qadd : xQadd R Z Cst Δ ≤ xQadd R Z Cst Γ
  /-- `sar(Σ') = sar(Σ)`. -/
  sar : xSar Δ = xSar Γ

theorem xTermDiscard_of_discard [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i : ι) (hR : R.Finite) (hsub : SubtermProperty R) (Z : (q : Sigma (Hole S α)) → α q.1)
    (Cst : (τ : S.Srt) → Term S α τ) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} (hdedN : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M) :
    XTermDiscard R Z Cst i (Γ₁ ++ XItem.know M t :: Γ₂)
      (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
  ⟨xTermPre_discard, xLevelSum_le_discard i hdedN hprec, xNmatch_le_discard i hR,
    xQadd_le_discard i hR hsub Z Cst, xSar_discard⟩

end TermDiscard


/-! ## `lem:term_princ`'s tail: the priority rules raise no component

A case of `lem:term_princ` is `Σ ⟹_R Σ₁ ⟹* Σ'` where the tail is made of **priority** rules — the
three pre-resolution ones and `Discard`. `lem:term_preres` and `lem:term_discard` together say that
tail raises nothing, which is the one thing every case of the lemma quotes them for.
-/

section PrioTail

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}


/-- **One priority step raises no component**, `Discard` giving the `ℓ` and `nmatch` bounds
unconditionally and the pre-resolution rules giving them once the first has not moved. -/
theorem xTermPreStep_of_prioStep (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hok : XNpsOk Γ)
    (hstep : XPrioStep Γ Δ) : XTermPreStep R i Γ Δ := by
  have : Finite ι := Finite.of_subsingleton
  cases hstep with
  | pre h =>
    exact xTermPreStep_of_xStep i hR hwf (xSysWF_of_step hwf h) hstrat hok h
  | discard hdedN hN hprec =>
    exact ⟨xTermPre_discard, xLevelSum_le_discard i hdedN hprec,
      fun _ => xNmatch_le_discard i hR⟩

/-- **And so does a whole run of them**, which is `lem:term_princ`'s tail. -/
theorem xTermPreStep_of_prioStar (i : ι) (hR : R.Finite) {Γ Γ' : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hok : XNpsOk Γ)
    (hrun : XPrioStar Γ Γ') : XTermPreStep R i Γ Γ' := by
  have : Finite ι := Finite.of_subsingleton
  induction hrun with
  | refl => exact XTermPreStep.rfl' R i Γ
  | @tail Δ Θ hrun hstep ih =>
    exact ih.trans (xTermPreStep_of_prioStep i hR (xSysWF_of_prioStar hwf hrun)
      (xStrat_of_prioStar hwf hstrat hrun) (xNpsOk_of_prioStar hok hrun) hstep)

/-- **`Relate`'s six**: the four it keeps outright (`xTermPre_relate`) and the two the first
component's equality buys, which are the block lemmas read at `μ = id`. With this the step side of
the `Relate` case is one bundle, to compose with the tail's. -/
theorem xTermPreStep_relate (i : ι) (hR : R.Finite) {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ)
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hstrat : XStrat Γ) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    XTermPreStep R i Γ (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) := by
  have : Finite ι := Finite.of_subsingleton
  exact ⟨xTermPre_relate X₀ hrule,
    xLevelSum_le_relate i hwf hwf' hstrat hX₀,
    fun heq => xNmatch_le_relate i hR hrule heq⟩

end PrioTail

/-! ## `lem:term_princ`: a drop at the first step survives the priority tail

Each case of `lem:term_princ` (procedure.tex:6873–7130) has the shape `Σ ⟹_R Σ₁ ⟹* Σ'`, the tail
being priority rules, and closes by: the step drops some component, the tail raises none, so the
measure drops. The two shapes below are the ones the `Narrowing` and `Constrain` cases take — a drop
at the first component, and a drop at the second with the first unmoved. The per-rule drops
themselves are `xNarr_lt_of_narrowing` and `cCount_constrain`.
-/

section MainCascade

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **The cascade, run once**: with the five main components bounded between the system a case
starts from and the end of the step's priority phase, and the sixth bounded too, either the measure
drops — and the case is closed — or all six agree, which is where the endgame starts. Each case of
`lem:term_princ` is this, plus the seventh component's dichotomy. -/
theorem measT_lt_or_eq_of_main (i : ι) {Γ Δ : XSystem S α ι} (h : XTermMain R i Γ Δ)
    (hqadd : xNarr R Δ i = xNarr R Γ i → cCount Δ = cCount Γ →
      xLevelSum R Δ = xLevelSum R Γ → xNmatch R Δ i = xNmatch R Γ i → xNres Δ = xNres Γ →
      xQadd R Z Cst Δ ≤ xQadd R Z Cst Γ) :
    measT R Z Cst Δ i < measT R Z Cst Γ i ∨
      (xNarr R Δ i = xNarr R Γ i ∧ cCount Δ = cCount Γ ∧ xLevelSum R Δ = xLevelSum R Γ ∧
        xNmatch R Δ i = xNmatch R Γ i ∧ xNres Δ = xNres Γ ∧
        xQadd R Z Cst Δ = xQadd R Z Cst Γ) := by
  rcases measT_lt_or_eq_of_narr (Z := Z) (C := Cst) h.narr with hlt | hn
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_c (Z := Z) (C := Cst) hn (le_of_eq h.c) with hlt | hc
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_level (Z := Z) (C := Cst) hn hc (h.level hn) with hlt | hl
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_nmatch (Z := Z) (C := Cst) hn hc hl (h.nmatch hn) with hlt | hm
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_nres (Z := Z) (C := Cst) hn hc hl hm (h.nres hn hm) with hlt | hr
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_qadd hn hc hl hm hr (hqadd hn hc hl hm hr) with hlt | hq
  · exact Or.inl hlt
  exact Or.inr ⟨hn, hc, hl, hm, hr, hq⟩

/-- **A case of `lem:term_princ`, in the shape they all have.** The five main components bounded
across the step and its priority phase; the sixth bounded once those five agree; and, once the fifth
agrees, the endgame's alternative — either the system the phase first makes pre-resolved is subsumed
by the one the case started from, or the seventh component drops. Then either the measure drops or
the subsumption holds, and a standard derivation's stopping condition forbids the second.

The later hypotheses are conditional because the thesis' own order of business makes them so: the
sixth component and the endgame both rest on the phase being unification-free, and that is read off
`Nres(Σ₂) = Nres(Σ)`, which is only in hand once the first five have been compared
(procedure.tex:7013–7017). Both are handed **all five** equalities, not just the fifth: at the two
`Context` rules the reading of the fifth itself rests on the fourth, so the branch a case works in
has to carry the earlier comparisons with it. -/
theorem measT_lt_or_subsumes_of_main (i : ι) {Γ Δ' : XSystem S α ι} {P : Prop}
    (hmain : XTermMain R i Γ Δ')
    (hqadd : xNarr R Δ' i = xNarr R Γ i → cCount Δ' = cCount Γ →
      xLevelSum R Δ' = xLevelSum R Γ → xNmatch R Δ' i = xNmatch R Γ i → xNres Δ' = xNres Γ →
      xQadd R Z Cst Δ' ≤ xQadd R Z Cst Γ)
    (hend : xNarr R Δ' i = xNarr R Γ i → cCount Δ' = cCount Γ →
      xLevelSum R Δ' = xLevelSum R Γ → xNmatch R Δ' i = xNmatch R Γ i → xNres Δ' = xNres Γ →
      P ∨ xSar Δ' < xSar Γ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i ∨ P := by
  rcases measT_lt_or_eq_of_main i hmain hqadd with h | ⟨hn, hc, hl, hm, hr, hq⟩
  · exact Or.inl h
  rcases hend hn hc hl hm hr with hsub | hsar
  · exact Or.inr hsub
  · exact Or.inl (measT_lt_of_sar hn hc hl hm hr hq hsar)

end MainCascade

section TermPrinc

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Fintype ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **A drop at the first component survives the tail** — `lem:term_princ`'s `Narrowing` case, and
the `Context` cases that consume a narrowable term. -/
theorem measT_lt_of_narr_drop (i : ι) (hR : R.Finite) {Γ Γ₁ Γ' : XSystem S α ι}
    (h₁ : xNarr R Γ₁ i < xNarr R Γ i)
    (hwf : XSysWF Γ₁) (hstrat : XStrat Γ₁) (hok : XNpsOk Γ₁)
    (hrun : XPrioStar Γ₁ Γ') : measT R Z Cst Γ' i < measT R Z Cst Γ i :=
  measT_lt_of_narr (lt_of_le_of_lt
    (xTermPreStep_of_prioStar i hR hwf hstrat hok hrun).pre.narr h₁)

/-- **And a drop at the second, the first unmoved** — `lem:term_princ`'s `Constrain` case: the rule
solves an equality constraint, and there is one fewer of them. -/
theorem measT_lt_of_c_drop (i : ι) (hR : R.Finite) {Γ Γ₁ Γ' : XSystem S α ι}
    (hn₁ : xNarr R Γ₁ i ≤ xNarr R Γ i) (hc₁ : cCount Γ₁ < cCount Γ)
    (hwf : XSysWF Γ₁) (hstrat : XStrat Γ₁) (hok : XNpsOk Γ₁)
    (hrun : XPrioStar Γ₁ Γ') : measT R Z Cst Γ' i < measT R Z Cst Γ i := by
  have h := xTermPreStep_of_prioStar i hR hwf hstrat hok hrun
  rcases lt_or_eq_of_le (le_trans h.pre.narr hn₁) with hlt | heq
  · exact measT_lt_of_narr hlt
  · refine measT_lt_of_c heq ?_
    have hc := h.pre.c
    omega

/-- **`lem:term_princ`'s `Narrowing` case** (procedure.tex:6919–6962): the step consumes a
narrowable term, so the first component drops, and the priority tail raises none. -/
theorem measT_lt_narrowing (i : ι) (hR : R.Finite) {e : ElemRepl S α}
    {Γ Γ₁ Γ' : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i)
    (hr : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
      ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α))
    (hwf : XSysWF (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hstrat : XStrat (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hok : XNpsOk (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hrun : XPrioStar (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Γ') :
    measT R Z Cst Γ' i < measT R Z Cst Γ i :=
  measT_lt_of_narr_drop i hR (xNarr_lt_of_narrowing hnar ht₀ hsupp hr) hwf hstrat hok hrun

/-- **And `lem:term_princ`'s `Constrain` case** (procedure.tex:6963–6981): the step solves an
equality constraint, so the second component drops with the first unmoved. -/
theorem measT_lt_constrain (i : ι) (hR : R.Finite) {Γ₁ Γ₂ Γ' : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i)
    (hwf : XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hstrat : XStrat (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hok : XNpsOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hrun : XPrioStar (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Γ') :
    measT R Z Cst Γ' i < measT R Z Cst (Γ₁ ++ XItem.eq u v :: Γ₂) i :=
  measT_lt_of_c_drop i hR (xNarr_le_of_constrain hsupp) (cCount_constrain μ xs) hwf hstrat hok
    hrun

end TermPrinc


/-! ## A rule a step adds contributes no secret of its own

The `Context` cases of `lem:term_princ` need one step the thesis marks as wanting detail ("d'où
`Secr(Σ₁) ⊆ Secr(Σ₁') ⊆ Secr(Σ)`. `% ** détailler...`", procedure.tex:7108): the step adds the rule
`M' ▷ rμ`, so `Φ₁^𝒩₁` is `(Φμ)^{𝒩₁}` plus that one rule, and the secrets could in principle grow by
the strict nodes of `rμ`. They do not, and the reason is general: `rμ` is already a **node of the
value of a rule the system has**, by a recipe `⪯ M'`, so a strict node of `rμ` is a strict node of
that value too — and a secret's two negative conditions, being stated at a recipe, hold a fortiori
at the smaller one.

The thesis flags this step itself.
-/

/-! What an inserted environment rule leaves alone, in the five readings the two lemmas below
need. A `know` item publishes no parameter and binds no constraint, so both levels — and hence
both arity numbers, and hence `⪯` — are unmoved; it carries no normality condition, so `𝒩` is
unmoved; and it only *adds* a rule, so `Φ^𝒩` grows and nothing becomes less visible. -/

section InsertKnow

@[simp] theorem nPars_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') : nPars (Γ₁ ++ XItem.know M' v :: Γ₂) = nPars (Γ₁ ++ Γ₂) := by
  simp [nPars_cons_of_par_none (it := XItem.know (ι := ι) M' v) rfl]

theorem xNormVals_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') :
    xNormVals (Γ₁ ++ XItem.know (ι := ι) M' v :: Γ₂) = xNormVals (Γ₁ ++ Γ₂) := by
  ext q
  simp only [mem_xNormVals, List.mem_append, List.mem_cons, reduceCtorEq, false_or]

end InsertKnow

section InsertKnowLevels

variable [DecidableEq (Sigma α)]

theorem parLevel_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') (q : Sigma α) :
    parLevel (Γ₁ ++ XItem.know M' v :: Γ₂) q = parLevel (Γ₁ ++ Γ₂) q := by
  have hcons : Γ₁ ++ [XItem.know (ι := ι) M' v] ++ Γ₂ = Γ₁ ++ XItem.know M' v :: Γ₂ := by simp
  rw [← hcons]
  exact parLevel_insert_block (fun jt hjt => by
    rw [List.mem_singleton] at hjt
    subst hjt
    rfl) Γ₁ Γ₂ q

theorem dedLevel_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') (q : Sigma α) :
    dedLevel (Γ₁ ++ XItem.know M' v :: Γ₂) q = dedLevel (Γ₁ ++ Γ₂) q := by
  have hcons : Γ₁ ++ [XItem.know (ι := ι) M' v] ++ Γ₂ = Γ₁ ++ XItem.know M' v :: Γ₂ := by simp
  rw [← hcons]
  exact dedLevel_insert_block (fun jt hjt => by
    rw [List.mem_singleton] at hjt
    subst hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩) Γ₁ Γ₂

/-- **Inserting a rule moves no `maxpar`**, the parameters being those of the `pub` items. -/
theorem maxpar_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') {τ : S.Srt} (N : Term S α τ) :
    maxpar (Γ₁ ++ XItem.know M' v :: Γ₂) N = maxpar (Γ₁ ++ Γ₂) N := by
  rw [maxpar, maxpar]
  exact Finset.sup_congr rfl fun q _ => parLevel_insert_know M' v q

end InsertKnowLevels

section InsertKnowFacts

variable [DecidableEq (Sigma α)] {R : Rules S α}

theorem xFactsNorm_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') :
    xFactsNorm R (Γ₁ ++ Γ₂) ⊆ xFactsNorm R (Γ₁ ++ XItem.know M' v :: Γ₂) := by
  rintro F (⟨X, hXe, hXmem⟩ | ⟨hr, hn⟩)
  · refine Or.inl ⟨X, hXe, ?_⟩
    simp only [List.mem_append, List.mem_cons] at hXmem ⊢
    tauto
  · refine Or.inr ⟨?_, hn.mono (le_of_eq (xNormVals_insert_know M' v).symm)⟩
    have hr' : XItem.know F.2.1 F.2.2 ∈ Γ₁ ++ Γ₂ := hr
    change XItem.know F.2.1 F.2.2 ∈ Γ₁ ++ XItem.know M' v :: Γ₂
    simp only [List.mem_append, List.mem_cons] at hr' ⊢
    tauto

/-- **A fact of a system with a rule inserted is a fact of the system, or that rule's own.** -/
theorem mem_xFactsSyn_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} {M' : Term S α τ'}
    {v : Val S α ι τ'} {F : XFact S α ι}
    (hF : F ∈ xFactsSyn (Γ₁ ++ XItem.know M' v :: Γ₂)) :
    F ∈ xFactsSyn (Γ₁ ++ Γ₂) ∨ F.2.1.varFinset = M'.varFinset := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  rcases List.mem_append.mp hit with hit' | hit'
  · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hit', hfact⟩)
  · rcases List.mem_cons.mp hit' with heq | hit''
    · refine Or.inr ?_
      rw [heq] at hfact
      simp only [XItem.factC, XItem.fact, Option.some.injEq] at hfact
      have h1 := congrArg (fun q : (υ : S.Srt) × Term S α υ => q.2.varFinset)
        (congrArg (fun G : XFact S α ι => (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ)) hfact)
      dsimp only at h1
      rw [← h1, Term.subst_id]
    · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hit'', hfact⟩)

end InsertKnowFacts

section InsertEq

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] in
/-- **An equality item publishes nothing.** -/
theorem nPars_insert_eq {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} (u v : Val S α ι τ) :
    nPars (Γ₁ ++ XItem.eq u v :: Γ₂) = nPars (Γ₁ ++ Γ₂) := by
  rw [nPars_append, nPars_append, nPars_cons_of_par_none (it := XItem.eq (ι := ι) u v) rfl]

omit [Kinds S] [Subsingleton ι] in
/-- **It moves no level either**, binding nothing. -/
theorem parLevel_insert_eq {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} (u v : Val S α ι τ)
    (q : Sigma α) : parLevel (Γ₁ ++ Γ₂) q = parLevel (Γ₁ ++ XItem.eq u v :: Γ₂) q := by
  rw [parLevel, parLevel, parLevel?_insert (it := XItem.eq (ι := ι) u v) rfl Γ₁ Γ₂ q]

omit [Kinds S] [Subsingleton ι] in
theorem dedLevel_insert_eq {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} (u v : Val S α ι τ)
    (q : Sigma α) : dedLevel (Γ₁ ++ Γ₂) q = dedLevel (Γ₁ ++ XItem.eq u v :: Γ₂) q := by
  have hcons : Γ₁ ++ [XItem.eq (ι := ι) u v] ++ Γ₂ = Γ₁ ++ XItem.eq u v :: Γ₂ := by simp
  rw [hcons.symm]
  exact (dedLevel_insert_block (fun jt hjt => by
    rw [List.mem_singleton] at hjt
    subst hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩) Γ₁ Γ₂).symm

omit [Kinds S] [Subsingleton ι] in
/-- **And it is no fact**, so the attacker's deductions are the same on both sides. -/
theorem xFactsNorm_insert_eq {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} (u v : Val S α ι τ) :
    xFactsNorm R (Γ₁ ++ XItem.eq u v :: Γ₂) ⊆ xFactsNorm R (Γ₁ ++ Γ₂) := by
  have hnorm : xNormVals (Γ₁ ++ XItem.eq (ι := ι) u v :: Γ₂) = xNormVals (Γ₁ ++ Γ₂) := by
    ext q
    simp only [mem_xNormVals, List.mem_append, List.mem_cons, reduceCtorEq, false_or]
  rintro F (⟨X, hXe, hXmem⟩ | ⟨hr, hn⟩)
  · refine Or.inl ⟨X, hXe, ?_⟩
    have h' : XItem.ded X F.2.2 ∈ Γ₁ ++ XItem.eq (ι := ι) u v :: Γ₂ := hXmem
    change XItem.ded X F.2.2 ∈ Γ₁ ++ Γ₂
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at h' ⊢
    exact h'
  · refine Or.inr ⟨?_, hn.mono (le_of_eq hnorm)⟩
    have hr' : XItem.know F.2.1 F.2.2 ∈ Γ₁ ++ XItem.eq (ι := ι) u v :: Γ₂ := hr
    change XItem.know F.2.1 F.2.2 ∈ Γ₁ ++ Γ₂
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hr' ⊢
    exact hr'

/-- **So dropping it moves neither the secrets nor the third component.** With `Secr` read over `Φ`,
the hypotheses of `lem:secrets` (3b) are all trivial here: the rules of the shortened system are
rules of the longer one, its constraints are the same, and a derivation replays with the same
recipe. -/
theorem xLevelSum_le_insert_eq [Finite ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    (u v : Val S α ι τ) :
    xLevelSum R (Γ₁ ++ Γ₂) ≤ xLevelSum R (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  refine xLevelSum_le_of_replay i (le_of_eq (nPars_insert_eq u v).symm)
    (fun q => parLevel_insert_eq u v q) (fun q => dedLevel_insert_eq u v q)
    (fun M t hd => ⟨M, XPrec.refl _, hd.mono (xFactsNorm_insert_eq u v)⟩)
    (fun υ M t hr => ?_) (fun υ X s hs => ?_)
  · have hr' : XItem.know M t ∈ Γ₁ ++ Γ₂ := hr
    change XItem.know M t ∈ Γ₁ ++ XItem.eq (ι := ι) u v :: Γ₂
    simp only [List.mem_append, List.mem_cons] at hr' ⊢
    tauto
  · have hs' : XItem.ded X s ∈ Γ₁ ++ XItem.eq (ι := ι) u v :: Γ₂ := hs
    change XItem.ded X s ∈ Γ₁ ++ Γ₂
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hs' ⊢
    exact hs'

/-- **`Constrain` does not raise the third component** — unconditionally, which is the second
dividend of reading `Secr` over `Φ`: the step is the shortened system substituted, with one
normality condition appended, so the block lemma applies to it and dropping the equality costs
nothing. -/
theorem xLevelSum_le_constrain [Finite ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  refine le_trans ?_ (xLevelSum_le_insert_eq i u v)
  have h := xLevelSum_le_of_block (R := R) (μ := μ) (xs := xs) (Γ₁ := Γ₁ ++ Γ₂)
    (Γ₂ := ([] : XSystem S α ι)) (B := [XItem.norm u]) i
    (by simpa using hwf.remove_eq) (by simpa using hwf')
    (by simpa using xStrat_remove hstrat rfl rfl)
    (fun jt hjt => by
      obtain rfl : jt = XItem.norm (ι := ι) u := by simpa using hjt
      rfl)
    (fun jt hjt p hp => by
      obtain rfl : jt = XItem.norm (ι := ι) u := by simpa using hjt
      exact absurd hp (by simp [XItem.dedVar]))
    (fun υ N w => by simp)
  simpa using h

end InsertEq

section InsertKnowVisible

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **An inserted environment rule keeps everything visible that was**, at the same level: it
moves neither arity and only adds a derivation. -/
theorem xVisibleAt_insert_know {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') {q : STerm S α} {k : ℕ} (h : XVisibleAt R (Γ₁ ++ Γ₂) q k) :
    XVisibleAt R (Γ₁ ++ XItem.know M' v :: Γ₂) q k := by
  obtain ⟨N, hNd, har, hp⟩ := h
  refine ⟨N, hNd.mono (xFactsNorm_insert_know M' v), ?_, ?_⟩
  · rw [maxar_congr_of_dedLevel (dedLevel_insert_know M' v)]
    exact har
  · rw [maxpar_congr_of_parLevel (parLevel_insert_know M' v)]
    exact hp

/-- **So a derivation below the recipe of a rule does not read a rule inserted above it**, and is a
derivation of the system without that rule. This is what the `Discard` phase of `lem:term_princ`'s
`Context` cases needs: the rule `Context-1` adds sits at the step's own insertion point, and a
`Discard` of a rule below it cannot reach it — `N ⪯ M` bounds `N`'s parameters by `maxpar(M)`, and
`XDed.restrict_maxpar` says the derivation reads no recipe past that bound. -/
theorem xDed_drop_know_of_maxpar_lt {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} {M' : Term S α τ'}
    {v : Val S α ι τ'} {k : ℕ} (hM' : k < maxpar (Γ₁ ++ Γ₂) M')
    {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}
    (h : XDed (xFactsSyn (Γ₁ ++ XItem.know M' v :: Γ₂)) N t)
    (hk : maxpar (Γ₁ ++ Γ₂) N ≤ k) :
    XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t := by
  refine XDed.mono ?_ (h.restrict_maxpar (Γ := Γ₁ ++ Γ₂) hk)
  rintro F ⟨hF, hFk⟩
  rcases mem_xFactsSyn_insert_know hF with h1 | h1
  · exact h1
  · exact absurd hFk (by rw [maxpar, h1, ← maxpar]; omega)

end InsertKnowVisible

/-! ## The replay a `Discard` phase lives on

A `Discard` step replaces a rule by the equation that made it redundant, so a derivation that used
the rule is lost — and replayed, by the recipe that made it redundant. That replay is the thesis'
"elle le reste tant qu'elle est présente" (procedure.tex:7218–7226), which is what makes the first
system without the rule a `Context-1` step added exist. What it does *not* give is that the phase
removes nothing else.
-/

section InsertFacts

/-- **A fact of a system with a rule inserted is a fact of the system, or that rule's own** — the
sharp form of `mem_xFactsSyn_insert_know`, which reads only the recipe. -/
theorem mem_xFactsSyn_insert_know' {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} {M' : Term S α τ'}
    {v : Val S α ι τ'} {F : XFact S α ι}
    (hF : F ∈ xFactsSyn (Γ₁ ++ XItem.know M' v :: Γ₂)) :
    F ∈ xFactsSyn (Γ₁ ++ Γ₂) ∨ F = (⟨τ', M', v⟩ : XFact S α ι) := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  rcases List.mem_append.mp hit with hc | hc
  · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hc, hfact⟩)
  · rcases List.mem_cons.mp hc with heq | hc'
    · refine Or.inr ?_
      rw [heq] at hfact
      simp only [XItem.factC, XItem.fact, Option.some.injEq] at hfact
      rw [← hfact, Term.subst_id, Val.isubst_dsubstVars]
    · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hc', hfact⟩)


/-- **A `Discard` step keeps every fact but the rule it removes.** -/
theorem xFactsSyn_subset_discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} (M N : Term S α τ) :
    xFactsSyn (Γ₁ ++ Γ₂) ⊆ xFactsSyn (Γ₁ ++ XItem.eqn (ι := ι) [] N M :: Γ₂) := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  refine List.mem_map.mpr ⟨it, ?_, hfact⟩
  rcases List.mem_append.mp hit with hc | hc
  · exact List.mem_append_left _ hc
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)

end InsertFacts

section InsertPrec

variable [DecidableEq (Sigma α)]

/-- **Inserting a rule does not move the pre-order**: `⪯` reads the system through `maxpar` and
`dedLevel`, and an environment rule publishes no parameter and binds no constraint. -/
theorem xPrec_insert_know_iff {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt} (M' : Term S α τ')
    (v : Val S α ι τ') {τ₁ τ₂ : S.Srt} (A : Term S α τ₁) (B : Term S α τ₂) :
    XPrec (Γ₁ ++ XItem.know M' v :: Γ₂) A B ↔ XPrec (Γ₁ ++ Γ₂) A B := by
  rw [XPrec, XPrec, maxpar_insert_know M' v A, maxpar_insert_know M' v B]
  constructor
  · refine fun h => ⟨h.1, fun p hp => (h.2 p hp).imp id ?_⟩
    rw [dedLevel_insert_know M' v p]
    exact id
  · refine fun h => ⟨h.1, fun p hp => (h.2 p hp).imp id ?_⟩
    rw [dedLevel_insert_know M' v p]
    exact id

end InsertPrec

section DiscardLevels

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Discard` step moves no arity**: it replaces a rule by an equation, and neither publishes
a parameter nor introduces a constraint, so `dedLevel?`'s recursion reads the same thing on both
sides. -/
theorem dedLevel_of_discardStep {Λ Θ : XSystem S α ι} (hstep : XDiscardStep Λ Θ)
    (p : Sigma α) : dedLevel Θ p = dedLevel Λ p := by
  cases hstep with
  | @mk Λ₁ Λ₂ τ' M' N' v _ _ _ =>
    rw [dedLevel, dedLevel, dedLevel?_insert (by simp [XItem.par]) (by simp [XItem.dedVar]),
      dedLevel?_insert (by simp [XItem.par]) (by simp [XItem.dedVar])]

/-- **A `Discard` phase raises none of the four either**, each step being one of the shapes
`XTermPre` is about. -/
theorem xTermPre_of_discardStar [Finite ι] {R : Rules S α} {i : ι} {Λ Θ : XSystem S α ι}
    (hdis : XDiscardStar Λ Θ) : XTermPre R i Λ Θ := by
  induction hdis with
  | refl => exact XTermPre.rfl' R i _
  | @tail Δ Θ _ hstep ih =>
    refine ih.trans ?_
    cases hstep with
    | @mk Λ₁ Λ₂ τ' M' N' v _ _ _ => exact xTermPre_discard

/-- **Nor does a whole phase of them.** -/
theorem dedLevel_of_discardStar {Λ Θ : XSystem S α ι} (hdis : XDiscardStar Λ Θ)
    (p : Sigma α) : dedLevel Θ p = dedLevel Λ p := by
  induction hdis with
  | refl => rfl
  | @tail Δ Θ _ hstep ih => rw [dedLevel_of_discardStep hstep p, ih]

/-- **And it introduces no constraint**, for the same reason: the item it removes is a rule and the
item it puts there is an equation. -/
theorem xDed_of_discardStep {Λ Θ : XSystem S α ι} (hstep : XDiscardStep Λ Θ) :
    xDed Θ = xDed Λ := by
  cases hstep with
  | @mk Λ₁ Λ₂ τ' M' N' v _ _ _ =>
    simp only [xDed, List.map_append, List.map_cons, XItem.dedVar]

/-- **Nor does a whole phase of them.** -/
theorem xDed_of_discardStar {Λ Θ : XSystem S α ι} (hdis : XDiscardStar Λ Θ) :
    xDed Θ = xDed Λ := by
  induction hdis with
  | refl => rfl
  | @tail Δ Θ _ hstep ih => rw [xDed_of_discardStep hstep, ih]

/-- **And it leaves them in order**, which is the reading the endgame's list equality is about,
where `xDed` as a set is not enough: the item the rule takes away is a rule of `Φ` and the item it
puts there is an equation, and neither is a constraint, so the list is untouched — positions and
all. -/
theorem xDedList_of_discardStep {Λ Θ : XSystem S α ι} (hstep : XDiscardStep Λ Θ) :
    xDedList Θ = xDedList Λ := by
  cases hstep with
  | @mk Λ₁ Λ₂ τ' M' N' v _ _ _ =>
    rw [xDedList_append, xDedList_append, xDedList_cons_of_none (by simp [XItem.dedVar]),
      xDedList_cons_of_none (by simp [XItem.dedVar])]

/-- **Nor does a whole phase of them.** -/
theorem xDedList_of_discardStar {Λ Θ : XSystem S α ι} (hdis : XDiscardStar Λ Θ) :
    xDedList Θ = xDedList Λ := by
  induction hdis with
  | refl => rfl
  | @tail Δ Θ _ hstep ih => rw [xDedList_of_discardStep hstep, ih]

end DiscardLevels


section InsertReplay

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A derivation that uses a rule whose value a smaller recipe derives without it replays without
that rule**, and no higher: this is `lem:inv_deduc_local`(3) at the facts a system offers as
written, which is what `Discard` reads. It is the step that was missing — the thesis appeals to it
in passing ("le lemme … rejoue par un récipient plus petit toute dérivation qu'un tel retrait fait
perdre") and the endgame needs it to say that the phase after a `Context-1` step removes nothing but
the rule that step added. -/
theorem exists_xDed_lower_of_insert_know {Γ Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt}
    {M' : Term S α τ'} {v : Val S α ι τ'} {N' : Term S α τ'}
    (hN' : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N' v) (hprec' : XPrec Γ N' M') :
    ∀ {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ},
      XDed (xFactsSyn (Γ₁ ++ XItem.know M' v :: Γ₂)) N t →
      ∃ N'' : Term S α τ, XPrec Γ N'' N ∧ XDed (xFactsSyn (Γ₁ ++ Γ₂)) N'' t := by
  intro τ N t h
  induction h with
  | @fact υ M₀ u hmem =>
    rcases mem_xFactsSyn_insert_know' hmem with hc | hc
    · exact ⟨M₀, XPrec.refl M₀, .fact hc⟩
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp hc
      obtain ⟨hM, hu⟩ := Prod.mk.injEq .. ▸ eq_of_heq h2
      subst hM
      subst hu
      exact ⟨N', hprec', hN'⟩
  | @app υ f hf hpub Ms ts _ ih =>
    choose Ns hprec hd using ih
    exact ⟨Term.app f hf Ns, XPrec.app hf hprec, .app hf hpub _ _ hd⟩


/-- **A `Discard` step does not move the pre-order**: it replaces a rule by an equation, and
neither publishes a parameter nor binds a constraint. -/
theorem xPrec_of_discardStep {Λ Θ : XSystem S α ι} (hstep : XDiscardStep Λ Θ)
    {τ₁ τ₂ : S.Srt} (A : Term S α τ₁) (B : Term S α τ₂) : XPrec Θ A B ↔ XPrec Λ A B := by
  cases hstep with
  | @mk Λ₁ Λ₂ τ' M' N' v hded hN hprec =>
    have hcons : Λ₁ ++ [XItem.eqn (ι := ι) [] N' M'] ++ Λ₂
        = Λ₁ ++ XItem.eqn [] N' M' :: Λ₂ := by simp
    have hmax : ∀ {υ : S.Srt} (C : Term S α υ),
        maxpar (Λ₁ ++ XItem.eqn (ι := ι) [] N' M' :: Λ₂) C
          = maxpar (Λ₁ ++ XItem.know M' v :: Λ₂) C := by
      intro υ C
      rw [← hcons]
      exact maxpar_replace_block (by simp [XItem.par]) (fun jt hjt => by
        rw [List.mem_singleton] at hjt; subst hjt; rfl) C
    have hded' : ∀ p : Sigma α,
        dedLevel (Λ₁ ++ XItem.eqn (ι := ι) [] N' M' :: Λ₂) p
          = dedLevel (Λ₁ ++ XItem.know M' v :: Λ₂) p := by
      intro p
      rw [← hcons]
      exact dedLevel_replace_block (by simp [XItem.par]) (by simp [XItem.dedVar])
        (fun jt hjt => by
          rw [List.mem_singleton] at hjt
          subst hjt
          exact ⟨rfl, by simp [XItem.dedVar]⟩)
    rw [XPrec, XPrec, hmax A, hmax B]
    constructor
    · exact fun h => ⟨h.1, fun p hp => (h.2 p hp).imp id (by rw [hded' p]; exact id)⟩
    · exact fun h => ⟨h.1, fun p hp => (h.2 p hp).imp id (by rw [hded' p]; exact id)⟩


/-- **And nor does a whole phase of them.** -/
theorem xPrec_of_discardStar {Λ Θ : XSystem S α ι} (hdis : XDiscardStar Λ Θ)
    {τ₁ τ₂ : S.Srt} (A : Term S α τ₁) (B : Term S α τ₂) : XPrec Θ A B ↔ XPrec Λ A B := by
  induction hdis with
  | refl => exact Iff.rfl
  | @tail Δ Θ hrun hstep ih => exact (xPrec_of_discardStep hstep A B).trans ih


/-- **A derivation replays along a `Discard` step, by a smaller recipe**: the step replaces a rule
by the equation that made it redundant, and the derivation the removal loses is replayed by the
recipe that made it redundant. -/
theorem exists_xDed_lower_of_discardStep {Λ Θ : XSystem S α ι} (hstep : XDiscardStep Λ Θ) :
    ∀ {τ : S.Srt} {N₀ : Term S α τ} {u : Val S α ι τ}, XDed (xFactsSyn Λ) N₀ u →
      ∃ N₁ : Term S α τ, XPrec Λ N₁ N₀ ∧ XDed (xFactsSyn Θ) N₁ u := by
  cases hstep with
  | @mk Λ₁ Λ₂ τ' M' N' v hded hN hprec =>
    intro τ N₀ u h
    obtain ⟨N₁, hprec₁, hd₁⟩ := exists_xDed_lower_of_insert_know hded hprec h
    exact ⟨N₁, hprec₁, hd₁.mono (xFactsSyn_subset_discard M' N')⟩


/-- **And along a whole `Discard` phase.** This is the thesis' "elle est éliminable par `Discard` à
partir de `Σ₂`, et elle le reste tant qu'elle est présente" (procedure.tex:7218–7226): the rule a
`Context-1` step adds stays redundant while it is there, so the first system without it exists. -/
theorem exists_xDed_lower_of_discardStar {Λ Θ : XSystem S α ι} (hdis : XDiscardStar Λ Θ) :
    ∀ {τ : S.Srt} {N₀ : Term S α τ} {u : Val S α ι τ}, XDed (xFactsSyn Λ) N₀ u →
      ∃ N₁ : Term S α τ, XPrec Λ N₁ N₀ ∧ XDed (xFactsSyn Θ) N₁ u := by
  induction hdis with
  | refl => exact fun h => ⟨_, xPrec_of_subset (Finset.Subset.refl _), h⟩
  | @tail Δ Θ hrun hstep ih =>
    intro τ N₀ u h
    obtain ⟨N₁, hprec₁, hd₁⟩ := ih h
    obtain ⟨N₂, hprec₂, hd₂⟩ := exists_xDed_lower_of_discardStep hstep hd₁
    exact ⟨N₂, ((xPrec_of_discardStar hrun N₂ N₁).mp hprec₂).trans hprec₁, hd₂⟩

end InsertReplay

section ContextNode

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The node `Context-1`'s rule contributes, with the rule taken from the closure.** The second
branch lands in `𝒡^∅` read at the closure, and that set is `ℛ`'s own
(`xRulesClosedSub_renClosureInj`): a *closed* reduced node of a renamed right-hand side is a node
of the right-hand side, the renaming fixing it. -/
theorem xContext₁_node_renClosureInj (i : ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ Δ : XSystem S α ι} {r : Term S α τ₀}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hΔ : Δ = xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
        ++ xRecordsFo xs μ) :
    (∃ (τ : S.Srt) (Mu : Term S α τ) (w : Val S α ι τ), XRule Δ Mu w ∧
        (⟨τ₀, Val.isubst (diag μ) (fun _ : ι => r) i⟩ : STerm S α) ∈ (w i).subterms ∧
        XPrec Δ Mu (d.ctx.subst rcp')) := by
  subst hΔ
  obtain ⟨q, hq, hsub, -⟩ := hr
  · refine ⟨q.1, rcp q.1 q.2, Val.isubst (diag μ) (tv q.1 q.2), ?_, ?_, ?_⟩
    · refine List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), ?_, rfl⟩)
      rcases List.mem_append.mp (hrules q hq) with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · rw [hunif q hq, isubst_diag_apply, isubst_diag_apply]
      exact mem_subterms_subst_of_mem μ hsub
    · refine XPrec.of_mem_subterms (q := ⟨q.1, rcp q.1 q.2⟩) ?_
      rw [← hsame q (List.mem_append_left _ hq)]
      exact mem_subterms_subst_of_holeIn
        (d.holeIn_of_mem_pars (by
          rw [Decomp.pars]
          exact List.mem_append_left _ (List.mem_append_left _ hq)))


/-- **The node data `Context-1`'s `ℓ` clause needs**, read off the rule's own premises: the thesis'
`rμ ∈ st(t₁μ,…,tₙμ)`: the rule `Mᵢ ▷ tᵢμ` is there — its value is one of the step's own normality
conditions, by the unifier — and `Mᵢ ⪯ M'` because `Mᵢ` is what the context puts at a hole, hence a
subterm of `M'`. -/
theorem xContext₁_node (i : ι) {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ Δ : XSystem S α ι} {r : Term S α τ₀}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hΔ : Δ = xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
        ++ xRecordsFo xs μ) :
    (∃ (τ : S.Srt) (Mu : Term S α τ) (w : Val S α ι τ), XRule Δ Mu w ∧
        (⟨τ₀, Val.isubst (diag μ) (fun _ : ι => r) i⟩ : STerm S α) ∈ (w i).subterms ∧
        XPrec Δ Mu (d.ctx.subst rcp')) := by
  subst hΔ
  obtain ⟨q, hq, hsub, -⟩ := hr
  · refine ⟨q.1, rcp q.1 q.2, Val.isubst (diag μ) (tv q.1 q.2), ?_, ?_, ?_⟩
    · refine List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), ?_, rfl⟩)
      rcases List.mem_append.mp (hrules q hq) with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    · rw [hunif q hq, isubst_diag_apply, isubst_diag_apply]
      exact mem_subterms_subst_of_mem μ hsub
    · refine XPrec.of_mem_subterms (q := ⟨q.1, rcp q.1 q.2⟩) ?_
      rw [← hsame q (List.mem_append_left _ hq)]
      exact mem_subterms_subst_of_holeIn
        (d.holeIn_of_mem_pars (by
          rw [Decomp.pars]
          exact List.mem_append_left _ (List.mem_append_left _ hq)))

end ContextNode

section SecrInsert

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **A rule whose value is a node of another rule's by a no-greater recipe — or a closed reduced
subterm of a right-hand side of `R` — adds no secret.** The dichotomy is the thesis'
`rμ ∈ st(t₁μ,…,tₙμ) ∪ 𝒥[∅]↓` (procedure.tex:7094), and the second branch is the one the chapter
leaves to the reader, and what it costs is `Secr`'s unconditional part having to be closed under
subterms. -/
theorem xSecrSet_subset_of_rule_sub (i : ι) {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt}
    {M' : Term S α τ'} {v : Val S α ι τ'}
    (hv : (∃ (τ : S.Srt) (M : Term S α τ) (w : Val S α ι τ), XRule (Γ₁ ++ Γ₂) M w ∧
        (⟨τ', v i⟩ : STerm S α) ∈ (w i).subterms ∧ XPrec (Γ₁ ++ Γ₂) M M')) :
    xSecrSet R (Γ₁ ++ XItem.know M' v :: Γ₂) ⊆ xSecrSet R (Γ₁ ++ Γ₂) := by
  have hpar := parLevel_insert_know (Γ₁ := Γ₁) (Γ₂ := Γ₂) M' v
  have hdedl := dedLevel_insert_know (Γ₁ := Γ₁) (Γ₂ := Γ₂) M' v
  have hfacts := xFactsNorm_insert_know (R := R) (Γ₁ := Γ₁) (Γ₂ := Γ₂) M' v
  have hnorm := xNormVals_insert_know (ι := ι) (Γ₁ := Γ₁) (Γ₂ := Γ₂) M' v
  have hded : ∀ (υ : S.Srt) (X : α υ) (sv : Val S α ι υ), XItem.ded X sv ∈ Γ₁ ++ Γ₂ →
      XItem.ded X sv ∈ Γ₁ ++ XItem.know M' v :: Γ₂ := by
    intro υ X sv hsv
    simp only [List.mem_append, List.mem_cons] at hsv ⊢
    tauto
  rintro ⟨υ, u⟩ ⟨τ₀, M₀, t₀, hrule₀, ⟨j, hsub⟩, hno₂, hno₃⟩
  dsimp only at hno₂ hno₃ hsub
  rw [Subsingleton.elim j i] at hsub
  by_cases hc : XItem.know M₀ t₀ = XItem.know (ι := ι) M' v
  · injection hc with h₁ h₂ h₃
    subst h₁
    obtain rfl := eq_of_heq h₂
    obtain rfl := eq_of_heq h₃
    obtain ⟨τ, M, w, hrule, hnode, hprec⟩ := hv
    have hsubw : IsProperSubterm u (w i) := by
      rcases eq_or_isProperSubterm_of_mem_subterms
        (Term.subterms_subset hnode (mem_subterms_of_isProperSubterm hsub)) with heq | hp
      · injection heq with e₁ e₂
        subst e₁
        have h1 := Term.size_lt_of_isProperSubterm hsub
        have h2 := Term.size_le_of_mem_subterms hnode
        dsimp only at h2
        rw [eq_of_heq e₂] at h1
        omega
      · exact hp
    refine ⟨τ, M, w, hrule, ⟨i, hsubw⟩, ?_, ?_⟩
    · intro υ₂ X sv hsv hpx j' hps
      refine hno₂ υ₂ X sv (hded υ₂ X sv hsv) ?_ j' hps
      exact (xPrec_congr_of_levels hpar hdedl hpx).trans
        (xPrec_congr_of_levels hpar hdedl hprec)
    · intro N hpN hNd
      refine hno₃ N ?_ (hNd.mono hfacts)
      exact (xPrec_congr_of_levels hpar hdedl hpN).trans
        (xPrec_congr_of_levels hpar hdedl hprec)
  · have hr₀ : XRule (Γ₁ ++ Γ₂) M₀ t₀ := by
      have hr' : XItem.know M₀ t₀ ∈ Γ₁ ++ XItem.know (ι := ι) M' v :: Γ₂ := hrule₀
      change XItem.know M₀ t₀ ∈ Γ₁ ++ Γ₂
      simp only [List.mem_append, List.mem_cons] at hr' ⊢
      rcases hr' with h | h | h
      · exact Or.inl h
      · exact absurd h hc
      · exact Or.inr h
    refine ⟨τ₀, M₀, t₀, hr₀, ⟨i, hsub⟩, ?_, ?_⟩
    · intro υ₂ X sv hsv hpx j' hps
      refine hno₂ υ₂ X sv (hded υ₂ X sv hsv) ?_ j' hps
      exact xPrec_congr_of_levels hpar hdedl hpx
    · intro N hpN hNd
      refine hno₃ N ?_ (hNd.mono hfacts)
      exact xPrec_congr_of_levels hpar hdedl hpN

/-- The node half on its own, which is how the `Context-1` rule's first branch reads. -/
theorem xSecrSet_subset_of_rule_node (i : ι) {Γ₁ Γ₂ : XSystem S α ι} {τ' : S.Srt}
    {M' : Term S α τ'} {v : Val S α ι τ'} {τ : S.Srt} {M : Term S α τ} {w : Val S α ι τ}
    (hrule : XRule (Γ₁ ++ Γ₂) M w)
    (hnode : (⟨τ', v i⟩ : STerm S α) ∈ (w i).subterms) (hprec : XPrec (Γ₁ ++ Γ₂) M M') :
    xSecrSet R (Γ₁ ++ XItem.know M' v :: Γ₂) ⊆ xSecrSet R (Γ₁ ++ Γ₂) :=
  xSecrSet_subset_of_rule_sub i ⟨τ, M, w, hrule, hnode, hprec⟩

/-- **So such a rule does not raise the third component either.** This is the other half of
`lem:term_princ`'s `Context` step "d'où `Secr(Σ₁) ⊆ Secr(Σ₁') ⊆ Secr(Σ)`" (procedure.tex:7108): the
secrets do not grow, by `xSecrSet_subset_of_rule_node`, and the levels do not rise, because the
inserted rule only *adds* a way to build things. -/
theorem xLevelSum_le_of_rule_sub [Finite ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {τ' : S.Srt} {M' : Term S α τ'} {v : Val S α ι τ'}
    (hv : (∃ (τ : S.Srt) (M : Term S α τ) (w : Val S α ι τ), XRule (Γ₁ ++ Γ₂) M w ∧
        (⟨τ', v i⟩ : STerm S α) ∈ (w i).subterms ∧ XPrec (Γ₁ ++ Γ₂) M M')) :
    xLevelSum R (Γ₁ ++ XItem.know M' v :: Γ₂) ≤ xLevelSum R (Γ₁ ++ Γ₂) := by
  refine xLevelSum_le (μ := Term.idSubst) (fun q hq => ⟨q,
    xSecrSet_subset_of_rule_sub i hv hq, by simp⟩) fun q _ => ?_
  refine le_trans (le_of_eq ?_) (xLevel_le_of_visible_mono (μ := Term.idSubst)
    (le_of_eq (nPars_insert_know M' v)) fun k hk => ?_)
  · rfl
  · simpa using xVisibleAt_insert_know M' v hk

/-- The node half on its own. -/
theorem xLevelSum_le_of_rule_node [Finite ι] (i : ι) {Γ₁ Γ₂ : XSystem S α ι}
    {τ' : S.Srt} {M' : Term S α τ'} {v : Val S α ι τ'} {τ : S.Srt} {M : Term S α τ}
    {w : Val S α ι τ} (hrule : XRule (Γ₁ ++ Γ₂) M w)
    (hnode : (⟨τ', v i⟩ : STerm S α) ∈ (w i).subterms) (hprec : XPrec (Γ₁ ++ Γ₂) M M') :
    xLevelSum R (Γ₁ ++ XItem.know M' v :: Γ₂) ≤ xLevelSum R (Γ₁ ++ Γ₂) :=
  xLevelSum_le_of_rule_sub i ⟨τ, M, w, hrule, hnode, hprec⟩

/-- **And at a block with one environment rule in it**, which is `Context-1`: the thesis' detour
through `Σ₁'` — the same step with that rule left out — composed with the fact that the rule adds
no secret and lowers no level (procedure.tex:7065–7108). -/
theorem xLevelSum_le_of_block_rule (i : ι) {μ : Subst S α α}
    {xs : List (Sigma α)} {Γ₁ Γ₂ B₁ B₂ : XSystem S α ι}
    {τ' : S.Srt} {M' : Term S α τ'} {v : Val S α ι τ'}
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hpar : ∀ jt ∈ B₁ ++ B₂, XItem.par jt = none)
    (hfr : ∀ jt ∈ B₁ ++ B₂, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂))
    (hB : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∉ B₁ ++ B₂)
    (hv : (∃ (τ : S.Srt) (Mu : Term S α τ) (w : Val S α ι τ),
        XRule (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) Mu w ∧
        (⟨τ', Val.isubst (diag μ) v i⟩ : STerm S α) ∈ (w i).subterms ∧
        XPrec (xSubstFo μ (Γ₁ ++ (B₁ ++ B₂) ++ Γ₂) ++ xRecordsFo xs μ) Mu M')) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ (B₁ ++ XItem.know M' v :: B₂) ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ Γ₂) := by
  have : Finite ι := Finite.of_subsingleton
  rw [substFo_block_cut (XItem.know M' v)]
  refine le_trans ?_ (xLevelSum_le_of_block i hwf hwf' hstrat hpar hfr hB)
  have h := xLevelSum_le_of_rule_sub (R := R) (Γ₁ := xSubstFo μ (Γ₁ ++ B₁))
    (Γ₂ := xSubstFo μ (B₂ ++ Γ₂) ++ xRecordsFo xs μ) (M' := M') (v := Val.isubst (diag μ) v)
    i (by
      obtain ⟨τ, Mu, w, hr, hnode, hprec⟩ := hv
      refine ⟨τ, Mu, w, ?_, hnode, ?_⟩
      · rw [substFo_block_cut']; exact hr
      · rw [substFo_block_cut']; exact hprec)
  rw [substFo_block_cut'] at h
  exact h

/-- **The third component's bound at `Context-1` with the step's rule taken from the closure.** The
rule's membership is read only at the node its right-hand side contributes, so this is the proof
below at that lemma's closure variant. -/
theorem xLevelSum_le_context₁_renClosureInj (i : ι) {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
        ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂)) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ Γ₂) :=
  xLevelSum_le_of_block_rule i hwf hwf' hstrat (par_eq_none_of_mem_blockFree d)
    (fun jt hjt p hp => by
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_blockFree d jt hjt p hp
      exact hYnew q hq)
    (fun υ N u => not_know_mem_blockFree d N u)
    (xContext₁_node_renClosureInj i d hr hrules hsame hunif rfl)


/-- **So `Context-1` does not raise the third component** once the first has not moved: the block
cut at the rule it adds is rule-free, and the rule itself costs nothing. -/
theorem xLevelSum_le_context₁ (i : ι) {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
        ++ xRecordsFo xs μ))
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂)) :
    xLevelSum R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      ≤ xLevelSum R (Γ₁ ++ Γ₂) :=
  xLevelSum_le_of_block_rule i hwf hwf' hstrat (par_eq_none_of_mem_blockFree d)
    (fun jt hjt p hp => by
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_blockFree d jt hjt p hp
      exact hYnew q hq)
    (fun υ N u => not_know_mem_blockFree d N u)
    (xContext₁_node i d hr hrules hsame hunif rfl)

end SecrInsert


/-! ## `lem:secrets` at a pre-resolved system: the second condition is vacuous

A secret's second negative condition is "no constraint `X ▷? s` with `X ⪯ M₀` has `t` **strictly
inside** `s`". At a **pre-resolved** system every constraint asks for a variable
(`def:syst_particuliers`), and nothing sits strictly inside a variable — so the condition holds for
free.

That matters out of proportion to its triviality, because the endgame's `(ii)` step is the **only**
consumer of the minimality of `M₁σ'`: discharging it by pre-resolvedness removes `XSecrWit`,
`exists_minimal_xSecrWit`, `xPrecS_of_xPrec_ded` and the second appeal to property (P′) from the
proof. And `lem:term_princ` compares systems *saturated for the priority rules*, which is to say
pre-resolved — so this is the form the measure actually needs.

What the variant still needs is the transport hypothesis `hprec`, because the transport branch of
(P′) is reachable at a pre-resolved system too: a node of `u` may sit inside what `μ` puts at a
variable whatever the constraints look like.
-/

section PreResolvedNode

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **Nothing sits strictly inside what a pre-resolved constraint asks for.** -/
theorem not_isProperSubterm_of_preResolved (hpre : XPreResolved Γ) {τ : S.Srt} {X : α τ}
    {s : Val S α ι τ} (hit : XItem.ded X s ∈ Γ) {υ : S.Srt} (u : Term S α υ) (i : ι) :
    ¬ IsProperSubterm u (s i) := by
  obtain ⟨x, rfl⟩ := hpre.varRhs _ hit
  exact IsProperSubterm.var_inv

end PreResolvedNode

section SecrPreResolved

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}
  {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}


/-- **`lem:secrets` at a pre-resolved system**, with no minimality and no second appeal to (P′). -/
theorem xSecrSet_subset_image_subst_of_preResolved (i : ι) (hwf : XSysWF Γ)
    (hstrat : XStrat Γ) (hpre : XPreResolved Γ)
    (hprec : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrecS Γ (⟨τ, M⟩ : STerm S α) ⟨τ', N⟩ →
        XPrecS Γ' (⟨τ, M.subst ρ⟩ : STerm S α) ⟨τ', N.subst ρ⟩)
    (hlev : ∀ {τ τ' : S.Srt} (M : Term S α τ) (N : Term S α τ'),
      ↑M.varFinset ⊆ xPars Γ ∪ xDed Γ → XPrec Γ M N → XPrec Γ' (M.subst ρ) (N.subst ρ))
    (hrep : ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XDed (xFactsNorm R Γ) M t →
      XDed (xFactsNorm R Γ') (M.subst ρ) (Val.isubst (diag μ) t))
    (hrules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ' M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag μ) t₀) :
    xSecrSet R Γ' ⊆ (fun q : STerm S α => (⟨q.1, q.2.subst μ⟩ : STerm S α)) '' xSecrSet R Γ := by
  rintro ⟨υ, u⟩ ⟨τ₀, MF, t₀', hrule', ⟨j₀, hsub'⟩, hno₂, hno₃⟩
  · dsimp only at hno₂ hno₃ hsub'
    obtain ⟨M₀, t₀, hrule, rfl, rfl⟩ := hrules τ₀ MF t₀' hrule'
    rw [Subsingleton.elim j₀ i, isubst_diag_apply] at hsub'
    rcases xSecrCases_of_isProperSubterm_rule hwf hstrat hprec hrep hrules hrule hsub' with
      ⟨τ₁, M₁, t₁, q, hrule₁, hprop₁, hueq, hpe⟩ | ⟨τ₂, X, s, hit, hprop, hpx⟩ |
        ⟨N, hN, hpN⟩
    · refine ⟨⟨υ, q⟩, ⟨τ₁, M₁, t₁, hrule₁, ⟨i, hprop₁⟩, ?_, ?_⟩, by rw [hueq]⟩
      · exact fun υ₂ Y w hw _ j hps =>
          not_isProperSubterm_of_preResolved hpre hw q j hps
      · intro N hpN hNd
        refine hno₃ (N.subst ρ) ?_ ?_
        · exact (hlev N M₁ (varFinset_subset_of_xDedNorm hwf hNd) hpN).trans
            (xPrec_of_xPrecSEq hpe)
        · have h1 := hrep N (fun _ : ι => q) hNd
          have h2 : Val.isubst (diag μ) (fun _ : ι => q) = fun _ : ι => u := by
            funext j
            simp only [isubst_diag_apply]
            exact hueq.symm
          rwa [h2] at h1
    · exact absurd hprop (hno₂ τ₂ X s hit hpx i)
    · exact absurd hN (hno₃ N hpN)

end SecrPreResolved


/-! ## Why a repeated `Relate` is immediately undone

`Relate` adds `X₀ ▷? t₀` and `∀∅. X₀ ⋈ M₀` for a rule `M₀ ▷ t₀` of `Φ`, with `X₀` **fresh**.
Firing it twice on the same rule therefore leaves two constraints asking for the *same* value — and
that is exactly `Coalesce`'s premise, so the second firing is undone at once, the rule keeping the
constraint of smaller arity, which is the first one. The lemma below is that observation: the data
a repeated `Relate` leaves is `Coalesce`'s data.

This is the evidence for making `Relate` one-shot (idea 3 of the refactor), and it also says why the
obvious premise for doing so does **not** work: `Relate`'s equation is written at a *fresh*
variable, so "the equation is new" is vacuous.
-/

section RelateRepeat

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **Two constraints on the same value are `Coalesce`'s premise.** -/
theorem xStep_coalesce_of_two_ded {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    XStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (some (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :=
  XStep.coalesce hne

end RelateRepeat

/-! ## The invariants §4.5 reads the measure under

`XPhaseOkBut` has six fields, four about the system alone and two about the pair of the system and
an assignment of recipes. §4.5 never reads an assignment, and the two it does not read are exactly
the ones that stop the bundle from travelling: `XPhaseOkBut.step` asks for the *new* assignment's
arity bound and avoidance at every step, which only the phase's own construction knows. Dropping
them leaves a bundle that a step carries with no hypothesis at all. -/

section SysOk

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Δ Θ : XSystem S α ι}

/-- **What §4.5 reads the measure under**: the four conditions of `XPhaseOkBut` that are about the
system alone. -/
structure XSysOk (Γ : XSystem S α ι) : Prop where
  /-- The system is well formed, which is §4.3's stratification invariant. -/
  wf : XSysWF Γ
  /-- And stratified in the sense of `prop:inv_strat`. -/
  strat : XStrat Γ
  /-- §4.1's kinds of variable are separated. -/
  sep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ
  /-- And what the system leaves not pre-resolved sits inside what it normalises (`lem:nps`). -/
  nps : XNpsOk Γ

/-- **The phase's invariant gives it**, which is how a system a standard derivation reaches comes
by it. -/
theorem XPhaseOkBut.toSysOk {rc : Subst S α α} (h : XPhaseOkBut Γ rc) : XSysOk Γ :=
  ⟨h.wf, h.strat, h.sep, h.nps⟩

theorem XPhaseOk.toSysOk {rc : Subst S α α} (h : XPhaseOk Γ rc) : XSysOk Γ :=
  h.toXPhaseOkBut.toSysOk

/-- **And a renaming keeps all four**, which is what replaying a phase at a renamed system reads of
its starting point. Each component is a reading the renaming carries; the two negative ones — a
variable the system does not introduce, two distinct constraint variables asking for one value —
are where invertibility enters. -/
theorem xSysOk_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) (h : XSysOk Γ) :
    XSysOk (xRen ρ Γ) :=
  ⟨xSysWF_ren hinv h.wf, xStrat_ren hinv.injective h.strat, xSep_ren hinv h.sep,
    xNpsOk_ren hinv h.nps⟩

/-- **A pre-resolution step keeps all four**, by the lemmas `XPhaseOkBut.step` reads them off —
and, no assignment being mentioned, with nothing left to discharge. -/
theorem XSysOk.step (h : XSysOk Γ) (hstep : XStep Γ (some Δ)) : XSysOk Δ :=
  ⟨xSysWF_of_step h.wf hstep, xStrat_of_step h.wf h.strat hstep, sep_of_step hstep h.sep,
    xNpsOk_of_step hstep h.nps⟩

/-- **And so does a `Discard` step**: the value that disappears is the one its rule carried, and the
equation it records introduces nothing. -/
theorem XSysOk.discardStep (h : XSysOk Γ) (hstep : XDiscardStep Γ Δ) : XSysOk Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
    refine ⟨h.wf.discard hN, h.strat.discard, ?_, xNpsOk_discard h.nps⟩
    refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h.sep
    · rcases List.mem_append.mp hjt with hj | hj
      · exact valVars_subset_xValVars (List.mem_append_left _ hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · simp [XItem.valVars]
        · exact valVars_subset_xValVars (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · rcases List.mem_append.mp hjt with hj | hj
      · exact mem_xIntro_of_mem (List.mem_append_left _ hj) hp
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [XItem.intro_eqn] at hp
          exact absurd hp (by simp)
        · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) hp

/-- **So a step of the priority phase keeps it**, whichever of the four rules it is. -/
theorem XSysOk.prioStep (h : XSysOk Γ) (hstep : XPrioStep Γ Δ) : XSysOk Δ := by
  cases hstep with
  | pre hstep => exact h.step hstep
  | discard hded hN hprec => exact h.discardStep (.mk hded hN hprec)

/-- And a run of the pre-resolution rules. -/
theorem XSysOk.preStar (h : XSysOk Γ) (hrun : XPreStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

/-- And a `Discard` phase. -/
theorem XSysOk.discardStar (h : XSysOk Γ) (hrun : XDiscardStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.discardStep hstep

/-- And the whole priority phase. -/
theorem XSysOk.prioStar (h : XSysOk Γ) (hrun : XPrioStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.prioStep hstep

/-- **And a `Relate` step keeps it**: the value it publishes is one the system already had, and the
variable it introduces is fresh, so the kinds stay separated; the other three are the step's own
per-rule lemmas. This is `XPhaseOkBut.relate` with the two recipe conditions — and so the choice of
the new assignment — left out. -/
theorem XSysOk.relate (h : XSysOk Γ) {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    XSysOk (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have hvalt₀ : Val.vars t₀ ⊆ xValVars Γ := fun q hq => Set.mem_biUnion hrule hq
  have hval : ∀ jt ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      XItem.valVars jt ⊆ xValVars Γ := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact fun q hq => Set.mem_biUnion hj hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      exacts [hvalt₀, by simp [XItem.valVars], hvalt₀]
  refine ⟨h.wf.relate hrule fun hc => hX₀ (mem_xVars_of_mem_xIntro hc), h.strat.relate X₀ M₀ t₀,
    ?_, xNpsOk_relate h.nps⟩
  refine sep_of_items hval (fun jt hjt p hp => ?_) h.sep
  rcases List.mem_append.mp hjt with hj | hj
  · exact Or.inl (mem_xIntro_of_mem hj hp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.intro, XItem.bound] using hp
      exact Or.inr fun hc => hX₀ (Or.inl (Or.inl (xValVars_subset_of_items hval hc)))
    · exact absurd hp (by simp [XItem.intro])
    · exact absurd hp (by simp [XItem.intro, XItem.bound])

/-- **A `Constrain` step keeps it**: the equality it solves carries no constraint and the unifier it
applies creates no variable the system did not have. -/
theorem XSysOk.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} (h : XSysOk (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v) :
    XSysOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) :=
  ⟨h.wf.constrain (μ := μ) hxsnd hxsfresh, xStrat_constrain h.strat,
    sep_constrain hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h.sep,
    xNpsOk_constrain hunif hsupp hxs h.nps⟩

/-- **A `Narrowing` step keeps it**: the replacement changes no constraint's term, which is
`prop:inv_calN` at that rule, and the rule's own variables are fresh. -/
theorem XSysOk.narrowing {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XSysOk Γ)
    (hstep : XNarrowStep R Γ Δ) : XSysOk Δ := by
  cases hstep with
  | @mk Γ' e l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo
      hlfresh ht₀vars hμvars =>
    exact ⟨xSysWF_narrowing hrvars hunif hnar hnorm hxsnd hxsfresh h.nps h.wf,
      xStrat_narrowing hrvars hunif hnar hnorm h.nps h.strat,
      sep_narrowing hrvars hnar hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hlfresh
        (fun p hp => xPhiVars_subset_xValVars Γ (ht₀vars p hp)) h.sep,
      xNpsOk_narrowing hl hunif hnar hsupp hxs hnorm h.nps⟩

/-- **A `Context-2` step keeps it**: its block's constraints are fresh and ask for the
decomposition's own variables. -/
theorem XSysOk.context₂ {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XSysOk Γ)
    (hstep : XContext₂Step R Γ Δ) : XSysOk Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    exact ⟨xSysWF_context₂ (μ := μ) h.wf hpub' hvars' hfresh hleg hYnew' hYinj hxsnd hxsfresh,
      xStrat_context₂ d hYnew' h.strat,
      sep_context₂ d hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew
        hqfresh h.sep,
      xNpsOk_context₂ hunif hsupp hxs h.nps⟩

/-- **And a `Context-1` step**, whose block adds the one environment rule as well. -/
theorem XSysOk.context₁ {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XSysOk Γ)
    (hstep : XContext₁Step R Γ Δ) : XSysOk Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    refine ⟨xSysWF_context₁ h.wf hrvars hsame hfresh
        (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls hYnew' hYinj
        hxsnd hxsfresh,
      xStrat_context₁ d hproper ?_ hrules hsame hunif hYnew' h.strat,
      sep_context₁ d ?_ hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew
        hqfresh h.sep,
      xNpsOk_context₁ hunif hsupp hxs h.nps⟩
    · obtain ⟨q, hq, hsub, -⟩ := hr
      exact ⟨q, hq, hsub⟩
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := hrvars p (Finset.mem_coe.mp hp)
      exact Set.mem_biUnion hq (Finset.mem_coe.mpr hpq)

/-- **And a main rule keeps it, whichever of the six it is.** A phase begins with an `XMainStep` and
nothing finer, so this is what the derivation-level plank of the bridge needs: the three rules with
bundled relations are rebuilt from the constructor's own fields, `Constrain` and `Relate` read their
lemmas directly, and `Discard` is a priority step. -/
theorem XSysOk.mainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XSysOk Γ)
    (hstep : XMainStep R Γ Δ) : XSysOk Δ := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact h.narrowing (.mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo
      hlfresh ht₀vars hμvars hmgu ht₀st)
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact h.constrain hunif hsupp hxs hxsnd hxsfresh hμimg hμvars
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact h.context₁ (.mk hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix)
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact h.context₂ (.mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ
      hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix)
  | relate X₀ hrule hX₀ => exact h.relate hrule hX₀
  | discard hded hN hprec => exact h.discardStep (.mk hded hN hprec)

end SysOk

end Procedure
