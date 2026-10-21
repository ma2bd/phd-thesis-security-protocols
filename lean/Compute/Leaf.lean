import Compute.Carry
import Procedure.Backward

/-!
# The leaf the verdict tests: a resolved system with its pending equations appended

The walk (`Compute/Carry.lean`) ends at a leaf `Λ` with pending equations `P`, the input's solution
solving `Λ` together with α-variants of `P`. The verdict reads one system: the leaf with the pending
equations appended, their binders renamed to fresh names — α-variants the tool computes — and the
leaf's records substituted into them, so that the result is a resolved, well-formed system whose
equations mention parameters, constrained variables and binders only (`XSysWF`). This file has the
pieces: the record substitution of a system (`recSubst`, the canonical assignment started from the
identity), equations appended to a satisfied, resolved, well-formed system (`xSatBy_append_eqns`,
`xResolved_append_eqns`, `xSysWF_append_eqns`), the assignment trimmed to the variables the leaf
reads (`rcOn`), and the transfer (`CarryAt.toLeaf`): the carried solution, trimmed, solves the leaf
with the tool's variants appended, is linked to `θ` through it, and avoids every equation's
binders.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The record substitution of a system -/

theorem XItem.bound_of_par {it : XItem S α ι} {p : Sigma α} (h : XItem.par it = some p) :
    XItem.bound it = some p := by
  cases it <;> simp_all [XItem.par, XItem.bound]

theorem XItem.bound_of_dedVar {it : XItem S α ι} {p : Sigma α} (h : XItem.dedVar it = some p) :
    XItem.bound it = some p := by
  cases it <;> simp_all [XItem.dedVar, XItem.bound]

theorem XItem.bound_of_solvedSo {it : XItem S α ι} {p : Sigma α}
    (h : XItem.solvedSo it = some p) : XItem.bound it = some p := by
  cases it <;> simp_all [XItem.solvedSo, XItem.bound]

section RecSubst

variable [DecidableEq (Sigma α)]

/-- **`σ` as a substitution**: the canonical assignment started from the identity, so that a
variable `σ` resolves is sent to its record (the records of the variables that record mentions
substituted in turn) and every other variable to itself. -/
def recSubst (Λ : XSystem S α ι) : Subst S α α :=
  (canonFrom (fun _ x => Term.var x) (dsubstVars S α ι) Λ).1

theorem recSubst_of_not_mem {Λ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    (h : (⟨τ, X⟩ : Sigma α) ∉ xSolvedSo Λ) : recSubst Λ τ X = Term.var X :=
  canonFrom_rc_of_not_mem h

/-- **An assignment absorbing the records reads through `σ`**: `σλ = λ`, `def:solutions_sce`(v). -/
theorem recSubst_absorb [Kinds S] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Λ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Λ)
    (τ : S.Srt) (X : α τ) : (recSubst Λ τ X).subst rc = rc τ X := by
  have h := subst_replaceConsts_canonFrom (ρ₂ := fun _ => none) (rc₀ := fun _ x => Term.var x)
    (lv₀ := dsubstVars S α ι) (rc := rc) (V := Set.univ) Λ
    (fun υ Z _ => by rw [replaceConsts_none, Term.subst_var])
    (fun υ Z M hmem _ => ⟨eq_subst_of_solSo_mem hsat hmem,
      fun ⟨_, hf, _⟩ => by simp [Replaced] at hf, Set.subset_univ _⟩) τ X (Set.mem_univ _)
  rwa [replaceConsts_none] at h

theorem substSo_recSubst [Kinds S] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Λ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Λ)
    (e : XItem S α ι) :
    XItem.substSo rc (XItem.substSo (recSubst Λ) e) = XItem.substSo rc e := by
  have key : ∀ {τ : S.Srt} (M : Term S α τ), (M.subst (recSubst Λ)).subst rc = M.subst rc :=
    fun M => by
      rw [Term.subst_subst]
      exact Term.subst_congr fun q _ => recSubst_absorb hsat q.1 q.2
  cases e <;> simp only [XItem.substSo, key]

theorem xSubstSo_recSubst [Kinds S] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Λ : XSystem S α ι} (hsat : XSatBy E R weak rc lv Λ)
    (Q : XSystem S α ι) : xSubstSo rc (xSubstSo (recSubst Λ) Q) = xSubstSo rc Q := by
  rw [xSubstSo, xSubstSo, xSubstSo, List.map_map]
  exact List.map_congr_left fun e _ => substSo_recSubst hsat e

/-- **`σ`'s images are public recipes over the parameters and the constrained variables**, at every
variable the system binds on the second-order side — by well-formedness, each record's recipe being
legal at its own position. -/
theorem recSubst_recipeIn [Kinds S] {Λ : XSystem S α ι} (hwf : XSysWF Λ) :
    ∀ (τ : S.Srt) (X : α τ), (⟨τ, X⟩ : Sigma α) ∈ xPars Λ ∪ xDed Λ ∪ xSolvedSo Λ →
      RecipeIn (xPars Λ ∪ xDed Λ) (recSubst Λ τ X) := by
  induction hwf with
  | nil => intro τ X h; simp [xPars, xDed, xSolvedSo] at h
  | @snoc Γ it h hb hv hr ih =>
    intro τ X hX
    have hpars : xPars Γ ∪ xDed Γ ⊆ xPars (Γ ++ [it]) ∪ xDed (Γ ++ [it]) := by
      rw [xPars_append, xDed_append]
      exact Set.union_subset_union Set.subset_union_left Set.subset_union_left
    have hmemit : it ∈ Γ ++ [it] := List.mem_append_right _ (List.mem_singleton_self _)
    simp only [xPars, xDed, xSolvedSo, Set.mem_union, Set.mem_ofPred_eq, List.map_append,
      List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hX
    by_cases hs : ∃ (τ' : S.Srt) (Z : α τ') (M : Term S α τ'), it = XItem.solSo Z M
    · obtain ⟨τ', Z, M, rfl⟩ := hs
      by_cases hZ : (⟨τ, X⟩ : Sigma α) = ⟨τ', Z⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hZ
        cases eq_of_heq hz
        rw [recSubst, canonFrom_append, canonStep_solSo_fst, updT_self]
        have hM : XRecipeOpen Γ M := hr
        refine ⟨pubTerm_subst_of_vars hM.1 fun p hp =>
          (ih p.1 p.2 (Or.inl (hM.2 (Finset.mem_coe.mpr hp)))).1, fun p hp => ?_⟩
        rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        exact hpars ((ih q.1 q.2 (Or.inl (hM.2 (Finset.mem_coe.mpr hq)))).2
          (Finset.mem_coe.mpr hpq))
      · have heq : recSubst (Γ ++ [XItem.solSo Z M]) τ X = recSubst Γ τ X := by
          rw [recSubst, canonFrom_append, canonStep_rc_of_ne fun p hp => by
            rw [XItem.solvedSo, Option.some.injEq] at hp
            exact fun hc => hZ (by rw [← hc, hp])]
          rfl
        rw [heq]
        refine (ih τ X ?_).mono hpars
        rcases hX with ((hX | hX) | (hX | hX)) | (hX | hX)
        · exact Or.inl (Or.inl hX)
        · exact absurd hX (by simp [XItem.par])
        · exact Or.inl (Or.inr hX)
        · exact absurd hX (by simp [XItem.dedVar])
        · exact Or.inr hX
        · exact absurd hX (by simp only [XItem.solvedSo, Option.some.injEq]; exact fun h => hZ h)
    · have hns : ∀ p, XItem.solvedSo it = some p → p ≠ ⟨τ, X⟩ := fun p hp => by
        cases it with
        | solSo Z M => exact absurd ⟨_, Z, M, rfl⟩ hs
        | _ => simp [XItem.solvedSo] at hp
      have heq : recSubst (Γ ++ [it]) τ X = recSubst Γ τ X := by
        rw [recSubst, canonFrom_append, canonStep_rc_of_ne hns]
        rfl
      rw [heq]
      have hsolit : XItem.solvedSo it = none := by
        cases it with
        | solSo Z M => exact absurd ⟨_, Z, M, rfl⟩ hs
        | _ => rfl
      rcases hX with ((hX | hX) | (hX | hX)) | (hX | hX)
      · exact (ih τ X (Or.inl (Or.inl hX))).mono hpars
      · -- the parameter the item publishes
        have hbd : XItem.bound it = some ⟨τ, X⟩ := XItem.bound_of_par hX.symm
        rw [recSubst_of_not_mem (hb _ (XItem.mem_intro_of_bound hbd) ∘ fun hc =>
            xBound_subset_xIntro Γ (List.mem_map.mpr (by
              obtain ⟨jt, hjt, hs'⟩ := List.mem_map.mp hc
              exact ⟨jt, hjt, XItem.bound_of_solvedSo hs'⟩)))]
        exact ⟨Specification.pubTerm_var X, fun p hp => by
          rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
          subst hp
          exact Or.inl (List.mem_map.mpr ⟨it, hmemit, hX.symm⟩)⟩
      · exact (ih τ X (Or.inl (Or.inr hX))).mono hpars
      · -- the constrained variable the item introduces
        have hbd : XItem.bound it = some ⟨τ, X⟩ := XItem.bound_of_dedVar hX.symm
        rw [recSubst_of_not_mem (hb _ (XItem.mem_intro_of_bound hbd) ∘ fun hc =>
            xBound_subset_xIntro Γ (List.mem_map.mpr (by
              obtain ⟨jt, hjt, hs'⟩ := List.mem_map.mp hc
              exact ⟨jt, hjt, XItem.bound_of_solvedSo hs'⟩)))]
        exact ⟨Specification.pubTerm_var X, fun p hp => by
          rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
          subst hp
          exact Or.inr (List.mem_map.mpr ⟨it, hmemit, hX.symm⟩)⟩
      · exact (ih τ X (Or.inr hX)).mono hpars
      · rw [hsolit] at hX; cases hX

end RecSubst

/-! ## Equations appended to a system -/

section EqnsSel

theorem xPars_eqns {Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) : xPars Q = ∅ :=
  xPars_eq_empty fun e he => by
    obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
    rfl

theorem xDed_eqns {Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) : xDed Q = ∅ := by
  ext p
  simp only [xDed, Set.mem_ofPred_eq, List.mem_map, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro e he
  obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
  exact fun h => by cases h

theorem xSolvedSo_eqns {Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) : xSolvedSo Q = ∅ := by
  ext p
  simp only [xSolvedSo, Set.mem_ofPred_eq, List.mem_map, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]
  intro e he
  obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
  exact fun h => by cases h

variable [DecidableEq (Sigma α)]

theorem xValVars_eqns {Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) : xValVars Q = ∅ := by
  ext p
  simp only [xValVars, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro e he
  obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
  simp [XItem.valVars]

/-- **The variables the assignment is read at are variables of the system.** -/
theorem xRcDom_subset_xVars (Λ : XSystem S α ι) : XRcDom Λ ⊆ xVars Λ := by
  rintro p (((h | h) | h) | ⟨it, hit, h⟩)
  · exact Or.inr (xBound_subset_xIntro Λ (xPars_subset_xBound Λ h))
  · exact Or.inr (xBound_subset_xIntro Λ (xDed_subset_xBound Λ h))
  · refine Or.inr (xBound_subset_xIntro Λ (List.mem_map.mpr ?_))
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp h
    exact ⟨it, hit, by cases it <;> simp_all [XItem.solvedSo, XItem.bound]⟩
  · exact mem_xVars_of_mem_recipeVars hit h

theorem xPreResolved_append_eqns {Λ Q : XSystem S α ι} (hpre : XPreResolved Λ)
    (hQ : ∀ e ∈ Q, XItem.IsEqn e) : XPreResolved (Λ ++ Q) := by
  rw [xPreResolved_iff_pairwise] at hpre ⊢
  have hcov : ∀ e ∈ Q, XItem.covered e = ∅ := fun e he => by
    obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ e he).exists
    rfl
  refine ⟨fun it hit => ?_, List.pairwise_append.mpr ⟨hpre.2, ?_, fun a _ b hb => ?_⟩⟩
  · rcases List.mem_append.mp hit with hit | hit
    · exact hpre.1 it hit
    · obtain ⟨Zs, τ, A, B, rfl⟩ := (hQ it hit).exists
      trivial
  · exact List.pairwise_of_forall_mem_list fun a ha b _ => by
      rw [hcov a ha]; exact Set.empty_disjoint _
  · rw [hcov b hb]; exact Set.disjoint_empty _

/-- **The second-order variables of the leaf are those of the leaf with equations appended.** -/
theorem xSoVars_subset_append_eqns {Λ Q : XSystem S α ι} (hQ : ∀ e ∈ Q, XItem.IsEqn e) :
    xSoVars Λ ⊆ xSoVars (Λ ++ Q) := by
  rintro p ⟨hp, hv⟩
  refine ⟨?_, fun hc => hv ?_⟩
  · rcases hp with hp | hp | ⟨it, hit, hp⟩
    · exact Or.inl (by rw [xDed_append]; exact Or.inl hp)
    · exact Or.inr (Or.inl (by rw [mem_xSolvedSo_append]; exact Or.inl hp))
    · exact Or.inr (Or.inr ⟨it, List.mem_append_left _ hit, hp⟩)
  · rw [xValVars_append, xValVars_eqns hQ, Set.union_empty] at hc
    exact hc

theorem xResolved_append_eqns {Λ Q : XSystem S α ι} (hres : XResolved E R Λ)
    (hQ : ∀ e ∈ Q, XItem.IsEqn e) : XResolved E R (Λ ++ Q) := by
  have hmem : ∀ it ∈ Λ ++ Q, ¬ XItem.IsEqn it → it ∈ Λ := fun it hit hn =>
    (List.mem_append.mp hit).resolve_right fun h => hn (hQ it h)
  refine ⟨xPreResolved_append_eqns hres.pre hQ, fun it hit hiseq => ?_, fun {τ u v} hmem' => ?_,
    fun {τ t} hmem' i => ?_⟩
  · refine hres.noEq it (hmem it hit fun heqn => ?_) hiseq
    obtain ⟨Zs, τ, A, B, rfl⟩ := heqn.exists
    exact hiseq
  · exact hres.neq (hmem _ hmem' fun h => by cases h)
  · exact hres.norm (hmem _ hmem' fun h => by cases h) i

end EqnsSel

section Eqns

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

theorem xRunsFrom_eqns {Γ pre : XSystem S α ι} :
    ∀ Q : XSystem S α ι, (∀ e ∈ Q, XItem.IsEqn e) → XRunsFrom E R weak rc lv Γ pre Q
  | [], _ => by simp
  | e :: Q, h => by
    rw [XRunsFrom_cons]
    refine ⟨?_, xRunsFrom_eqns Q fun e' he' => h e' (List.mem_cons_of_mem _ he')⟩
    obtain ⟨Zs, τ, A, B, rfl⟩ := (h e (List.mem_cons_self ..)).exists
    trivial

/-- **Equations cost a solution nothing.** -/
theorem xSatBy_append_eqns {Λ Q : XSystem S α ι} (hsat : XSatBy E R weak rc lv Λ)
    (hQ : ∀ e ∈ Q, XItem.IsEqn e) : XSatBy E R weak rc lv (Λ ++ Q) :=
  XSatBy.append_tail (xRunsFrom_eqns Q hQ) hsat

/-- **Equations whose binders are new and whose recipes are legal at the end keep a system well
formed**, each equation's binders disjoint from the ones before it. -/
theorem xSysWF_append_eqns {Λ : XSystem S α ι} (hwf : XSysWF Λ) :
    ∀ Q : XSystem S α ι,
      (∀ e ∈ Q, ∃ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ), e = XItem.eqn Zs M N ∧
        RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs}) M ∧
        RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs}) N ∧ ∀ z ∈ Zs, z ∉ xIntro Λ) →
      Q.Pairwise (fun e e' => ∀ Zs Zs' : List (Sigma α), e.binderList = some Zs →
        e'.binderList = some Zs' → ∀ z ∈ Zs', z ∉ Zs) →
      XSysWF (Λ ++ Q) := by
  intro Q
  induction Q using List.reverseRecOn with
  | nil => intro _ _; simpa using hwf
  | append_singleton Q e ih =>
    intro hQ hpair
    have hQ' : ∀ e' ∈ Q, ∃ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ),
        e' = XItem.eqn Zs M N ∧ RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs}) M ∧
        RecipeIn (xPars Λ ∪ xDed Λ ∪ {p | p ∈ Zs}) N ∧ ∀ z ∈ Zs, z ∉ xIntro Λ :=
      fun e' he' => hQ e' (List.mem_append_left _ he')
    have hpair' := (List.pairwise_append.mp hpair).1
    have hlast := (List.pairwise_append.mp hpair).2.2
    obtain ⟨Zs, τ, M, N, rfl, hM, hN, hfresh⟩ :=
      hQ e (List.mem_append_right _ (List.mem_singleton_self _))
    have hQe : ∀ e' ∈ Q, XItem.IsEqn e' := fun e' he' => by
      obtain ⟨_, _, _, _, rfl, -⟩ := hQ' e' he'; trivial
    have hpq : xPars (Λ ++ Q) = xPars Λ := by
      rw [xPars_append, xPars_eqns hQe, Set.union_empty]
    have hdq : xDed (Λ ++ Q) = xDed Λ := by
      rw [xDed_append, xDed_eqns hQe, Set.union_empty]
    rw [← List.append_assoc]
    refine XSysWF.snoc (ih hQ' hpair') (fun p hp => ?_) (by simp [XItem.ruleVars]) ?_
    · rw [xIntro_append, Set.mem_union, not_or]
      refine ⟨hfresh p hp, fun hc => ?_⟩
      obtain ⟨e', he', hp'⟩ := Set.mem_iUnion₂.mp hc
      obtain ⟨Zs', _, _, _, heq, -⟩ := hQ' e' he'
      rw [heq] at hp'
      exact hlast e' he' _ (List.mem_singleton_self _) Zs' Zs (by rw [heq]; rfl) rfl p hp hp'
    · change RecipeIn (xPars (Λ ++ Q) ∪ xDed (Λ ++ Q) ∪ {p | p ∈ Zs}) M ∧
        RecipeIn (xPars (Λ ++ Q) ∪ xDed (Λ ++ Q) ∪ {p | p ∈ Zs}) N
      rw [hpq, hdq]
      exact ⟨hM, hN⟩

end Eqns

/-! ## The assignment trimmed to what the leaf reads -/

section Trim

open Classical in
/-- **The assignment restricted to a set of variables**, every other variable sent to itself. -/
noncomputable def rcOn (D : Set (Sigma α)) (rc : Subst S α α) : Subst S α α :=
  fun τ y => if (⟨τ, y⟩ : Sigma α) ∈ D then rc τ y else Term.var y

theorem rcOn_of_mem {D : Set (Sigma α)} {rc : Subst S α α} {p : Sigma α} (hp : p ∈ D) :
    rcOn D rc p.1 p.2 = rc p.1 p.2 := by
  simp only [rcOn, hp, ↓reduceIte]

theorem rcOn_of_not_mem {D : Set (Sigma α)} {rc : Subst S α α} {p : Sigma α} (hp : p ∉ D) :
    rcOn D rc p.1 p.2 = Term.var p.2 := by
  simp only [rcOn, hp, ↓reduceIte]

variable [DecidableEq (Sigma α)] {rc : Subst S α α} {Λ : XSystem S α ι}

theorem rcOk_rcOn (hrc : RcOk rc Λ) : RcOk (rcOn (XRcDom Λ) rc) Λ := fun p hp => by
  rw [rcOn_of_mem (mem_xRcDom_of_mem_xPars hp)]
  exact hrc p hp

variable [Kinds S] {E R : Rules S α} {weak : Bool} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The recipes a satisfied well-formed system reads mention its parameters, or the variable
itself when that is a parameter or a binder**: a constraint's by `def:solutions_sce`'s legality, a
record's by the absorption of the record, a parameter's and a binder's being themselves. -/
theorem varFinset_rc_subset_of_satBy (hwf : XSysWF Λ) (hrc : RcOk rc Λ)
    (hsat : XSatBy E R weak rc lv Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs) :
    ∀ p ∈ XRcDom Λ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ xPars Λ ∨ q = p := by
  -- the recipe at a constraint is legal at the constraint's position
  have hded : ∀ p ∈ xDed Λ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ xPars Λ := by
    intro p hp q hq
    obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    have h := xRecipe_of_soVar hwf hrc hsat rfl (XItem.soVar_of_dedVar hd)
    rw [xPars_append]
    exact Or.inl (h.2 (Finset.mem_coe.mpr hq))
  have hpar : ∀ p ∈ xPars Λ, ∀ q ∈ (rc p.1 p.2).varFinset, q = p := by
    intro p hp q hq
    rw [hrc p hp, Term.varFinset_var, Finset.mem_singleton] at hq
    exact hq
  -- a record's recipe is over the parameters and the constrained variables
  have hsol : ∀ p ∈ xSolvedSo Λ, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ xPars Λ := by
    intro p hp q hq
    obtain ⟨it, hit, hs⟩ := List.mem_map.mp hp
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    cases it with
    | solSo X M =>
      rw [XItem.solvedSo, Option.some.injEq] at hs
      subst hs
      have hM : XRecipeOpen Γ₁ M := hwf.recipesOk_of_eq rfl
      rw [eq_subst_of_solSo_mem hsat hit, Term.varFinset_subst, Finset.mem_biUnion] at hq
      obtain ⟨y, hy, hqy⟩ := hq
      rcases hM.2 (Finset.mem_coe.mpr hy) with hyp | hyd
      · have hyp' : y ∈ xPars (Γ₁ ++ XItem.solSo X M :: Γ₂) := by
          rw [xPars_append]; exact Or.inl hyp
        rw [hpar y hyp' q hqy]
        exact hyp'
      · exact hded y (by rw [xDed_append]; exact Or.inl hyd) q hqy
    | _ => simp [XItem.solvedSo] at hs
  rintro p (((hp | hp) | hp) | ⟨it, hit, hp⟩) q hq
  · exact Or.inr (hpar p hp q hq)
  · exact Or.inl (hded p hp q hq)
  · exact Or.inl (hsol p hp q hq)
  · -- a variable of a recipe: a parameter, a constrained variable, or a binder
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    have hok := hwf.recipesOk_of_eq rfl
    have hsub : xPars Γ₁ ∪ xDed Γ₁ ⊆ xPars (Γ₁ ++ it :: Γ₂) ∪ xDed (Γ₁ ++ it :: Γ₂) := by
      rw [xPars_append, xDed_append]
      exact Set.union_subset_union Set.subset_union_left Set.subset_union_left
    have hcase : p ∈ xPars (Γ₁ ++ it :: Γ₂) ∪ xDed (Γ₁ ++ it :: Γ₂) ∨
        ∃ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          it = XItem.eqn Zs A B ∧ p ∈ Zs := by
      cases it with
      | know M t =>
        exact Or.inl (hsub ((hok : XRecipeOpen Γ₁ M).2 hp))
      | solSo X M =>
        exact Or.inl (hsub ((hok : XRecipeOpen Γ₁ M).2 hp))
      | eqn Zs A B =>
        obtain ⟨hA, hB⟩ := (hok : RecipeIn _ A ∧ RecipeIn _ B)
        rcases hp with hp | hp
        · rcases hA.2 hp with h | h
          · exact Or.inl (hsub h)
          · exact Or.inr ⟨Zs, _, A, B, rfl, h⟩
        · rcases hB.2 hp with h | h
          · exact Or.inl (hsub h)
          · exact Or.inr ⟨Zs, _, A, B, rfl, h⟩
      | _ => simp [XItem.recipeVars] at hp
    rcases hcase with (hp' | hp') | ⟨Zs, υ, A, B, rfl, hpZ⟩
    · exact Or.inr (hpar p hp' q hq)
    · exact Or.inl (hded p hp' q hq)
    · rw [(havoid Zs υ A B hit).1 p hpZ, Term.varFinset_var, Finset.mem_singleton] at hq
      exact Or.inr hq

/-- **Trimming keeps the solution**: the system reads the assignment at `XRcDom` only. -/
theorem xSatBy_rcOn (hsat : XSatBy E R weak rc lv Λ) : XSatBy E R weak (rcOn (XRcDom Λ) rc) lv Λ :=
  XSatBy.congr_rc_of_dom (fun _ hp => rcOn_of_mem (mem_xRcDom_of_mem_xDed hp))
    (fun _ hp => rcOn_of_mem (Or.inl (Or.inr hp)))
    (fun jt hjt _ hp => rcOn_of_mem (Or.inr ⟨jt, hjt, hp⟩)) hsat

/-- **The trimmed assignment mentions, at any variable, only parameters and the variable
itself** — and so avoids every binder list of variables the system does not mention. -/
theorem varFinset_rcOn_subset (hwf : XSysWF Λ) (hrc : RcOk rc Λ) (hsat : XSatBy E R weak rc lv Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs) (p : Sigma α) :
    ∀ q ∈ (rcOn (XRcDom Λ) rc p.1 p.2).varFinset, q ∈ xPars Λ ∨ q = p := by
  intro q hq
  by_cases hp : p ∈ XRcDom Λ
  · rw [rcOn_of_mem hp] at hq
    exact varFinset_rc_subset_of_satBy hwf hrc hsat havoid p hp q hq
  · rw [rcOn_of_not_mem hp, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inr hq

theorem soAvoids_rcOn_of_fresh (hwf : XSysWF Λ) (hrc : RcOk rc Λ)
    (hsat : XSatBy E R weak rc lv Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    {Zs : List (Sigma α)} (hZs : ∀ z ∈ Zs, z ∉ xVars Λ) : SoAvoids (rcOn (XRcDom Λ) rc) Zs := by
  have hdom : ∀ z ∈ Zs, z ∉ XRcDom Λ := fun z hz hc => hZs z hz (by
    rcases hc with ((h | h) | h) | ⟨it, hit, h⟩
    · exact Or.inr (xBound_subset_xIntro Λ (xPars_subset_xBound Λ h))
    · exact Or.inr (xBound_subset_xIntro Λ (xDed_subset_xBound Λ h))
    · exact Or.inr (xBound_subset_xIntro Λ (List.mem_map.mpr (by
        obtain ⟨it, hit, hs⟩ := List.mem_map.mp h
        exact ⟨it, hit, by cases it <;> simp_all [XItem.solvedSo, XItem.bound]⟩)))
    · exact mem_xVars_of_mem_recipeVars hit h)
  refine ⟨fun z hz => rcOn_of_not_mem (hdom z hz), fun υ y hy q hq hqZ => ?_⟩
  rcases varFinset_rcOn_subset hwf hrc hsat havoid ⟨υ, y⟩ q hq with h | h
  · exact hZs q hqZ (Or.inr (xBound_subset_xIntro Λ (xPars_subset_xBound Λ h)))
  · exact hy (h ▸ hqZ)

theorem soAvoids_rcOn (hwf : XSysWF Λ) (hrc : RcOk rc Λ) (hsat : XSatBy E R weak rc lv Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ}
    (hit : (XItem.eqn Zs A B : XItem S α ι) ∈ Λ) : SoAvoids (rcOn (XRcDom Λ) rc) Zs := by
  refine ⟨fun z hz => ?_, fun υ' y hy q hq hqZ => ?_⟩
  · by_cases hz' : z ∈ XRcDom Λ
    · rw [rcOn_of_mem hz']; exact (havoid Zs υ A B hit).1 z hz
    · exact rcOn_of_not_mem hz'
  · rcases varFinset_rcOn_subset hwf hrc hsat havoid ⟨υ', y⟩ q hq with h | h
    · exact not_mem_xPars_of_binder hwf ⟨υ, A, B, hit⟩ hqZ h
    · exact hy (h ▸ hqZ)

end Trim

/-! ## The carried solution, on the leaf with its pending equations -/

section Transfer

variable [DecidableEq (Sigma α)]

/-- **α-variance is transitive**, the two renamings composing and each fixing the free variables. -/
theorem AlphaEqn.trans {e e' e'' : XItem S α ι} (h : AlphaEqn e e') (h' : AlphaEqn e' e'') :
    AlphaEqn e e'' := by
  obtain ⟨Zs, τ, M, N, ζ, ζ', rfl, hinv, hfix, rfl⟩ := h
  obtain ⟨Zs₂, τ₂, M₂, N₂, η, η', heq, hinv₂, hfix₂, rfl⟩ := h'
  simp only [XItem.ren, XItem.eqn.injEq] at heq
  obtain ⟨hZ, hτ, hA, hB⟩ := heq
  subst hτ
  subst hZ
  obtain rfl := eq_of_heq hA
  obtain rfl := eq_of_heq hB
  refine ⟨Zs, τ, M, N, fun υ x => η υ (ζ υ x), fun υ x => ζ' υ (η' υ x), rfl,
    ⟨fun υ x => by simp only [hinv₂.left, hinv.left],
      fun υ x => by simp only [hinv.right, hinv₂.right]⟩, fun p hp => ?_, ?_⟩
  · change η p.1 (ζ p.1 p.2) = p.2
    rw [hfix p hp]
    exact hfix₂ p (by rw [eqnFree_ren hfix hinv.injective]; exact hp)
  · rw [XItem.ren_comp]

theorem forall₂_comp {β γ δ : Type} {Rel : β → γ → Prop} {Rel' : β → δ → Prop}
    {T : γ → δ → Prop} (hT : ∀ a b c, Rel a b → Rel' a c → T b c) :
    ∀ {l : List β} {l₁ : List γ} {l₂ : List δ},
      List.Forall₂ Rel l l₁ → List.Forall₂ Rel' l l₂ → List.Forall₂ T l₁ l₂
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hab h₁, .cons hac h₂ => .cons (hT _ _ _ hab hac) (forall₂_comp hT h₁ h₂)

variable [Kinds S] {E R : Rules S α} {V : Set (Sigma α)} {θ : Subst S α α}

/-- **The carried solution solves the leaf with the tool's variants of its pending equations
appended**, the records substituted into them: the assignment trimmed to what the leaf reads
avoids the variants' fresh binders outright, the link moves from the carried variants to the tool's
(`xEqv_alpha_lists`) and does not see the records (`xSubstSo_recSubst`), and the appended
equations cost the solution nothing. -/
theorem CarryAt.toLeaf {Λ P : XSystem S α ι} (h : CarryAt E R V θ Λ P) (hwf : XSysWF Λ)
    (hV : V ⊆ XRcDom Λ) (hP : ∀ e ∈ P, PendOk Λ e) {Q' : XSystem S α ι}
    (hQ' : List.Forall₂ AlphaEqn P Q')
    (hbind : ∀ e ∈ Q', ∀ Zs : List (Sigma α), e.binderList = some Zs → ∀ z ∈ Zs, z ∉ xVars Λ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R false rc lv (Λ ++ xSubstSo (recSubst Λ) Q') ∧
      RcOk rc (Λ ++ xSubstSo (recSubst Λ) Q') ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Λ ++ xSubstSo (recSubst Λ) Q' → SoAvoids rc Zs) ∧
      XLinked V θ rc (Λ ++ xSubstSo (recSubst Λ) Q') ∧
      ∀ p : Sigma α, ∀ q ∈ (rc p.1 p.2).varFinset, q ∈ xPars Λ ∨ q = p := by
  obtain ⟨rc, lv, P', hsat, hrcOk, havoid, halpha, havoidP, hlink⟩ := h
  have hQeqn : ∀ e ∈ Q', XItem.IsEqn e := fun e he =>
    (exists_of_forall₂_mem' hQ' he).choose_spec.2.isEqn'
  have hQ'' : ∀ e ∈ xSubstSo (recSubst Λ) Q', XItem.IsEqn e := fun e he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact XItem.IsEqn.substSo (hQeqn e' he')
  have hsat' := xSatBy_rcOn hsat
  have hrcOk' := rcOk_rcOn hrcOk
  have hvars := varFinset_rcOn_subset hwf hrcOk hsat havoid
  have hkeep : xKeep Λ ⊆ XRcDom Λ := fun p hp => by
    rcases hp with hp | hp | hp
    · exact mem_xRcDom_of_mem_xPars hp
    · exact mem_xRcDom_of_mem_xDed hp
    · exact Or.inl (Or.inr hp)
  -- the free variables of the variants are variables the leaf keeps
  have hfreeP' : ∀ e' ∈ P', e'.eqnFreeOf ⊆ XRcDom Λ := fun e' he' => by
    obtain ⟨e, he, hα⟩ := exists_of_forall₂_mem' halpha he'
    rw [hα.eqnFreeOf_eq]
    exact (hP e he).eqnFreeOf_subset.trans hkeep
  have hfreeQ' : ∀ e' ∈ Q', e'.eqnFreeOf ⊆ XRcDom Λ := fun e' he' => by
    obtain ⟨e, he, hα⟩ := exists_of_forall₂_mem' hQ' he'
    rw [hα.eqnFreeOf_eq]
    exact (hP e he).eqnFreeOf_subset.trans hkeep
  -- the trimming does not see the leaf nor the carried variants
  have hagree : ∀ it ∈ Λ ++ P', ∀ p ∈ XItem.recipeVars it,
      rcOn (XRcDom Λ) rc p.1 p.2 = rc p.1 p.2 := by
    intro it hit p hp
    rcases List.mem_append.mp hit with hit | hit
    · exact rcOn_of_mem (Or.inr ⟨it, hit, hp⟩)
    · obtain ⟨Zs, τ, M, N, rfl⟩ := (exists_of_forall₂_mem' halpha hit).choose_spec.2.isEqn'.exists
      by_cases hpZ : p ∈ Zs
      · rw [(havoidP _ hit Zs rfl).1 p hpZ]
        by_cases hpD : p ∈ XRcDom Λ
        · rw [rcOn_of_mem hpD, (havoidP _ hit Zs rfl).1 p hpZ]
        · exact rcOn_of_not_mem hpD
      · exact rcOn_of_mem (hfreeP' _ hit ⟨hp, hpZ⟩)
  have hlink' : XLinked V θ (rcOn (XRcDom Λ) rc) (Λ ++ P') := fun p hp => by
    rw [xSubstSo_congr_recipeVars hagree, rcOn_of_mem (hV hp)]
    exact hlink p hp
  -- the trimmed assignment avoids the carried variants and the tool's
  have havoidP' : ∀ e ∈ P', AvoidsEqn (rcOn (XRcDom Λ) rc) e := by
    intro e he Zs hZs
    have h₀ := havoidP e he Zs hZs
    refine ⟨fun z hz => ?_, fun p hp hpZ q hq => ?_⟩
    · by_cases hzD : z ∈ XRcDom Λ
      · rw [rcOn_of_mem hzD]; exact h₀.1 z hz
      · exact rcOn_of_not_mem hzD
    · rw [rcOn_of_mem (hfreeP' e he hp)] at hq
      exact h₀.2 p hp hpZ q hq
  have havoidQ' : ∀ e ∈ Q', AvoidsEqn (rcOn (XRcDom Λ) rc) e := by
    intro e he Zs hZs
    have hfresh := hbind e he Zs hZs
    refine ⟨fun z hz => rcOn_of_not_mem fun hc => hfresh z hz (xRcDom_subset_xVars Λ hc),
      fun p hp hpZ q hq => ?_⟩
    rcases hvars p q hq with h | h
    · exact fun hqZ => hfresh q hqZ (Or.inr (xBound_subset_xIntro Λ (xPars_subset_xBound Λ h)))
    · exact fun hqZ => hpZ (h ▸ hqZ)
  have hPQ : List.Forall₂ AlphaEqn P' Q' :=
    forall₂_comp (Rel := AlphaEqn) (Rel' := AlphaEqn) (T := AlphaEqn)
      (fun _ _ _ hab hac => AlphaEqn.trans (AlphaEqn.symm hab) hac) halpha hQ'
  have hlinkQ : XLinked V θ (rcOn (XRcDom Λ) rc) (Λ ++ Q') := fun p hp =>
    xEqv_alpha_lists hPQ havoidP' havoidQ' (hlink' p hp)
  refine ⟨rcOn (XRcDom Λ) rc, lv, xSatBy_append_eqns hsat' hQ'', fun p hp => ?_, ?_, ?_, hvars⟩
  · rw [xPars_append, xPars_eqns hQ'', Set.union_empty] at hp
    exact hrcOk' p hp
  · intro Zs υ A B hit
    rcases List.mem_append.mp hit with hit | hit
    · exact soAvoids_rcOn hwf hrcOk hsat havoid hit
    · obtain ⟨e, he, heq⟩ := List.mem_map.mp hit
      have hZs : e.binderList = some Zs := by
        rw [← XItem.binderList_substSo (recSubst Λ) e, heq]
        rfl
      exact soAvoids_rcOn_of_fresh hwf hrcOk hsat havoid (hbind e he Zs hZs)
  · intro p hp
    have hQsub : xSubstSo (rcOn (XRcDom Λ) rc) (xSubstSo (recSubst Λ) Q')
        = xSubstSo (rcOn (XRcDom Λ) rc) Q' := xSubstSo_recSubst hsat' Q'
    have heq : xSubstSo (rcOn (XRcDom Λ) rc) (Λ ++ xSubstSo (recSubst Λ) Q')
        = xSubstSo (rcOn (XRcDom Λ) rc) (Λ ++ Q') := by
      simp only [xSubstSo, List.map_append] at hQsub ⊢
      rw [hQsub]
    rw [heq]
    exact hlinkQ p hp

end Transfer

end Compute
