import Procedure.SoUnif
import Procedure.Strat

/-!
# The link survives a step (`def:solutions_sce`(vi) along a derivation)

Completeness (`prop:completude`) is proved for *assignments*: the rules' completeness lemmas take an
assignment `rc` satisfying the system and produce one, `rc'`, satisfying the system the step
reaches. A solution `θ ⊨ Σ` of `def:solutions_sce` is more than that — it is a substitution of the
fixed variables `𝒴` of the initial problem, related to the assignment through the equations of `Ψ`
(`XLinked`) — and the equivalence verdict of §4.4 needs the solution, not the assignment: it asks
whether every solution of one problem is a solution of the other, and the resolved system the search
reaches has to be one the *same* `θ` solves.

What a step has to hand over for the link to be carried is `XLinkStep`: whatever the equations of
the system identified, those of the new system still identify — the equations are carried, and
substituting the recipes keeps their instances — and on the second-order variables the system has
introduced, the thesis' `dom(λ)` (`xSoDom`: those its constraints bind and those `σ` has resolved),
the new assignment is identified with the old one by the new equations. Along a run that is
transitive, and at the end `XLinked Y θ rc Γ` becomes `XLinked Y θ rc' Λ` for any `Y ⊆ dom(λ)` —
which the initial problem's variables are, and stay, every rule keeping that domain.

The domain is not `intro(Σ)`: a step may trim the assignment to the identity away from where the
system reads it (`exists_rcOff_of_satBy`), which moves it on first-order variables the system binds
but never reads, and the link has nothing to say there.

The constructors below are the three ways a rule meets it. `xLinkStep_same`: the assignment does not
move and the equations are kept as items (`Relate`, `Constrain`, `Narrowing`, the `Context` rules'
equation side). `xLinkStep_of_agree`: the assignment moves only on fresh variables, and the
equations of the new system are the old ones substituted by a record the new assignment absorbs
(`Project`, `Imitate`). `xLinkStep_of_eqv`: the assignment moves, but each recipe is identified with
the one it replaces by an equation of the new system — the one `Discard` or a `Context` rule
records, or those `Coalesce` reads — both assignments avoiding the equations' binders, which is what
lets an instance of an old equation be rebuilt as an instance of the new one.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The domain of the assignment -/

section SoDom

/-- **The second-order variables a system has introduced**: those its constraints bind and those
`σ` has resolved — the thesis' `dom(λ)`, read off the encoding. -/
def xSoDom (Γ : XSystem S α ι) : Set (Sigma α) := xDed Γ ∪ xSolvedSo Γ

theorem xSoDom_subset_xRcDom [DecidableEq (Sigma α)] (Γ : XSystem S α ι) :
    xSoDom Γ ⊆ XRcDom Γ := fun _ hp =>
  hp.elim (fun h => Or.inl (Or.inl (Or.inr h))) fun h => Or.inl (Or.inr h)

theorem xSoDom_mono {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xSoDom Γ ⊆ xSoDom Δ := by
  rintro p (hp | hp)
  · obtain ⟨it, hit, he⟩ := List.mem_map.mp hp
    exact Or.inl (List.mem_map.mpr ⟨it, h hit, he⟩)
  · exact Or.inr (xSolvedSo_mono h hp)

@[simp] theorem mem_xDed_cons {it : XItem S α ι} {Δ : XSystem S α ι} {p : Sigma α} :
    p ∈ xDed (it :: Δ) ↔ XItem.dedVar it = some p ∨ p ∈ xDed Δ := by
  simp only [xDed, Set.mem_ofPred_eq, List.map_cons, List.mem_cons, eq_comm]

@[simp] theorem XItem.solvedSo_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).solvedSo = it.solvedSo := by cases it <;> rfl

@[simp] theorem xSolvedSo_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xSolvedSo (xSubstFo μ Γ) = xSolvedSo Γ := by
  ext p
  simp only [xSolvedSo, Set.mem_ofPred_eq, xSubstFo, List.map_map, Function.comp_def,
    XItem.solvedSo_substFo]

theorem XItem.solvedSo_narrows {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) : jt.solvedSo = it.solvedSo := by cases h <;> rfl

theorem xSolvedSo_forall₂ {ρ : ElemRepl S α} {B A : XSystem S α ι}
    (h : List.Forall₂ (XItem.Narrows ρ) B A) : xSolvedSo A = xSolvedSo B := by
  ext p
  rw [xSolvedSo, xSolvedSo, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    map_forall₂_eq (fun _ _ => XItem.solvedSo_narrows) h]

/-- The recipes an item mentions are read by the assignment. -/
theorem recipeVars_subset_xRcDom [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {it : XItem S α ι}
    (hit : it ∈ Γ) :
    XItem.recipeVars it ⊆ XRcDom Γ := fun _ hp => Or.inr ⟨it, hit, hp⟩

end SoDom

/-! ## The relation -/

section LinkStep

/-- **The link survives a step**: the equations still identify what they identified, the new
assignment is identified with the old one on the second-order variables the system has introduced,
and those are still introduced. -/
structure XLinkStep (rc : Subst S α α) (Γ : XSystem S α ι) (rc' : Subst S α α)
    (Δ : XSystem S α ι) : Prop where
  /-- Whatever the equations identified they still identify. -/
  eqv : ∀ {τ : S.Srt} {M N : Term S α τ}, XEqv (xSubstSo rc Γ) M N → XEqv (xSubstSo rc' Δ) M N
  /-- On the second-order variables the system has introduced the new assignment is identified
  with the old one. -/
  rc : ∀ p ∈ xSoDom Γ, XEqv (xSubstSo rc' Δ) (rc p.1 p.2) (rc' p.1 p.2)
  /-- And the step keeps every one of them. -/
  dom : xSoDom Γ ⊆ xSoDom Δ

theorem XLinkStep.refl (rc : Subst S α α) (Γ : XSystem S α ι) : XLinkStep rc Γ rc Γ :=
  ⟨fun h => h, fun _ _ => .refl _, fun _ hp => hp⟩

theorem XLinkStep.trans {rc rc' rc'' : Subst S α α} {Γ Δ Λ : XSystem S α ι}
    (h₁ : XLinkStep rc Γ rc' Δ) (h₂ : XLinkStep rc' Δ rc'' Λ) : XLinkStep rc Γ rc'' Λ :=
  ⟨fun h => h₂.eqv (h₁.eqv h),
    fun p hp => (h₂.eqv (h₁.rc p hp)).trans (h₂.rc p (h₁.dom hp)),
    fun _ hp => h₂.dom (h₁.dom hp)⟩

/-- **`def:solutions_sce`(vi) is carried along a step**, for any set of second-order variables the
system has introduced: `θ` was identified with the old recipe, which is identified with the new one.
-/
theorem XLinkStep.linked [Kinds S] {Y : Set (Sigma α)}
    {θ rc rc' : Subst S α α} {Γ Δ : XSystem S α ι} (h : XLinkStep rc Γ rc' Δ)
    (hY : Y ⊆ xSoDom Γ) (hl : XLinked Y θ rc Γ) : XLinked Y θ rc' Δ :=
  fun p hp => (h.eqv (hl p hp)).trans (h.rc p (hY hp))

/-- An assignment is linked to itself, by reflexivity. -/
theorem xLinked_self [Kinds S] (Y : Set (Sigma α)) (rc : Subst S α α) (Γ : XSystem S α ι) :
    XLinked Y rc rc Γ := fun _ _ => .refl _

/-- **The solution a run keeps** (`def:solutions_sce`): a `θ` linked to the assignment at the start
is a solution of the system the run reaches, with the assignment the run arrives at. -/
theorem XLinkStep.xSol [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {Y : Set (Sigma α)}
    {θ rc rc' : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ Δ : XSystem S α ι} (h : XLinkStep rc Γ rc' Δ)
    (hY : Y ⊆ xSoDom Γ) (hl : XLinked Y θ rc Γ) (hrc : RcOk rc' Δ)
    (hsat : XSatBy E R false rc' lv Δ) : XSol E R false Y θ Δ :=
  ⟨rc', lv, hrc, hsat, h.linked hY hl⟩

/-- **The link survives a permutation of the new system**: it reads membership only. -/
theorem XLinkStep.perm {rc rc' : Subst S α α} {Γ Δ Δ' : XSystem S α ι} (h : XLinkStep rc Γ rc' Δ)
    (hp : Δ.Perm Δ') : XLinkStep rc Γ rc' Δ' :=
  ⟨fun he => XEqv.mono (fun _ hit => (hp.map _).mem_iff.mp hit) (h.eqv he),
    fun p hpd => XEqv.mono (fun _ hit => (hp.map _).mem_iff.mp hit) (h.rc p hpd),
    fun _ hpd => (h.dom hpd).elim (fun hd => Or.inl (xDed_perm hp ▸ hd))
      fun hs => Or.inr (xSolvedSo_mono hp.subset hs)⟩

end LinkStep

/-! ## Equations of a substituted system -/

section Eqns

variable {rc : Subst S α α} {Γ : XSystem S α ι}

/-- An item that is an equation is an `eqn`. -/
theorem XItem.IsEqn.exists {it : XItem S α ι} (h : XItem.IsEqn it) :
    ∃ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ), it = XItem.eqn Zs A B := by
  cases it <;> simp [XItem.IsEqn] at h
  exact ⟨_, _, _, _, rfl⟩

/-- An equation of the substituted system is an equation of the system, substituted. -/
theorem exists_of_eqn_mem_xSubstSo {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (h : (XItem.eqn Zs M N : XItem S α ι) ∈ xSubstSo rc Γ) :
    ∃ A B : Term S α τ, (XItem.eqn Zs A B : XItem S α ι) ∈ Γ ∧
      A.subst rc = M ∧ B.subst rc = N := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | eqn Zs' A B =>
    rw [XItem.substSo, XItem.eqn.injEq] at heq
    obtain ⟨hτ, hZs, hA, hB⟩ := heq
    subst hτ
    subst hZs
    exact ⟨A, B, hit, eq_of_heq hA, eq_of_heq hB⟩
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- An item of a system other than the one at a cut is in the system with another item at the
cut. -/
theorem mem_replace_of_mem_of_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt kt : XItem S α ι}
    (h : it ∈ Γ₁ ++ jt :: Γ₂) (hne : it ≠ jt) : it ∈ Γ₁ ++ kt :: Γ₂ := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h hne
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- And in the system without it. -/
theorem mem_remove_of_mem_of_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (h : it ∈ Γ₁ ++ jt :: Γ₂) (hne : it ≠ jt) : it ∈ Γ₁ ++ Γ₂ := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with h | h
    · exact absurd h hne
    · exact List.mem_append_right _ h

/-- A record the assignment reads as an equation is absorbed by it. -/
theorem compSo_oneSubst_eq [DecidableEq (Sigma α)] {τ : S.Srt} {X : α τ} {M : Term S α τ}
    (hXrec : rc τ X = M.subst rc) : compSo (oneSubst X M) rc = rc := by
  funext υ y
  by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
  · obtain rfl : υ = τ := congrArg Sigma.fst hy
    obtain rfl : y = X := by simpa using hy
    rw [compSo, oneSubst_self, hXrec]
  · rw [compSo, oneSubst_of_ne X M y hy, Term.subst_var]

/-- The equations of a system are those of its narrowing. -/
theorem eqn_mem_of_forall₂_narrows {ρ : ElemRepl S α} :
    ∀ {Γ Γ' : XSystem S α ι}, List.Forall₂ (XItem.Narrows ρ) Γ Γ' →
      ∀ {Zs : List (Sigma α)} {υ : S.Srt} {A B : Term S α υ},
        (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → (XItem.eqn Zs A B : XItem S α ι) ∈ Γ'
  | _, _, .nil, _, _, _, _, h => absurd h List.not_mem_nil
  | _, _, .cons hhd htl, _, _, _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · cases hhd
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (eqn_mem_of_forall₂_narrows htl h)

end Eqns

/-! ## The three constructors -/

section Constructors

variable [DecidableEq (Sigma α)] {rc rc' : Subst S α α} {Γ Δ : XSystem S α ι}

/-- **The assignment moves only where the system does not read it**, and each equation of the
system, substituted by the new assignment, is an equation of the new system substituted by it. -/
theorem xLinkStep_of_agree (hagree : ∀ p ∈ XRcDom Γ, rc' p.1 p.2 = rc p.1 p.2)
    (heqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ →
        (XItem.eqn Zs (A.subst rc') (B.subst rc') : XItem S α ι) ∈ xSubstSo rc' Δ)
    (hdom : xSoDom Γ ⊆ xSoDom Δ) : XLinkStep rc Γ rc' Δ := by
  refine ⟨fun h => XEqv.mono_eqn (fun it hit hEqn => ?_) h,
    fun p hp => by rw [hagree p (xSoDom_subset_xRcDom Γ hp)]; exact .refl _, hdom⟩
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  have hEqn' : XItem.IsEqn jt := by cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  obtain ⟨Zs, υ, A, B, rfl⟩ := hEqn'.exists
  have hsub : ∀ C : Term S α υ,
      ↑C.varFinset ⊆ XItem.recipeVars (XItem.eqn Zs A B : XItem S α ι) →
      C.subst rc = C.subst rc' := fun C hC => subst_congr_of_vars fun υ y hy =>
    (hagree ⟨υ, y⟩ (recipeVars_subset_xRcDom hjt (hC (Finset.mem_coe.mpr hy)))).symm
  have heq : XItem.substSo rc (XItem.eqn Zs A B : XItem S α ι)
      = XItem.eqn Zs (A.subst rc') (B.subst rc') := by
    rw [XItem.substSo, hsub A Set.subset_union_left, hsub B Set.subset_union_right]
  rw [heq]
  exact heqn Zs υ A B hjt

/-- **The assignment moves**, each recipe identified with the one it replaces by the equations of
the new system — where the system reads it — and both assignments avoid every equation's
binders. An instance of an old equation is then rebuilt as an instance of the new one: the binders
are instantiated the same way on both sides, and the free variables, which the instance leaves
alone, carry recipes the equations identify. -/
theorem xLinkStep_of_eqv
    (heqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ →
        (XItem.eqn Zs (A.subst rc') (B.subst rc') : XItem S α ι) ∈ xSubstSo rc' Δ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc' Zs)
    (heqv : ∀ p ∈ XRcDom Γ, XEqv (xSubstSo rc' Δ) (rc p.1 p.2) (rc' p.1 p.2))
    (hdom : xSoDom Γ ⊆ xSoDom Δ) : XLinkStep rc Γ rc' Δ := by
  refine ⟨fun h => ?_, fun p hp => heqv p (xSoDom_subset_xRcDom Γ hp), hdom⟩
  induction h with
  | step hit σ hσ =>
    rename_i Zs τ M N
    obtain ⟨A, B, hAB, rfl, rfl⟩ := exists_of_eqn_mem_xSubstSo hit
    -- a side of the old instance is identified with the same side of the new one
    have hside : ∀ C : Term S α τ,
        ↑C.varFinset ⊆ XItem.recipeVars (XItem.eqn Zs A B : XItem S α ι) →
        XEqv (xSubstSo rc' Δ) ((C.subst rc).subst σ) ((C.subst rc').subst σ) := by
      intro C hC
      rw [Term.subst_subst, Term.subst_subst]
      refine XEqv.subst_congr_of_vars fun q hq => ?_
      by_cases hqZ : q ∈ Zs
      · rw [(havoid Zs τ A B hAB).1 q hqZ, (havoid' Zs τ A B hAB).1 q hqZ]
        exact .refl _
      · rw [Term.subst_eq_self_of_eq_var fun x hx =>
            hσ x.1 x.2 ((havoid Zs τ A B hAB).2 q.1 q.2 hqZ x hx),
          Term.subst_eq_self_of_eq_var fun x hx =>
            hσ x.1 x.2 ((havoid' Zs τ A B hAB).2 q.1 q.2 hqZ x hx)]
        exact heqv q (recipeVars_subset_xRcDom hAB (hC (Finset.mem_coe.mpr hq)))
    exact ((hside A Set.subset_union_left).trans
      (XEqv.step (heqn Zs τ A B hAB) σ hσ)).trans (hside B Set.subset_union_right).symm
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

/-- **Equations read the same under two assignments agreeing on their variables**, so whatever a
family of them identifies under one it identifies under the other, in any system carrying the
family. -/
theorem xEqv_mono_of_agree {rc₁ rc₂ : Subst S α α} {Ψ Δ : XSystem S α ι}
    (hsub : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → (XItem.eqn Zs A B : XItem S α ι) ∈ Δ)
    (hagree : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → ∀ p ∈ A.varFinset ∪ B.varFinset,
        rc₂ p.1 p.2 = rc₁ p.1 p.2)
    {τ : S.Srt} {M N : Term S α τ} (h : XEqv (xSubstSo rc₁ Ψ) M N) : XEqv (xSubstSo rc₂ Δ) M N := by
  refine XEqv.mono_eqn (fun it hit hEqn => ?_) h
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  have hEqn' : XItem.IsEqn jt := by cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
  obtain ⟨Zs, υ, A, B, rfl⟩ := hEqn'.exists
  refine List.mem_map.mpr ⟨XItem.eqn Zs A B, hsub Zs υ A B hjt, ?_⟩
  rw [XItem.substSo, XItem.substSo,
    subst_congr_of_vars (t := A) (σ := rc₂) (σ' := rc₁) fun υ y hy =>
      hagree Zs _ A B hjt ⟨υ, y⟩ (Finset.mem_union_left _ hy),
    subst_congr_of_vars (t := B) (σ := rc₂) (σ' := rc₁) fun υ y hy =>
      hagree Zs _ A B hjt ⟨υ, y⟩ (Finset.mem_union_right _ hy)]

end Constructors

section Same

variable {rc : Subst S α α} {Γ Δ : XSystem S α ι}

/-- **Instances of a context are identified when its fillers are**, hole by hole. -/
theorem XEqv.subst_congr_holes {β : S.Srt → Type} {Γ : XSystem S α ι} {σ σ' : Subst S β α} :
    ∀ {τ : S.Srt} (t : Term S β τ),
      (∀ q : Sigma β, HoleIn q t → XEqv Γ (σ q.1 q.2) (σ' q.1 q.2)) →
      XEqv Γ (t.subst σ) (t.subst σ')
  | _, .var x, h => h ⟨_, x⟩ rfl
  | _, .app f hf ts, h => by
    rw [Term.subst_app, Term.subst_app]
    exact XEqv.app hf _ _ fun i => XEqv.subst_congr_holes (ts i) fun q hq => h q ⟨i, hq⟩

/-- **The assignment does not move** and the equations are kept as items. -/
theorem xLinkStep_same
    (heqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → (XItem.eqn Zs A B : XItem S α ι) ∈ Δ)
    (hdom : xSoDom Γ ⊆ xSoDom Δ) : XLinkStep rc Γ rc Δ := by
  classical
  exact xLinkStep_of_agree (fun _ _ => rfl)
    (fun Zs υ A B h => List.mem_map.mpr ⟨_, heqn Zs υ A B h, rfl⟩) hdom

end Same

/-! ## The rules -/

section Rules

variable [DecidableEq (Sigma α)] {rc rc' : Subst S α α}

/-- **`Project`**: the assignment does not move, and it absorbs the record. -/
theorem xLinkStep_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} (hXrec : rc τ X = M.subst rc) :
    XLinkStep rc (Γ₁ ++ XItem.ded X t :: Γ₂) rc
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs μ) := by
  have hcomp : compSo (oneSubst X M) rc = rc := compSo_oneSubst_eq hXrec
  refine xLinkStep_of_agree (fun _ _ => rfl) (fun Zs υ A B h => ?_) ?_
  · refine List.mem_map.mpr ⟨XItem.substFo μ (XItem.substSo (oneSubst X M) (XItem.eqn Zs A B)),
      List.mem_append_left _ (List.mem_map.mpr ⟨XItem.substSo (oneSubst X M) (XItem.eqn Zs A B),
        List.mem_map.mpr ⟨XItem.eqn Zs A B, mem_replace_of_mem_of_ne h nofun, rfl⟩, rfl⟩), ?_⟩
    have hfo : XItem.substFo μ (XItem.substSo (oneSubst X M) (XItem.eqn Zs A B : XItem S α ι))
        = XItem.substSo (oneSubst X M) (XItem.eqn Zs A B) := rfl
    rw [hfo, XItem.substSo_substSo, hcomp]
    rfl
  · intro p hp
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substFo, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, xSolvedSo_xSubstFo,
      XItem.dedVar, XItem.solvedSo] at hp ⊢
    tauto

/-- **`Imitate`**: the assignment moves only on the fresh variables, and it absorbs the record. -/
theorem xLinkStep_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hagree : ∀ p ∈ XRcDom (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂),
      rc' p.1 p.2 = rc p.1 p.2)
    (hX : rc' τ X = Term.app f hf fun i => rc' _ (Xs i)) :
    XLinkStep rc (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc'
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  have hcomp : compSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) rc' = rc' :=
    compSo_oneSubst_eq (by rw [hX, Term.subst_app]; rfl)
  refine xLinkStep_of_agree hagree (fun Zs υ A B h => ?_) ?_
  · have hmem : (XItem.eqn Zs A B : XItem S α ι)
        ∈ Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i))
          ++ XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂ := by
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with h | h
        · cases h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem, rfl⟩, ?_⟩
    rw [XItem.substSo_substSo, hcomp]
    rfl
  · intro p hp
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, XItem.dedVar,
      XItem.solvedSo] at hp ⊢
    tauto

/-- **`Coalesce`**: the assignment moves, each recipe identified with the one it replaces by
equations the system already has (`exists_xSatBy_eqns_coalesce`), and it absorbs the record. -/
theorem xLinkStep_coalesce {Γ₁ Γ₂ Γ₃ Ψ₀ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (heq : rc' τ X₂ = rc' τ X₁)
    (hΨ₀ : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ₀ →
        (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' Ψ₀) (rc' p.1 p.2) (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
        SoAvoids rc Zs)
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
        SoAvoids rc' Zs) :
    XLinkStep rc (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) rc'
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have hcomp : compSo (oneSubst X₂ (Term.var X₁)) rc' = rc' := compSo_oneSubst_eq heq
  have hmem : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      (XItem.eqn Zs A B : XItem S α ι)
        ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) := by
    intro Zs υ A B h
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with h | h
      · cases h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_replace_of_mem_of_ne h nofun))
  have heqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      (XItem.eqn Zs (A.subst rc') (B.subst rc') : XItem S α ι)
        ∈ xSubstSo rc' (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
    intro Zs υ A B h
    refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hmem Zs υ A B h, rfl⟩, ?_⟩
    rw [XItem.substSo_substSo, hcomp]
    rfl
  refine xLinkStep_of_eqv heqn havoid havoid' (fun p _ => (XEqv.mono_eqn ?_ (heqv p)).symm) ?_
  · intro it hit hEqn
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    have hEqn' : XItem.IsEqn jt := by cases jt <;> simp_all [XItem.substSo, XItem.IsEqn]
    obtain ⟨Zs, υ, A, B, rfl⟩ := hEqn'.exists
    exact heqn Zs υ A B (hΨ₀ Zs υ A B hjt)
  · intro p hp
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, XItem.dedVar,
      XItem.solvedSo] at hp ⊢
    tauto

/-- **`Discard`**: the assignment moves, each recipe identified with the one it replaces by the
equation the step records (`exists_xSatBy_discard`). -/
theorem xLinkStep_discard {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ N : Term S α τ₀}
    {t₀ : Val S α ι τ₀}
    (heqv : ∀ p : Sigma α, XEqv (xSubstSo rc' ([XItem.eqn [] N M₀] : XSystem S α ι))
      (rc' p.1 p.2) (rc p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂ → SoAvoids rc Zs)
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.know M₀ t₀ :: Γ₂ → SoAvoids rc' Zs) :
    XLinkStep rc (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂) rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) := by
  refine xLinkStep_of_eqv (fun Zs υ A B h =>
    List.mem_map.mpr ⟨_, mem_replace_of_mem_of_ne h nofun, rfl⟩) havoid havoid'
    (fun p _ => (XEqv.mono (fun it hit => ?_) (heqv p)).symm) ?_
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [List.mem_singleton] at hjt
    exact List.mem_map.mpr ⟨_, hjt ▸ List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  · intro p hp
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, mem_xSolvedSo_append,
      mem_xSolvedSo_cons, XItem.dedVar, XItem.solvedSo] at hp ⊢
    tauto

/-- **`Relate`**: the assignment moves only on the fresh variable the step introduces. -/
theorem xLinkStep_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hagree : ∀ p : Sigma α, p ≠ (⟨τ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2) :
    XLinkStep rc Γ rc' (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) :=
  xLinkStep_of_agree (fun p hp => hagree p fun hc => hX₀ (hc ▸ mem_xVars_of_mem_xRcDom hp))
    (fun _ _ _ _ h => List.mem_map.mpr ⟨_, List.mem_append_left _ h, rfl⟩)
    (xSoDom_mono (List.subset_append_left _ _))

/-- **The `Context` rules**: the assignment moves, each recipe identified with the one it replaces
by the equation the block records (`exists_rc_replace_hole`'s equivalence), the equations of the
system being kept around the block. -/
theorem xLinkStep_context {Γ₁ Γ₂ B : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (heqv : ∀ p ∈ XRcDom (Γ₁ ++ Γ₂),
      XEqv (xSubstSo rc' (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ))
        (rc p.1 p.2) (rc' p.1 p.2))
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ Γ₂ → SoAvoids rc Zs)
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ Γ₂ → SoAvoids rc' Zs) :
    XLinkStep rc (Γ₁ ++ Γ₂) rc' (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) := by
  refine xLinkStep_of_eqv (fun Zs υ A B h =>
    List.mem_map.mpr ⟨XItem.substFo μ (XItem.eqn Zs A B), List.mem_append_left _
      (List.mem_map.mpr ⟨XItem.eqn Zs A B, ?_, rfl⟩), rfl⟩) havoid havoid' heqv ?_
  · rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  · intro p hp
    simp only [xSoDom, Set.mem_union, xDed_append, xDed_substFo, mem_xSolvedSo_append,
      xSolvedSo_xSubstFo] at hp ⊢
    tauto

end Rules

section RulesPlain

variable {rc : Subst S α α}

/-- **`Constrain`**: the assignment does not move and the equations are untouched. -/
theorem xLinkStep_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} :
    XLinkStep rc (Γ₁ ++ XItem.eq u v :: Γ₂) rc
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  refine xLinkStep_same (fun Zs υ A B h => List.mem_append_left _
    (List.mem_map.mpr ⟨_, List.mem_append_left _ (mem_remove_of_mem_of_ne h nofun), rfl⟩)) ?_
  intro p hp
  simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substFo,
    mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstFo, XItem.dedVar,
    XItem.solvedSo] at hp ⊢
  tauto

/-- **`Narrowing`**: the assignment does not move and the equations are untouched. -/
theorem xLinkStep_narrowing {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α} {μ : Subst S α α}
    {xs : List (Sigma α)} (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') :
    XLinkStep rc Γ rc (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  refine xLinkStep_same (fun Zs υ A B h => List.mem_append_left _
    (List.mem_map.mpr ⟨_, List.mem_append_left _ (eqn_mem_of_forall₂_narrows hnar h), rfl⟩)) ?_
  intro p hp
  simp only [xSoDom, Set.mem_union, xDed_append, xDed_substFo, mem_xSolvedSo_append,
    xSolvedSo_xSubstFo, xDed_forall₂ hnar, xSolvedSo_forall₂ hnar] at hp ⊢
  tauto

/-- **A `Narrowing` step**, read off its premises. -/
theorem XNarrowStep.linkStep [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ Δ : XSystem S α ι} (h : XNarrowStep R Γ Δ) : XLinkStep rc Γ rc Δ := by
  cases h with
  | mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    exact xLinkStep_narrowing hnar

end RulesPlain

/-! ## The domain grows along a derivation

`dom(λ)` is read off the constraints and the records, and no rule loses either: a constraint
resolved becomes a record, and everything else is kept or substituted. So the set is monotone along
every step, which is what lets a fixed set of the input's second-order variables be carried through
a derivation's coverings (`Compute/Complete.lean`). -/

section SoDomMono

/-- A record resolves a variable the item binds. -/
theorem XItem.bound_of_solvedSo {it : XItem S α ι} {p : Sigma α} (h : it.solvedSo = some p) :
    it.bound = some p := by
  cases it <;> simp_all [XItem.solvedSo, XItem.bound]

variable [DecidableEq (Sigma α)]

/-- **The domain is made of the system's variables.** -/
theorem xSoDom_subset_xVars (Γ : XSystem S α ι) : xSoDom Γ ⊆ xVars Γ := by
  rintro p (hp | hp)
  · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
  · obtain ⟨it, hit, he⟩ := List.mem_map.mp hp
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (List.mem_map.mpr ⟨it, hit, XItem.bound_of_solvedSo he⟩))

variable [Kinds S]

/-- **A pre-resolution step keeps it.** -/
theorem xSoDom_mono_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) :
    xSoDom Γ ⊆ xSoDom Δ := by
  intro p hp
  cases h with
  | coalesce =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, XItem.dedVar,
      XItem.solvedSo] at hp ⊢
    tauto
  | imitate =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, XItem.dedVar,
      XItem.solvedSo] at hp ⊢
    tauto
  | project =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substFo, xDed_substSo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstSo, xSolvedSo_xSubstFo,
      XItem.dedVar, XItem.solvedSo] at hp ⊢
    tauto

/-- **So does a run of them.** -/
theorem xSoDom_mono_of_xPreStar {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    xSoDom Γ ⊆ xSoDom Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact ih.trans (xSoDom_mono_of_xStep hstep)

/-- **A `Discard` step keeps it**, the rule it removes binding nothing. -/
theorem xSoDom_mono_of_xDiscardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    xSoDom Γ ⊆ xSoDom Δ := by
  intro p hp
  cases h with
  | mk =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, mem_xSolvedSo_append,
      mem_xSolvedSo_cons, XItem.dedVar, XItem.solvedSo] at hp ⊢
    tauto

/-- **And a run of them.** -/
theorem xSoDom_mono_of_xDiscardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    xSoDom Γ ⊆ xSoDom Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact ih.trans (xSoDom_mono_of_xDiscardStep hstep)

/-- **A main step keeps it.** -/
theorem xSoDom_mono_of_xMainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XMainStep R Γ Δ) :
    xSoDom Γ ⊆ xSoDom Δ := by
  intro p hp
  cases h with
  | narrowing _ _ _ _ hnar =>
    simp only [xSoDom, Set.mem_union, xDed_append, xDed_substFo, mem_xSolvedSo_append,
      xSolvedSo_xSubstFo, xDed_forall₂ hnar, xSolvedSo_forall₂ hnar] at hp ⊢
    tauto
  | constrain =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, xDed_substFo,
      mem_xSolvedSo_append, mem_xSolvedSo_cons, xSolvedSo_xSubstFo, XItem.dedVar,
      XItem.solvedSo] at hp ⊢
    tauto
  | context₁ =>
    simp only [xSoDom, Set.mem_union, xDed_append, xDed_substFo, mem_xSolvedSo_append,
      xSolvedSo_xSubstFo] at hp ⊢
    tauto
  | context₂ =>
    simp only [xSoDom, Set.mem_union, xDed_append, xDed_substFo, mem_xSolvedSo_append,
      xSolvedSo_xSubstFo] at hp ⊢
    tauto
  | relate => exact xSoDom_mono (List.subset_append_left _ _) hp
  | discard =>
    simp only [xSoDom, Set.mem_union, xDed_append, mem_xDed_cons, mem_xSolvedSo_append,
      mem_xSolvedSo_cons, XItem.dedVar, XItem.solvedSo] at hp ⊢
    tauto

end SoDomMono

/-! ## The records an assignment absorbs

`def:solutions_sce` reads `σ` as equations the assignment satisfies: `XItemOk` asks `rc X = M rc` of
a record `X ↦ M`. Along a derivation the records are substituted by the later ones, and an
assignment satisfying the later system's records satisfies the earlier one's as they stood — the
record `X ↦ M` becomes `X ↦ Mσ` and `rc X = (Mσ) rc = M rc` once `rc` absorbs `σ`. This is what lets
an equation an earlier system recorded be read, under the leaf's assignment, with its later images:
the two substitute to the same item (`XItem.substSo_substSo` with `compSo_oneSubst_eq`). -/

section Absorbs

theorem solSo_mem_of_forall₂_narrows {ρ : ElemRepl S α} :
    ∀ {Γ Γ' : XSystem S α ι}, List.Forall₂ (XItem.Narrows ρ) Γ Γ' →
      ∀ {τ : S.Srt} {X : α τ} {M : Term S α τ},
        (XItem.solSo X M : XItem S α ι) ∈ Γ → (XItem.solSo X M : XItem S α ι) ∈ Γ'
  | _, _, .nil, _, _, _, h => absurd h List.not_mem_nil
  | _, _, .cons hhd htl, _, _, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · cases hhd
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (solSo_mem_of_forall₂_narrows htl h)

variable {rc : Subst S α α}

/-- **`rc` absorbs the records of `Γ`**: each `X ↦ M` of `σ` reads `rc X = M rc`. -/
def XAbsorbs (rc : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ → rc τ X = M.subst rc

theorem XAbsorbs.mono {Γ Δ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (X : α τ) (M : Term S α τ), XItem.solSo X M ∈ Γ → XItem.solSo X M ∈ Δ)
    (hΔ : XAbsorbs rc Δ) : XAbsorbs rc Γ := fun τ X M hit => hΔ τ X M (h τ X M hit)

theorem XAbsorbs.append_left {Γ Δ : XSystem S α ι} (h : XAbsorbs rc (Γ ++ Δ)) : XAbsorbs rc Γ :=
  h.mono fun _ _ _ hit => List.mem_append_left _ hit

/-- A first-order substitution leaves the records alone. -/
theorem XAbsorbs.of_substFo {μ : Subst S α α} {Γ : XSystem S α ι}
    (h : XAbsorbs rc (xSubstFo μ Γ)) : XAbsorbs rc Γ :=
  fun _ X M hit => h _ X M (List.mem_map.mpr ⟨XItem.solSo X M, hit, rfl⟩)

variable [DecidableEq (Sigma α)]

/-- **Through a record the assignment absorbs**: the records of `Γ{X ↦ M}` read as those of `Γ`. -/
theorem XAbsorbs.of_substSo {τ : S.Srt} {X : α τ} {M : Term S α τ} {Γ : XSystem S α ι}
    (hX : rc τ X = M.subst rc) (h : XAbsorbs rc (xSubstSo (oneSubst X M) Γ)) : XAbsorbs rc Γ := by
  intro υ Y N hit
  have h' := h υ Y (N.subst (oneSubst X M)) (List.mem_map.mpr ⟨XItem.solSo Y N, hit, rfl⟩)
  rwa [Term.subst_subst, show (fun υ x => (oneSubst X M υ x).subst rc) = rc from
    compSo_oneSubst_eq hX] at h'

/-- **A record substituted by itself is itself**, the resolved variable being absent from its
recipe. -/
theorem subst_oneSubst_self {τ : S.Srt} {X : α τ} {M : Term S α τ}
    (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset) : M.subst (oneSubst X M) = M :=
  Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne X M p.2 fun hc => hX (hc ▸ hp)

variable [Kinds S]

/-- **Backwards along a pre-resolution step.** -/
theorem xAbsorbs_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) (hΔ : XAbsorbs rc Δ) :
    XAbsorbs rc Γ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hX : rc τ X₂ = (Term.var X₁).subst rc := by
      have h' := hΔ τ X₂ ((Term.var X₁).subst (oneSubst X₂ (Term.var X₁)))
        (List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁),
          by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
      rwa [Term.subst_var, oneSubst_of_ne _ _ _ hne] at h'
    refine (XAbsorbs.of_substSo hX hΔ).mono fun υ Y N hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    tauto
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hX : rc τ X = (Term.app f hf fun i => Term.var (Xs i)).subst rc := by
      have hself : (Term.app f hf fun i => Term.var (Xs i)).subst
          (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          = Term.app f hf fun i => Term.var (Xs i) := by
        refine subst_oneSubst_self fun hc => ?_
        rw [Term.varFinset_app, Finset.mem_biUnion] at hc
        obtain ⟨i, -, hi⟩ := hc
        rw [Term.varFinset_var, Finset.mem_singleton] at hi
        refine hXs i ?_
        rw [← hi]
        exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
          (by simp only [xDed_append, mem_xDed_cons, Set.mem_union, XItem.dedVar]; tauto)))
      have h' := hΔ τ X _ (List.mem_map.mpr ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)),
        by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
      rwa [hself] at h'
    refine (XAbsorbs.of_substSo hX hΔ).mono fun υ Y N hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    tauto
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu =>
    have hXM : rc τ X = M.subst rc := by
      have h' := hΔ.append_left.of_substFo τ X _ (List.mem_map.mpr ⟨XItem.solSo X M,
        by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
      rwa [subst_oneSubst_self hX] at h'
    refine (XAbsorbs.of_substSo hXM hΔ.append_left.of_substFo).mono fun υ Y N hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    tauto

/-- **And along a run of them.** -/
theorem xAbsorbs_of_xPreStar {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) (hΔ : XAbsorbs rc Δ) :
    XAbsorbs rc Γ := by
  induction h with
  | refl => exact hΔ
  | tail _ hstep ih => exact ih (xAbsorbs_of_xStep hstep hΔ)

/-- **Backwards along a `Discard` step**, which touches no record. -/
theorem xAbsorbs_of_xDiscardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ)
    (hΔ : XAbsorbs rc Δ) : XAbsorbs rc Γ := by
  cases h with
  | mk =>
    refine hΔ.mono fun τ X M hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    exact hit

theorem xAbsorbs_of_xDiscardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ)
    (hΔ : XAbsorbs rc Δ) : XAbsorbs rc Γ := by
  induction h with
  | refl => exact hΔ
  | tail _ hstep ih => exact ih (xAbsorbs_of_xDiscardStep hstep hΔ)

/-- **Backwards along a main step**: the rules that substitute recipes are the pre-resolution ones;
a main rule moves the records only by a first-order substitution, which leaves them alone. -/
theorem xAbsorbs_of_xMainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XMainStep R Γ Δ)
    (hΔ : XAbsorbs rc Δ) : XAbsorbs rc Γ := by
  cases h with
  | narrowing _ _ _ _ hnar =>
    exact hΔ.append_left.of_substFo.mono fun τ X M hit =>
      List.mem_append_left _ (solSo_mem_of_forall₂_narrows hnar hit)
  | constrain =>
    refine hΔ.append_left.of_substFo.mono fun τ X M hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    tauto
  | context₁ =>
    refine hΔ.append_left.of_substFo.mono fun τ X M hit => ?_
    simp only [List.mem_append] at hit ⊢
    tauto
  | context₂ =>
    refine hΔ.append_left.of_substFo.mono fun τ X M hit => ?_
    simp only [List.mem_append] at hit ⊢
    tauto
  | relate => exact hΔ.mono fun _ _ _ hit => List.mem_append_left _ hit
  | discard =>
    refine hΔ.mono fun τ X M hit => ?_
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hit ⊢
    exact hit

end Absorbs

end Procedure
