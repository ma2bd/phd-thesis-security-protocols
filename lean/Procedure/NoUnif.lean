import Procedure.TermStep

/-!
# `lem:preres_nounif`: a pre-resolution run that applies no unifier is a renaming

The endgame of `lem:term_princ` (procedure.tex:7275–7301, and 7020 for its first use) runs on a
phase of pre-resolution rules in which **no unification happens** — every `Project`'s mgu is the
identity, which is what `lem:nres_idempot`'s second half hands it once the fifth component has not
moved (`substFo_eq_id_of_xNres_eq`). `lem:preres_nounif` (procedure.tex:6741–6763) says what such a
run does: it applies a single second-order substitution `ρ`, and `ρ` is a **renaming** away from the
constraints that were not pre-resolved to begin with.

Of the three rules, `Coalesce` and `Imitate` carry no unifier at all, and `Project`'s output at
`μ = id` is its second-order record alone (`xSubstFo_id`), up to the trivial records `x ↦ x` the
step still appends. So the run's `ρ` is the composite of the steps' own records, and this file
carries it as an **index** of the relation rather than as an existential: the lemma's five
conclusions are all statements about `ρ`, and a run composes with `compSo`.

`PLAN-CH4.md`'s §4d records how the thesis' statement reads here. The short version: the thesis'
`𝒳²`, `var²(𝒞₁)` and `var¹(𝒞')` are *roles*, not types, in an encoding with one supply of variables
per sort, and the roles are already separated by an invariant (`XPhaseOkBut.sep`) — so
`supp(ρ) ⊆ 𝒳²` is read as "`ρ` moves only a constraint's variable or one the system does not have",
and the partition `𝒞 = 𝒞₀ ⊎ 𝒞₁` as a set of constraint variables.
-/

open Preliminaires Specification

namespace Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section NoUnifDefs

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A pre-resolution step that applies no unifier**, with the record it leaves as an index.
`Coalesce` and `Imitate` carry no unifier at all; `Project` carries one, and this is the case where
it is the identity, so that the step is purely second-order (`xSubstFo_id`). The record is an index
rather than an existential because `lem:preres_nounif`'s five conclusions are all statements about
it, and a run composes the records with `compSo`. -/
inductive XNoUnifStep : XSystem S α ι → Subst S α α → XSystem S α ι → Prop
  | coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
      (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
      XNoUnifStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        (oneSubst X₂ (Term.var X₁))
        (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
  | imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} (hf : S.resSort f = τ)
      (hpub : Kinds.Pub f) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
        xVars (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
      (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
      XNoUnifStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (oneSubst X (.app f hf fun i => .var (Xs i)))
        (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))
  | /-- `Project`, with its unifier the identity. `hrule` is the step's own `hunif` read there: at
    `μ = id` the rule's value *is* the constraint's, which is what keeps the constraint's variables
    in the system after the step has dropped it. -/
    project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
      {f : S.Op} (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      {xs : List (Sigma α)}
      (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) M
        (fun j => .app f hf fun i => ts i j))
      (hleg : XRecipeOpen Γ₁ M)
      (hxs : ∀ p ∈ xs, p ∈ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
      (hstep : XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++
          xRecordsFo xs Term.idSubst))) :
      XNoUnifStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (oneSubst X M)
        (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++ xRecordsFo xs Term.idSubst)

/-- **Such a step is a pre-resolution step.** -/
theorem XNoUnifStep.toStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStep Γ ρ Δ) :
    XStep Γ (some Δ) := by
  cases h with
  | coalesce hne => exact .coalesce hne
  | imitate hf hpub Xs ts hXs hXsnd => exact .imitate hf hpub Xs ts hXs hXsnd
  | project hf ts hrule hleg hxs hstep => exact hstep

/-- **A run of them**, carrying the composite record. -/
inductive XNoUnifStar : XSystem S α ι → Subst S α α → XSystem S α ι → Prop
  | refl (Γ : XSystem S α ι) : XNoUnifStar Γ Term.idSubst Γ
  | tail {Γ Δ Θ : XSystem S α ι} {ρ ρ' : Subst S α α} (h : XNoUnifStar Γ ρ Δ)
      (hstep : XNoUnifStep Δ ρ' Θ) : XNoUnifStar Γ (compSo ρ ρ') Θ

/-- **And it is a run of pre-resolution rules.** -/
theorem XNoUnifStar.toPreStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : XPreStar Γ Δ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail hstep.toStep

end NoUnifDefs

/-! ## Where such a run comes from

A phase of pre-resolution rules is one of these as soon as the **fifth** component has not moved:
`Coalesce` and `Imitate` carry no unifier at all, and `Project`'s is then the identity
(`substFo_eq_id_of_project`, which is `lem:nres_idempot`'s second half). That is the branch
`lem:term_princ`'s endgame runs in, and this is what puts it there.
-/

section NoUnifOf

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **The fifth component does not rise along a phase of pre-resolution rules.** -/
theorem xNres_le_of_preStar (i : ι) {Γ Δ : XSystem S α ι} (hrun : XPreStar Γ Δ)
    :
    xNres Δ ≤ xNres Γ := by
  have : Finite ι := Finite.of_subsingleton
  induction hrun with
  | refl => exact le_rfl
  | @tail Δ Θ hrun hstep ih =>
    exact le_trans (xTermPre_of_xStep (R := (∅ : Rules S α)) (i := i) hstep).nres ih

/-- **A pre-resolution step whose phase leaves the fifth component alone applies no unifier.** -/
theorem exists_noUnifStep_of_xStep {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ))
    (heq : xNres Δ = xNres Γ) : ∃ ρ : Subst S α α, XNoUnifStep Γ ρ Δ := by
  have : Finite ι := Finite.of_subsingleton
  cases hstep with
  | coalesce hne => exact ⟨_, .coalesce hne⟩
  | imitate hf hpub Xs ts hXs hXsnd => exact ⟨_, .imitate hf hpub Xs ts hXs hXsnd⟩
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
      hxsfresh hμimg hμvars hmgu =>
    -- the values the unifier may move are the system's own
    have hvt : ∀ p ∈ Val.vars t ∪
        Val.vars (fun j => Term.app f hf fun k => ts k j : Val S α ι τ),
        p ∈ xNresSet (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) := by
      rintro p (hp | hp)
      · exact vars_subset_xNresSet_of_mem_flatMap
          (List.mem_flatMap.mpr ⟨XItem.know M t, hrule, List.mem_singleton_self _⟩) hp
      · refine vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr
          ⟨XItem.ded X (fun j => Term.app f hf fun k => ts k j), ?_,
            List.mem_singleton_self _⟩) hp
        exact List.mem_append_right _ (List.mem_cons_self ..)
    have hsupp' : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 →
        p ∈ xNresSet (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) := by
      intro p hp
      by_cases hc : p ∈ xs
      · exact hvt p (hxs p hc)
      · exact absurd (hsupp p hc) hp
    have himg' : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ xNresSet (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂) ∧
          μ q.1 q.2 = Term.var q.2 := by
      intro p hp q hq
      by_cases hc : p ∈ xs
      · exact ⟨hvt q (hμvars p hc q hq), hsupp q (hμimg p hc q hq).1⟩
      · exact absurd (hsupp p hc) hp
    -- so it is the identity, and the step is one that applies none
    have hid : μ = Term.idSubst := by
      funext υ x
      exact substFo_eq_id_of_project hsupp' himg' heq υ x
    subst hid
    have hteq : t = fun j => Term.app f hf fun k => ts k j := by
      have h1 : Val.isubst (diag (Term.idSubst : Subst S α α)) t = t := isubst_diag_id t
      have h2 : Val.isubst (diag (Term.idSubst : Subst S α α))
          (fun j => Term.app f hf fun k => ts k j) = fun j => Term.app f hf fun k => ts k j :=
        isubst_diag_id _
      rw [h1, h2] at hunif
      exact hunif
    subst hteq
    refine ⟨oneSubst X M, ?_⟩
    have hre : xSubstFo (Term.idSubst : Subst S α α)
        (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
        ++ xRecordsFo xs Term.idSubst
        = xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)
          ++ xRecordsFo xs Term.idSubst := by
      rw [xSubstFo, List.map_id'' XItem.substFo_id]
    rw [hre]
    refine .project hf ts hrule hleg (fun p hp => (hxs p hp).elim id id) ?_
    rw [← hre]
    exact .project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars
      hmgu

/-- **And so a whole phase of them is a run that applies no unifier**, which is where
`lem:preres_nounif` and the endgame get their hypothesis. -/
theorem exists_noUnifStar_of_preStar (i : ι) {Γ Δ : XSystem S α ι} (hrun : XPreStar Γ Δ)
    (heq : xNres Δ = xNres Γ) : ∃ ρ : Subst S α α, XNoUnifStar Γ ρ Δ := by
  have : Finite ι := Finite.of_subsingleton
  induction hrun with
  | refl => exact ⟨Term.idSubst, .refl Γ⟩
  | @tail Δ Θ hrun hstep ih =>
    have hle₁ : xNres Δ ≤ xNres Γ := xNres_le_of_preStar i hrun
    have hle₂ : xNres Θ ≤ xNres Δ :=
      (xTermPre_of_xStep (R := (∅ : Rules S α)) (i := i) hstep).nres
    obtain ⟨ρ, hρ⟩ := ih (by omega)
    obtain ⟨ρ', hρ'⟩ := exists_noUnifStep_of_xStep hstep (by omega)
    exact ⟨compSo ρ ρ', hρ.tail hρ'⟩

end NoUnifOf

/-! ## What such a run does to the constraints and the values

Three of `lem:preres_nounif`'s conclusions are statements of this kind, and they are the ones that
need no invariant: (ii) the record moves only a constraint or a variable the system does not have,
(v) the constraints ask for no new first-order variable, and — the fact both of those compose
through — the values keep every variable they had.
-/

section NoUnifAux

/-- A constraint variable of the system is carried by one of its items. -/
theorem exists_ded_item_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDed Γ) :
    ∃ it ∈ Γ, XItem.dedVar it = some p := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  exact ⟨it, hit, heq⟩

/-- Substituting by a composite is substituting twice. -/
theorem Term.subst_compSo {ρ ρ' : Subst S α α} {τ : S.Srt} (M : Term S α τ) :
    M.subst (compSo ρ ρ') = (M.subst ρ).subst ρ' := by
  induction M with
  | var x => rfl
  | app f hf ts ih => simp only [Term.subst_app, ih]

/-- Substituting a value by a composite is substituting twice. -/
theorem isubst_diag_compSo {ν ν' : Subst S α α} {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (diag (compSo ν ν')) t = Val.isubst (diag ν') (Val.isubst (diag ν) t) := by
  funext j
  rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, Term.subst_compSo]

theorem XItem.substSo_compSo {ρ ρ' : Subst S α α} (it : XItem S α ι) :
    XItem.substSo (compSo ρ ρ') it = XItem.substSo ρ' (XItem.substSo ρ it) := by
  cases it <;> simp [XItem.substSo, Term.subst_compSo]

/-- **The two item substitutions act on different components**, the recipes and the values, so
they commute. -/
theorem XItem.substSo_substFo (ρ μ : Subst S α α) (it : XItem S α ι) :
    XItem.substSo ρ (XItem.substFo μ it) = XItem.substFo μ (XItem.substSo ρ it) := by
  cases it <;> rfl

theorem xSubstSo_xSubstFo (ρ μ : Subst S α α) (Γ : XSystem S α ι) :
    xSubstSo ρ (xSubstFo μ Γ) = xSubstFo μ (xSubstSo ρ Γ) := by
  rw [xSubstSo, xSubstFo, xSubstFo, xSubstSo, List.map_map, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substSo_substFo ρ μ it

/-- **Substituting the values twice is substituting by the composite.** -/
theorem XItem.substFo_substFo (μ μ' : Subst S α α) (it : XItem S α ι) :
    XItem.substFo μ' (XItem.substFo μ it) = XItem.substFo (compSo μ μ') it := by
  cases it <;> simp only [XItem.substFo, isubst_diag_compSo]

theorem xSubstFo_xSubstFo (μ μ' : Subst S α α) (Γ : XSystem S α ι) :
    xSubstFo μ' (xSubstFo μ Γ) = xSubstFo (compSo μ μ') Γ := by
  rw [xSubstFo, xSubstFo, xSubstFo, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substFo_substFo μ μ' it

/-- **A second-order substitution leaves the constraints alone**, so a constraint of the
substituted system is one of the system. -/
theorem mem_ded_of_mem_substSo {ρ : Subst S α α} {L : XSystem S α ι} {τ : S.Srt} {Y : α τ}
    {t : Val S α ι τ} (h : XItem.ded Y t ∈ xSubstSo ρ L) : XItem.ded Y t ∈ L := by
  obtain ⟨jt, hjt, heq⟩ := List.mem_map.mp h
  cases jt with
  | ded Y' t' =>
    have heq' : (XItem.ded Y' t' : XItem S α ι) = XItem.ded Y t := heq
    rwa [heq'] at hjt
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- And the records a step appends are not constraints. -/
theorem mem_ded_of_mem_records {ρ μ : Subst S α α} {L : XSystem S α ι} {xs : List (Sigma α)}
    {τ : S.Srt} {Y : α τ} {t : Val S α ι τ}
    (h : XItem.ded Y t ∈ xSubstSo ρ L ++ xRecordsFo xs μ) : XItem.ded Y t ∈ L := by
  rcases List.mem_append.mp h with hc | hc
  · exact mem_ded_of_mem_substSo hc
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hc
    exact absurd heq (by simp)

/-- Applying a composite at a variable the first factor sends to a variable. -/
theorem compSo_apply_of_var {ρ σ : Subst S α α} {p : Sigma α} {y : α p.1}
    (hy : ρ p.1 p.2 = Term.var y) : compSo ρ σ p.1 p.2 = σ p.1 y := by
  rw [compSo, hy, Term.subst_var]

end NoUnifAux

section NoUnifRecipe

variable [DecidableEq (Sigma α)]

/-- A recipe variable the substitution fixes is a recipe variable of the substituted item. -/
theorem mem_recipeVars_substSo {ρ : Subst S α α} {it : XItem S α ι} {p : Sigma α}
    (hp : p ∈ XItem.recipeVars it) (hfix : ρ p.1 p.2 = Term.var p.2) :
    p ∈ XItem.recipeVars (XItem.substSo ρ it) := by
  have hkey : ∀ {τ : S.Srt} (M : Term S α τ), p ∈ M.varFinset →
      p ∈ (M.subst ρ).varFinset := by
    intro τ M hM
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨p, hM, by rw [hfix]; simp⟩
  cases it with
  | know M t =>
    simp only [XItem.recipeVars, XItem.substSo, Finset.mem_coe] at hp ⊢
    exact hkey M hp
  | eqn Zs M N =>
    simp only [XItem.recipeVars, XItem.substSo, Set.mem_union, Finset.mem_coe] at hp ⊢
    exact hp.imp (hkey M) (hkey N)
  | solSo X M =>
    simp only [XItem.recipeVars, XItem.substSo, Finset.mem_coe] at hp ⊢
    exact hkey M hp
  | pub w => exact absurd hp (by simp [XItem.recipeVars])
  | ded X t => exact absurd hp (by simp [XItem.recipeVars])
  | eq u v => exact absurd hp (by simp [XItem.recipeVars])
  | neq u v => exact absurd hp (by simp [XItem.recipeVars])
  | norm t => exact absurd hp (by simp [XItem.recipeVars])
  | solFo x t => exact absurd hp (by simp [XItem.recipeVars])

end NoUnifRecipe

section NoUnifSupp

/-- The support of a composite is inside the union of the two supports. -/
theorem supp_compSo {ρ ρ' : Subst S α α} {p : Sigma α}
    (h : compSo ρ ρ' p.1 p.2 ≠ Term.var p.2) :
    ρ p.1 p.2 ≠ Term.var p.2 ∨ ρ' p.1 p.2 ≠ Term.var p.2 := by
  by_cases h1 : ρ p.1 p.2 = Term.var p.2
  · refine Or.inr fun h2 => h ?_
    rw [compSo, h1, Term.subst_var, h2]
  · exact Or.inl h1

end NoUnifSupp

section NoUnifStepFacts

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Conclusion (ii)**: the record of such a step moves exactly the constraint the step resolves,
so its support is a single constraint variable of the system it is read at. -/
theorem mem_xDed_of_noUnifStep_supp {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) {p : Sigma α} (hp : ρ p.1 p.2 ≠ Term.var p.2) : p ∈ xDed Γ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    by_cases hc : p = (⟨τ, X₂⟩ : Sigma α)
    · subst hc
      exact mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..))))
    · exact absurd (oneSubst_of_ne X₂ (Term.var X₁) p.2 hc) hp
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    by_cases hc : p = (⟨τ, X⟩ : Sigma α)
    · subst hc
      exact mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    · exact absurd (oneSubst_of_ne X _ p.2 hc) hp
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    by_cases hc : p = (⟨τ, X⟩ : Sigma α)
    · subst hc
      exact mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    · exact absurd (oneSubst_of_ne X M p.2 hc) hp

/-- **A constraint of what the step leaves is one it was given, or fresh**: only `Imitate` adds
any, and its are fresh for the system. -/
theorem mem_xDed_or_fresh_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) {p : Sigma α} (hp : p ∈ xDed Δ) : p ∈ xDed Γ ∨ p ∉ xVars Γ := by
  obtain ⟨it, hit, hid⟩ := exists_ded_item_of_mem_xDed hp
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine Or.inl ?_
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.dedVar_substSo] at hid
    rcases List.mem_append.mp hjt with hc | hc
    · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hc, hid⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), hid⟩
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact List.mem_map.mpr ⟨jt, List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hc')), hid⟩
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · exact absurd hid (by simp [XItem.dedVar])
          · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hc''))), hid⟩
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rw [XItem.dedVar_substSo] at hid
    rcases List.mem_append.mp hjt with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · exact Or.inl (List.mem_map.mpr ⟨jt, List.mem_append_left _ hc', hid⟩)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc'
        refine Or.inr ?_
        have : p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := by
          rw [← Option.some_inj]
          exact hid.symm
        rw [this]
        exact hXs i
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hid (by simp [XItem.dedVar])
      · exact Or.inl (List.mem_map.mpr ⟨jt, List.mem_append_right _
          (List.mem_cons_of_mem _ hc'), hid⟩)
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    refine Or.inl ?_
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rw [XItem.dedVar_substSo] at hid
      rcases List.mem_append.mp hjt with hc' | hc'
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hc', hid⟩
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · exact absurd hid (by simp [XItem.dedVar])
        · exact List.mem_map.mpr ⟨jt, List.mem_append_right _
            (List.mem_cons_of_mem _ hc''), hid⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
      exact absurd hid (by simp [XItem.dedVar])

/-- **A step keeps every first-order variable its values mention.** `Coalesce` drops a constraint
whose value the one it keeps still carries; `Imitate` splits the value into the arguments; and
`Project` drops a constraint whose value is, at `μ = id`, the value of the rule it used. -/
theorem xValVars_subset_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xValVars Γ ⊆ xValVars Δ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact Set.mem_biUnion (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hc'))) hp
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hc'')))) hp
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_left _ hc)) hp
    · rcases List.mem_cons.mp hc with rfl | hc'
      · rw [XItem.valVars, Val.vars_app] at hp
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_right _
          (List.mem_ofFn.mpr ⟨i, rfl⟩))) hi
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    have hmk : ∀ jt ∈ Γ₁ ++ XItem.solSo X M :: Γ₂, p ∈ XItem.valVars jt →
        p ∈ xValVars (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++
          xRecordsFo xs Term.idSubst) := by
      intro jt hjt hpj
      refine Set.mem_biUnion (List.mem_append_left _ (List.mem_map.mpr ⟨jt, hjt, rfl⟩)) ?_
      rwa [XItem.valVars_substSo]
    rcases List.mem_append.mp hit with hc | hc
    · exact hmk it (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc'
      · -- the constraint's value is the value of the rule the step used
        rcases List.mem_append.mp hrule with hk | hk
        · exact hmk _ (List.mem_append_left _ hk) hp
        · rcases List.mem_cons.mp hk with hc'' | hk'
          · exact absurd hc'' (by simp)
          · exact hmk _ (List.mem_append_right _ (List.mem_cons_of_mem _ hk')) hp
      · exact hmk it (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp

/-- **A step introduces every variable the system introduced**: the constraint it resolves becomes
a record of `σ`, which binds the same variable. -/
theorem xIntro_subset_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xIntro Γ ⊆ xIntro Δ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xIntro_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact Set.mem_biUnion (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hc'))) hp
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · refine Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_self ..)))) ?_
            simpa [XItem.intro, XItem.bound] using hp
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hc'')))) hp
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xIntro_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ (List.mem_append_left _ hc)) hp
    · rcases List.mem_cons.mp hc with rfl | hc'
      · refine Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) ?_
        simpa [XItem.intro, XItem.bound] using hp
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    have hmk : ∀ jt ∈ Γ₁ ++ XItem.solSo X M :: Γ₂, p ∈ XItem.intro jt →
        p ∈ xIntro (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂) ++
          xRecordsFo xs Term.idSubst) := by
      intro jt hjt hpj
      refine Set.mem_biUnion (List.mem_append_left _ (List.mem_map.mpr ⟨jt, hjt, rfl⟩)) ?_
      rwa [XItem.intro_substSo]
    rcases List.mem_append.mp hit with hc | hc
    · exact hmk it (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc'
      · refine hmk _ (List.mem_append_right _ (List.mem_cons_self ..)) ?_
        simpa [XItem.intro, XItem.bound] using hp
      · exact hmk it (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp

/-- **The constraint `Coalesce` resolves is gone from what it leaves**, the system binding each
variable once. -/
theorem not_mem_ded_coalesce {Δ₁ Δ₂ Δ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) {ρ' : Subst S α α} {s : Val S α ι τ} :
    XItem.ded X₂ s ∉ xSubstSo ρ' (Δ₁ ++ XItem.ded X₁ t ::
      (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)) := by
  intro hmem
  have hL := mem_ded_of_mem_substSo hmem
  have hre : Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)
      = (Δ₁ ++ XItem.ded X₁ t :: Δ₂) ++ XItem.ded X₂ t :: Δ₃ := by simp
  obtain ⟨hA, hB⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X₂ t) (hre ▸ hwf) rfl
  rcases List.mem_append.mp hL with hc | hc
  · exact hA (List.mem_map.mpr ⟨_, List.mem_append_left _ hc, rfl⟩)
  · rcases List.mem_cons.mp hc with heq | hc'
    · injection heq with e₁ e₂
      exact hne (by rw [e₂])
    · rcases List.mem_append.mp hc' with hd | hd
      · exact hA (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ hd), rfl⟩)
      · rcases List.mem_cons.mp hd with heq | hd'
        · exact absurd heq (by simp)
        · exact hB (List.mem_map.mpr ⟨_, hd', rfl⟩)

/-- **The record such a step applies satisfies Lemma 4.17(3)'s second condition**, which is what
bounds the arity of what it puts at a constraint by that constraint's own. Each rule has it
already; collecting them here is what makes `ar(Yρ) ≤ ar(Y)` available along a whole run. -/
theorem XNoUnifStep.recordOk {Δ Θ : XSystem S α ι} {ρ' : Subst S α α} (hwf : XSysWF Δ)
    (h : XNoUnifStep Δ ρ' Θ) : XRecordOk Δ Θ ρ' := by
  cases h with
  | @coalesce Δ₁ Δ₂ Δ₃ τ X₁ X₂ t hne =>
    have hre : Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)
        = (Δ₁ ++ XItem.ded X₁ t :: Δ₂) ++ XItem.ded X₂ t :: Δ₃ := by simp
    have hre' : Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)
        = (Δ₁ ++ XItem.ded X₁ t :: Δ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃ := by simp
    rw [hre, hre']
    exact xRecordOk_coalesce (hre ▸ hwf) (by rw [← hre, ← hre']; exact xLevelsOk_coalesce hwf)
  | @imitate Δ₁ Δ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    exact xRecordOk_imitate hwf hXs (xLevelsOk_imitate hwf hXs)
  | @project Δ₁ Δ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    have hwf' := xSysWF_of_step hwf hstep
    have h1 := xRecordOk_project (μ := Term.idSubst) (xs := xs) hwf (by simpa using hwf') hleg
      (by simpa using (xLevelsOk_project (μ := Term.idSubst) (M := M) (xs := xs) hwf))
    simpa using h1

/-- **A step does not raise the arity of a variable it keeps as a variable.** This is the inequality
`ar(Yρ) ≤ ar(Y)` that `lem:term_princ`'s endgame reads its dichotomy off, and it is generic: the
record's own `XRecordOk` bounds the arity of what it puts at a constraint by that constraint's, and
at anything else the record is the identity, so the question is only whether the step *introduces*
the variable — which it does only for `Imitate`'s fresh ones, which are outside the system
altogether. -/
theorem levStep_of_recordOk {Δ Θ : XSystem S α ι} {ρ' : Subst S α α}
    (hstep : XNoUnifStep Δ ρ' Θ) (hrec : XRecordOk Δ Θ ρ') {q : Sigma α} (hq : q ∈ xVars Δ)
    {x : α q.1} (hx : ρ' q.1 q.2 = Term.var x) :
    dedLevel Θ (⟨q.1, x⟩ : Sigma α) ≤ dedLevel Δ q := by
  by_cases hc : q ∈ xDed Δ
  · have h1 := (hrec.2 q hc).2
    rw [hx, maxar_var] at h1
    exact h1
  · have hfix : ρ' q.1 q.2 = Term.var q.2 := by
      by_contra hcc
      exact hc (mem_xDed_of_noUnifStep_supp hstep hcc)
    have hxq : (⟨q.1, x⟩ : Sigma α) = q := by
      rw [hfix, Term.var.injEq] at hx
      rw [← hx]
    rw [hxq, dedLevel_eq_zero_of_not_mem hc]
    refine le_of_eq (dedLevel_eq_zero_of_not_mem fun hcc => ?_)
    rcases mem_xDed_or_fresh_of_noUnifStep hstep hcc with hd | hd
    · exact hc hd
    · exact hd hq

/-- **Conclusion (v)**: no step adds a first-order variable to the constraints. `Coalesce` drops
one of two constraints asking for the same value, `Imitate` replaces one by its arguments, and
`Project` drops one outright; and a second-order substitution asks for nothing new. -/
theorem xCovered_subset_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xCovered Δ ⊆ xCovered Γ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xCovered_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
      · rcases List.mem_append.mp hc with hc' | hc'
        · exact Set.mem_biUnion (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hc'))) hp
        · rcases List.mem_cons.mp hc' with rfl | hc''
          · exact absurd hp (by simp [XItem.covered])
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hc'')))) hp
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xCovered_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · exact Set.mem_biUnion (List.mem_append_left _ hc') hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc'
        refine Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) ?_
        rw [XItem.covered] at hp ⊢
        rw [Val.vars_app]
        exact Set.mem_iUnion.mpr ⟨i, hp⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hp (by simp [XItem.covered])
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rw [XItem.covered_substSo] at hp
      rcases List.mem_append.mp hjt with hc' | hc'
      · exact Set.mem_biUnion (List.mem_append_left _ hc') hp
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · exact absurd hp (by simp [XItem.covered])
        · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc'')) hp
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hc
      exact absurd hp (by simp [XItem.covered])

/-- **And a step keeps every variable the recipes mentioned**: the one the record moves is the
constraint's own, which the record of `σ` the step leaves still binds. -/
theorem recipeVars_subset_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : (⋃ it ∈ Γ, XItem.recipeVars it) ⊆ xVars Δ := by
  intro p hp
  obtain ⟨it, hit, hpit⟩ := Set.mem_iUnion₂.mp hp
  have hint : ∀ (τ : S.Srt) (X : α τ) (N : Term S α τ), XItem.solSo X N ∈ Δ →
      p = (⟨τ, X⟩ : Sigma α) → p ∈ xVars Δ := by
    intro τ X N hmem heq
    refine Or.inr (Set.mem_biUnion hmem ?_)
    rw [heq]
    simp [XItem.intro, XItem.bound]
  have hrcp : ∀ jt ∈ Δ, p ∈ XItem.recipeVars jt → p ∈ xVars Δ :=
    fun jt hjt hpj => Or.inl (Or.inr (Set.mem_biUnion hjt hpj))
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    by_cases hc : p = (⟨τ, X₂⟩ : Sigma α)
    · refine hint τ X₂ _ (List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁), ?_, rfl⟩) hc
      exact List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    · have hfix := oneSubst_of_ne X₂ (Term.var X₁) p.2 hc
      refine hrcp (XItem.substSo (oneSubst X₂ (Term.var X₁)) it) ?_
        (mem_recipeVars_substSo hpit hfix)
      refine List.mem_map.mpr ⟨it, ?_, rfl⟩
      rcases List.mem_append.mp hit with hd | hd
      · exact List.mem_append_left _ hd
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact List.mem_append_right _ (List.mem_cons_self ..)
        · rcases List.mem_append.mp hd' with he | he
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))
          · rcases List.mem_cons.mp he with rfl | he'
            · exact absurd hpit (by simp [XItem.recipeVars])
            · exact List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ he')))
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    by_cases hc : p = (⟨τ, X⟩ : Sigma α)
    · refine hint τ X ((Term.app f hf fun i => Term.var (Xs i)).subst
        (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))) ?_ hc
      refine List.mem_map.mpr
        ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)), ?_, rfl⟩
      exact List.mem_append_right _ (List.mem_cons_self ..)
    · have hfix := oneSubst_of_ne X (Term.app f hf fun i => Term.var (Xs i)) p.2 hc
      refine hrcp (XItem.substSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) it) ?_
        (mem_recipeVars_substSo hpit hfix)
      refine List.mem_map.mpr ⟨it, ?_, rfl⟩
      rcases List.mem_append.mp hit with hd | hd
      · exact List.mem_append_left _ (List.mem_append_left _ hd)
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hpit (by simp [XItem.recipeVars])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    by_cases hc : p = (⟨τ, X⟩ : Sigma α)
    · refine hint τ X _ (List.mem_append_left _
        (List.mem_map.mpr ⟨XItem.solSo X M, ?_, rfl⟩)) hc
      exact List.mem_append_right _ (List.mem_cons_self ..)
    · have hfix := oneSubst_of_ne X M p.2 hc
      refine hrcp (XItem.substSo (oneSubst X M) it) ?_ (mem_recipeVars_substSo hpit hfix)
      refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
      rcases List.mem_append.mp hit with hd | hd
      · exact List.mem_append_left _ hd
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hpit (by simp [XItem.recipeVars])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')

/-- **So a step keeps every variable the system had.** -/
theorem xVars_subset_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xVars Γ ⊆ xVars Δ := by
  intro p hp
  rcases hp with (hval | hrcp) | hintro
  · exact Or.inl (Or.inl (xValVars_subset_of_noUnifStep h hval))
  · exact recipeVars_subset_of_noUnifStep h hrcp
  · exact Or.inr (xIntro_subset_of_noUnifStep h hintro)

/-- **And so does a whole run**, which is what makes `Imitate`'s fresh variables miss everything
the run has already produced. -/
theorem xVars_subset_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xVars Γ ⊆ xVars Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact fun p hp => xVars_subset_of_noUnifStep hstep (ih hp)

/-- **Conclusion (v) along a whole run.** -/
theorem xCovered_subset_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xCovered Δ ⊆ xCovered Γ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact fun p hp => ih (xCovered_subset_of_noUnifStep hstep hp)

/-- **And the values keep their variables along a whole run.** -/
theorem xValVars_subset_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xValVars Γ ⊆ xValVars Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact fun p hp => xValVars_subset_of_noUnifStep hstep (ih hp)

/-- **A constraint of what a run leaves is one it started with, or one no value of the start
mentions**: the fresh constraints `Imitate` invents are outside the system altogether. -/
theorem mem_xDed_or_fresh_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : ∀ p ∈ xDed Δ, p ∈ xDed Γ ∨ p ∉ xValVars Γ := by
  induction h with
  | refl => exact fun p hp => Or.inl hp
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    intro p hp
    rcases mem_xDed_or_fresh_of_noUnifStep hstep hp with hc | hc
    · exact ih p hc
    · exact Or.inr fun hcc => hc (mem_xVars_of_mem_xValVars
        (xValVars_subset_of_noUnifStar hrun hcc))

/-- **The record of a run moves only variables the run's own system mentions.** Each step's record
moves exactly the constraint that step resolves, and a step keeps every variable the system had, so
the support stays inside what the run has reached. -/
theorem supp_subset_xVars_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : ∀ p : Sigma α, ρ p.1 p.2 ≠ Term.var p.2 → p ∈ xVars Δ := by
  induction h with
  | refl => exact fun p hp => absurd rfl hp
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    intro p hp
    rcases supp_compSo hp with hc | hc
    · exact xVars_subset_of_noUnifStep hstep (ih p hc)
    · exact xVars_subset_of_noUnifStep hstep
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
          (mem_xDed_of_noUnifStep_supp hstep hc))))

/-- **So a variable the run never reaches is fixed by the record.** This is clause 2 of the `Qadd`
transport, and it is where the thesis' reservation of `𝒴` enters: the binders of `∀Z̄. M ⋈ N` are
taken from a family fixed once, and the clause to state is that the derivation never invents one of
its names — after which the record fixes them, and the equations transport. -/
theorem fix_of_not_mem_xVars {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStar Γ ρ Δ)
    {p : Sigma α} (hp : p ∉ xVars Δ) : ρ p.1 p.2 = Term.var p.2 := by
  by_contra hc
  exact hp (supp_subset_xVars_of_noUnifStar h p hc)

/-- **Conclusion (ii) along a whole run**: the composite record moves only a constraint the run
started with, or a variable no value of it mentions. This is the thesis' `supp(ρ) ⊆ 𝒳²` in the
sharper form its own commented-out version has, `(𝒳² - var(Σ)) ∪ var²(𝒞)` — which is what
`Imitate`'s fresh variables force and what the rest of the lemma needs. -/
theorem supp_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStar Γ ρ Δ) :
    ∀ p : Sigma α, ρ p.1 p.2 ≠ Term.var p.2 → p ∈ xDed Γ ∨ p ∉ xValVars Γ := by
  induction h with
  | refl => exact fun p hp => absurd rfl hp
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    intro p hp
    rcases supp_compSo hp with hc | hc
    · exact ih p hc
    · exact mem_xDed_or_fresh_of_noUnifStar hrun p (mem_xDed_of_noUnifStep_supp hstep hc)

/-- **A constraint of what a run leaves is one it started with, or one the start did not have at
all** — the sharp form of `mem_xDed_or_fresh_of_noUnifStar`, which reads the alternative at the
*values* of the start. `Imitate`'s fresh constraints are fresh for the whole system, and a step
keeps every variable the system had (`xVars_subset_of_noUnifStar`), so the sharper reading
survives the induction. -/
theorem mem_xDed_or_fresh_of_noUnifStar' {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : ∀ p ∈ xDed Δ, p ∈ xDed Γ ∨ p ∉ xVars Γ := by
  induction h with
  | refl => exact fun p hp => Or.inl hp
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    intro p hp
    rcases mem_xDed_or_fresh_of_noUnifStep hstep hp with hc | hc
    · exact ih p hc
    · exact Or.inr fun hcc => hc (xVars_subset_of_noUnifStar hrun hcc)

/-- **So the record moves only a constraint the run started with, or a variable it did not have** —
conclusion (ii) read at `var*(Σ)` rather than at its values. -/
theorem supp_of_noUnifStar' {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStar Γ ρ Δ) :
    ∀ p : Sigma α, ρ p.1 p.2 ≠ Term.var p.2 → p ∈ xDed Γ ∨ p ∉ xVars Γ := by
  induction h with
  | refl => exact fun p hp => absurd rfl hp
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    intro p hp
    rcases supp_compSo hp with hc | hc
    · exact ih p hc
    · exact mem_xDed_or_fresh_of_noUnifStar' hrun p (mem_xDed_of_noUnifStep_supp hstep hc)

/-- **And it fixes every variable the system has otherwise than at a constraint.** -/
theorem fix_of_not_mem_xDed {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (h : XNoUnifStar Γ ρ Δ)
    {p : Sigma α} (hp : p ∈ xVars Γ) (hpd : p ∉ xDed Γ) : ρ p.1 p.2 = Term.var p.2 := by
  by_contra hc
  rcases supp_of_noUnifStar' h p hc with hd | hd
  · exact hpd hd
  · exact hd hp

/-- **In particular it fixes an equation's binders**, which is the thesis' reservation of `𝒴`
**derived** for the equations the system already carries: a binder is introduced by its own
equation, a well-formed system introduces each variable once, so a binder is not a constraint's
variable — and the record moves nothing else the system has. The reservation is therefore needed
only for the family `Qadd`'s two `Context` clauses draw *their* binders from, which sits in no
system. -/
theorem fix_binders_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (hwf : XSysWF Γ)
    (h : XNoUnifStar Γ ρ Δ) {Zs : List (Sigma α)} {τ : S.Srt} {A B : Term S α τ}
    (hit : XItem.eqn Zs A B ∈ Γ) {p : Sigma α} (hp : p ∈ Zs) :
    ρ p.1 p.2 = Term.var p.2 := by
  have hintro : p ∈ XItem.intro (XItem.eqn (ι := ι) Zs A B) := hp
  refine fix_of_not_mem_xDed h (mem_xVars_of_mem_xIntro (Set.mem_biUnion hit hintro)) ?_
  intro hpd
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  obtain ⟨hA, hB⟩ := not_mem_xIntro_of_intro hwf hintro
  obtain ⟨jt, hjt, hdv⟩ := exists_ded_item_of_mem_xDed hpd
  have hjintro : p ∈ XItem.intro jt := by
    cases jt <;> simp only [XItem.dedVar, Option.some.injEq, reduceCtorEq] at hdv
    exact congrArg some hdv
  rcases List.mem_append.mp hjt with hc | hc
  · exact hA (Set.mem_biUnion hc hjintro)
  · rcases List.mem_cons.mp hc with heq | hc'
    · rw [heq] at hdv
      simp [XItem.dedVar] at hdv
    · exact hB (Set.mem_biUnion hc' hjintro)

end NoUnifStepFacts

section DedOrder

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A pre-resolution step only ever adds records**: the item it replaces is a constraint, which is
none. -/
theorem xSolvedSo_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hstep : XNoUnifStep Γ ρ Δ) : xSolvedSo Γ ⊆ xSolvedSo Δ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xSolvedSo_xSubstSo]
    refine xSolvedSo_subset_of_records fun it hit hsome => ?_
    simp only [List.mem_append, List.mem_cons] at hit ⊢
    rcases hit with hc | rfl | hc | rfl | hc
    · tauto
    · exact absurd hsome (by simp [XItem.solvedSo])
    · tauto
    · exact absurd hsome (by simp [XItem.solvedSo])
    · tauto
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xSolvedSo_xSubstSo]
    refine xSolvedSo_subset_of_records fun it hit hsome => ?_
    simp only [List.mem_append, List.mem_cons] at hit ⊢
    rcases hit with hc | rfl | hc
    · tauto
    · exact absurd hsome (by simp [XItem.solvedSo])
    · tauto
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
    intro p hp
    refine xSolvedSo_mono (List.subset_append_left _ _) ?_
    rw [xSolvedSo_xSubstSo]
    refine xSolvedSo_subset_of_records (fun it hit hsome => ?_) hp
    simp only [List.mem_append, List.mem_cons] at hit ⊢
    rcases hit with hc | rfl | hc
    · tauto
    · exact absurd hsome (by simp [XItem.solvedSo])
    · tauto

/-- **And so a run only adds them.** -/
theorem xSolvedSo_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xSolvedSo Γ ⊆ xSolvedSo Δ := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hstep ih => exact ih.trans (xSolvedSo_of_noUnifStep hstep)

/-- **A step that resolves no tracked constraint keeps the tracked ones where they are.** Each of
the three rules changes the list of constraints at one position — deleting the one it resolves, or
replacing it by a block there — so a list of constraints that the step's records do **not** mention
stays a sublist of what the step leaves. Reading the condition off the records rather than off the
substitution is what makes it monotone along a run. -/
theorem dedList_sublist_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hstep : XNoUnifStep Γ ρ Δ) {K : List (Sigma α)} (hK : K.Sublist (xDedList Γ))
    (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ) : K.Sublist (xDedList Δ) := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hnm : (⟨τ, X₂⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (by
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁), by
          simp only [List.mem_append, List.mem_cons]
          tauto, rfl⟩)
    rw [xDedList_coalesce]
    have hsrc : xDedList (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        = (xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂)
          ++ (⟨τ, X₂⟩ : Sigma α) :: xDedList Γ₃ := by
      simp only [xDedList_append, xDedList_cons_ded]
      simp
    rw [hsrc] at hK
    have h2 := sublist_of_append_cons_of_not_mem hK hnm
    have h3 : xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: (xDedList Γ₂ ++ xDedList Γ₃)
        = xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂ ++ xDedList Γ₃ := by simp
    rw [h3]
    exact h2
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hnm : (⟨τ, X⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (by
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr
          ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)), by
            simp only [List.mem_append, List.mem_cons]
            tauto, rfl⟩)
    rw [xDedList_imitate]
    simp only [xDedList_append, xDedList_cons_ded] at hK
    exact sublist_of_append_cons_of_not_mem' hK hnm
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
    have hnm : (⟨τ, X⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (by
        refine xSolvedSo_mono (List.subset_append_left _ _) ?_
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr ⟨XItem.solSo X M, by
          simp only [List.mem_append, List.mem_cons]
          tauto, rfl⟩)
    rw [xDedList_project]
    simp only [xDedList_append, xDedList_cons_ded] at hK
    exact sublist_of_append_cons_of_not_mem hK hnm

/-- **And so does a whole run.** The condition is read at the run's *end*, which is where the
endgame has it: records only accumulate (`xSolvedSo_of_noUnifStar`), so a constraint the end does
not record was recorded at no point along the way. -/
theorem dedList_sublist_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) {K : List (Sigma α)} (hK : K.Sublist (xDedList Γ))
    (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ) : K.Sublist (xDedList Δ) := by
  induction h generalizing K with
  | refl => exact hK
  | tail h hstep ih =>
    exact dedList_sublist_of_noUnifStep hstep
      (ih hK fun p hp hc => hres p hp (xSolvedSo_of_noUnifStep hstep hc)) hres

/-- **And a step preserves it.** `Coalesce` and `Project` only delete, `Imitate` replaces a
constraint by its block at that constraint's own position — and the block's own members inherit its
arity, so what stood before it stands before them. -/
theorem xDedAfter_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α} {K : List (Sigma α)}
    (hwf : XSysWF Γ) (hstep : XNoUnifStep Γ ρ Δ) (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ)
    (hK : K.Sublist (xDedList Γ)) (h : XDedAfter K Γ) : XDedAfter K Δ := by
  have hnd := nodup_xDedList hwf
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hsrc : xDedList (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        = (xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂)
          ++ (⟨τ, X₂⟩ : Sigma α) :: xDedList Γ₃ := by
      simp only [xDedList_append, xDedList_cons_ded]
      simp
    have hX₂ : (⟨τ, X₂⟩ : Sigma α) ∈ xSolvedSo (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
      rw [xSolvedSo_xSubstSo]
      exact List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁), by
        simp only [List.mem_append, List.mem_cons]
        tauto, rfl⟩
    -- the deleted constraint is gone from the list, by duplicate-freeness
    have hout : (⟨τ, X₂⟩ : Sigma α) ∉ xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) ::
        (xDedList Γ₂ ++ xDedList Γ₃) := by
      rw [hsrc] at hnd
      obtain ⟨-, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
      have hnA : (⟨τ, X₂⟩ : Sigma α) ∉ xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂ :=
        fun hc => hdisj _ hc _ (List.mem_cons_self ..) rfl
      have hnL : (⟨τ, X₂⟩ : Sigma α) ∉ xDedList Γ₃ := (List.nodup_cons.mp hnd₂).1
      have he : xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: (xDedList Γ₂ ++ xDedList Γ₃)
          = (xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂) ++ xDedList Γ₃ := by simp
      rw [he, List.mem_append]
      exact fun hc => hc.elim hnA hnL
    intro p hp q hq hqK harity
    rw [xDedList_coalesce] at hq ⊢
    have hpne : p ≠ (⟨τ, X₂⟩ : Sigma α) := fun hc => hres p hp (hc ▸ hX₂)
    have hqne : q ≠ (⟨τ, X₂⟩ : Sigma α) := fun hc => hout (hc ▸ hq)
    have hpΓ : p ∈ xDedList (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      hK.subset hp
    have hqΓ : q ∈ xDedList (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
      rw [hsrc]
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      tauto
    have hsub := h p hp q hqΓ hqK (by
      rw [← dedLevel_coalesce (X₁ := X₁) (t := t) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) hqne,
        ← dedLevel_coalesce (X₁ := X₁) (t := t) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ₃ := Γ₃) hpne]
      exact harity)
    rw [hsrc] at hsub
    have hnotpair : (⟨τ, X₂⟩ : Sigma α) ∉ [p, q] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun hc => hc.elim (fun h1 => hpne h1.symm) fun h1 => hqne h1.symm
    have h2 := sublist_of_append_cons_of_not_mem hsub hnotpair
    have h3 : xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: (xDedList Γ₂ ++ xDedList Γ₃)
        = xDedList Γ₁ ++ (⟨τ, X₁⟩ : Sigma α) :: xDedList Γ₂ ++ xDedList Γ₃ := by simp
    rw [h3]
    exact h2
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hX : (⟨τ, X⟩ : Sigma α) ∈ xSolvedSo (xSubstSo
        (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
      rw [xSolvedSo_xSubstSo]
      exact List.mem_map.mpr ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)), by
        simp only [List.mem_append, List.mem_cons]
        tauto, rfl⟩
    have hsrc : xDedList (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        = xDedList Γ₁ ++ (⟨τ, X⟩ : Sigma α) :: xDedList Γ₂ := by
      simp only [xDedList_append, xDedList_cons_ded]
    have hvars : ∀ r : Sigma α,
        r ∈ xDedList (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) →
        r ∈ xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      fun r hr => mem_xVars_of_mem_xIntro
        (xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDedList.mp hr)))
    have hout : (⟨τ, X⟩ : Sigma α) ∉ xDedList Γ₁ ++ xDedList Γ₂ := by
      rw [hsrc] at hnd
      obtain ⟨-, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
      rw [List.mem_append]
      exact fun hc => hc.elim (fun h1 => hdisj _ h1 _ (List.mem_cons_self ..) rfl)
        (List.nodup_cons.mp hnd₂).1
    intro p hp q hq hqK harity
    rw [xDedList_imitate] at hq ⊢
    have hpne : p ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hres p hp (hc ▸ hX)
    have hpΓ := hK.subset hp
    have hXsp : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ p :=
      fun i hc => hXs i (hc ▸ hvars p hpΓ)
    have hlevp := dedLevel_imitate (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (Xs := Xs) (ts := ts)
      (hf := hf) hpne hXsp
    -- the fresh constraints of the block, and the old ones, separately
    rcases List.mem_append.mp hq with hq1 | hq2
    · rcases List.mem_append.mp hq1 with hqold | hqnew
      · -- an old constraint of the prefix
        have hqne : q ≠ (⟨τ, X⟩ : Sigma α) := fun hc =>
          hout (hc ▸ List.mem_append_left _ hqold)
        have hqΓ : q ∈ xDedList (Γ₁ ++ XItem.ded X
            (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
          rw [hsrc]
          exact List.mem_append_left _ hqold
        have hXsq : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ q :=
          fun i hc => hXs i (hc ▸ hvars q hqΓ)
        have hlevq := dedLevel_imitate (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (Xs := Xs) (ts := ts)
          (hf := hf) hqne hXsq
        have hsub := h p hp q hqΓ hqK (by rw [← hlevq, ← hlevp]; exact harity)
        rw [hsrc] at hsub
        refine sublist_of_append_cons_of_not_mem' hsub ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact fun hc => hc.elim (fun h1 => hpne h1.symm) fun h1 => hqne h1.symm
      · -- one of the block's own, which inherits the resolved constraint's arity
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hqnew
        have hXK : (⟨τ, X⟩ : Sigma α) ∉ K := fun hc => hres _ hc hX
        have hXΓ : (⟨τ, X⟩ : Sigma α) ∈ xDedList (Γ₁ ++ XItem.ded X
            (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
          rw [hsrc]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        have hfresh := dedLevel_imitate_fresh (Γ₁ := Γ₁) (Γ₂ := Γ₂) (ts := ts) (hf := hf)
          (Xs := Xs) hwf hXs i
        have hsub := h p hp _ hXΓ hXK (by rw [← hlevp, ← hfresh]; exact harity)
        rw [hsrc] at hsub
        have hp₁ := mem_of_pair_sublist_append_cons (by rw [← hsrc]; exact hnd) hsub hpne
        exact pair_sublist_of_mem hp₁ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    · -- an old constraint of the suffix
      have hqne : q ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hout (hc ▸ List.mem_append_right _ hq2)
      have hqΓ : q ∈ xDedList (Γ₁ ++ XItem.ded X
          (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
        rw [hsrc]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hq2)
      have hXsq : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ q :=
        fun i hc => hXs i (hc ▸ hvars q hqΓ)
      have hlevq := dedLevel_imitate (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (Xs := Xs) (ts := ts)
        (hf := hf) hqne hXsq
      have hsub := h p hp q hqΓ hqK (by rw [← hlevq, ← hlevp]; exact harity)
      rw [hsrc] at hsub
      refine sublist_of_append_cons_of_not_mem' hsub ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact fun hc => hc.elim (fun h1 => hpne h1.symm) fun h1 => hqne h1.symm
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
    have hX : (⟨τ, X⟩ : Sigma α) ∈ xSolvedSo (xSubstSo (oneSubst X M)
        (Γ₁ ++ XItem.solSo X M :: Γ₂) ++ xRecordsFo (ι := ι) xs Term.idSubst) := by
      refine xSolvedSo_mono (List.subset_append_left _ _) ?_
      rw [xSolvedSo_xSubstSo]
      exact List.mem_map.mpr ⟨XItem.solSo X M, by
        simp only [List.mem_append, List.mem_cons]
        tauto, rfl⟩
    have hsrc : xDedList (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        = xDedList Γ₁ ++ (⟨τ, X⟩ : Sigma α) :: xDedList Γ₂ := by
      simp only [xDedList_append, xDedList_cons_ded]
    have hout : (⟨τ, X⟩ : Sigma α) ∉ xDedList Γ₁ ++ xDedList Γ₂ := by
      rw [hsrc] at hnd
      obtain ⟨-, hnd₂, hdisj⟩ := List.nodup_append.mp hnd
      rw [List.mem_append]
      exact fun hc => hc.elim (fun h1 => hdisj _ h1 _ (List.mem_cons_self ..) rfl)
        (List.nodup_cons.mp hnd₂).1
    intro p hp q hq hqK harity
    rw [xDedList_project] at hq ⊢
    have hpne : p ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hres p hp (hc ▸ hX)
    have hqne : q ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hout (hc ▸ hq)
    have hlev : ∀ r : Sigma α, r ≠ (⟨τ, X⟩ : Sigma α) →
        dedLevel (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)
          ++ xRecordsFo (ι := ι) xs Term.idSubst) r
          = dedLevel (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) r := by
      intro r hr
      have h1 := dedLevel_project (Γ₁ := Γ₁) (Γ₂ := Γ₂) (X := X) (M := M)
        (t₀ := fun j => Term.app f hf fun i => ts i j) (μ := Term.idSubst) (xs := xs) hr
      rwa [xSubstFo_id] at h1
    have hqΓ : q ∈ xDedList (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
      rw [hsrc]
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      tauto
    have hsub := h p hp q hqΓ hqK (by rw [← hlev q hqne, ← hlev p hpne]; exact harity)
    rw [hsrc] at hsub
    refine sublist_of_append_cons_of_not_mem hsub ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact fun hc => hc.elim (fun h1 => hpne h1.symm) fun h1 => hqne h1.symm


/-- **And a whole run preserves it.** With it and the sublist invariant, the fourth part of the
endgame's list equality is an induction and nothing more. -/
theorem xDedAfter_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α} {K : List (Sigma α)}
    (h : XNoUnifStar Γ ρ Δ) (hwf : XSysWF Γ) (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ)
    (hK : K.Sublist (xDedList Γ)) (hafter : XDedAfter K Γ) : XDedAfter K Δ := by
  induction h with
  | refl => exact hafter
  | tail hrun hstep ih =>
    have hres' := fun p hp hc => hres p hp (xSolvedSo_of_noUnifStep hstep hc)
    exact xDedAfter_of_noUnifStep (xSysWF_of_preStar hwf hrun.toPreStar) hstep hres
      (dedList_sublist_of_noUnifStar hrun hK hres') (ih hres')

end DedOrder

/-! ## The lemma's five conclusions, bundled

The induction carries all five at once, so they are one structure. Its last three fields are
`lem:preres_nounif`'s (iv) taken apart: `𝒞₀ρ` is pre-resolved, `𝒞₁'` meets the start's variables
only inside `𝒞₁`, and `𝒞₁'` avoids the image of what lies outside `𝒞₁`. The third is the clause
that makes the induction go through at `Coalesce`, whose record is **not** injective — it sends one
constraint variable to another that is already there — and the clause is what says the one it
moves was in `𝒞₁` to begin with.
-/

section NoUnifOk

variable [DecidableEq (Sigma α)]

/-- **`lem:preres_nounif`'s conclusions, as the invariant its induction carries.**

`V` is the thesis' `var²(𝒞₁)`: the constraints of `Σ` that were *not* pre-resolved to begin with,
named by their variables — in a well-formed system a constraint is determined by its variable, so a
set of variables is the partition `𝒞 = 𝒞₀ ⊎ 𝒞₁`. `V'` is the same reading of `𝒞₁'` at the system
the run leaves. -/
structure XNoUnifOk (V : Set (Sigma α)) (Γ : XSystem S α ι) (ρ : Subst S α α)
    (Δ : XSystem S α ι) (V' : Set (Sigma α)) : Prop where
  /-- **(ii)**: the record moves only a constraint of `Σ`, or a variable no value of `Σ`
  mentions. -/
  supp : ∀ p : Sigma α, ρ p.1 p.2 ≠ Term.var p.2 → p ∈ xDed Γ ∨ p ∉ xValVars Γ
  /-- **(iii)**, first half: on the variables of `Σ` outside `𝒞₁`, the record is a variable map. -/
  ren : ∀ p ∈ xVars Γ, p ∉ V → ∃ x : α p.1, ρ p.1 p.2 = Term.var x
  /-- **(iii)**, second half: and an injective one. Read at the *variables* the first half
  produces, which is what spares every use the inversion of `Term.var`. -/
  inj : ∀ p ∈ xVars Γ, p ∉ V → ∀ p' ∈ xVars Γ, p' ∉ V → ∀ (x : α p.1) (x' : α p'.1),
    ρ p.1 p.2 = Term.var x → ρ p'.1 p'.2 = Term.var x' →
    (⟨p.1, x⟩ : Sigma α) = ⟨p'.1, x'⟩ → p = p'
  /-- **(iv)**, first part: `𝒞₀ρ` is pre-resolved — a constraint of `Δ` outside `V'` asks for a
  variable. -/
  pre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ →
    (⟨τ, X⟩ : Sigma α) ∉ V' → ∃ x : α τ, t = fun _ => Term.var x
  /-- **(iv)**, first part again, the other half of Definition 4.4: two distinct constraints
  outside `V'` do not ask for the same value. This is the half `Coalesce` needs — it is what says
  the constraint that rule resolves was in `𝒞₁` to begin with. -/
  nodup : ∀ (τ : S.Srt) (X X' : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ →
    XItem.ded X' t ∈ Δ → (⟨τ, X⟩ : Sigma α) ∉ V' → (⟨τ, X'⟩ : Sigma α) ∉ V' → X = X'
  /-- **(iv)**, second part: `V'` meets the start's variables only inside `V`. -/
  v'start : ∀ p ∈ V', p ∈ xVars Γ → p ∈ V
  /-- **(iv)**, third part: and `V'` avoids the image of what lies outside `V`. -/
  v'img : ∀ p ∈ xVars Γ, p ∉ V → ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
    (⟨p.1, x⟩ : Sigma α) ∉ V'
  /-- And that image lies in the system the run has reached, which is what makes the fresh
  variables a later `Imitate` invents miss it. -/
  img : ∀ p ∈ xVars Γ, p ∉ V → ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
    (⟨p.1, x⟩ : Sigma α) ∈ xVars Δ
  /-- And it does not raise the arity, which is the inequality `lem:term_princ`'s endgame reads its
  dichotomy off: either every arity is kept, and the record is an invertible well-formed renaming,
  or one of them strictly drops. -/
  lev : ∀ p ∈ xVars Γ, p ∉ V → ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
    dedLevel Δ (⟨p.1, x⟩ : Sigma α) ≤ dedLevel Γ p
  /-- **(i)** and the shape: every item of `Σ` that is not a constraint reappears in `Δ` with its
  recipes substituted — which is what `Σ' = Σρ` says away from `𝒞`. -/
  items : ∀ it ∈ Γ, XItem.dedVar it = none → XItem.substSo ρ it ∈ Δ
  /-- **(v)**: the constraints ask for no new first-order variable. -/
  cov : xCovered Δ ⊆ xCovered Γ
  /-- **(iv)**, the half the endgame's comparison with `Σρ` needs: the constraints of `𝒞₀` do not
  merely stay pre-resolved, they **survive** — each reappears in `Δ` at the image of its variable,
  asking for the same value. This is the thesis' `𝒞₀ρ ⊆ 𝒞₂`, and `Coalesce` is the case with
  content: the record sends the resolved constraint's variable to one that asks for the very same
  value. -/
  dedImg : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
    (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, ρ τ X = Term.var x ∧ XItem.ded x t ∈ Δ
  /-- **And the constraints it keeps, it keeps where they were**: a list `K` of constraints of `Σ`
  outside `𝒞₁` whose own creations come last in their zone (`XDedAfter`) and whose arities the run
  has *all* kept is a list the run never records &mdash; so the record is the identity on them, and
  they are still constraints of what it leaves. These are the endgame's exclusions, and they are
  what turns `𝒞₂ = 𝒞₀ρ` as a set into the equality **in order** that the subsumption needs. -/
  dedTrack : ∀ K : List (Sigma α), K.Sublist (xDedList Γ) → (∀ p ∈ K, p ∉ V) →
    (∀ p ∈ K, p ∉ xSolvedSo Γ) → XDedAfter K Γ → (xDedList Γ).Nodup →
    (∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p) →
    (∀ p ∈ K, p ∉ xSolvedSo Δ ∧ ρ p.1 p.2 = Term.var p.2) ∧ XDedAfter K Δ

/-- **The base case**: the empty run, where the only hypothesis is that `𝒞₀` is pre-resolved. -/
theorem XNoUnifOk.refl {V : Set (Sigma α)} {Γ : XSystem S α ι}
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hnodup : ∀ (τ : S.Srt) (X X' : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      XItem.ded X' t ∈ Γ → (⟨τ, X⟩ : Sigma α) ∉ V → (⟨τ, X'⟩ : Sigma α) ∉ V → X = X') :
    XNoUnifOk V Γ Term.idSubst Γ V where
  supp := fun p hp => absurd rfl hp
  ren := fun p _ _ => ⟨p.2, rfl⟩
  inj := by
    rintro ⟨τ, y⟩ _ _ ⟨τ', y'⟩ _ _ x x' hx hx' heq
    simp only [Term.idSubst, Term.var.injEq] at hx hx'
    subst hx
    subst hx'
    exact heq
  pre := hpre
  nodup := hnodup
  v'start := fun _ hp _ => hp
  v'img := by
    rintro ⟨τ, y⟩ _ hpV x hx
    simp only [Term.idSubst, Term.var.injEq] at hx
    subst hx
    exact hpV
  img := by
    rintro ⟨τ, y⟩ hp _ x hx
    simp only [Term.idSubst, Term.var.injEq] at hx
    subst hx
    exact hp
  lev := by
    rintro ⟨τ, y⟩ _ _ x hx
    simp only [Term.idSubst, Term.var.injEq] at hx
    subst hx
    exact le_refl _
  items := fun it hit _ => by rwa [XItem.substSo_id]
  cov := fun _ hp => hp
  dedImg := fun _ X _ hit _ => ⟨X, rfl, hit⟩
  dedTrack := fun _ _ _ hsol hafter _ _ => ⟨fun p hp => ⟨hsol p hp, rfl⟩, hafter⟩

/-- **The variable a one-point record moves is one the run has already put in `𝒞₁'`, so the
composite agrees with what it was** on the variables of `Σ` outside `𝒞₁`. This is the step the
thesis takes three times over ("comme ci-dessus … `X ∉ var((var²(Σ) − var²(𝒞₁))ρ)`"). -/
theorem XNoUnifOk.compSo_eq (h : XNoUnifOk V Γ ρ Δ V') {τ₀ : S.Srt} {X : α τ₀}
    {N : Term S α τ₀} (hX : (⟨τ₀, X⟩ : Sigma α) ∈ V') {p : Sigma α} (hp : p ∈ xVars Γ)
    (hpV : p ∉ V) : compSo ρ (oneSubst X N) p.1 p.2 = ρ p.1 p.2 := by
  obtain ⟨x, hx⟩ := h.ren p hp hpV
  have hne : (⟨p.1, x⟩ : Sigma α) ≠ ⟨τ₀, X⟩ := fun hc => h.v'img p hp hpV x hx (hc ▸ hX)
  rw [compSo, hx, Term.subst_var, oneSubst_of_ne X N x hne]

/-- **A constraint asking for an application is in `𝒞₁'`**: the constraints outside it ask for
variables. This is why `Project` and `Imitate` never move a variable the clause protects. -/
theorem XNoUnifOk.mem_of_app [Nonempty ι] (h : XNoUnifOk V Γ ρ Δ V') {τ : S.Srt} {X : α τ}
    {f : S.Op} (hf : S.resSort f = τ)
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Δ) :
    (⟨τ, X⟩ : Sigma α) ∈ V' := by
  by_contra hc
  obtain ⟨x, hx⟩ := h.pre τ X _ hit hc
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact absurd (congrFun hx j) (by simp)

/-- **And of two constraints asking for the same value, at least one is in `𝒞₁'`** — which is what
`Coalesce` needs, and the one case where the record is not injective. -/
theorem XNoUnifOk.mem_of_two (h : XNoUnifOk V Γ ρ Δ V') {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (h₁ : XItem.ded X₁ t ∈ Δ) (h₂ : XItem.ded X₂ t ∈ Δ)
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
    (⟨τ, X₁⟩ : Sigma α) ∈ V' ∨ (⟨τ, X₂⟩ : Sigma α) ∈ V' := by
  by_contra hc
  rw [not_or] at hc
  exact hne (by rw [h.nodup τ X₁ X₂ t h₁ h₂ hc.1 hc.2])

/-- **The step case where the record moves a variable `𝒞₁'` already holds**: `Project`, `Imitate`,
and the first of `Coalesce`'s two cases. Everything but the constraints is bookkeeping, since the
composite then *agrees* with the record the run had (`compSo_eq`). -/
theorem XNoUnifOk.stepOfMem [Kinds S] {Θ : XSystem S α ι} {τ₀ : S.Srt} {X : α τ₀}
    {N : Term S α τ₀}
    {V'' : Set (Sigma α)} (hwf : XSysWF Δ) (hrun : XNoUnifStar Γ ρ Δ)
    (h : XNoUnifOk V Γ ρ Δ V')
    (hstep : XNoUnifStep Δ (oneSubst X N) Θ) (hX : (⟨τ₀, X⟩ : Sigma α) ∈ V')
    (hpre : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Θ →
      (⟨τ, Y⟩ : Sigma α) ∉ V'' → ∃ x : α τ, t = fun _ => Term.var x)
    (hnodup : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Θ →
      XItem.ded Y' t ∈ Θ → (⟨τ, Y⟩ : Sigma α) ∉ V'' → (⟨τ, Y'⟩ : Sigma α) ∉ V'' → Y = Y')
    (hv'start : ∀ p ∈ V'', p ∈ xVars Γ → p ∈ V)
    (hv'new : ∀ p ∈ V'', p ∉ V' → p ∉ xVars Δ)
    (hitems : ∀ it ∈ Δ, XItem.dedVar it = none → XItem.substSo (oneSubst X N) it ∈ Θ)
    (hkeep : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      (⟨τ, Y⟩ : Sigma α) ≠ (⟨τ₀, X⟩ : Sigma α) → XItem.ded Y t ∈ Θ)
    (hsol : ∀ p : Sigma α, p ∉ xSolvedSo Δ → p ≠ (⟨τ₀, X⟩ : Sigma α) → p ∉ xSolvedSo Θ) :
    XNoUnifOk V Γ (compSo ρ (oneSubst X N)) Θ V'' where
  supp := supp_of_noUnifStar (hrun.tail hstep)
  ren := fun p hp hpV => by
    rw [h.compSo_eq hX hp hpV]
    exact h.ren p hp hpV
  inj := fun p hp hpV p' hp' hpV' x x' hx hx' heq => by
    rw [h.compSo_eq hX hp hpV] at hx
    rw [h.compSo_eq hX hp' hpV'] at hx'
    exact h.inj p hp hpV p' hp' hpV' x x' hx hx' heq
  pre := hpre
  nodup := hnodup
  v'start := hv'start
  v'img := fun p hp hpV x hx => by
    rw [h.compSo_eq hX hp hpV] at hx
    intro hc
    rcases Classical.em ((⟨p.1, x⟩ : Sigma α) ∈ V') with hc' | hc'
    · exact h.v'img p hp hpV x hx hc'
    · exact hv'new _ hc hc' (h.img p hp hpV x hx)
  img := fun p hp hpV x hx => by
    rw [h.compSo_eq hX hp hpV] at hx
    exact xVars_subset_of_noUnifStep hstep (h.img p hp hpV x hx)
  lev := fun p hp hpV x hx => by
    rw [h.compSo_eq hX hp hpV] at hx
    have h2 : oneSubst X N p.1 x = Term.var x :=
      oneSubst_of_ne X N x fun hc => h.v'img p hp hpV x hx (hc ▸ hX)
    exact le_trans (levStep_of_recordOk hstep (hstep.recordOk hwf) (h.img p hp hpV x hx) h2)
      (h.lev p hp hpV x hx)
  items := fun it hit hid => by
    rw [XItem.substSo_compSo]
    refine hitems _ (h.items it hit hid) ?_
    rwa [XItem.dedVar_substSo]
  cov := xCovered_subset_of_noUnifStar (hrun.tail hstep)
  dedImg := fun τ Y t hit hV => by
    obtain ⟨x, hx, hmem⟩ := h.dedImg τ Y t hit hV
    have hY : (⟨τ, Y⟩ : Sigma α) ∈ xVars Γ :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hit, rfl⟩)))
    have hne : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ₀, X⟩ := fun hc =>
      h.v'img ⟨τ, Y⟩ hY hV x hx (hc ▸ hX)
    refine ⟨x, ?_, hkeep τ x t hmem hne⟩
    rw [compSo, hx, Term.subst_var, oneSubst_of_ne X N x hne]
  dedTrack := fun K hK hKV hsolΓ hafter hnd harity => by
    -- the variable the step resolves is excused, so it is none of the tracked ones
    have hvars : ∀ p ∈ K, p ∈ xVars Γ := fun p hp =>
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (mem_xDedList.mp (hK.subset hp))))
    have hneX : ∀ p ∈ K, p ≠ (⟨τ₀, X⟩ : Sigma α) := fun p hp hc =>
      hKV p hp (h.v'start p (hc ▸ hX) (hvars p hp))
    -- the arity hypothesis pulls back to the run, the step only lowering it further
    have harity' : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
        dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p := by
      intro p hp x hx
      have h2 : oneSubst X N p.1 x = Term.var x :=
        oneSubst_of_ne X N x fun hc => h.v'img p (hvars p hp) (hKV p hp) x hx (hc ▸ hX)
      have h3 : dedLevel Θ (⟨p.1, x⟩ : Sigma α) ≤ dedLevel Δ (⟨p.1, x⟩ : Sigma α) :=
        levStep_of_recordOk hstep (hstep.recordOk hwf)
          (h.img p (hvars p hp) (hKV p hp) x hx) h2
      have h4 := harity p hp x (by rw [compSo_apply_of_var hx, h2])
      have h5 := h.lev p (hvars p hp) (hKV p hp) x hx
      omega
    obtain ⟨hIH, hafterΔ⟩ := h.dedTrack K hK hKV hsolΓ hafter hnd harity'
    have hres : ∀ p ∈ K, p ∉ xSolvedSo Θ := fun p hp => hsol p (hIH p hp).1 (hneX p hp)
    refine ⟨fun p hp => ⟨hres p hp, ?_⟩, xDedAfter_of_noUnifStep hwf hstep hres
      (dedList_sublist_of_noUnifStar hrun hK fun p hp => (hIH p hp).1) hafterΔ⟩
    rw [compSo_apply_of_var (hIH p hp).2]
    exact oneSubst_of_ne X N p.2 (hneX p hp)

/-- **`Project` and `Imitate` keep the invariant.** Both resolve a constraint asking for an
application, so the variable they move is one `𝒞₁'` already holds (`mem_of_app`) and `stepOfMem`
does the work; what each supplies is that the constraints of what it leaves are the constraints it
was given — except `Imitate`'s own fresh ones, which go into `𝒞₁''`. -/
theorem XNoUnifOk.stepProject [Kinds S] [Nonempty ι] (hwf : XSysWF Δ)
    (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    {Δ₁ Δ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {xs : List (Sigma α)}
    (hdec : Δ = Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Δ₂)
    (hstep : XNoUnifStep Δ (oneSubst X M)
      (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂) ++ xRecordsFo xs Term.idSubst)) :
    XNoUnifOk V Γ (compSo ρ (oneSubst X M))
      (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂) ++
        xRecordsFo xs Term.idSubst) V' := by
  have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Δ := by
    rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hded : ∀ (τ' : S.Srt) (Y : α τ') (t : Val S α ι τ'),
      XItem.ded Y t ∈ xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂) ++
        xRecordsFo xs Term.idSubst → XItem.ded Y t ∈ Δ := by
    intro τ' Y t hmem
    have h1 := mem_ded_of_mem_records hmem
    rw [hdec]
    rcases List.mem_append.mp h1 with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with heq | hc'
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  refine h.stepOfMem hwf hrun hstep (h.mem_of_app hf hit)
    (fun τ' Y t hmem hV => h.pre τ' Y t (hded τ' Y t hmem) hV)
    (fun τ' Y Y' t hm hm' hV hV' => h.nodup τ' Y Y' t (hded τ' Y t hm) (hded τ' Y' t hm') hV hV')
    h.v'start (fun p hp hp' => absurd hp hp') ?_ (fun τ' Y s hmem hne => by
      rw [hdec] at hmem
      refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.ded Y s, ?_, rfl⟩)
      rcases List.mem_append.mp hmem with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp hc with heq | hc'
        · refine absurd ?_ hne
          simpa [XItem.dedVar] using congrArg XItem.dedVar heq
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc'))
    (fun q hqΔ hqne hc => by
      rcases mem_xSolvedSo_append.mp hc with hd | hd
      · rw [xSolvedSo_xSubstSo] at hd
        rcases mem_xSolvedSo_append.mp hd with hd' | hd'
        · exact hqΔ (by rw [hdec]; exact xSolvedSo_mono (List.subset_append_left _ _) hd')
        · rcases mem_xSolvedSo_cons.mp hd' with he | hd''
          · exact hqne (by simpa [XItem.solvedSo] using he.symm)
          · refine hqΔ ?_
            rw [hdec]
            exact xSolvedSo_mono (fun r hr => List.mem_append_right _
              (List.mem_cons_of_mem _ hr)) hd''
      · rw [xSolvedSo_xRecordsFo] at hd
        exact hd)
  intro it hitΔ hid
  refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
  rw [hdec] at hitΔ
  rcases List.mem_append.mp hitΔ with hc | hc
  · exact List.mem_append_left _ hc
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact absurd hid (by simp [XItem.dedVar])
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')

/-- **`Imitate` keeps the invariant**, its own fresh constraints going into `𝒞₁''` — which they may,
being fresh for everything the run has reached. -/
theorem XNoUnifOk.stepImitate [Kinds S] [Nonempty ι] (hwf : XSysWF Δ)
    (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    {Δ₁ Δ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Δ)
    (hdec : Δ = Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Δ₂)
    (hstep : XNoUnifStep Δ (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂))) :
    XNoUnifOk V Γ (compSo ρ (oneSubst X (Term.app f hf fun i => Term.var (Xs i))))
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂))
      (V' ∪ {p : Sigma α | ∃ i, p = (⟨S.argSort f i, Xs i⟩ : Sigma α)}) := by
  have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Δ := by
    rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
  have hded : ∀ (τ' : S.Srt) (Y : α τ') (t : Val S α ι τ'),
      XItem.ded Y t ∈ xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂) →
      (⟨τ', Y⟩ : Sigma α) ∉ V' ∪ {p : Sigma α | ∃ i, p = (⟨S.argSort f i, Xs i⟩ : Sigma α)} →
      XItem.ded Y t ∈ Δ := by
    intro τ' Y t hmem hV
    have h1 := mem_ded_of_mem_substSo hmem
    rw [hdec]
    rcases List.mem_append.mp h1 with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · exact List.mem_append_left _ hc'
      · obtain ⟨i, heq⟩ := List.mem_ofFn.mp hc'
        refine absurd (Or.inr ⟨i, ?_⟩) hV
        injection heq with e₁ e₂
        subst e₁
        obtain rfl := eq_of_heq e₂
        rfl
    · rcases List.mem_cons.mp hc with heq | hc'
      · exact absurd heq (by simp)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  refine h.stepOfMem hwf hrun hstep (h.mem_of_app hf hit)
    (fun τ' Y t hmem hV => h.pre τ' Y t (hded τ' Y t hmem hV) fun hc => hV (Or.inl hc))
    (fun τ' Y Y' t hm hm' hV hV' => h.nodup τ' Y Y' t (hded τ' Y t hm hV) (hded τ' Y' t hm' hV')
      (fun hc => hV (Or.inl hc)) fun hc => hV' (Or.inl hc))
    ?_ ?_ ?_ ?_ (fun q hqΔ hqne hc => by
      rw [xSolvedSo_xSubstSo] at hc
      rcases mem_xSolvedSo_append.mp hc with hd | hd
      · rcases mem_xSolvedSo_append.mp hd with hd' | hd'
        · exact hqΔ (by rw [hdec]; exact xSolvedSo_mono (List.subset_append_left _ _) hd')
        · obtain ⟨it, hit', he⟩ := List.mem_map.mp hd'
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit'
          exact absurd he (by simp [XItem.solvedSo])
      · rcases mem_xSolvedSo_cons.mp hd with he | hd'
        · exact hqne (by simpa [XItem.solvedSo] using he.symm)
        · refine hqΔ ?_
          rw [hdec]
          exact xSolvedSo_mono (fun r hr => List.mem_append_right _
            (List.mem_cons_of_mem _ hr)) hd')
  · rintro p (hp | ⟨i, rfl⟩) hpΓ
    · exact h.v'start p hp hpΓ
    · exact absurd (xVars_subset_of_noUnifStar hrun hpΓ) (hXs i)
  · rintro p (hp | ⟨i, rfl⟩) hp'
    · exact absurd hp hp'
    · exact hXs i
  · intro it hitΔ hid
    refine List.mem_map.mpr ⟨it, ?_, rfl⟩
    rw [hdec] at hitΔ
    rcases List.mem_append.mp hitΔ with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hid (by simp [XItem.dedVar])
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  · intro τ' Y s hmem hne
    rw [hdec] at hmem
    refine List.mem_map.mpr ⟨XItem.ded Y s, ?_, rfl⟩
    rcases List.mem_append.mp hmem with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · rcases List.mem_cons.mp hc with heq | hc'
      · refine absurd ?_ hne
        simpa [XItem.dedVar] using congrArg XItem.dedVar heq
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')

/-- **`Coalesce` keeps the invariant when the constraint it resolves is already in `𝒞₁'`** — the
first of the thesis' two cases for that rule, where it is `stepOfMem` like the other two rules. -/
theorem XNoUnifOk.stepCoalesceMem [Kinds S] (hwf : XSysWF Δ)
    (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    {Δ₁ Δ₂ Δ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hdec : Δ = Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
    (hX₂ : (⟨τ, X₂⟩ : Sigma α) ∈ V')
    (hstep : XNoUnifStep Δ (oneSubst X₂ (Term.var X₁))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)))) :
    XNoUnifOk V Γ (compSo ρ (oneSubst X₂ (Term.var X₁)))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃))) V' := by
  have hded : ∀ (τ' : S.Srt) (Y : α τ') (s : Val S α ι τ'),
      XItem.ded Y s ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)) →
      XItem.ded Y s ∈ Δ := by
    intro τ' Y s hmem
    have h1 := mem_ded_of_mem_substSo hmem
    rw [hdec]
    rcases List.mem_append.mp h1 with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with heq | hc'
      · rw [heq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · rcases List.mem_append.mp hc' with hd | hd
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
        · rcases List.mem_cons.mp hd with heq | hd'
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
  refine h.stepOfMem hwf hrun hstep hX₂
    (fun τ' Y s hmem hV => h.pre τ' Y s (hded τ' Y s hmem) hV)
    (fun τ' Y Y' s hm hm' hV hV' => h.nodup τ' Y Y' s (hded τ' Y s hm) (hded τ' Y' s hm') hV hV')
    h.v'start (fun p hp hp' => absurd hp hp') ?_ (fun τ' Y s hmem hne => by
      rw [hdec] at hmem
      refine List.mem_map.mpr ⟨XItem.ded Y s, ?_, rfl⟩
      rcases List.mem_append.mp hmem with hc | hc
      · exact List.mem_append_left _ hc
      · rcases List.mem_cons.mp hc with heq | hc'
        · rw [heq]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        · rcases List.mem_append.mp hc' with hd | hd
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
          · rcases List.mem_cons.mp hd with heq' | hd'
            · refine absurd ?_ hne
              simpa [XItem.dedVar] using congrArg XItem.dedVar heq'
            · exact List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ hd'))))
    (fun q hqΔ hqne hc => by
      rw [xSolvedSo_xSubstSo] at hc
      rcases mem_xSolvedSo_append.mp hc with hd | hd
      · exact hqΔ (by rw [hdec]; exact xSolvedSo_mono (List.subset_append_left _ _) hd)
      · rcases mem_xSolvedSo_cons.mp hd with he | hd'
        · exact absurd he (by simp [XItem.solvedSo])
        · rcases mem_xSolvedSo_append.mp hd' with he | hd''
          · refine hqΔ ?_
            rw [hdec]
            exact xSolvedSo_mono (fun r hr => List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) he
          · rcases mem_xSolvedSo_cons.mp hd'' with he' | hd'''
            · exact hqne (by simpa [XItem.solvedSo] using he'.symm)
            · refine hqΔ ?_
              rw [hdec]
              exact xSolvedSo_mono (fun r hr => List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ hr)))) hd''')
  intro it hitΔ hid
  refine List.mem_map.mpr ⟨it, ?_, rfl⟩
  rw [hdec] at hitΔ
  rcases List.mem_append.mp hitΔ with hc | hc
  · exact List.mem_append_left _ hc
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · rcases List.mem_append.mp hc' with hd | hd
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hid (by simp [XItem.dedVar])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _
            (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))

/-- **`Coalesce` keeps the invariant in its other case too**: the constraint it resolves is *not*
in `𝒞₁'`, so the one it resolves *to* is (`mem_of_two`), and the record genuinely sends a protected
variable to a protected one. The clause that survives it is the thesis': the target leaves `𝒞₁''`,
which is `𝒞₁' − {X₁ ▷? t}`. -/
theorem XNoUnifOk.stepCoalesceNew [Kinds S] (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    {Δ₁ Δ₂ Δ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hwf : XSysWF Δ)
    (hdec : Δ = Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) (hX₂ : (⟨τ, X₂⟩ : Sigma α) ∉ V')
    (hstep : XNoUnifStep Δ (oneSubst X₂ (Term.var X₁))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)))) :
    XNoUnifOk V Γ (compSo ρ (oneSubst X₂ (Term.var X₁)))
      (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)))
      (V' \ {(⟨τ, X₁⟩ : Sigma α)}) := by
  subst hdec
  have hit₁ : XItem.ded X₁ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hit₂ : XItem.ded X₂ t ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) :=
    List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_self ..)))
  have hX₁ : (⟨τ, X₁⟩ : Sigma α) ∈ V' := by
    rcases h.mem_of_two hit₁ hit₂ hne with hc | hc
    · exact hc
    · exact absurd hc hX₂
  -- the constraints of what the step leaves are the ones it was given
  have hded : ∀ (τ' : S.Srt) (Y : α τ') (s : Val S α ι τ'),
      XItem.ded Y s ∈ xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)) →
      XItem.ded Y s ∈ Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) := by
    intro τ' Y s hmem
    have h1 := mem_ded_of_mem_substSo hmem
    rcases List.mem_append.mp h1 with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with heq | hc'
      · rw [heq]
        exact hit₁
      · rcases List.mem_append.mp hc' with hd | hd
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
        · rcases List.mem_cons.mp hd with heq | hd'
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
  -- the value the two constraints share is a variable, `X₂` not being excused
  have hpreX : ∀ (s : Val S α ι τ), XItem.ded X₁ s ∈
      Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) →
      ∃ x : α τ, s = fun _ => Term.var x := by
    intro s hs
    have heq : s = t := eq_of_ded_mem hwf hs hit₁
    rw [heq]
    exact h.pre τ X₂ t hit₂ hX₂
  refine ⟨supp_of_noUnifStar (hrun.tail hstep), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    xCovered_subset_of_noUnifStar (hrun.tail hstep), ?_, ?_⟩
  · -- the composite is still a variable map
    intro p hp hpV
    obtain ⟨y, hy⟩ := h.ren p hp hpV
    rw [compSo_apply_of_var hy]
    by_cases hc : (⟨p.1, y⟩ : Sigma α) = ⟨τ, X₂⟩
    · obtain ⟨σp, yp⟩ := p
      injection hc with e₁ e₂
      subst e₁
      exact ⟨X₁, by rw [eq_of_heq e₂, oneSubst_self]⟩
    · exact ⟨y, oneSubst_of_ne X₂ (Term.var X₁) y hc⟩
  · -- injectively: the one variable it moves goes to a protected one, which nothing else hits
    intro p hp hpV p' hp' hpV' x x' hx hx' heq
    obtain ⟨y, hy⟩ := h.ren p hp hpV
    obtain ⟨y', hy'⟩ := h.ren p' hp' hpV'
    rw [compSo_apply_of_var hy] at hx
    rw [compSo_apply_of_var hy'] at hx'
    have hny : (⟨p.1, y⟩ : Sigma α) ∉ V' := h.v'img p hp hpV y hy
    have hny' : (⟨p'.1, y'⟩ : Sigma α) ∉ V' := h.v'img p' hp' hpV' y' hy'
    refine h.inj p hp hpV p' hp' hpV' y y' hy hy' ?_
    by_cases hc : (⟨p.1, y⟩ : Sigma α) = ⟨τ, X₂⟩
    · by_cases hc' : (⟨p'.1, y'⟩ : Sigma α) = ⟨τ, X₂⟩
      · rw [hc, hc']
      · rw [oneSubst_of_ne X₂ (Term.var X₁) y' hc', Term.var.injEq] at hx'
        obtain ⟨σp, yp⟩ := p
        injection hc with e₁ e₂
        subst e₁
        obtain rfl := eq_of_heq e₂
        rw [oneSubst_self, Term.var.injEq] at hx
        subst hx
        subst hx'
        exact absurd (heq ▸ hX₁) hny'
    · rw [oneSubst_of_ne X₂ (Term.var X₁) y hc, Term.var.injEq] at hx
      subst hx
      by_cases hc' : (⟨p'.1, y'⟩ : Sigma α) = ⟨τ, X₂⟩
      · obtain ⟨σp, yp⟩ := p'
        injection hc' with e₁ e₂
        subst e₁
        obtain rfl := eq_of_heq e₂
        rw [oneSubst_self, Term.var.injEq] at hx'
        subst hx'
        exact absurd (heq.symm ▸ hX₁) hny
      · rw [oneSubst_of_ne X₂ (Term.var X₁) y' hc', Term.var.injEq] at hx'
        subst hx'
        exact heq
  · -- `𝒞₀ρ` is still pre-resolved: the one constraint that left `𝒞₁''` asks for `t`, which is a
    -- variable because `X₂` was not excused
    intro τ' Y s hmem hV
    by_cases hc : (⟨τ', Y⟩ : Sigma α) ∈ V'
    · have heq : (⟨τ', Y⟩ : Sigma α) = ⟨τ, X₁⟩ := by
        by_contra hcc
        exact hV ⟨hc, hcc⟩
      injection heq with e₁ e₂
      obtain rfl : τ = τ' := e₁.symm
      obtain rfl := eq_of_heq e₂
      exact hpreX s (hded _ Y s hmem)
    · exact h.pre τ' Y s (hded τ' Y s hmem) hc
  · -- and no two of them ask for the same value
    intro τ' Y Y' s hm hm' hV hV'
    by_cases hc : (⟨τ', Y⟩ : Sigma α) ∈ V'
    · have heq : (⟨τ', Y⟩ : Sigma α) = ⟨τ, X₁⟩ := by
        by_contra hcc
        exact hV ⟨hc, hcc⟩
      by_cases hc' : (⟨τ', Y'⟩ : Sigma α) ∈ V'
      · have heq' : (⟨τ', Y'⟩ : Sigma α) = ⟨τ, X₁⟩ := by
          by_contra hcc
          exact hV' ⟨hc', hcc⟩
        have hYY : (⟨τ', Y⟩ : Sigma α) = ⟨τ', Y'⟩ := heq.trans heq'.symm
        simpa using hYY
      · injection heq with e₁ e₂
        obtain rfl : τ = τ' := e₁.symm
        obtain rfl := eq_of_heq e₂
        have hst : s = t := eq_of_ded_mem hwf (hded _ Y s hm) hit₁
        subst hst
        have hYX := h.nodup τ Y' X₂ s (hded _ Y' s hm') hit₂ hc' hX₂
        subst hYX
        exact absurd hm' (not_mem_ded_coalesce hwf hne)
    · by_cases hc' : (⟨τ', Y'⟩ : Sigma α) ∈ V'
      · have heq' : (⟨τ', Y'⟩ : Sigma α) = ⟨τ, X₁⟩ := by
          by_contra hcc
          exact hV' ⟨hc', hcc⟩
        injection heq' with e₁' e₂'
        obtain rfl : τ = τ' := e₁'.symm
        obtain rfl := eq_of_heq e₂'
        have hst : s = t := eq_of_ded_mem hwf (hded _ Y' s hm') hit₁
        subst hst
        have hYX := h.nodup τ Y X₂ s (hded _ Y s hm) hit₂ hc hX₂
        subst hYX
        exact absurd hm (not_mem_ded_coalesce hwf hne)
      · exact h.nodup τ' Y Y' s (hded τ' Y s hm) (hded τ' Y' s hm') hc hc'
  · exact fun p hp hpΓ => h.v'start p hp.1 hpΓ
  · -- the target leaves `𝒞₁''`, which is the whole point of removing it
    intro p hp hpV x hx
    obtain ⟨y, hy⟩ := h.ren p hp hpV
    rw [compSo_apply_of_var hy] at hx
    by_cases hc : (⟨p.1, y⟩ : Sigma α) = ⟨τ, X₂⟩
    · obtain ⟨σp, yp⟩ := p
      injection hc with e₁ e₂
      subst e₁
      obtain rfl := eq_of_heq e₂
      rw [oneSubst_self, Term.var.injEq] at hx
      subst hx
      exact fun hcc => hcc.2 rfl
    · rw [oneSubst_of_ne X₂ (Term.var X₁) y hc, Term.var.injEq] at hx
      subst hx
      exact fun hcc => h.v'img p hp hpV y hy hcc.1
  · -- and it is a variable the run has already produced
    intro p hp hpV x hx
    obtain ⟨y, hy⟩ := h.ren p hp hpV
    rw [compSo_apply_of_var hy] at hx
    by_cases hc : (⟨p.1, y⟩ : Sigma α) = ⟨τ, X₂⟩
    · obtain ⟨σp, yp⟩ := p
      injection hc with e₁ e₂
      subst e₁
      obtain rfl := eq_of_heq e₂
      rw [oneSubst_self, Term.var.injEq] at hx
      subst hx
      exact xVars_subset_of_noUnifStep hstep
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
          (mem_xDed_of_mem hit₁))))
    · rw [oneSubst_of_ne X₂ (Term.var X₁) y hc, Term.var.injEq] at hx
      subst hx
      exact xVars_subset_of_noUnifStep hstep (h.img p hp hpV y hy)
  · -- and it does not raise the arity, `Coalesce` keeping the constraint that comes first
    intro p hp hpV x hx
    obtain ⟨y, hy⟩ := h.ren p hp hpV
    rw [compSo_apply_of_var hy] at hx
    exact le_trans (levStep_of_recordOk hstep (hstep.recordOk hwf) (h.img p hp hpV y hy) hx)
      (h.lev p hp hpV y hy)
  · intro it hit hid
    rw [XItem.substSo_compSo]
    refine List.mem_map.mpr ⟨XItem.substSo ρ it, ?_, rfl⟩
    have h1 := h.items it hit hid
    have h2 : XItem.dedVar (XItem.substSo ρ it) = none := by rwa [XItem.dedVar_substSo]
    rcases List.mem_append.mp h1 with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with heq | hc'
      · rw [heq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · rcases List.mem_append.mp hc' with hd | hd
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
        · rcases List.mem_cons.mp hd with heq | hd'
          · rw [heq] at h2
            exact absurd h2 (by simp [XItem.dedVar])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
  · -- and the constraints of `𝒞₀` survive: the one the rule resolves is replaced by one asking
    -- for the very same value
    intro τ' Y s hit hV
    obtain ⟨x, hx, hmem⟩ := h.dedImg τ' Y s hit hV
    by_cases hc : (⟨τ', x⟩ : Sigma α) = ⟨τ, X₂⟩
    · injection hc with e₁ e₂
      subst e₁
      obtain rfl := eq_of_heq e₂
      have hst : s = t := eq_of_ded_mem hwf hmem hit₂
      subst hst
      refine ⟨X₁, ?_, List.mem_map.mpr ⟨XItem.ded X₁ s,
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩⟩
      rw [compSo, hx, Term.subst_var, oneSubst_self]
    · refine ⟨x, ?_, List.mem_map.mpr ⟨XItem.ded x s, ?_, rfl⟩⟩
      · rw [compSo, hx, Term.subst_var, oneSubst_of_ne X₂ (Term.var X₁) x hc]
      · rcases List.mem_append.mp hmem with hd | hd
        · exact List.mem_append_left _ hd
        · rcases List.mem_cons.mp hd with heq | hd'
          · rw [heq]
            exact List.mem_append_right _ (List.mem_cons_self ..)
          · rcases List.mem_append.mp hd' with he | he
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ he))
            · rcases List.mem_cons.mp he with heq' | he'
              · refine absurd ?_ hc
                simpa [XItem.dedVar] using congrArg XItem.dedVar heq'
              · exact List.mem_append_right _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ he')))
  · -- **and the tracked constraints stay put**, which is the one exclusion with content: the
    -- constraint this rule resolves is *not* one of them. Its arity is the one the constraint the
    -- rule keeps carries — the step moves none, and the kept one stands first, so no arity
    -- separates them — and `XDedAfter` would then put the tracked constraint before the kept
    -- one, which `hdec` puts first.
    intro K hK hKV hsolΓ hafter hnd harity
    have hvars : ∀ p ∈ K, p ∈ xVars Γ := fun p hp =>
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (mem_xDedList.mp (hK.subset hp))))
    have hndΔ := nodup_xDedList hwf
    have hmem₁ : (⟨τ, X₁⟩ : Sigma α) ∈
        xDedList (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)) :=
      mem_xDedList.mpr (mem_xDed_of_mem hit₁)
    have hvars₁ : (⟨τ, X₁⟩ : Sigma α) ∈
        xVars (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)) :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDed_of_mem hit₁)))
    have hvars₂ : (⟨τ, X₂⟩ : Sigma α) ∈
        xVars (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃)) :=
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDed_of_mem hit₂)))
    -- the rule's own record, read at each of the two constraints
    have hstep₂ := levStep_of_recordOk hstep (hstep.recordOk hwf) (q := (⟨τ, X₂⟩ : Sigma α))
      (x := X₁) hvars₂ (oneSubst_self X₂ (Term.var X₁))
    have hstep₁ := levStep_of_recordOk hstep (hstep.recordOk hwf) (q := (⟨τ, X₁⟩ : Sigma α))
      (x := X₁) hvars₁ (oneSubst_of_ne X₂ (Term.var X₁) X₁ hne)
    -- the arity hypothesis pulls back to the run: the step lowers no arity it keeps, and the one
    -- point its record moves goes to the constraint it keeps
    have harity' : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
        dedLevel (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
          (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p := by
      intro p hp x hx
      have h5 := h.lev p (hvars p hp) (hKV p hp) x hx
      by_cases hc : oneSubst X₂ (Term.var X₁) p.1 x = Term.var x
      · have h3 := levStep_of_recordOk hstep (hstep.recordOk hwf)
          (h.img p (hvars p hp) (hKV p hp) x hx) hc
        have h4 := harity p hp x (by rw [compSo_apply_of_var hx, hc])
        exact le_antisymm h5 (h4.symm.trans_le h3)
      · -- the image is the constraint the rule resolves, which it replaces by the one it keeps
        have heq : (⟨p.1, x⟩ : Sigma α) = ⟨τ, X₂⟩ := by
          by_contra hcc
          exact hc (oneSubst_of_ne X₂ (Term.var X₁) x hcc)
        have hsort : p.1 = τ := congrArg Sigma.fst heq
        subst hsort
        obtain rfl : x = X₂ := by simpa using heq
        have h4 := harity p hp X₁ (by rw [compSo_apply_of_var hx, oneSubst_self])
        exact le_antisymm h5 (h4.symm.trans_le hstep₂)
    obtain ⟨hIH, hafterΔ⟩ := h.dedTrack K hK hKV hsolΓ hafter hnd harity'
    -- the constraint the rule keeps is in `𝒞₁'`, so it is not a tracked one either
    have hX₁K : (⟨τ, X₁⟩ : Sigma α) ∉ K := fun hc =>
      hKV _ hc (h.v'start _ hX₁ (hvars _ hc))
    have hsrc : xDedList (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
        = xDedList Δ₁ ++ (⟨τ, X₁⟩ : Sigma α) ::
          (xDedList Δ₂ ++ (⟨τ, X₂⟩ : Sigma α) :: xDedList Δ₃) := by
      simp only [xDedList_append, xDedList_cons_ded]
    have hpair : [(⟨τ, X₁⟩ : Sigma α), (⟨τ, X₂⟩ : Sigma α)].Sublist
        (xDedList (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))) := by
      rw [hsrc]
      refine List.Sublist.trans ?_ (List.sublist_append_right (xDedList Δ₁) _)
      exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr
        (List.mem_append_right _ (List.mem_cons_self ..)))
    have hlev₁₂ := dedLevel_le_of_pair_sublist hndΔ hpair
    -- **the exclusion**: the constraint the rule resolves is none of the tracked ones
    have hneX₂ : ∀ p ∈ K, p ≠ (⟨τ, X₂⟩ : Sigma α) := by
      intro p hp hc
      subst hc
      have hρp : ρ τ X₂ = Term.var X₂ := (hIH _ hp).2
      have h4 : dedLevel (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)))
          (⟨τ, X₁⟩ : Sigma α) = dedLevel Γ (⟨τ, X₂⟩ : Sigma α) :=
        harity _ hp X₁ (by
          change compSo ρ (oneSubst X₂ (Term.var X₁)) τ X₂ = Term.var X₁
          rw [compSo, hρp, Term.subst_var, oneSubst_self])
      have h5 : dedLevel (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
          (⟨τ, X₂⟩ : Sigma α) ≤ dedLevel Γ (⟨τ, X₂⟩ : Sigma α) :=
        h.lev _ (hvars _ hp) (hKV _ hp) X₂ hρp
      -- no arity separates the two, so the order decides — and it decides against the rule
      have hlev : dedLevel (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
          (⟨τ, X₁⟩ : Sigma α) = dedLevel (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃))
          (⟨τ, X₂⟩ : Sigma α) :=
        le_antisymm hlev₁₂ (h5.trans (h4.symm.trans_le hstep₁))
      have hsub := hafterΔ _ hp (⟨τ, X₁⟩ : Sigma α) hmem₁ hX₁K hlev
      rw [hsrc] at hsub hndΔ
      have hin := mem_of_pair_sublist_append_cons hndΔ hsub (Ne.symm hne)
      obtain ⟨-, -, hdisj⟩ := List.nodup_append.mp hndΔ
      exact hdisj _ hin _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_self ..))) rfl
    -- and so the step records none of them, and its record fixes them
    have hres : ∀ p ∈ K, p ∉ xSolvedSo (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃))) := by
      intro p hp hcc
      rw [xSolvedSo_xSubstSo] at hcc
      rcases mem_xSolvedSo_append.mp hcc with hd | hd
      · exact (hIH p hp).1 (xSolvedSo_mono (List.subset_append_left _ _) hd)
      · rcases mem_xSolvedSo_cons.mp hd with he | hd'
        · exact absurd he (by simp [XItem.solvedSo])
        · rcases mem_xSolvedSo_append.mp hd' with he | hd''
          · exact (hIH p hp).1 (xSolvedSo_mono (fun r hr => List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hr))) he)
          · rcases mem_xSolvedSo_cons.mp hd'' with he' | hd'''
            · exact hneX₂ p hp (by simpa [XItem.solvedSo] using he'.symm)
            · exact (hIH p hp).1 (xSolvedSo_mono (fun r hr => List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_append_right _
                  (List.mem_cons_of_mem _ hr)))) hd''')
    refine ⟨fun p hp => ⟨hres p hp, ?_⟩, xDedAfter_of_noUnifStep hwf hstep hres
      (dedList_sublist_of_noUnifStar hrun hK fun p hp => (hIH p hp).1) hafterΔ⟩
    rw [compSo_apply_of_var (hIH p hp).2]
    exact oneSubst_of_ne X₂ (Term.var X₁) p.2 (hneX₂ p hp)

/-- **`lem:preres_nounif`** (procedure.tex:6741–6763): a run of pre-resolution rules that applies
**no unifier** applies a single second-order record, and that record is a renaming away from the
constraints that were not pre-resolved to begin with.

The hypotheses are Definition 4.4's two halves read at `𝒞₀` — the thesis' "`𝒞 = 𝒞₀ ⊎ 𝒞₁` pour un
certain ensemble pré-résolu `𝒞₀`", with `V` naming `var²(𝒞₁)` — and well-formedness, which the
`Coalesce` case needs and which §4.1 gives for free along a derivation. -/
theorem exists_noUnifOk [Kinds S] [Nonempty ι] {V : Set (Sigma α)}
    {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hrun : XNoUnifStar Γ ρ Δ)
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hnodup : ∀ (τ : S.Srt) (X X' : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      XItem.ded X' t ∈ Γ → (⟨τ, X⟩ : Sigma α) ∉ V → (⟨τ, X'⟩ : Sigma α) ∉ V → X = X') :
    ∃ V' : Set (Sigma α), XNoUnifOk V Γ ρ Δ V' := by
  induction hrun with
  | refl => exact ⟨V, XNoUnifOk.refl hpre hnodup⟩
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    obtain ⟨V', h⟩ := ih
    have hwfΔ : XSysWF Δ := xSysWF_of_preStar hwf hrun.toPreStar
    cases hstep with
    | @coalesce Δ₁ Δ₂ Δ₃ τ X₁ X₂ t hne =>
      by_cases hc : (⟨τ, X₂⟩ : Sigma α) ∈ V'
      · exact ⟨V', h.stepCoalesceMem hwfΔ hrun rfl hc (.coalesce hne)⟩
      · exact ⟨V' \ {(⟨τ, X₁⟩ : Sigma α)},
          h.stepCoalesceNew hrun hwfΔ rfl hne hc (.coalesce hne)⟩
    | @imitate Δ₁ Δ₂ τ X f hf hpub Xs ts hXs hXsnd =>
      exact ⟨V' ∪ {p : Sigma α | ∃ i, p = (⟨S.argSort f i, Xs i⟩ : Sigma α)},
        h.stepImitate hwfΔ hrun hXs rfl (.imitate hf hpub Xs ts hXs hXsnd)⟩
    | @project Δ₁ Δ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
      exact ⟨V', h.stepProject hwfΔ hrun rfl (.project hf ts hrule hleg hxs hstep')⟩

/-- **And the hypotheses it asks for are the old system's**, read through the step's own reading of
its constraints: a constraint of the step's target outside `𝒞₁` is a constraint of the system the
step started from (`hded0`, one of the five readings), so Definition 4.4's two halves travel from
there. This is what discharges the endgame cases' `hok` where they are applied. -/
theorem exists_noUnifOk_of_step [Kinds S] [Nonempty ι] {V : Set (Sigma α)}
    {Γ₀ Λ Δ : XSystem S α ι} {ρ₀ : Subst S α α}
    (hwfΛ : XSysWF Λ) (hrun : XNoUnifStar Λ ρ₀ Δ)
    (hded0 : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Λ →
      (⟨τ, X⟩ : Sigma α) ∉ V → XItem.ded X t ∈ Γ₀)
    (hpreΓ : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₀ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hnodupΓ : ∀ (τ : S.Srt) (X X' : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₀ →
      XItem.ded X' t ∈ Γ₀ → X = X') :
    ∃ V' : Set (Sigma α), XNoUnifOk V Λ ρ₀ Δ V' :=
  exists_noUnifOk hwfΛ hrun (fun τ X t hit hV => hpreΓ τ X t (hded0 τ X t hit hV))
    fun τ X X' t h h' hV hV' => hnodupΓ τ X X' t (hded0 τ X t h hV) (hded0 τ X' t h' hV')


/-- **The record of a unification-free run fixes every variable the values mention.** This is the
first of the two clauses the `Qadd` transport needs, and it is free: conclusion (ii) says the record
moves only a constraint's variable or one no value mentions, and §4.1's separation of the kinds of
variable — carried as `XPhaseOkBut.sep` — says a value's variable is never a constraint's. Where the
thesis gets the clause from `supp(ρ) ⊆ 𝒳²` by typing, this encoding gets it from an invariant it
carries anyway. -/
theorem fix_xValVars_of_noUnifOk {V V' : Set (Sigma α)} {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifOk V Γ ρ Δ V') (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    {p : Sigma α} (hp : p ∈ xValVars Γ) : ρ p.1 p.2 = Term.var p.2 := by
  by_contra hc
  rcases h.supp p hc with hd | hd
  · exact hsep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hd))
  · exact hd hp

end NoUnifOk

/-! ## The record as a renaming -/

section NoUnifRen

variable [DecidableEq (Sigma α)] [Finite ι]

/-- **The record of a unification-free run is an invertible renaming, globally.** The thesis asks
`ρ|var(Σ)−{Y₁,…,Y_p}` to be a well-formed invertible renaming (procedure.tex:7288–7290) and both
`XSubsumes` and the `Qadd` transport ask for a global `Ren`; the two are the same thing here. The
record is a variable map on the variables outside `𝒞₁` (`ren`) and injective there (`inj`), so it
extends (`exists_renInv_of_injOn_fix`), and the extension **fixes everything the run never reaches**
— which is the form the two reservations are stated in: a name outside `var*(Σ₁)` and outside
`var*(Σ₂)` is left alone, the images of the record landing in the second (`img`). -/
theorem exists_ren_of_noUnifOk {V V' : Set (Sigma α)} {Γ Δ : XSystem S α ι}
    {ρ₀ : Subst S α α} (h : XNoUnifOk V Γ ρ₀ Δ V') :
    ∃ ρ σ : Ren S α, RenInv ρ σ ∧
      (∀ p ∈ xVars Γ, p ∉ V → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2)) ∧
      (∀ p : Sigma α, p ∉ xVars Γ → p ∉ xVars Δ → ρ p.1 p.2 = p.2) := by
  classical
  -- the variable the record sends each variable of `𝒞₀`'s side to, chosen once
  have hex : ∀ p : Sigma α, ∃ y : α p.1, p ∈ xVars Γ → p ∉ V →
      ρ₀ p.1 p.2 = Term.var y := by
    intro p
    by_cases hp : p ∈ xVars Γ ∧ p ∉ V
    · obtain ⟨y, hy⟩ := h.ren p hp.1 hp.2
      exact ⟨y, fun _ _ => hy⟩
    · exact ⟨p.2, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose f hf using hex
  have hmemV₀ : ∀ p : Sigma α,
      p ∈ (xVars_finite Γ).toFinset.filter (fun q => q ∉ V) ↔ (p ∈ xVars Γ ∧ p ∉ V) := by
    intro p
    rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  have hinj' : ∀ p ∈ (xVars_finite Γ).toFinset.filter (fun q => q ∉ V),
      ∀ q ∈ (xVars_finite Γ).toFinset.filter (fun q => q ∉ V), p.1 = q.1 →
      (⟨p.1, f p⟩ : Sigma α) = ⟨q.1, f q⟩ → p = q := by
    intro p hp q hq _ hfe
    obtain ⟨hpΓ, hpV⟩ := (hmemV₀ p).mp hp
    obtain ⟨hqΓ, hqV⟩ := (hmemV₀ q).mp hq
    exact h.inj p hpΓ hpV q hqΓ hqV (f p) (f q) (hf p hpΓ hpV) (hf q hqΓ hqV) hfe
  obtain ⟨ρ, σ, hinv, hagree, hfix⟩ :=
    exists_renInv_of_injOn_fix ((xVars_finite Γ).toFinset.filter (fun q => q ∉ V)) f hinj'
  refine ⟨ρ, σ, hinv, fun p hp hpV => ?_, fun p hpΓ hpΔ => ?_⟩
  · rw [hagree p ((hmemV₀ p).mpr ⟨hp, hpV⟩), hf p hp hpV]
  · refine hfix p (fun hc => hpΓ ((hmemV₀ p).mp hc).1) fun q hq hqe => ?_
    obtain ⟨hqΓ, hqV⟩ := (hmemV₀ q).mp hq
    exact hpΔ (hqe ▸ h.img q hqΓ hqV (f q) (hf q hqΓ hqV))

end NoUnifRen

section NoUnifData

variable [DecidableEq (Sigma α)]

/-- **The endgame's data, got in one call from the branch the cascade reaches.** In the branch
where the fifth component has not moved, the phase of pre-resolution rules **is** a unification-free
run (`exists_noUnifStar_of_preStar`), it carries `lem:preres_nounif`'s conclusions
(`exists_noUnifOk_of_step`, whose two halves of Definition 4.4 come from the pre-resolvedness of
the system the step started from), and its record is an invertible renaming agreeing with it
(`exists_ren_of_noUnifOk`). Each case of `lem:term_princ` needs all four, and needs them only in
that branch. -/
theorem exists_noUnif_data [Kinds S] [Nonempty ι] [Subsingleton ι] {V : Set (Sigma α)}
    {Γ₀ Λ Δ : XSystem S α ι} (i : ι) (hwfΛ : XSysWF Λ) (hphase : XPreStar Λ Δ)
    (hnres : xNres Δ = xNres Λ)
    (hded0 : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Λ →
      (⟨τ, X⟩ : Sigma α) ∉ V → XItem.ded X t ∈ Γ₀)
    (hpreΓ : XPreResolved Γ₀) :
    ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α) (V' : Set (Sigma α)),
      XNoUnifStar Λ ρ₀ Δ ∧ XNoUnifOk V Λ ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars Λ, p ∉ V → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
  have : Finite ι := Finite.of_subsingleton
  obtain ⟨ρ₀, hrun⟩ := exists_noUnifStar_of_preStar i hphase hnres
  obtain ⟨V', hok⟩ := exists_noUnifOk_of_step hwfΛ hrun hded0
    (fun τ X t hit => hpreΓ.varRhs _ hit)
    fun τ X X' t h h' => eq_of_ded_of_preResolved hpreΓ h h'
  obtain ⟨ρ, σ, hinv, hagree, -⟩ := exists_ren_of_noUnifOk hok
  exact ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩

end NoUnifData

/-! ## What the phase hands the two `Context` clauses -/

section NoUnifDed

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A pre-resolution step that applies no unifier replays a derivation of `Φ^𝒩` through its own
record**, the values untouched: this is `lem:inv_deduc_local`(1) at the three rules, read with the
record given rather than existential. `Project`'s occurs check comes out of its legality premise
(`not_mem_varFinset_of_xRecipeOpen`). -/
theorem xDedNorm_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XNoUnifStep Γ ρ Δ) :
    ∀ {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ},
      XDed (xFactsNorm R Γ) N u → XDed (xFactsNorm R Δ) (N.subst ρ) u := by
  cases h with
  | coalesce hne => exact fun hded => xDedNorm_coalesce hwf hded
  | imitate hf hpub Xs ts hXs hXsnd => exact fun hded => xDedNorm_imitate hf hpub hwf hded
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    intro υ N u hded
    have h1 := xDedNorm_project (xs := xs) hf hwf hok hrule
      (not_mem_varFinset_of_xRecipeOpen hwf hleg) (μ := Term.idSubst) rfl hded
    rwa [xSubstFo_id, isubst_diag_id] at h1

/-- **And so does a whole run**, through the record it composes. -/
theorem xDedNorm_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XNoUnifStar Γ ρ Δ) :
    ∀ {υ : S.Srt} {N : Term S α υ} {u : Val S α ι υ},
      XDed (xFactsNorm R Γ) N u → XDed (xFactsNorm R Δ) (N.subst ρ) u := by
  induction h with
  | refl =>
    intro υ N u hded
    rwa [Term.subst_id]
  | tail hrun hstep ih =>
    intro υ N u hded
    have h2 := xDedNorm_of_noUnifStep (R := R) (xSysWF_of_preStar hwf hrun.toPreStar)
      (xNpsOk_of_preStar hok hrun.toPreStar) hstep (ih hded)
    rwa [← Term.subst_compSo] at h2

/-- **Every constraint of the system a run starts from is derivable in the system it reaches**, by
the image of its own variable — the derivation the two `Context` clauses of `Qadd` ask for at the
`yⱼ`: the rule puts the fresh `Yⱼ` there and adds the constraint `Yⱼ ▷? yⱼμ`, and the pre-resolution
phase that follows resolves it, which is this statement read at that constraint. -/
theorem xDedNorm_ded_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hok : XNpsOk Γ) (h : XNoUnifStar Γ ρ Δ)
    {τ : S.Srt} {Y : α τ} {u : Val S α ι τ} (hit : XItem.ded Y u ∈ Γ) :
    XDed (xFactsNorm R Δ) (ρ τ Y) u := by
  have h1 := xDedNorm_of_noUnifStar hwf hok h (xDedNorm_of_ded (R := R) hit)
  rwa [Term.subst_var] at h1

end NoUnifDed

/-! ## What the phase does not create

The endgame compares the system the phase reaches with `Σρ`, and what it needs of the comparison is
the four hypotheses of `xQaddSet_mono` (`xQadd_le_of_ren_mono`). Three of them are statements that
the phase **creates** nothing of a given kind: no rule of `Φ`, no equation of `Ψ`, and no variable
in a value. All three come from one observation — the three rules add only constraints and records,
and every one of those binds a variable.
-/

section NoUnifShape

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A step creates no item that binds nothing**: `Coalesce`, `Imitate` and `Project` add only
constraints and records — `ded`, `solSo` and `solFo` items, each of which binds a variable — so an
item of the system reached that binds none is the record's image of one of the system it started
from. Read at a `know` and at an `eqn`, this is what says the phase creates no rule of `Φ` and no
equation of `Ψ`. -/
theorem exists_mem_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) {it : XItem S α ι} (hit : it ∈ Δ) (hb : XItem.bound it = none) :
    ∃ jt ∈ Γ, XItem.substSo ρ jt = it := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    have hbj : XItem.bound jt = none := by rwa [XItem.bound_substSo] at hb
    refine ⟨jt, ?_, rfl⟩
    rcases List.mem_append.mp hjt with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hbj (by simp [XItem.bound])
      · rcases List.mem_append.mp hc' with hd | hd
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hd))
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact absurd hbj (by simp [XItem.bound])
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    have hbj : XItem.bound jt = none := by rwa [XItem.bound_substSo] at hb
    refine ⟨jt, ?_, rfl⟩
    rcases List.mem_append.mp hjt with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact List.mem_append_left _ hd
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        exact absurd hbj (by simp [XItem.bound])
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hbj (by simp [XItem.bound])
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc')
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hstep =>
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      have hbj : XItem.bound jt = none := by rwa [XItem.bound_substSo] at hb
      refine ⟨jt, ?_, rfl⟩
      rcases List.mem_append.mp hjt with hd | hd
      · exact List.mem_append_left _ hd
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hbj (by simp [XItem.bound])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
      exact absurd hb (by simp [XItem.bound])

/-- **And so does a whole run.** -/
theorem exists_mem_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) :
    ∀ {it : XItem S α ι}, it ∈ Δ → XItem.bound it = none → ∃ jt ∈ Γ, XItem.substSo ρ jt = it := by
  induction h with
  | refl => exact fun hit _ => ⟨_, hit, by rw [XItem.substSo_id]⟩
  | tail hrun hstep ih =>
    intro it hit hb
    obtain ⟨kt, hkt, rfl⟩ := exists_mem_of_noUnifStep hstep hit hb
    have hbk : XItem.bound kt = none := by rwa [XItem.bound_substSo] at hb
    obtain ⟨jt, hjt, rfl⟩ := ih hkt hbk
    exact ⟨jt, hjt, by rw [XItem.substSo_compSo]⟩

/-- **A unification-free step creates no rule**, read at the step rather than at a run of them. -/
theorem exists_know_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hit : XItem.know M t ∈ Δ) : ∃ M₀ : Term S α τ, XRule Γ M₀ t ∧ M = M₀.subst ρ := by
  obtain ⟨jt, hjt, hje⟩ := exists_mem_of_noUnifStep h hit (by simp [XItem.bound])
  cases jt <;> simp only [XItem.substSo, XItem.know.injEq, reduceCtorEq] at hje
  obtain ⟨rfl, hM, ht⟩ := hje
  obtain rfl := eq_of_heq ht
  exact ⟨_, hjt, (eq_of_heq hM).symm⟩

/-- **A unification-free step keeps the reading of which terms are old** (`XStBut`): all three rules
apply a second-order record, which leaves the values alone, and the only one that touches a value is
`Imitate`, which replaces a constraint's by its arguments — subterms of what it replaced, so still
old. The exception being tracked is a `know` item's value, which no rule of the phase touches at
all. -/
theorem XStBut.noUnifStep {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (hB : XStBut F v₀ i Γ)
    (hstep : XNoUnifStep Γ ρ Δ) : XStBut F v₀ i Δ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine (hB.mono fun it hit => ?_).xSubstSo _
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with hc | rfl | hc | rfl | hc
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr rfl
    · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine XStBut.xSubstSo (fun it hit => ?_) _
    -- the constraint the step takes apart carries the arguments the block asks for
    have hold := hB (XItem.ded X (fun j => Term.app f hf fun k => ts k j))
      (List.mem_append_right _ (List.mem_cons_self ..))
    simp only [List.mem_append, List.mem_cons] at hit
    rcases hit with (hc | hc) | rfl | hc
    · exact hB it (List.mem_append_left _ hc)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hc
      refine Or.inl fun q hq w hw => ?_
      obtain rfl : q = ( ⟨S.argSort f k, ts k⟩ : XVal S α ι) := List.mem_singleton.mp hq
      rcases hold with hgood | ⟨M, hM⟩
      · refine hgood ⟨τ, fun j => Term.app f hf fun k' => ts k' j⟩
          (List.mem_singleton_self _) ?_
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨k, hw⟩)
      · exact absurd hM (by simp)
    · exact Or.inl fun q hq => absurd hq (by simp [XItem.measVals])
    · exact hB it (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    have h0 : XStBut F v₀ i (Γ₁ ++ XItem.solSo X M :: Γ₂) := by
      intro it hit
      rcases List.mem_append.mp hit with hc | hc
      · exact hB it (List.mem_append_left _ hc)
      · rcases List.mem_cons.mp hc with rfl | hc'
        · exact Or.inl fun q hq => absurd hq (by simp [XItem.measVals])
        · exact hB it (List.mem_append_right _ (List.mem_cons_of_mem _ hc'))
    refine (h0.xSubstSo (oneSubst X M)).mono fun it hit => ?_
    rcases List.mem_append.mp hit with hc | hc
    · exact Or.inl hc
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hc
      exact Or.inr rfl

/-- **And so does a whole run of them.** -/
theorem XStBut.noUnifStar {F : Set (STerm S α)} {τ₀ : S.Srt} {v₀ : Val S α ι τ₀} {i : ι}
    {Γ Δ : XSystem S α ι} {ρ : Subst S α α} (hB : XStBut F v₀ i Γ)
    (hrun : XNoUnifStar Γ ρ Δ) : XStBut F v₀ i Δ := by
  induction hrun with
  | refl => exact hB
  | tail _ hstep ih => exact ih.noUnifStep hstep

/-- **A run creates no rule of `Φ`**: every rule of the system it reaches is a rule of the system
it started from, its recipe read through the record and its value untouched. -/
theorem exists_know_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hit : XItem.know M t ∈ Δ) : ∃ M₀ : Term S α τ, XRule Γ M₀ t ∧ M = M₀.subst ρ := by
  obtain ⟨jt, hjt, hje⟩ := exists_mem_of_noUnifStar h hit (by simp [XItem.bound])
  cases jt <;> simp only [XItem.substSo, XItem.know.injEq, reduceCtorEq] at hje
  obtain ⟨rfl, hM, ht⟩ := hje
  obtain rfl := eq_of_heq ht
  exact ⟨_, hjt, (eq_of_heq hM).symm⟩

/-- **And no equation of `Ψ`**: every equation of the system it reaches is one of the system it
started from, under the same binders and with both recipes read through the record. -/
theorem exists_eqn_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) {Zs : List (Sigma α)} {τ : S.Srt} {A B : Term S α τ}
    (hit : XItem.eqn Zs A B ∈ Δ) :
    ∃ A₀ B₀ : Term S α τ, XItem.eqn (ι := ι) Zs A₀ B₀ ∈ Γ ∧
      A = A₀.subst ρ ∧ B = B₀.subst ρ := by
  obtain ⟨jt, hjt, hje⟩ := exists_mem_of_noUnifStar h hit (by simp [XItem.bound])
  cases jt <;> simp only [XItem.substSo, XItem.eqn.injEq, reduceCtorEq] at hje
  obtain ⟨rfl, rfl, hA, hB⟩ := hje
  exact ⟨_, _, hjt, (eq_of_heq hA).symm, (eq_of_heq hB).symm⟩

/-- **A step adds no first-order variable to the values either**: the constraint it resolves
becomes a record of `σ`, which carries no value at all (`Coalesce`, `Project`) or splits the value
it resolved into the arguments (`Imitate`), and `Project`'s own records carry the variables of the
value its rule met. With the inclusion above, the values' variables are therefore **unchanged**
along the run — which is what makes `Qadd`'s variable premise read the same at both ends. -/
theorem xValVars_subset_of_noUnifStep' {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xValVars Δ ⊆ xValVars Γ := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · exact Set.mem_biUnion (List.mem_append_left _ hc) hp
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) hp
      · rcases List.mem_append.mp hc' with hd | hd
        · exact Set.mem_biUnion (List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_left _ hd))) hp
        · rcases List.mem_cons.mp hd with rfl | hd'
          · exact absurd hp (by simp [XItem.valVars])
          · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ hd')))) hp
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xValVars_substSo]
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact Set.mem_biUnion (List.mem_append_left _ hd) hp
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
        refine Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) ?_
        rw [XItem.valVars, Val.vars_app]
        exact Set.mem_iUnion.mpr ⟨i, hp⟩
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hp (by simp [XItem.valVars])
      · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hc')) hp
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    intro p hp
    obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp hp
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rw [XItem.valVars_substSo] at hp
      rcases List.mem_append.mp hjt with hd | hd
      · exact Set.mem_biUnion (List.mem_append_left _ hd) hp
      · rcases List.mem_cons.mp hd with rfl | hd'
        · exact absurd hp (by simp [XItem.valVars])
        · exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_of_mem _ hd')) hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      rw [XItem.valVars, Val.vars] at hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      have hi2 : p ∈ ((Term.var q.2 : Term S α q.1).varFinset : Finset (Sigma α)) := hi
      simp only [Term.varFinset_var, Finset.mem_singleton] at hi2
      subst hi2
      exact Set.mem_biUnion (List.mem_append_right _ (List.mem_cons_self ..)) (hxs q hq)

/-- **And so along a run**, which with `xValVars_subset_of_noUnifStar` says the values' variables
are **the same** at both ends: the run is second-order, and the records it leaves carry only
variables the values already had. -/
theorem xValVars_subset_of_noUnifStar' {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xValVars Δ ⊆ xValVars Γ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact fun p hp => ih (xValVars_subset_of_noUnifStep' hstep hp)

theorem xValVars_eq_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xValVars Δ = xValVars Γ :=
  Set.Subset.antisymm (xValVars_subset_of_noUnifStar' h) (xValVars_subset_of_noUnifStar h)

end NoUnifShape

section NoUnifShapeFinset

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **Read on the `Finset`**, which is where `Qadd`'s variable premise lives. -/
theorem xValVarsFinset_subset_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xValVarsFinset Δ ⊆ xValVarsFinset Γ := fun _ hp =>
  mem_xValVarsFinset_iff.mpr
    (xValVars_subset_of_noUnifStar' h (mem_xValVarsFinset_iff.mp hp))

end NoUnifShapeFinset

/-! ## The facts a system offers, read at its items -/

section FactsSyn

/-- **A constraint's own fact**, its variable as recipe. -/
theorem mem_xFactsSyn_of_ded {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (hit : XItem.ded X t ∈ Γ) : (⟨τ, Term.var X, t⟩ : XFact S α ι) ∈ xFactsSyn Γ := by
  refine List.mem_map.mpr ⟨XItem.ded X t, hit, ?_⟩
  simp [XItem.factC, Val.isubst_dsubstVars]

/-- **And a rule's.** -/
theorem mem_xFactsSyn_of_know {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hit : XItem.know M t ∈ Γ) :
    (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsSyn Γ := by
  refine List.mem_map.mpr ⟨XItem.know M t, hit, ?_⟩
  simp [XItem.factC, XItem.fact, Term.subst_id, Val.isubst_dsubstVars]

/-- **And those are all of them**: a fact of `Φ, 𝒞` is a rule of the frame or a constraint. -/
theorem ded_or_know_of_mem_xFactsSyn {Γ : XSystem S α ι} {F : XFact S α ι}
    (hF : F ∈ xFactsSyn Γ) :
    (∃ X : α F.1, XItem.ded X F.2.2 ∈ Γ ∧ F.2.1 = Term.var X) ∨
      XItem.know F.2.1 F.2.2 ∈ Γ := by
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  cases it <;>
    simp only [XItem.factC, XItem.fact, Option.some.injEq, reduceCtorEq] at hfact
  · rename_i τ X t
    subst hfact
    exact Or.inl ⟨X, by simpa [Val.isubst_dsubstVars] using hit, by simp [Term.idSubst]⟩
  · rename_i τ M t
    subst hfact
    exact Or.inr (by simpa [Term.subst_id, Val.isubst_dsubstVars] using hit)

end FactsSyn

/-! ## The counting the fourth premise needs -/

section NoUnifCount

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Finite ι]

/-- **A pre-resolved system's constraints are counted by the variables they cover.** Each asks for
a variable, so it covers exactly one; two that ask for the same variable are the same constraint,
and a well-formed system asks for one value per variable — so the covered variable determines the
constraint and the two sets have the same size.

This is the counting the thesis' `card(𝒞₂) = card(𝒞₀')` rests on, the step that turns
`var¹(𝒞₂) = var¹(𝒞ρ)` into `𝒞₂ = 𝒞ρ`. -/
theorem ncard_xDed_eq_xCovered {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hnodup : ∀ (τ : S.Srt) (X X' : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      XItem.ded X' t ∈ Γ → X = X') :
    (xDed Γ).ncard = (xCovered Γ).ncard := by
  classical
  -- the variable each constraint covers, chosen once
  have hex : ∀ p : Sigma α, ∃ y : α p.1, p ∈ xDed Γ →
      XItem.ded p.2 (fun _ : ι => (Term.var y : Term S α p.1)) ∈ Γ := by
    intro p
    by_cases hp : p ∈ xDed Γ
    · obtain ⟨it, hit, hdv⟩ := exists_ded_item_of_mem_xDed hp
      cases it <;> simp only [XItem.dedVar, Option.some.injEq, reduceCtorEq] at hdv
      subst hdv
      obtain ⟨y, rfl⟩ := hpre _ _ _ hit
      exact ⟨y, fun _ => hit⟩
    · exact ⟨p.2, fun hc => absurd hc hp⟩
  choose y hy using hex
  have hmem : ∀ p ∈ xDed Γ, (⟨p.1, y p⟩ : Sigma α) ∈ xCovered Γ := by
    intro p hp
    refine Set.mem_biUnion (hy p hp) ?_
    rw [XItem.covered, Val.vars]
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
  have hinj : Set.InjOn (fun p : Sigma α => (⟨p.1, y p⟩ : Sigma α)) (xDed Γ) := by
    rintro ⟨τ, X⟩ hp ⟨τ', X'⟩ hp' hpp
    dsimp only at hpp
    obtain ⟨rfl, hyy⟩ := Sigma.mk.inj_iff.mp hpp
    have h1 := hy ⟨τ, X⟩ hp
    have h2 := hy ⟨τ, X'⟩ hp'
    rw [(eq_of_heq hyy : y (⟨τ, X⟩ : Sigma α) = y (⟨τ, X'⟩ : Sigma α))] at h1
    rw [hnodup τ X X' _ h1 h2]
  have hsurj : xCovered Γ ⊆ (fun p : Sigma α => (⟨p.1, y p⟩ : Sigma α)) '' xDed Γ := by
    intro q hq
    obtain ⟨it, hit, hqc⟩ := Set.mem_iUnion₂.mp hq
    cases it <;>
      simp only [XItem.covered, Set.mem_empty_iff_false] at hqc
    rename_i τ X t
    obtain ⟨z, rfl⟩ := hpre τ X t hit
    have hp : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
    have hval : (fun _ : ι => (Term.var (y ⟨τ, X⟩) : Term S α τ)) = fun _ => Term.var z :=
      eq_of_ded_mem hwf (hy ⟨τ, X⟩ hp) hit
    have hyz : y (⟨τ, X⟩ : Sigma α) = z := by
      have := congrFun hval (Classical.arbitrary ι)
      simpa using this
    refine ⟨⟨τ, X⟩, hp, ?_⟩
    dsimp only
    rw [hyz]
    rw [Val.vars] at hqc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hqc
    have hi2 : q ∈ ((Term.var z : Term S α τ).varFinset : Finset (Sigma α)) := hi
    simp only [Term.varFinset_var, Finset.mem_singleton] at hi2
    exact hi2.symm
  have hfinD : (xDed Γ).Finite :=
    (xVars_finite Γ).subset fun p hp =>
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
  have hfinC : (xCovered Γ).Finite :=
    (xVars_finite Γ).subset fun p hp => by
      obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
      refine mem_xVars_of_mem_xValVars (Set.mem_biUnion hit ?_)
      cases it <;> simp_all [XItem.covered, XItem.valVars]
  refine le_antisymm ?_ ?_
  · exact Set.ncard_le_ncard_of_injOn _ hmem hinj hfinC
  · exact le_trans (Set.ncard_le_ncard hsurj (hfinD.image _)) (Set.ncard_image_le hfinD)

/-- **A set of variables covered by pre-resolved constraints is no bigger than the set of those
constraints**: each asks for a variable, so it covers exactly one, and a well-formed system asks
for one value per variable — so the constraint determines the variable, and the covering is a
surjection. This is the half of the counting that survives the `𝒞₀`/`𝒞₁` split, where
`ncard_xDed_eq_xCovered` cannot be read because the system is pre-resolved only away from `W`. -/
theorem ncard_le_ncard_xDed_sdiff {Γ : XSystem S α ι} (hwf : XSysWF Γ) {W : Set (Sigma α)}
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ W → ∃ x : α τ, t = fun _ => Term.var x)
    {C : Set (Sigma α)}
    (hC : ∀ q ∈ C, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ W ∧ q ∈ Val.vars t) :
    C.ncard ≤ (xDed Γ \ W).ncard := by
  classical
  -- the variable each constraint of `𝒞₀` covers, chosen once
  have hex : ∀ p : Sigma α, ∃ y : α p.1, p ∈ xDed Γ → p ∉ W →
      XItem.ded p.2 (fun _ : ι => (Term.var y : Term S α p.1)) ∈ Γ := by
    intro p
    by_cases hp : p ∈ xDed Γ ∧ p ∉ W
    · obtain ⟨it, hit, hdv⟩ := exists_ded_item_of_mem_xDed hp.1
      cases it <;> simp only [XItem.dedVar, Option.some.injEq, reduceCtorEq] at hdv
      subst hdv
      obtain ⟨y, rfl⟩ := hpre _ _ _ hit hp.2
      exact ⟨y, fun _ _ => hit⟩
    · exact ⟨p.2, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose k hk using hex
  have hfinD : (xDed Γ \ W).Finite :=
    ((xVars_finite Γ).subset fun p hp =>
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))).subset
      Set.sdiff_subset
  have hsub : C ⊆ (fun p : Sigma α => (⟨p.1, k p⟩ : Sigma α)) '' (xDed Γ \ W) := by
    intro q hq
    obtain ⟨τ, X, t, hit, hW, hqt⟩ := hC q hq
    have hp : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ \ W := ⟨List.mem_map.mpr ⟨_, hit, rfl⟩, hW⟩
    obtain ⟨x, rfl⟩ := hpre τ X t hit hW
    have hval : (fun _ : ι => (Term.var (k (⟨τ, X⟩ : Sigma α)) : Term S α τ))
        = fun _ => Term.var x := eq_of_ded_mem hwf (hk ⟨τ, X⟩ hp.1 hp.2) hit
    have hkx : k (⟨τ, X⟩ : Sigma α) = x := by
      have := congrFun hval (Classical.arbitrary ι)
      simpa using this
    refine ⟨⟨τ, X⟩, hp, ?_⟩
    dsimp only
    rw [hkx]
    rw [Val.vars] at hqt
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hqt
    have hi2 : q ∈ ((Term.var x : Term S α τ).varFinset : Finset (Sigma α)) := hi
    simp only [Term.varFinset_var, Finset.mem_singleton] at hi2
    exact hi2.symm
  exact le_trans (Set.ncard_le_ncard hsub (hfinD.image _)) (Set.ncard_image_le hfinD)

/-- **`𝒞₂ = 𝒞₀ρ`**, the thesis' `𝒞₁' = ∅` (procedure.tex:7301–7311): at a run whose target is
pre-resolved, every constraint of the target is the record's image of one of `𝒞₀`, asking for the
same value. The counting chain is the thesis':
`card(𝒞₂) = card(var¹(𝒞₂)) ≤ card(𝒞₀) = card(𝒞₀ρ) ≤ card(𝒞₂)`, whose first step is
`ncard_xDed_eq_xCovered` at the target, whose second is `hcov` — the thesis' use of stratification,
which puts the variables the run's own constraints cover back inside `var¹(𝒞₀)` — whose third is
`dedImg` with `inj`, and whose fourth is the inclusion that then becomes an equality. -/
theorem exists_ded_of_noUnifOk {V V' : Set (Sigma α)} {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hwfΔ : XSysWF Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcov : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    {τ : S.Srt} {y : α τ} {t : Val S α ι τ} (hit : XItem.ded y t ∈ Δ) :
    ∃ X : α τ, XItem.ded X t ∈ Γ ∧ (⟨τ, X⟩ : Sigma α) ∉ V ∧ ρ τ X = Term.var y := by
  classical
  -- the image of each constraint of `𝒞₀`, chosen once
  have hex : ∀ p : Sigma α, ∃ z : α p.1, p ∈ xDed Γ → p ∉ V →
      (ρ p.1 p.2 = Term.var z ∧ ∀ s : Val S α ι p.1, XItem.ded p.2 s ∈ Γ →
        XItem.ded z s ∈ Δ) := by
    intro p
    by_cases hp : p ∈ xDed Γ ∧ p ∉ V
    · obtain ⟨z, hz⟩ := h.ren p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ hp.1))) hp.2
      refine ⟨z, fun _ _ => ⟨hz, fun s hs => ?_⟩⟩
      obtain ⟨z', hz', hmem⟩ := h.dedImg p.1 p.2 s hs hp.2
      rw [hz, Term.var.injEq] at hz'
      rw [hz']
      exact hmem
    · exact ⟨p.2, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose g hg using hex
  -- a constraint variable of `𝒞₀` carries a constraint
  have hitem : ∀ p ∈ xDed Γ, ∃ s : Val S α ι p.1, XItem.ded p.2 s ∈ Γ := by
    intro p hp
    obtain ⟨it, hit', hdv⟩ := exists_ded_item_of_mem_xDed hp
    cases it <;> simp only [XItem.dedVar, Option.some.injEq, reduceCtorEq] at hdv
    subst hdv
    exact ⟨_, hit'⟩
  have hmaps : ∀ p ∈ xDed Γ \ V, (⟨p.1, g p⟩ : Sigma α) ∈ xDed Δ := by
    intro p hp
    obtain ⟨s, hs⟩ := hitem p hp.1
    exact List.mem_map.mpr ⟨_, (hg p hp.1 hp.2).2 s hs, rfl⟩
  have hinj : Set.InjOn (fun p : Sigma α => (⟨p.1, g p⟩ : Sigma α)) (xDed Γ \ V) := by
    intro p hp p' hp' hpp
    refine h.inj p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ hp.1))) hp.2 p' (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ hp'.1))) hp'.2 (g p) (g p')
      (hg p hp.1 hp.2).1 (hg p' hp'.1 hp'.2).1 hpp
  have hfinΔ : (xDed Δ).Finite :=
    (xVars_finite Δ).subset fun p hp =>
      mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
  have hle : (xDed Δ).ncard ≤
      ((fun p : Sigma α => (⟨p.1, g p⟩ : Sigma α)) '' (xDed Γ \ V)).ncard := by
    rw [hinj.ncard_image, ncard_xDed_eq_xCovered hwfΔ hpreΔ hnodupΔ]
    exact ncard_le_ncard_xDed_sdiff hwf hpre hcov
  have heq : (fun p : Sigma α => (⟨p.1, g p⟩ : Sigma α)) '' (xDed Γ \ V) = xDed Δ :=
    Set.eq_of_subset_of_ncard_le (fun q hq => by
      obtain ⟨p, hp, rfl⟩ := hq
      exact hmaps p hp) hle hfinΔ
  -- the constraint's variable is therefore an image
  have hy : (⟨τ, y⟩ : Sigma α) ∈ xDed Δ := List.mem_map.mpr ⟨_, hit, rfl⟩
  rw [← heq] at hy
  obtain ⟨p, hp, hpe⟩ := hy
  dsimp only at hpe
  obtain ⟨he1, he2⟩ := Sigma.mk.inj_iff.mp hpe
  subst he1
  obtain ⟨s, hs⟩ := hitem p hp.1
  have hmem := (hg p hp.1 hp.2).2 s hs
  obtain rfl : g p = y := eq_of_heq he2
  obtain rfl : s = t := eq_of_ded_mem hwfΔ hmem hit
  exact ⟨p.2, hs, hp.2, (hg p hp.1 hp.2).1⟩

/-- **And so the constraints of the target are `𝒞₀`'s, in order** — the endgame's list equality at
the constraints, closed. `K` is `𝒞₀` read as a list: a sublist of the start's constraints holding
exactly those outside `𝒞₁`, which at a pre-resolved start is the whole list and in the endgame is
the start's own constraints, the `Context` step's block being `𝒞₁`.

Three of the four parts say where the constraints of `K` can be: they keep their positions
(`dedList_sublist_of_noUnifStar`), they come last in their arity zone (`xDedAfter_of_noUnifStar`),
and the exclusions that feed both invariants' hypothesis are `dedTrack`. The counting says the
target has no others: every constraint of the target is the record's image of one of `𝒞₀`
(`exists_ded_of_noUnifOk`), and on `𝒞₀` the record is the identity, so `K` is a sublist of the
target's constraints whose members are all of them — and a sublist with the length of the list it
sits in **is** that list.

The two hypotheses the endgame supplies are `hafter`, that the step's own constraints come last in
their zone, and `hlev`, the arities; in the dichotomy's other branch `sar` strictly drops and
`lem:term_princ` is closed by the measure, with no comparison with `Σρ` to make. -/
theorem xDedList_eq_of_noUnifOk {V V' : Set (Sigma α)} {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    {K : List (Sigma α)}
    (hwf : XSysWF Γ) (hwfΔ : XSysWF Δ) (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hK : K.Sublist (xDedList Γ)) (hKV : ∀ p ∈ K, p ∉ V)
    (hKall : ∀ p ∈ xDedList Γ, p ∉ V → p ∈ K) (hafter : XDedAfter K Γ)
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcov : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    (hlev : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p) :
    (∀ p ∈ K, p ∉ xSolvedSo Δ ∧ ρ p.1 p.2 = Term.var p.2) ∧ xDedList Δ = K := by
  have hnd := nodup_xDedList hwf
  obtain ⟨hfix, -⟩ := h.dedTrack K hK hKV
    (fun p hp => hwf.not_mem_xSolvedSo_of_mem_xDed (mem_xDedList.mp (hK.subset hp)))
    hafter hnd hlev
  refine ⟨hfix, ?_⟩
  -- the constraints of `𝒞₀` stay where they were
  have hsub : K.Sublist (xDedList Δ) :=
    dedList_sublist_of_noUnifStar hrun hK fun p hp => (hfix p hp).1
  -- and the target has no others: each of its constraints is an image, and the record fixes them
  have hsubset : xDedList Δ ⊆ K := by
    intro q hq
    obtain ⟨t, hit⟩ := exists_ded_of_mem_xDed (mem_xDedList.mp hq)
    obtain ⟨X, hX, hXV, hXe⟩ := exists_ded_of_noUnifOk hwf hwfΔ h hpre hpreΔ hnodupΔ hcov hit
    have hXd : (⟨q.1, X⟩ : Sigma α) ∈ K :=
      hKall _ (mem_xDedList.mpr (mem_xDed_of_mem hX)) hXV
    obtain rfl : X = q.2 := by
      have hvar : ρ q.1 X = Term.var X := (hfix _ hXd).2
      rw [hXe, Term.var.injEq] at hvar
      exact hvar.symm
    exact hXd
  exact (hsub.eq_of_length (le_antisymm hsub.length_le
    ((nodup_xDedList hwfΔ).length_le_of_subset hsubset))).symm

/-- **Every fact of the system a run leaves is the record's image of a fact of the system it
started from**, its value unchanged. This is the fourth premise of the endgame's comparison with
`Σρ`, read at the facts: a fact is a rule of the frame or a constraint, the rules of the target are
the images of rules (`exists_know_of_noUnifStar`) and its constraints are the images of `𝒞₀`'s
(`exists_ded_of_noUnifOk`), the counting having retired the ones the run invented. -/
theorem exists_fact_of_noUnifOk {V V' : Set (Sigma α)} {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hwf : XSysWF Γ) (hwfΔ : XSysWF Δ) (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcov : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    {F : XFact S α ι} (hF : F ∈ xFactsSyn Δ) :
    ∃ M₀ : Term S α F.1, (⟨F.1, M₀, F.2.2⟩ : XFact S α ι) ∈ xFactsSyn Γ ∧
      F.2.1 = M₀.subst ρ := by
  rcases ded_or_know_of_mem_xFactsSyn hF with ⟨y, hit, hrec⟩ | hit
  · obtain ⟨X, hX, -, hρ⟩ :=
      exists_ded_of_noUnifOk hwf hwfΔ h hpre hpreΔ hnodupΔ hcov hit
    exact ⟨Term.var X, mem_xFactsSyn_of_ded hX, by rw [hrec, Term.subst_var, hρ]⟩
  · obtain ⟨M₀, hM₀, hrec⟩ := exists_know_of_noUnifStar hrun hit
    exact ⟨M₀, mem_xFactsSyn_of_know hM₀, hrec⟩

end NoUnifCount

/-! ## The sixth component across a step and its phase -/

section QaddRun

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **The sixth component does not rise across a step followed by its pre-resolution phase and the
`Discard`s that close it** — `lem:term_princ`'s endgame at `qadd`, with everything the run supplies
discharged and only the step's own bookkeeping left as hypotheses.

The system compared with is the one the **step** started from, `Γ₀`, not the step's target `Γ₁`:
the equation a `Context` step inserts carries its fresh constraint variables, which the record
sends to recipes rather than to variables, so the renaming and the record part company there. Read
at `Γ₀`, whose variables the step's fresh ones avoid (`hfresh`), they agree on everything.

What the step must supply is five readings of "the step added nothing that survives": its target's
values are the old ones (`hvalΓ`), its items include the old ones (`hsub0`), a rule that survives
the `Discard` phase is an old rule's recipe under the record with the old value (`hknow0` — the rule
`Context-1` adds is the one the phase removes), a constraint outside `V` was already there
(`hded0`), and `V` itself avoids `Γ₀` (`hfresh`). The last two hypotheses are the two reservations,
in the form
`exists_ren_of_noUnifOk` discharges them: a name the run never reaches. -/
theorem xQadd_le_of_run [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    {R : Rules S α} (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ}
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {Γ₀ Γ₁ Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {V V' : Set (Sigma α)}
    (hwfΓ : XSysWF Γ₁) (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar Γ₁ ρ₀ Δ) (h : XNoUnifOk V Γ₁ ρ₀ Δ V') (hdis : XDiscardStar Δ Δ')
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcovΔ : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    (hsep : ∀ p ∈ xValVars Γ₁, p ∉ xDed Γ₁)
    (hfresh : ∀ p ∈ xVars Γ₀, p ∉ V)
    (hsub0 : ∀ it ∈ Γ₀, it ∈ Γ₁)
    (hvalΓ : xValVars Γ₁ ⊆ xValVars Γ₀)
    (hknow0 : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
      ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₀ ∧ M = M₀.subst ρ₀)
    (hded0 : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ →
      (⟨τ, X⟩ : Sigma α) ∉ V → XItem.ded X t ∈ Γ₀)
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Γ₁ ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars Γ₁ ∧ p ∉ xVars Δ) :
    xQadd R Z C Δ' ≤ xQadd R Z C Γ₀ := by
  classical
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨ρ, σ, hinv, hagree, hfixρ⟩ := exists_ren_of_noUnifOk h
  -- `Γ₀`'s items are `Γ₁`'s, so its variables are too
  have hvar0 : ∀ p ∈ xVars Γ₀, p ∈ xVars Γ₁ := fun p hp => xVars_mono hsub0 hp
  have hval0 : ∀ p ∈ xValVars Γ₀, p ∈ xValVars Γ₁ := by
    intro p hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Set.mem_biUnion (hsub0 it hit) hp'
  -- the renaming fixes the values' variables, the record moving only constraints
  have hfo0 : ∀ p ∈ xValVars Γ₀, ρ p.1 p.2 = p.2 := by
    intro p hp
    have hpΓ : p ∈ xValVars Γ₁ := hval0 p hp
    have h1 : ρ₀ p.1 p.2 = Term.var p.2 :=
      fix_of_not_mem_xDed hrun (mem_xVars_of_mem_xValVars hpΓ) (hsep p hpΓ)
    have h2 := hagree p (mem_xVars_of_mem_xValVars hpΓ) (hfresh p (mem_xVars_of_mem_xValVars hp))
    rw [h1, Term.var.injEq] at h2
    exact h2.symm
  -- and it fixes the names the run never reaches: the binders and the rules' variables
  have hfixZ : ∀ q : Sigma (Hole S α), σ q.1 (Z q) = Z q := by
    intro q
    have h1 := hfixρ ⟨q.1, Z q⟩ (hZres q).1 (hZres q).2
    have h2 := hinv.left q.1 (Z q)
    rwa [h1] at h2
  have hfixR : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      σ p.1 p.2 = p.2 := by
    intro rule hrule p hp
    have h1 := hfixρ p (hRres rule hrule p hp).1 (hRres rule hrule p hp).2
    have h2 := hinv.left p.1 p.2
    rwa [h1] at h2
  -- agreement on the recipes of `Γ₀`'s items
  have hagree0 : ∀ p ∈ xVars Γ₀, ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := fun p hp =>
    hagree p (hvar0 p hp) (hfresh p hp)
  refine xQadd_le_of_ren_mono i₀ hinv hR hsubt ?_ hfixZ hfixR hC ?_ ?_ ?_ ?_
  · intro p hp
    exact hfo0 p (mem_xValVarsFinset_iff.mp hp)
  · -- the values' variables
    intro p hp
    have h1 : p ∈ xValVars Γ₀ :=
      hvalΓ (xValVars_subset_of_noUnifStar' hrun
        (xValVars_subset_of_discardStar hdis (mem_xValVarsFinset_iff.mp hp)))
    refine mem_xValVarsFinset_iff.mpr ?_
    rw [xValVars_xRen]
    exact ⟨p, h1, by dsimp only; rw [hfo0 p h1]⟩
  · -- the rules
    intro τ M t hru
    obtain ⟨M₀, h0, hrec⟩ := hknow0 τ M t hru
    rw [hrec]
    refine mem_xRen_know_of_agree h0 (fun p hp => hagree0 p ?_) (fun p hp => hfo0 p ?_)
    · exact mem_xVars_of_mem_recipeVars h0 (by rw [XItem.recipeVars]; exact hp)
    · exact Set.mem_biUnion h0 hp
  · -- the facts
    intro F hF
    rcases ded_or_know_of_mem_xFactsSyn hF with ⟨y, hit, hrecF⟩ | hit
    · obtain ⟨X, hX, hXV, hρX⟩ := exists_ded_of_noUnifOk hwfΓ hwfΔ h hpre hpreΔ hnodupΔ hcovΔ
        (mem_ded_of_discardStar hdis hit)
      have h0 : XItem.ded X F.2.2 ∈ Γ₀ := hded0 F.1 X F.2.2 hX hXV
      have hy : ρ F.1 X = y := by
        have h1 := hagree0 ⟨F.1, X⟩ (mem_xVars_of_mem_xIntro (Set.mem_biUnion h0
          (by exact rfl)))
        rw [hρX, Term.var.injEq] at h1
        exact h1.symm
      have hmem := mem_xRen_ded_of_agree (ρ := ρ) h0 (fun p hp => hfo0 p (Set.mem_biUnion h0 hp))
      rw [hy] at hmem
      have hFeq : F = (⟨F.1, Term.var y, F.2.2⟩ : XFact S α ι) := by rw [← hrecF]
      rw [hFeq]
      exact mem_xFactsSyn_of_ded hmem
    · obtain ⟨M₀, h0, hrec⟩ := hknow0 F.1 _ _ hit
      have hFeq : F = (⟨F.1, M₀.subst ρ₀, F.2.2⟩ : XFact S α ι) := by rw [← hrec]
      rw [hFeq]
      refine mem_xFactsSyn_of_know (mem_xRen_know_of_agree h0 (fun p hp => hagree0 p ?_)
        (fun p hp => hfo0 p ?_))
      · exact mem_xVars_of_mem_recipeVars h0 (by rw [XItem.recipeVars]; exact hp)
      · exact Set.mem_biUnion h0 hp
  · -- the equations
    intro Zs τ A B hne hc
    refine hne ?_
    obtain ⟨it, hit, hite⟩ := List.mem_map.mp hc
    cases it <;> simp only [XItem.ren, XItem.eqn.injEq, reduceCtorEq] at hite
    rename_i Zs₀ υ A₀ B₀
    obtain ⟨hzs, rfl, hA, hB⟩ := hite
    obtain rfl := eq_of_heq hA
    obtain rfl := eq_of_heq hB
    have hitΓ : XItem.eqn Zs₀ A₀ B₀ ∈ Γ₁ := hsub0 _ hit
    have hzs' : Zs₀ = Zs := by
      rw [← hzs]
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _) |>.symm
      have hbind : ρ₀ p.1 p.2 = Term.var p.2 := fix_binders_of_noUnifStar hwfΓ hrun hitΓ hp
      have h1 := hagree0 p (mem_xVars_of_mem_xIntro (Set.mem_biUnion hit (by exact hp)))
      rw [hbind, Term.var.injEq] at h1
      rw [← h1]
      rfl
    subst hzs'
    have hitems := h.items _ hitΓ (by simp [XItem.dedVar])
    rw [XItem.substSo] at hitems
    have hA' : A₀.subst ρ₀ = A₀.subst ρ.toSubst :=
      Term.subst_congr fun p hp => by
        rw [hagree0 p (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact Or.inl hp)),
          Ren.toSubst]
    have hB' : B₀.subst ρ₀ = B₀.subst ρ.toSubst :=
      Term.subst_congr fun p hp => by
        rw [hagree0 p (mem_xVars_of_mem_recipeVars hit (by rw [XItem.recipeVars]; exact Or.inr hp)),
          Ren.toSubst]
    rw [hA', hB'] at hitems
    exact mem_of_discardStar_of_ne_know hdis hitems (by simp)

end QaddRun

section SarRun

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Fintype ι]

/-- **The seventh component at `lem:term_princ`'s endgame**: either the record keeps the arity of
every variable `var*(Σ)` reads — and is then the invertible well-formed renaming whose existence
contradicts the derivation's stopping condition — or `sar` strictly drops.

This is the renaming dichotomy with everything the run supplies discharged. The thesis reads it off
`var*(Σ₂') = var*(Σ)ρ` (procedure.tex:7290–7297), which this encoding does not give: `var*` is read
at **every** second-order record, so a constraint the run resolves leaves its variable behind. What
replaces the equality is `arity_eq_or_xSar_lt_of_zero`'s hypothesis, and `exists_ded_of_noUnifOk` —
the thesis' `𝒞₂ = 𝒞₀ρ` — is exactly what discharges it: a variable of `var*(Σ₂')` that is **not** an
image is no constraint of `Σ₂'`, so its arity is `0` and the sum does not see it.

As at `qadd`, the system compared with is the one the **step** started from. What the step must
supply is three readings of "the step added nothing that survives": a constraint of its target
outside `V` was already there (`hded0`), its items include the old ones (`hsub0`), and it raises no
arity that `var*(Σ)` reads (`hlev0` — for a `Context` step an equality away from the constraint it
resolves, whose arity drops to `0`, the inserted block publishing no parameter). -/
theorem arity_eq_or_xSar_lt_of_run {Γ₀ Γ₁ Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α}
    {V V' : Set (Sigma α)} {ρ : Ren S α}
    (hwfΓ : XSysWF Γ₁) (hwfΔ : XSysWF Δ)
    (h : XNoUnifOk V Γ₁ ρ₀ Δ V') (hdis : XDiscardStar Δ Δ')
    (hagree : ∀ p ∈ xVars Γ₁, p ∉ V → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcovΔ : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    (hfresh : ∀ p ∈ xVars Γ₀, p ∉ V)
    (hsub0 : ∀ it ∈ Γ₀, it ∈ Γ₁)
    (hded0 : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ →
      (⟨τ, X⟩ : Sigma α) ∉ V → XItem.ded X t ∈ Γ₀)
    (hlev0 : ∀ p ∈ xVarStarFinset Γ₀, dedLevel Γ₁ p ≤ dedLevel Γ₀ p) :
    (∀ p ∈ xVarStarFinset Γ₀, dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel Γ₀ p) ∨
      xSar Δ' < xSar Γ₀ := by
  classical
  -- a variable `var*(Σ)` reads is one of `Σ`'s, hence one of the step's target's, hence outside `V`
  have hvar0 : ∀ p ∈ xVarStarFinset Γ₀, p ∈ xVars Γ₁ ∧ p ∉ V := by
    intro p hp
    have h0 : p ∈ xVars Γ₀ :=
      mem_xVars_of_mem_xVarFinset (xVarStarFinset_subset Γ₀ hp)
    exact ⟨xVars_mono hsub0 h0, hfresh p h0⟩
  refine arity_eq_or_xSar_lt_of_zero (fun p hp q hq hpq => ?_) (fun q hq hq' => ?_)
    fun p hp => ?_
  · exact h.inj p (hvar0 p hp).1 (hvar0 p hp).2 q (hvar0 q hq).1 (hvar0 q hq).2 _ _
      (hagree p (hvar0 p hp).1 (hvar0 p hp).2) (hagree q (hvar0 q hq).1 (hvar0 q hq).2) hpq
  · -- a constraint of the end system is the image of one of `Σ`'s, so what is left is no constraint
    refine dedLevel_eq_zero_of_not_mem fun hc => hq' ?_
    rw [xDed_of_discardStar hdis] at hc
    obtain ⟨it, hit, hdv⟩ := exists_ded_item_of_mem_xDed hc
    cases it <;> simp only [XItem.dedVar, Option.some.injEq, reduceCtorEq] at hdv
    subst hdv
    rename_i τ y t
    obtain ⟨X, hX, hXV, hXρ⟩ :=
      exists_ded_of_noUnifOk hwfΓ hwfΔ h hpre hpreΔ hnodupΔ hcovΔ hit
    have hX0 : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ₀ :=
      List.mem_map.mpr ⟨_, hded0 τ X t hX hXV, rfl⟩
    have hmem : (⟨τ, X⟩ : Sigma α) ∈ xVarStarFinset Γ₀ := mem_xVarStarFinset_of_mem_xDed hX0
    have hagr := hagree ⟨τ, X⟩ (hvar0 _ hmem).1 (hvar0 _ hmem).2
    rw [hXρ, Term.var.injEq] at hagr
    refine Finset.mem_image.mpr ⟨⟨τ, X⟩, hmem, ?_⟩
    simp only [hagr]
  · -- and no arity rises, the `Discard` phase moving none
    rw [dedLevel_of_discardStar hdis]
    rcases Nat.lt_or_ge (dedLevel Δ (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) (dedLevel Γ₀ p) with hlt | hge
    · exact Or.inr hlt
    · refine Or.inl (le_antisymm ?_ hge)
      exact le_trans (h.lev p (hvar0 p hp).1 (hvar0 p hp).2 _
        (hagree p (hvar0 p hp).1 (hvar0 p hp).2)) (hlev0 p hp)

end SarRun

/-! ## `Context-2`'s sixth component -/


/-! ### Pulling the endgame's hypotheses back along a run

The endgame's exclusions are an induction on the run, and `lem:preres_nounif`'s clauses are stated
at the run's **end**. Each of the three the argument uses pulls back to a prefix, which is what lets
the induction go through: an application stays an application under any further substitution, so a
variable image at the end was one all along; two images that agree at a prefix agree at the end; and
an arity that is already right at the end was right at every point, arities only falling. -/

/-- **A variable image at the end was a variable image all along.** -/
theorem exists_var_of_compSo {ρ ρ' : Subst S α α} {τ : S.Srt} {y : α τ} {x : α τ}
    (h : compSo ρ ρ' τ y = Term.var x) : ∃ z : α τ, ρ τ y = Term.var z := by
  rw [compSo] at h
  generalize hr : ρ τ y = T at h
  cases T with
  | var z => exact ⟨z, rfl⟩
  | app f hf ts => exact absurd h (by simp [Term.subst])

/-- **And two images that agree at a prefix still agree at the end.** -/
theorem compSo_congr {ρ ρ' : Subst S α α} {τ : S.Srt} {y z : α τ} {x w : α τ}
    (hy : ρ τ y = Term.var x) (hz : ρ τ z = Term.var w) (hxw : x = w) :
    compSo ρ ρ' τ y = compSo ρ ρ' τ z := by
  rw [compSo, compSo, hy, hz, hxw]

section NormValsAux

/-- **So `Φ^𝒩`'s condition on a value is the same at both ends of a phase.** -/
theorem xNormBased_congr [DecidableEq (Sigma α)] {R : Rules S α} {Γ Δ : XSystem S α ι}
    (h : xNormVals Δ = xNormVals Γ) {τ : S.Srt} {t : Val S α ι τ} :
    XNormBased R Δ t ↔ XNormBased R Γ t := by
  rw [XNormBased, XNormBased, h]

end NormValsAux

section NormVals

variable [Kinds S] [DecidableEq (Sigma α)]

/-! ### The normality conditions a phase leaves

`Φ^𝒩` is read off the normality conditions, and neither the pre-resolution rules nor `Discard`
touch them — the first three insert and delete constraints and records, the last replaces a rule by
an equation. So `𝒩` is the step's, which is what lets the fourth component's pullback be read at the
**step** (`xNormBased_of_substFo_of_xNarr_eq`) and carried along the phase unchanged.
-/

theorem xNormVals_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hstep : XNoUnifStep Γ ρ Δ) : xNormVals Δ = xNormVals Γ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine xNormVals_congr_of_norms (fun q hq => ?_) fun q hq => ?_
    · refine List.mem_map.mpr ⟨XItem.norm q.2, ?_, rfl⟩
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      tauto
    · have h1 := mem_norm_of_mem_substSo hq
      simp only [List.mem_append, List.mem_cons] at h1 ⊢
      tauto
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine xNormVals_congr_of_norms (fun q hq => ?_) fun q hq => ?_
    · refine List.mem_map.mpr ⟨XItem.norm q.2, ?_, rfl⟩
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      tauto
    · have h1 := mem_norm_of_mem_substSo hq
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at h1 ⊢
      rcases h1 with (hc | ⟨i, hc⟩) | hc
      · tauto
      · exact absurd hc (by simp)
      · tauto
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
    refine xNormVals_congr_of_norms (fun q hq => ?_) fun q hq => ?_
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm q.2, ?_, rfl⟩)
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      tauto
    · rcases List.mem_append.mp hq with hc | hc
      · have h1 := mem_norm_of_mem_substSo hc
        simp only [List.mem_append, List.mem_cons] at h1 ⊢
        tauto
      · obtain ⟨y, -, he⟩ := List.mem_map.mp hc
        exact absurd he (by simp)

theorem xNormVals_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xNormVals Δ = xNormVals Γ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [xNormVals_of_noUnifStep hstep, ih]

theorem xNormVals_of_discardStep {Γ Δ : XSystem S α ι} (hstep : XDiscardStep Γ Δ) :
    xNormVals Δ = xNormVals Γ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ' M' N' v _ _ _ => exact xNormVals_discard

theorem xNormVals_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    xNormVals Δ = xNormVals Γ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rw [xNormVals_of_discardStep hstep, ih]

end NormVals

section SlackRun

variable [DecidableEq (Sigma α)]

/-- **And the slack items of that system reappear in what the run reaches** — the other clause `≥`
asks for. A slack item is no constraint, so the structure's `items` field carries it through the
run; and the record fixes it, so it reappears **as itself** rather than as an image. -/
theorem mem_of_slack_of_noUnifOk {V V' : Set (Sigma α)} {Γ₀ Γ Δ : XSystem S α ι}
    {ρ : Subst S α α} (h : XNoUnifOk V Γ ρ Δ V') (hsub0 : ∀ it ∈ Γ₀, it ∈ Γ)
    (hfix : ∀ p ∈ xVars Γ₀, ρ p.1 p.2 = Term.var p.2)
    {it : XItem S α ι} (hit : it ∈ Γ₀) (hs : XItem.isSlack it = true) : it ∈ Δ := by
  have hd : XItem.dedVar it = none := by
    cases it <;> simp_all [XItem.isSlack, XItem.dedVar]
  have h1 := h.items it (hsub0 it hit) hd
  rwa [XItem.substSo_eq_self_of_fix fun p hp =>
    hfix p (mem_xVars_of_mem_recipeVars hit hp)] at h1

end SlackRun

section FrameRun

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **And neither does a run of the pre-resolution rules change it**, beyond substituting the
recipes: each of the three rules inserts and deletes constraints and records only. -/
theorem xFrameList_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStep Γ ρ Δ) : xFrameList Δ = xSubstSo ρ (xFrameList Γ) := by
  cases h with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    rw [xFrameList_xSubstSo]
    congr 1
    simp only [xFrameList_append, xFrameList_cons_ded,
      xFrameList_cons_slack (rfl : XItem.isSlack (XItem.solSo X₂ (Term.var X₁)) = true)]
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    rw [xFrameList_xSubstSo]
    congr 1
    have hofn : xFrameList (List.ofFn fun i => XItem.ded (ι := ι) (Xs i) (ts i)) = [] := by
      refine xFrameList_eq_nil fun it hit => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
      exact Or.inr rfl
    simp only [xFrameList_append, xFrameList_cons_ded, hofn,
      xFrameList_cons_slack
        (rfl : XItem.isSlack (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) = true),
      List.append_nil]
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep =>
    rw [xFrameList_append, xFrameList_xRecordsFo, List.append_nil, xFrameList_xSubstSo]
    congr 1
    simp only [xFrameList_append,
      xFrameList_cons_slack (rfl : XItem.isSlack (XItem.solSo X M) = true),
      xFrameList_cons_ded]

/-- **So the whole run leaves it alone**, up to its own record. -/
theorem xFrameList_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) : xFrameList Δ = xSubstSo ρ (xFrameList Γ) := by
  induction h with
  | refl => rw [xSubstSo_id]
  | tail h hstep ih => rw [xFrameList_of_noUnifStep hstep, ih, xSubstSo_xSubstSo]

/-- **And the two parts read as one list**: a step that resolves no tracked constraint leaves what
`≥` compares where it was, up to its own record and up to the constraints it creates. `Imitate` is
the one rule that makes this a *sublist* rather than an equality — its block sits at the resolved
constraint's place — and the count closes that gap once the run is over
(`xDropSlack_eq_of_noUnifOk`). -/
theorem keptList_sublist_of_noUnifStep {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (hstep : XNoUnifStep Γ ρ Δ) {K : List (Sigma α)} (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ) :
    (xSubstSo ρ (xKeptList K Γ)).Sublist (xKeptList K Δ) := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hnm : (⟨τ, X₂⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (by
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁), by
          simp only [List.mem_append, List.mem_cons]
          tauto, rfl⟩)
    have hre : ∀ C : XSystem S α ι, Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ C)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ C := fun C => by simp
    simp only [hre, xKeptList_xSubstSo, xKeptList_append,
      xKeptList_cons_ded_of_not_mem hnm,
      xKeptList_cons_slack K
        (rfl : XItem.isSlack (XItem.solSo X₂ (Term.var X₁)) = true)]
    exact List.Sublist.refl _
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hnm : (⟨τ, X⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (by
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)), by
          simp only [List.mem_append, List.mem_cons]
          tauto, rfl⟩)
    simp only [xKeptList_xSubstSo, xKeptList_append, xKeptList_cons_ded_of_not_mem hnm,
      xKeptList_cons_slack K
        (rfl : XItem.isSlack (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) = true),
      List.append_assoc]
    exact List.Sublist.map _
      ((List.sublist_append_right _ _).append_left (xKeptList K Γ₁))
  | @project Γ₁ Γ₂ τ X M f hf ts xs hrule hleg hxs hstep' =>
    have hnm : (⟨τ, X⟩ : Sigma α) ∉ K := fun hc =>
      hres _ hc (xSolvedSo_mono (List.subset_append_left _ _) (by
        rw [xSolvedSo_xSubstSo]
        exact List.mem_map.mpr ⟨XItem.solSo X M, by
          simp only [List.mem_append, List.mem_cons]
          tauto, rfl⟩))
    simp only [xKeptList_append, xKeptList_xRecordsFo, List.append_nil, xKeptList_xSubstSo,
      xKeptList_cons_ded_of_not_mem hnm,
      xKeptList_cons_slack K (rfl : XItem.isSlack (XItem.solSo X M) = true)]
    exact List.Sublist.refl _

/-- **And so does a whole run.** The condition is read at the run's end, as everywhere in the
endgame: records only accumulate. -/
theorem keptList_sublist_of_noUnifStar {Γ Δ : XSystem S α ι} {ρ : Subst S α α}
    (h : XNoUnifStar Γ ρ Δ) {K : List (Sigma α)} (hres : ∀ p ∈ K, p ∉ xSolvedSo Δ) :
    (xSubstSo ρ (xKeptList K Γ)).Sublist (xKeptList K Δ) := by
  induction h with
  | refl => rw [xSubstSo_id]
  | @tail Δ Θ ρ ρ' hrun hstep ih =>
    rw [← xSubstSo_xSubstSo]
    exact (List.Sublist.map _ (ih fun p hp hc =>
      hres p hp (xSolvedSo_of_noUnifStep hstep hc))).trans
      (keptList_sublist_of_noUnifStep hstep hres)

/-- **What `≥` compares, in order** — the endgame's list equality in the one shape the subsumption
order reads. `xDropSlack` is a single list, interleaving the rules of `Φ` with the constraints, so
the two part-equalities do not compose into it directly: what does is the run's **sublist**
(`keptList_sublist_of_noUnifStar`) together with a **count**, and the count is exactly what the two
parts give — the frame list is the start's, substituted (`xFrameList_of_noUnifStar`), and the
constraints are `K` (`xDedList_eq_of_noUnifOk`), so by `length_xKeptList` the sublist has the length
of the list it sits in and is that list.

What comes out is the endgame's `Σ₂ = Σρ` away from the slack: every item of `Σ₂` that `≥` reads is
the record's image of one of `Σ`'s, in the same place — with the constraints of `𝒞₁` dropped, which
is what `xKeptList` says and what the `Context` step's own block is. -/
theorem xDropSlack_eq_of_noUnifOk [Nonempty ι] [Finite ι] {V V' : Set (Sigma α)}
    {Γ Δ : XSystem S α ι} {ρ : Subst S α α} {K : List (Sigma α)}
    (hwf : XSysWF Γ) (hwfΔ : XSysWF Δ) (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hK : K.Sublist (xDedList Γ)) (hKV : ∀ p ∈ K, p ∉ V)
    (hKall : ∀ p ∈ xDedList Γ, p ∉ V → p ∈ K) (hafter : XDedAfter K Γ)
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcov : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    (hlev : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p) :
    xDropSlack Δ = xSubstSo ρ (xKeptList K Γ) := by
  obtain ⟨hfix, hded⟩ := xDedList_eq_of_noUnifOk hwf hwfΔ hrun h hK hKV hKall hafter hpre
    hpreΔ hnodupΔ hcov hlev
  have hsub := keptList_sublist_of_noUnifStar hrun fun p hp => (hfix p hp).1
  -- the count: the frame list is the start's and the constraints are `K`
  have hfiltΓ : (xDedList Γ).filter (· ∈ K) = K :=
    filter_mem_eq_of_sublist hK (nodup_xDedList hwf)
  have hfiltΔ : (xDedList Δ).filter (· ∈ K) = K := by
    rw [hded]
    exact filter_mem_eq_of_sublist (List.Sublist.refl K) (hK.nodup (nodup_xDedList hwf))
  have hlen : (xSubstSo ρ (xKeptList K Γ)).length = (xKeptList K Δ).length := by
    rw [xSubstSo, List.length_map, length_xKeptList, length_xKeptList, hfiltΓ, hfiltΔ,
      xFrameList_of_noUnifStar hrun, xSubstSo, List.length_map]
  rw [← xKeptList_eq_xDropSlack (K := K) fun p hp => by rw [← hded]; exact hp]
  exact (hsub.eq_of_length hlen).symm

/-- **And in that branch the record is the identity on the system the step started from.** The
thesis compares `Σ₂'` with `Σρ` for an invertible renaming `ρ` (procedure.tex:7288–7297) and asks no
more of `ρ` than invertibility; the first branch gives more — on `var(Σ)` the record is the
**identity**. A variable of `Σ` is either not a constraint of the system the run starts from, where
the record moves nothing at all (`fix_of_not_mem_xDed`), or one of `𝒞₀`'s, where the exclusions say
the run never records it (`dedTrack`). So the comparison `Σ ≥ Σ₂'` is made with the **identity**
renaming, and the thesis' `var*(Σ₂') = var*(Σ)ρ` is not needed for it. -/
theorem fix_of_noUnifOk_of_mem_xVars {V V' : Set (Sigma α)} {Γ₀ Γ Δ : XSystem S α ι}
    {ρ : Subst S α α} {K : List (Sigma α)}
    (hwf : XSysWF Γ) (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hK : K.Sublist (xDedList Γ)) (hKV : ∀ p ∈ K, p ∉ V)
    (hKall : ∀ p ∈ xDedList Γ, p ∉ V → p ∈ K) (hafter : XDedAfter K Γ)
    (hlev : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p)
    (hfresh : ∀ p ∈ xVars Γ₀, p ∉ V) (hsub0 : ∀ it ∈ Γ₀, it ∈ Γ)
    {p : Sigma α} (hp : p ∈ xVars Γ₀) : ρ p.1 p.2 = Term.var p.2 := by
  have hpΓ : p ∈ xVars Γ := xVars_mono hsub0 hp
  by_cases hc : p ∈ xDed Γ
  · obtain ⟨hfix, -⟩ := h.dedTrack K hK hKV
      (fun q hq => hwf.not_mem_xSolvedSo_of_mem_xDed (mem_xDedList.mp (hK.subset hq)))
      hafter (nodup_xDedList hwf) hlev
    exact (hfix p (hKall p (mem_xDedList.mpr hc) (hfresh p hp))).2
  · exact fix_of_not_mem_xDed hrun hpΓ hc

/-- **`Σ ≥ Σ₂'`, assembled from the run's side** (procedure.tex:7283–7338): in the branch where
every arity is kept, the system a unification-free phase reaches is subsumed by the system the step
that opened the phase started from.

`hkept` is what that step contributes — `xKeptList_context₂` and `xKeptList_relate` give it for the
two rules that add no rule of `Φ`, and `Context-1` gives it at the one-step target of the `Discard`
that takes its own rule away again, spent exactly once. Everything else is the run's: the list
equality (`xDropSlack_eq_of_noUnifOk`), the record's being the identity on `Σ`
(`fix_of_noUnifOk_of_mem_xVars`), and the slack items' survival (`mem_of_slack_of_noUnifOk`). -/
theorem xSubsumes_of_noUnifOk [Nonempty ι] [Finite ι] {V V' : Set (Sigma α)}
    {Γ₀ Γ Δ : XSystem S α ι} {ρ : Subst S α α} {K : List (Sigma α)}
    (hwf : XSysWF Γ) (hwfΔ : XSysWF Δ) (hrun : XNoUnifStar Γ ρ Δ) (h : XNoUnifOk V Γ ρ Δ V')
    (hK : K.Sublist (xDedList Γ)) (hKV : ∀ p ∈ K, p ∉ V)
    (hKall : ∀ p ∈ xDedList Γ, p ∉ V → p ∈ K) (hafter : XDedAfter K Γ)
    (hpre : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ →
      (⟨τ, X⟩ : Sigma α) ∉ V → ∃ x : α τ, t = fun _ => Term.var x)
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hcov : ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ ∧
      (⟨τ, X⟩ : Sigma α) ∉ V ∧ q ∈ Val.vars t)
    (hlev : ∀ p ∈ K, ∀ x : α p.1, ρ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel Γ p)
    (hkept : xKeptList K Γ = xDropSlack Γ₀)
    (hfresh : ∀ p ∈ xVars Γ₀, p ∉ V) (hsub0 : ∀ it ∈ Γ₀, it ∈ Γ) :
    XSubsumes Γ₀ Δ := by
  have hfix : ∀ p ∈ xVars Γ₀, ρ p.1 p.2 = Term.var p.2 := fun p hp =>
    fix_of_noUnifOk_of_mem_xVars hwf hrun h hK hKV hKall hafter hlev hfresh hsub0 hp
  refine xSubsumes_of_dropSlack ?_ hfix fun it hit hs =>
    mem_of_slack_of_noUnifOk h hsub0 hfix hit hs
  rw [xDropSlack_eq_of_noUnifOk hwf hwfΔ hrun h hK hKV hKall hafter hpre hpreΔ hnodupΔ hcov hlev,
    hkept]

end FrameRun

section InsertSplit

variable [DecidableEq (Sigma α)] {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **An item of the system a `Context` step reaches is an old item, one of its block's, or a
record of the unifier** — and the only thing that takes is that the unifier fixes the old values'
variables, so that every old item comes back unchanged. Both `Context` rules read it, at their own
block. -/
theorem mem_or_block_of_mem_insert {Γ₁ Γ₂ Δ : XSystem S α ι}
    (hμval : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    {it : XItem S α ι} (hit : it ∈ xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo xs μ) :
    it ∈ Γ₁ ++ Γ₂ ∨ it ∈ xSubstFo μ Δ ∨ it ∈ xRecordsFo xs μ := by
  rcases List.mem_append.mp hit with hc | hc
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
    rcases List.mem_append.mp hjt with hd | hd
    · rcases List.mem_append.mp hd with he | he
      · rw [XItem.substFo_eq_self fun p hp =>
          hμval p (Set.mem_biUnion (List.mem_append_left _ he) hp)]
        exact Or.inl (List.mem_append_left _ he)
      · exact Or.inr (Or.inl (List.mem_map.mpr ⟨jt, he, rfl⟩))
    · rw [XItem.substFo_eq_self fun p hp =>
        hμval p (Set.mem_biUnion (List.mem_append_right _ hd) hp)]
      exact Or.inl (List.mem_append_right _ hd)
  · exact Or.inr (Or.inr hc)

end InsertSplit

section Context2Data

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **`Context-2` adds nothing that survives, in the branch where the fifth component has not
dropped.** The unifier then fixes every variable the system has — its support meets the system only
at the values of the rules it reuses, which `nres` pins, the rest of it being the rewrite rule's own
variables, which are fresh — so the step is a pure insertion: the old items are untouched, the
block's values are the reused rules' values on the nose (`lᵢμ = tᵢ`), and the records it appends
carry nothing new. These are the five readings `xQadd_le_of_run` asks of the step. -/
theorem context₂_insert_data {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {rcp : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    (∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) ∧
      (∀ q ∈ d.ls, (fun _ : ι => (q.2).subst μ) = tv q.1 q.2) := by
  -- the support meets the system only where `nres` pins it
  have hμvars : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    by_contra hc
    have hps : p ∈ xs := by
      by_contra hcc
      exact hc (hsupp p hcc)
    obtain ⟨q, hq, hpq⟩ := hxs p hps
    rcases hpq with hv | hv
    · refine hc (hμnres p (Set.mem_iUnion₂.mpr ⟨⟨q.1, tv q.1 q.2⟩, ?_, hv⟩))
      exact List.mem_flatMap.mpr ⟨XItem.know (rcp q.1 q.2) (tv q.1 q.2), hrules q hq,
        by simp [XItem.measVals]⟩
    · exact hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
        (Finset.mem_coe.mp hv) hp
  refine ⟨hμvars, fun q hq => ?_⟩
  -- so the block's normality conditions are the reused rules' values
  have hfixt : Val.isubst (diag μ) (tv q.1 q.2) = tv q.1 q.2 := by
    refine Val.isubst_diag_eq_self fun p hp => hμvars p ?_
    exact mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules q hq) hp)
  have h1 := hunif q hq
  rw [hfixt] at h1
  refine h1.symm.trans ?_
  funext i
  rfl



/-- **And so the step is a pure insertion**: the five readings `xQadd_le_of_run` asks of the step
that opened the phase, at `Context-2`'s block. -/
theorem context₂_readings [Nonempty ι] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    (∀ p ∈ xVars (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}) ∧
      (∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++
        xRecordsFo xs μ) ∧
      (xValVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
        ⊆ xValVars (Γ₁ ++ Γ₂)) ∧
      (∀ (τ : S.Srt) (M₀ : Term S α τ) (t : Val S α ι τ),
        XItem.know M₀ t ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ →
        XItem.know M₀ t ∈ Γ₁ ++ Γ₂) ∧
      (∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        XItem.ded X t ∈ Γ₁ ++ Γ₂) ∧
      ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ∀ q ∈ Val.vars t, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2) := by
  obtain ⟨hμvars, hnorm⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh hμnres
  have hμval : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hμvars p (mem_xVars_of_mem_xValVars hp)
  -- the values the step's own items carry are the reused rules' own
  have htvval : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars (Γ₁ ++ Γ₂) :=
    fun q hq p hp => Set.mem_biUnion (hrules q hq) hp
  have hqval : ∀ q ∈ d.ls, ∀ p ∈ ((q.2).subst μ).varFinset, p ∈ xValVars (Γ₁ ++ Γ₂) := by
    intro q hq p hp
    refine htvval q hq ?_
    rw [← hnorm q hq]
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, Finset.mem_coe.mpr hp⟩
  -- an item of what the step leaves is an old item, a block item, or a record
  have hsplit : ∀ it ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ,
      it ∈ Γ₁ ++ Γ₂ ∨ it ∈ xSubstFo μ (d.block₂ Ys rcp ctx') ∨ it ∈ xRecordsFo xs μ :=
    fun it hit => mem_or_block_of_mem_insert hμval hit
  refine ⟨fun p hp hc => ?_, fun it hit => ?_, fun p hp => ?_, fun τ M₀ t hit => ?_,
    fun τ X t hit hV => ?_, fun τ X t hit hV q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hc
    exact hYnew q (List.mem_append_left _ hq) hp
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, ?_⟩)
    · rcases List.mem_append.mp hit with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ hc
    · exact XItem.substFo_eq_self fun p hp => hμval p (Set.mem_biUnion hit hp)
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    rcases hsplit it hit with hc | hc | hc
    · exact Set.mem_biUnion hc hp'
    · -- a block item: a constraint, a normality condition, or the equation
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · -- `Yⱼ ▷? yⱼμ`, and `yⱼ` is a variable of one of the `lᵢ`
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          obtain ⟨p', hp'ls, y, hy, hyvar⟩ := d.ysVar q hq
          rw [XItem.substFo, XItem.valVars] at hp'
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
          rw [isubst_diag_apply] at hi
          refine hqval p' hp'ls p ?_
          rw [hy, Term.subst_var] at hi
          rw [Term.varFinset_subst, Finset.mem_biUnion]
          exact ⟨⟨q.1, y⟩, hyvar, Finset.mem_coe.mp hi⟩
        · -- `lᵢμ`, which is the reused rule's value
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          rw [XItem.substFo, XItem.valVars] at hp'
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
          rw [isubst_diag_apply] at hi
          exact hqval q hq p (Finset.mem_coe.mp hi)
      · rw [List.mem_singleton] at hd
        subst hd
        simp only [XItem.substFo, XItem.valVars, Set.mem_empty_iff_false] at hp'
    · -- a record of `σ`
      obtain ⟨p', hp'xs, rfl⟩ := List.mem_map.mp hc
      rw [XItem.valVars] at hp'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
      dsimp only at hi
      obtain ⟨q, hq, hpq⟩ := hxs p' hp'xs
      rcases hpq with hv | hv
      · have hfix : μ p'.1 p'.2 = Term.var p'.2 :=
          hμvars p' (mem_xVars_of_mem_xValVars (htvval q hq hv))
        rw [hfix, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hi
        rw [hi]
        exact htvval q hq hv
      · refine hqval q hq p ?_
        rw [Term.varFinset_subst, Finset.mem_biUnion]
        exact ⟨p', Finset.mem_coe.mp hv, Finset.mem_coe.mp hi⟩
  · -- no rule is inserted
    rcases hsplit _ hit with hc | hc | hc
    · exact hc
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
      cases jt <;> simp only [XItem.substFo, XItem.know.injEq, reduceCtorEq] at hje
      obtain ⟨rfl, hM, ht⟩ := hje
      exact absurd hjt (not_know_mem_blockFree d _ _)
    · obtain ⟨p', -, hje⟩ := List.mem_map.mp hc
      exact absurd hje (by simp)
  · -- and the only constraints are the old ones and the block's, whose variables `V` names
    rcases hsplit _ hit with hc | hc | hc
    · exact hc
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
      cases jt <;> simp only [XItem.substFo, XItem.ded.injEq, reduceCtorEq] at hje
      rename_i υ Y u
      obtain ⟨rfl, hY, ht⟩ := hje
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp he
          refine absurd ⟨q, hq, ?_⟩ hV
          have h1 := congrArg XItem.dedVar hqe
          simp only [XItem.dedVar, Option.some.injEq] at h1
          obtain rfl : Y = X := eq_of_heq hY
          exact h1.symm
        · obtain ⟨q, -, hqe⟩ := List.mem_map.mp he
          exact absurd hqe (by simp)
      · rw [List.mem_singleton] at hd
        exact absurd hd (by simp)
    · obtain ⟨p', -, hje⟩ := List.mem_map.mp hc
      exact absurd hje (by simp)
  · -- a constraint of the block asks for a variable of one of the `lᵢ`, read through `μ`
    rcases hsplit _ hit with hc | hc | hc
    · obtain ⟨qy, hqy, hqe⟩ := hV
      refine absurd ?_ (hYnew qy (List.mem_append_left _ hqy))
      rw [← hqe]
      exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hc, rfl⟩)))
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
      cases jt <;> simp only [XItem.substFo, XItem.ded.injEq, reduceCtorEq] at hje
      rename_i υ Y u
      obtain ⟨rfl, hY, hu⟩ := hje
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · obtain ⟨qy, hqy, hqe⟩ := List.mem_map.mp he
          simp only [XItem.ded.injEq] at hqe
          obtain ⟨hs, hYu⟩ := hqe
          subst hs
          obtain ⟨-, hue⟩ := hYu
          obtain rfl : (fun _ : ι => qy.2) = u := eq_of_heq hue
          obtain rfl : Val.isubst (diag μ) (fun _ : ι => qy.2) = t := eq_of_heq hu
          obtain ⟨p', hp'ls, y, hy, hyvar⟩ := d.ysVar qy hqy
          refine ⟨p', hp'ls, ?_⟩
          rw [← hnorm p' hp'ls]
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
          rw [isubst_diag_apply, hy, Term.subst_var] at hi
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [Term.varFinset_subst, Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨⟨qy.1, y⟩, hyvar, Finset.mem_coe.mp hi⟩
        · obtain ⟨qq, -, hqe⟩ := List.mem_map.mp he
          exact absurd hqe (by simp)
      · rw [List.mem_singleton] at hd
        exact absurd hd (by simp)
    · obtain ⟨p', -, hje⟩ := List.mem_map.mp hc
      exact absurd hje (by simp)

/-- **The four readings `Context-1`'s block gives for free.** Everything `context₂_readings` says
holds of `Context-1`'s block too, except at the two readings that mention the rule the step adds:
the values (which need the step's premise on `r`) and the rules themselves (which need the added
rule to be gone again). The other four — that the step's fresh constraint variables are new, that
the old items survive, that a constraint outside them is an old one, and that the new ones ask only
for variables of the reused rules' values — ask nothing of the added rule at all. This is what lets
the **seventh** component close at `Context-1` outright while the sixth waits. -/
theorem context₁_readings_free [Nonempty ι] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {r : Term S α τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    (∀ p ∈ xVars (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}) ∧
      (∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++
        xRecordsFo xs μ) ∧
      (∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        XItem.ded X t ∈ Γ₁ ++ Γ₂) ∧
      ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ∀ q ∈ Val.vars t, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2) := by
  obtain ⟨hμvars, hnorm⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh hμnres
  have hμval : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hμvars p (mem_xVars_of_mem_xValVars hp)
  have htvval : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars (Γ₁ ++ Γ₂) :=
    fun q hq p hp => Set.mem_biUnion (hrules q hq) hp
  have hqval : ∀ q ∈ d.ls, ∀ p ∈ ((q.2).subst μ).varFinset, p ∈ xValVars (Γ₁ ++ Γ₂) := by
    intro q hq p hp
    refine htvval q hq ?_
    rw [← hnorm q hq]
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, Finset.mem_coe.mpr hp⟩
  have hsplit : ∀ it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ,
      it ∈ Γ₁ ++ Γ₂ ∨ it ∈ xSubstFo μ (d.block₁ Ys rcp rcp' r) ∨ it ∈ xRecordsFo xs μ :=
    fun it hit => mem_or_block_of_mem_insert hμval hit
  refine ⟨fun p hp hc => ?_, fun it hit => ?_, fun τ X t hit hV => ?_,
    fun τ X t hit hV q hq => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := hc
    exact hYnew q (List.mem_append_left _ hq) hp
  · refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, ?_⟩)
    · rcases List.mem_append.mp hit with hc | hc
      · exact List.mem_append_left _ (List.mem_append_left _ hc)
      · exact List.mem_append_right _ hc
    · exact XItem.substFo_eq_self fun p hp => hμval p (Set.mem_biUnion hit hp)
  · rcases hsplit _ hit with hc | hc | hc
    · exact hc
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
      cases jt <;> simp only [XItem.substFo, XItem.ded.injEq, reduceCtorEq] at hje
      rename_i υ Y u
      obtain ⟨rfl, hY, ht⟩ := hje
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp he
          refine absurd ⟨q, hq, ?_⟩ hV
          have h1 := congrArg XItem.dedVar hqe
          simp only [XItem.dedVar, Option.some.injEq] at h1
          obtain rfl : Y = X := eq_of_heq hY
          exact h1.symm
        · obtain ⟨q, -, hqe⟩ := List.mem_map.mp he
          exact absurd hqe (by simp)
      · rcases List.mem_cons.mp hd with heq | hd'
        · exact absurd heq (by simp)
        · rw [List.mem_singleton] at hd'
          exact absurd hd' (by simp)
    · obtain ⟨p', -, hje⟩ := List.mem_map.mp hc
      exact absurd hje (by simp)
  · -- a constraint of the block asks for a variable of one of the `lᵢ`, read through `μ`
    rcases hsplit _ hit with hc | hc | hc
    · obtain ⟨qy, hqy, hqe⟩ := hV
      refine absurd ?_ (hYnew qy (List.mem_append_left _ hqy))
      rw [← hqe]
      exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hc, rfl⟩)))
    · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hc
      cases jt <;> simp only [XItem.substFo, XItem.ded.injEq, reduceCtorEq] at hje
      rename_i υ Y u
      obtain ⟨rfl, hY, hu⟩ := hje
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · obtain ⟨qy, hqy, hqe⟩ := List.mem_map.mp he
          simp only [XItem.ded.injEq] at hqe
          obtain ⟨hs, hYu⟩ := hqe
          subst hs
          obtain ⟨-, hue⟩ := hYu
          obtain rfl : (fun _ : ι => qy.2) = u := eq_of_heq hue
          obtain rfl : Val.isubst (diag μ) (fun _ : ι => qy.2) = t := eq_of_heq hu
          obtain ⟨p', hp'ls, y, hy, hyvar⟩ := d.ysVar qy hqy
          refine ⟨p', hp'ls, ?_⟩
          rw [← hnorm p' hp'ls]
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
          rw [isubst_diag_apply, hy, Term.subst_var] at hi
          refine Set.mem_iUnion.mpr ⟨i, ?_⟩
          rw [Term.varFinset_subst, Finset.mem_coe, Finset.mem_biUnion]
          exact ⟨⟨qy.1, y⟩, hyvar, Finset.mem_coe.mp hi⟩
        · obtain ⟨qq, -, hqe⟩ := List.mem_map.mp he
          exact absurd hqe (by simp)
      · rcases List.mem_cons.mp hd with heq | hd'
        · exact absurd heq (by simp)
        · rw [List.mem_singleton] at hd'
          exact absurd hd' (by simp)
    · obtain ⟨p', -, hje⟩ := List.mem_map.mp hc
      exact absurd hje (by simp)

/-- **And the same at `Context-1`'s block**, which differs in one item: the rule the step adds. Its
value is the rule's right-hand side, whose variables the step's own premise puts inside the `lᵢ` —
so it is a system term too — and the one reading that does not come for free is that the rule
itself is not an old rule, which is what the `Discard` phase has to supply.

The fourth reading is the one the `Discard` phase supplies, and it is taken here in the form the
phase's clause (3) yields it (`exists_rules_context₁_of_policy_noUnif`): every rule at the phase's
end is an old rule's recipe under the record, with the old value — the rule the step added being
removed first, where the thesis spends that clause ("par définition des dérivations standard, deux
cas sont donc possibles", procedure.tex:7212–7217). It is passed through, the sixth component
reading it in that form (`xQadd_le_of_run`). -/
theorem context₁_readings [Nonempty ι] {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {r : Term S α τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Δ' : XSystem S α ι} {ρ₀ : Subst S α α}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms) ∨
      r.varFinset = ∅)
    (hknow' : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
      ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀) :
    (∀ p ∈ xVars (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}) ∧
      (∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++
        xRecordsFo xs μ) ∧
      (xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
        ⊆ xValVars (Γ₁ ++ Γ₂)) ∧
      (∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
        ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀) ∧
      (∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        XItem.ded X t ∈ Γ₁ ++ Γ₂) ∧
      ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ →
        (⟨τ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ∀ q ∈ Val.vars t, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2) := by
  obtain ⟨hμvars, hnorm⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh hμnres
  have hμval : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hμvars p (mem_xVars_of_mem_xValVars hp)
  have htvval : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xValVars (Γ₁ ++ Γ₂) :=
    fun q hq p hp => Set.mem_biUnion (hrules q hq) hp
  have hqval : ∀ q ∈ d.ls, ∀ p ∈ ((q.2).subst μ).varFinset, p ∈ xValVars (Γ₁ ++ Γ₂) := by
    intro q hq p hp
    refine htvval q hq ?_
    rw [← hnorm q hq]
    exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, Finset.mem_coe.mpr hp⟩
  -- the rule's right-hand side is a term over the `lᵢ`, so its instance is a system term
  have hrval : ∀ p ∈ (r.subst μ).varFinset, p ∈ xValVars (Γ₁ ++ Γ₂) := by
    intro p hp
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hp
    obtain ⟨z, hz, hp⟩ := hp
    obtain ⟨q, hq, hzq⟩ := Set.mem_iUnion₂.mp (d.varFinset_subset_lsVars hr (Finset.mem_coe.mpr hz))
    refine hqval q hq p ?_
    rw [Term.varFinset_subst, Finset.mem_biUnion]
    exact ⟨z, Finset.mem_coe.mp hzq, hp⟩
  have hsplit : ∀ it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ,
      it ∈ Γ₁ ++ Γ₂ ∨ it ∈ xSubstFo μ (d.block₁ Ys rcp rcp' r) ∨ it ∈ xRecordsFo xs μ :=
    fun it hit => mem_or_block_of_mem_insert hμval hit
  obtain ⟨h1, h2, h5, h6⟩ :=
    context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew hμnres
  refine ⟨h1, h2, fun p hp => ?_, hknow', h5, h6⟩
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    rcases hsplit it hit with hc | hc | hc
    · exact Set.mem_biUnion hc hp'
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hjt with hd | hd
      · rcases List.mem_append.mp hd with he | he
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          obtain ⟨p', hp'ls, y, hy, hyvar⟩ := d.ysVar q hq
          rw [XItem.substFo, XItem.valVars] at hp'
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
          rw [isubst_diag_apply] at hi
          refine hqval p' hp'ls p ?_
          rw [hy, Term.subst_var] at hi
          rw [Term.varFinset_subst, Finset.mem_biUnion]
          exact ⟨⟨q.1, y⟩, hyvar, Finset.mem_coe.mp hi⟩
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
          rw [XItem.substFo, XItem.valVars] at hp'
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
          rw [isubst_diag_apply] at hi
          exact hqval q hq p (Finset.mem_coe.mp hi)
      · -- the rule the step adds, and the equation
        rcases List.mem_cons.mp hd with heq | hd'
        · subst heq
          rw [XItem.substFo, XItem.valVars] at hp'
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
          rw [isubst_diag_apply] at hi
          exact hrval p (Finset.mem_coe.mp hi)
        · rw [List.mem_singleton] at hd'
          subst hd'
          simp only [XItem.substFo, XItem.valVars, Set.mem_empty_iff_false] at hp'
    · obtain ⟨p', hp'xs, rfl⟩ := List.mem_map.mp hc
      rw [XItem.valVars] at hp'
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp'
      dsimp only at hi
      obtain ⟨q, hq, hpq⟩ := hxs p' hp'xs
      rcases hpq with hv | hv
      · have hfix : μ p'.1 p'.2 = Term.var p'.2 :=
          hμvars p' (mem_xVars_of_mem_xValVars (htvval q hq hv))
        rw [hfix, Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff] at hi
        rw [hi]
        exact htvval q hq hv
      · refine hqval q hq p ?_
        rw [Term.varFinset_subst, Finset.mem_biUnion]
        exact ⟨p', Finset.mem_coe.mp hv, Finset.mem_coe.mp hi⟩

/-- **The `hcov` input, from the readings and stratification.** Every variable the constraints of
what the step leaves cover is covered by a constraint *outside* the block: a block constraint asks
for a variable of one of the `lᵢ`, hence of the value of a rule the step reuses, and stratification
covers that value's variables already (`valVars_subset_xCovered_of_xStrat`) — the thesis' "par
stratification de `Σ`, on a `var(t) ⊆ var¹(𝒞)`". -/
theorem hcov_of_readings {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Γ₁ Γ₂ Λ Δ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    {ρ₀ : Subst S α α} {V' : Set (Sigma α)}
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsub0 : ∀ it ∈ Γ₁ ++ Γ₂, it ∈ Λ)
    (hcov6 : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Λ →
      (⟨τ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
      ∀ q ∈ Val.vars t, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2))
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} Λ ρ₀ Δ V') :
    ∀ q ∈ xCovered Δ, ∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Λ ∧
      (⟨τ, X⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} ∧ q ∈ Val.vars t := by
  intro q hq
  obtain ⟨it, hit, hq'⟩ := Set.mem_iUnion₂.mp (hok.cov hq)
  cases it <;> simp only [XItem.covered, Set.mem_empty_iff_false] at hq'
  rename_i υ X t
  by_cases hV : (⟨υ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
  · obtain ⟨p', hp'ls, hqp⟩ := hcov6 υ X t hit hV q hq'
    obtain ⟨jt, hjt, hqj⟩ := Set.mem_iUnion₂.mp
      (valVars_subset_xCovered_of_xStrat hstrat (hrules p' hp'ls) hqp)
    cases jt <;> simp only [XItem.covered, Set.mem_empty_iff_false] at hqj
    rename_i υ' X' t'
    refine ⟨υ', X', t', hsub0 _ hjt, fun hc => ?_, hqj⟩
    obtain ⟨qy, hqy, hqe⟩ := hc
    refine absurd ?_ (hYnew qy (List.mem_append_left _ hqy))
    rw [← hqe]
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hjt, rfl⟩)))
  · exact ⟨υ, X, t, hit, hV, hq'⟩


end Context2Data

section RelateData

variable [DecidableEq (Sigma α)]

/-- **`Relate` adds nothing that survives either**, and here there is nothing to assume: the step
appends a constraint, its equation and its normality condition, all three carrying the value of a
rule the system already has, and it applies no unifier at all. These are the five readings
`xQadd_le_of_run` asks for, at `Relate`'s items. -/
theorem relate_readings {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    (∀ p ∈ xVars Γ, p ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α))) ∧
      (∀ it ∈ Γ, it ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
        XItem.norm t₀]) ∧
      (xValVars (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
        ⊆ xValVars Γ) ∧
      (∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
        XItem.know M t ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
          XItem.norm t₀] → XItem.know M t ∈ Γ) ∧
      (∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ),
        XItem.ded Y t ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
          XItem.norm t₀] → (⟨υ, Y⟩ : Sigma α) ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
        XItem.ded Y t ∈ Γ) ∧
      ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ),
        XItem.ded Y t ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
          XItem.norm t₀] → (⟨υ, Y⟩ : Sigma α) ∈ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
        ∀ q ∈ Val.vars t, q ∈ Val.vars t₀ := by
  have ht₀ : Val.vars t₀ ⊆ xValVars Γ := fun p hp => Set.mem_biUnion hrule hp
  have hsplit : ∀ it ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn (ι := ι) [] (Term.var X₀) M₀,
      XItem.norm t₀], it ∈ Γ ∨ it = XItem.ded X₀ t₀ ∨
      it = XItem.eqn [] (Term.var X₀) M₀ ∨ it = XItem.norm t₀ := by
    intro it hit
    rcases List.mem_append.mp hit with hc | hc
    · exact Or.inl hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact Or.inr (Or.inl rfl)
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · exact Or.inr (Or.inr (Or.inl rfl))
        · rw [List.mem_singleton] at hc''
          exact Or.inr (Or.inr (Or.inr hc''))
  refine ⟨fun p hp hc => ?_, fun it hit => List.mem_append_left _ hit, fun p hp => ?_,
    fun υ M t hit => ?_, fun υ Y t hit hV => ?_, fun υ Y t hit hV q hq => ?_⟩
  · rw [Set.mem_singleton_iff] at hc
    exact hX₀ (hc ▸ hp)
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    rcases hsplit it hit with hc | rfl | rfl | rfl
    · exact Set.mem_biUnion hc hp'
    · exact ht₀ hp'
    · exact absurd hp' (by simp [XItem.valVars])
    · exact ht₀ hp'
  · rcases hsplit _ hit with hc | hc | hc | hc
    · exact hc
    · exact absurd hc (by simp)
    · exact absurd hc (by simp)
    · exact absurd hc (by simp)
  · rcases hsplit _ hit with hc | hc | hc | hc
    · exact hc
    · refine absurd ?_ hV
      have h1 := congrArg XItem.dedVar hc
      simp only [XItem.dedVar, Option.some.injEq] at h1
      rw [h1, Set.mem_singleton_iff]
    · exact absurd hc (by simp)
    · exact absurd hc (by simp)
  · rcases hsplit _ hit with hc | hc | hc | hc
    · rw [Set.mem_singleton_iff] at hV
      exact absurd (hV ▸ mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hc, rfl⟩)))) hX₀
    · simp only [XItem.ded.injEq] at hc
      obtain ⟨hs, hYt⟩ := hc
      subst hs
      obtain ⟨-, hte⟩ := hYt
      obtain rfl : t = t₀ := eq_of_heq hte
      exact hq
    · exact absurd hc (by simp)
    · exact absurd hc (by simp)


/-- **And the variables `Relate`'s own constraint covers are covered already**: it asks for the
value of a rule the system has, and stratification puts that value's variables inside what `𝒞`
covers. This is the `hcov` input of both `xQadd_le_of_run` and `arity_eq_or_xSar_lt_of_run`. -/
theorem hcov_of_relate_readings {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} {Δ : XSystem S α ι} {ρ₀ : Subst S α α} {V' : Set (Sigma α)}
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) (hstrat : XStrat Γ)
    (hok : XNoUnifOk ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α))
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ρ₀ Δ V') :
    ∀ q ∈ xCovered Δ, ∃ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ),
      XItem.ded Y t ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀] ∧
      (⟨υ, Y⟩ : Sigma α) ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) ∧ q ∈ Val.vars t := by
  obtain ⟨-, hsub0, -, -, -, hcov6⟩ := relate_readings hrule hX₀
  intro q hq
  obtain ⟨it, hit, hq'⟩ := Set.mem_iUnion₂.mp (hok.cov hq)
  cases it <;> simp only [XItem.covered, Set.mem_empty_iff_false] at hq'
  rename_i υ Y t
  by_cases hV : (⟨υ, Y⟩ : Sigma α) ∈ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α))
  · obtain ⟨jt, hjt, hqj⟩ := Set.mem_iUnion₂.mp
      (valVars_subset_xCovered_of_xStrat hstrat hrule (hcov6 υ Y t hit hV q hq'))
    cases jt <;> simp only [XItem.covered, Set.mem_empty_iff_false] at hqj
    rename_i υ' Y' t'
    refine ⟨υ', Y', t', hsub0 _ hjt, fun hc => ?_, hqj⟩
    rw [Set.mem_singleton_iff] at hc
    refine absurd ?_ hX₀
    rw [← hc]
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (List.mem_map.mpr ⟨_, hjt, rfl⟩)))
  · exact ⟨υ, Y, t, hit, hV, hq'⟩

/-- **A `Relate` step moves no arity the old system's variables carry**: it appends a constraint,
its equation and its normality condition; none publishes a parameter, and the only constraint is
the fresh `X₀`. -/
theorem dedLevel_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) {p : Sigma α}
    (hp : p ∈ xVars Γ) :
    dedLevel (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) p
      = dedLevel Γ p := by
  have h := dedLevel_insert_block
    (Δ := [XItem.ded X₀ t₀, XItem.eqn (ι := ι) [] (Term.var X₀) M₀, XItem.norm t₀])
    (p := p) ?_ Γ []
  · simpa using h
  · intro jt hjt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
    rcases hjt with rfl | rfl | rfl
    · refine ⟨rfl, fun hc => ?_⟩
      simp only [XItem.dedVar, Option.some.injEq] at hc
      exact hX₀ (hc ▸ hp)
    · exact ⟨rfl, by simp [XItem.dedVar]⟩
    · exact ⟨rfl, by simp [XItem.dedVar]⟩

end RelateData

section KeptStep

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}
  {K : List (Sigma α)}

/-! ## What the step that opens the phase does to what `≥` compares

The endgame compares the system the phase reaches with the one the **step** started from, so the
step's own insertions have to come out of the comparison. In the branch where the fifth component
has not moved the unifier fixes everything the system had (`context₂_insert_data`), so each of the
three rules is a pure insertion of its block, and the block contributes nothing to `xKeptList` —
except `Context-1`'s rule, which the `Discard` the endgame reads then takes away again.
-/

/-- **`Context-2` leaves what `≥` compares alone.** -/
theorem xKeptList_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    xKeptList K (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = xKeptList K (Γ₁ ++ Γ₂) := by
  rw [xKeptList_append, xKeptList_xRecordsFo, List.append_nil, xKeptList_xSubstFo,
    xKeptList_append, xKeptList_append, xKeptList_block₂ hYs, List.append_nil,
    ← xKeptList_append]
  refine xSubstFo_eq_self_of_fix fun p hp => ?_
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  exact hμ p (mem_xVars_of_mem_xValVars (Set.mem_biUnion (xKeptList_subset hit) hp'))

/-- **And `Context-1` leaves it alone but for the rule it derives**, which sits at the block's own
place — the one item the phase's `Discard` then takes away again. -/
theorem xKeptList_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) :
    xKeptList K (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xKeptList K Γ₁ ++
          XItem.substFo μ (XItem.know (d.ctx.subst rcp') (fun _ : ι => r)) :: xKeptList K Γ₂ := by
  have hfix : ∀ A : XSystem S α ι, (∀ it ∈ A, it ∈ Γ₁ ++ Γ₂) →
      List.map (XItem.substFo μ) (xKeptList K A) = xKeptList K A := by
    intro A hA
    refine xSubstFo_eq_self_of_fix fun p hp => ?_
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact hμ p (mem_xVars_of_mem_xValVars
      (Set.mem_biUnion (hA it (xKeptList_subset hit)) hp'))
  rw [xKeptList_append, xKeptList_xRecordsFo, List.append_nil, xKeptList_xSubstFo,
    xKeptList_append, xKeptList_append, xKeptList_block₁ hYs, xSubstFo, List.map_append,
    List.map_append, hfix Γ₁ (fun it hit => List.mem_append_left _ hit),
    hfix Γ₂ fun it hit => List.mem_append_right _ hit]
  simp

/-- **`Context-2`'s equation, in the shape the subsumption consumes.** -/
theorem xKeptList_eq_dropSlack_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hKin : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), p ∈ K) :
    xKeptList K (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = xDropSlack (Γ₁ ++ Γ₂) := by
  rw [xKeptList_context₂ hYs hμ, xKeptList_eq_xDropSlack hKin]

/-- **And `Context-1`'s**, which differs in the one item the `Discard` after it takes away: there
the subsumption is built at that `Discard`'s target, where `xDropSlack` loses exactly this item
(`xDropSlack_append` and `xDropSlack_cons_not_slack` at the rule, `xDropSlack_cons_slack` at the
equation it becomes). -/
theorem xKeptList_eq_dropSlack_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    (hYs : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ K)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hKin₁ : ∀ p ∈ xDedList Γ₁, p ∈ K) (hKin₂ : ∀ p ∈ xDedList Γ₂, p ∈ K) :
    xKeptList K (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xDropSlack Γ₁ ++
          XItem.substFo μ (XItem.know (d.ctx.subst rcp') (fun _ : ι => r)) :: xDropSlack Γ₂ := by
  rw [xKeptList_context₁ hYs hμ, xKeptList_eq_xDropSlack hKin₁, xKeptList_eq_xDropSlack hKin₂]

end KeptStep

section KeptRelate

variable [DecidableEq (Sigma α)] {K : List (Sigma α)}

/-- **And `Relate` leaves it alone too**, its constraint fresh and its two other items slack. -/
theorem xKeptList_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ K) :
    xKeptList K (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      = xKeptList K Γ := by
  rw [xKeptList_append, xKeptList_cons_ded_of_not_mem hX₀,
    xKeptList_cons_slack K (rfl : XItem.isSlack
      (XItem.eqn (ι := ι) [] (Term.var X₀) M₀) = true),
    xKeptList_cons_slack K (rfl : XItem.isSlack (XItem.norm (ι := ι) t₀) = true)]
  simp [xKeptList]

/-- **`Relate`'s equation, in the shape the subsumption consumes.** -/
theorem xKeptList_eq_dropSlack_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ K)
    (hKin : ∀ p ∈ xDedList Γ, p ∈ K) :
    xKeptList K (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      = xDropSlack Γ := by
  rw [xKeptList_relate hX₀, xKeptList_eq_xDropSlack hKin]

end KeptRelate

section Context2Qadd

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **`Context-2`'s sixth component**: `qadd` does not rise across a `Context-2` step, the
pre-resolution phase that follows it and the `Discard`s that close it. This is `lem:term_princ`'s
endgame at `qadd`, in the branch where the fifth component has not dropped — where the unifier
therefore fixes the system's variables and the step is a pure insertion, so that the five readings
`xQadd_le_of_run` asks for are the step's own premises. -/
theorem xQadd_le_context₂ [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ}
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {V' : Set (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hpreΓ : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ++ Γ₂ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ∧
      p ∉ xVars Δ) :
    xQadd R Z C Δ' ≤ xQadd R Z C (Γ₁ ++ Γ₂) := by
  obtain ⟨hfresh, hsub0, hvalΓ, hknow, hded0, hcov6⟩ :=
    context₂_readings d hrules hunif hsupp hxs hqfresh hYnew hμnres
  refine xQadd_le_of_run i₀ hR hsubt hC hwfΓ₁ hwfΔ hrun hok hdis
    (fun τ X t hit hV => hpreΓ τ X t (hded0 τ X t hit hV)) hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) hsep
    hfresh hsub0 hvalΓ (fun τ M t hru => ?_) hded0 hZres hRres
  obtain ⟨M₀, hM₀, hrec⟩ := exists_know_of_noUnifStar hrun (mem_know_of_discardStar hdis hru)
  exact ⟨M₀, hknow τ M₀ t hM₀, hrec⟩

/-- **`Context-1`'s sixth component**: `qadd` does not rise across a `Context-1` step, the
pre-resolution phase that follows it and the `Discard`s that close it. Everything is `Context-2`'s
(`xQadd_le_context₂`) but the rule the step adds, and what is asked of it is the one thing the
thesis spends two pages on: that it is gone from the system the endgame compares with `Σρ`, so that
every rule left is an old one's image (`hknow'`). What that costs is the thesis' clause (3) on
standard derivations, read at the one rule the endgame reads it at
(`exists_rules_context₁_of_policy_noUnif`). -/
theorem xQadd_le_context₁ [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i₀ : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ : S.Srt) → Term S α τ}
    (hC : ∀ τ : S.Srt, (C τ).varFinset = ∅)
    {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {r : Term S α τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {V' : Set (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms) ∨
      r.varFinset = ∅)
    (hknow' : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
      ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀)
    (hpreΓ : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ++ Γ₂ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      ρ₀ Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∧
      p ∉ xVars Δ) :
    xQadd R Z C Δ' ≤ xQadd R Z C (Γ₁ ++ Γ₂) := by
  obtain ⟨hfresh, hsub0, hvalΓ, hknow, hded0, hcov6⟩ :=
    context₁_readings d hrules hunif hsupp hxs hqfresh hYnew hμnres hr hknow'
  exact xQadd_le_of_run i₀ hR hsubt hC hwfΓ₁ hwfΔ hrun hok hdis
    (fun τ X t hit hV => hpreΓ τ X t (hded0 τ X t hit hV)) hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) hsep
    hfresh hsub0 hvalΓ hknow hded0 hZres hRres

/-- **`Relate`'s sixth component**: `qadd` does not rise across a `Relate` step, the pre-resolution
phase that follows it and the `Discard`s that close it — the other half of `lem:term_princ`'s
endgame (procedure.tex:7029–7060), and the one that needs **nothing assumed**: the step adds no
environment rule, so there is no analogue of `Context-1`'s clause (3). -/
theorem xQadd_le_relate [Nonempty ι] [Subsingleton ι] [∀ τ' : S.Srt, Infinite (α τ')]
    (i₀ : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {C : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (C τ').varFinset = ∅)
    {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {V' : Set (Sigma α)}
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) (hstrat : XStrat Γ)
    (hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hwfΓ₁ : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]) ρ₀ Δ)
    (hok : XNoUnifOk ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α))
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hsep : ∀ p ∈ xValVars (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]), p ∉ xDed (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
      p ∉ xVars Δ) :
    xQadd R Z C Δ' ≤ xQadd R Z C Γ := by
  obtain ⟨hfresh, hsub0, hvalΓ, hknow, hded0, hcov6⟩ := relate_readings hrule hX₀
  have hcovΔ := hcov_of_relate_readings hrule hX₀ hstrat hok
  refine xQadd_le_of_run i₀ hR hsubt hC hwfΓ₁ hwfΔ hrun hok hdis
    (fun υ Y t hit hV => hpreΓ υ Y t (hded0 υ Y t hit hV)) hpreΔ hnodupΔ hcovΔ hsep
    hfresh hsub0 hvalΓ (fun υ M t hru => ?_) hded0 hZres hRres
  obtain ⟨M₀, hM₀, hrec⟩ := exists_know_of_noUnifStar hrun (mem_know_of_discardStar hdis hru)
  exact ⟨M₀, hknow υ M₀ t hM₀, hrec⟩

/-- **`Context-2`'s seventh component**: at the end of a `Context-2` step, its pre-resolution phase
and the `Discard`s that close it, either the record keeps the arity of every variable `var*(Σ)`
reads — and is then the invertible well-formed renaming that contradicts the derivation's stopping
condition — or `sar` strictly drops.

Everything `arity_eq_or_xSar_lt_of_run` asks is the step's own premises, three of them shared with
the sixth component (`context₂_readings`) and the fourth being that the step moves no arity the old
system's variables carry (`dedLevel_context₂`): its block publishes no parameter, and the only
constraints it adds are the fresh `Yⱼ`. Unlike the sixth component this needs **no** hypothesis
about the rules, so `Context-1` will come out the same way, `sar` summing arities and never looking
at the rules. -/
theorem arity_eq_or_xSar_lt_context₂ [Nonempty ι] [Subsingleton ι]
    {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {ρ : Ren S α} {V' : Set (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hpreΓ : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ++ Γ₂ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hagree : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    (∀ p ∈ xVarStarFinset (Γ₁ ++ Γ₂),
        dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel (Γ₁ ++ Γ₂) p) ∨
      xSar Δ' < xSar (Γ₁ ++ Γ₂) := by
  obtain ⟨hfresh, hsub0, -, -, hded0, hcov6⟩ :=
    context₂_readings d hrules hunif hsupp hxs hqfresh hYnew hμnres
  exact arity_eq_or_xSar_lt_of_run hwfΓ₁ hwfΔ hok hdis hagree
    (fun τ X t hit hV => hpreΓ τ X t (hded0 τ X t hit hV)) hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) hfresh hsub0 hded0
    fun p hp => le_of_eq
      (dedLevel_context₂ d hYnew (mem_xVars_of_mem_xVarFinset (xVarStarFinset_subset _ hp)))

/-- **`Context-1`'s seventh component, closed outright.** `Context-1` differs from `Context-2` in
the rule it adds, and the seventh component never looks at the rules: `sar` sums the arities of the
constraints' variables, and `𝒞₂ = 𝒞₀ρ` is what bounds those. So the hypothesis the sixth component
cannot shake — that the added rule is gone from the system compared with `Σρ` — does not appear
here, and the four readings `context₁_readings_free` gives for free are all the step has to
supply. -/
theorem arity_eq_or_xSar_lt_context₁ [Nonempty ι] [Subsingleton ι]
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {ρ : Ren S α} {V' : Set (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hμnres : ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hpreΓ : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ₁ ++ Γ₂ →
      ∃ x : α τ, t = fun _ => Term.var x)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hagree : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hpreΔ : ∀ (τ : S.Srt) (Y : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      ∃ y : α τ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (τ : S.Srt) (Y Y' : α τ) (t : Val S α ι τ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hstrat : XStrat (Γ₁ ++ Γ₂)) :
    (∀ p ∈ xVarStarFinset (Γ₁ ++ Γ₂),
        dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel (Γ₁ ++ Γ₂) p) ∨
      xSar Δ' < xSar (Γ₁ ++ Γ₂) := by
  obtain ⟨hfresh, hsub0, hded0, hcov6⟩ :=
    context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew hμnres
  exact arity_eq_or_xSar_lt_of_run hwfΓ₁ hwfΔ hok hdis hagree
    (fun τ X t hit hV => hpreΓ τ X t (hded0 τ X t hit hV)) hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) hfresh hsub0 hded0
    fun p hp => le_of_eq
      (dedLevel_context₁ d hYnew (mem_xVars_of_mem_xVarFinset (xVarStarFinset_subset _ hp)))

/-- **`Relate`'s seventh component, closed outright**: nothing is assumed. The step appends a
constraint, its equation and its normality condition; the constraint's variable is fresh, so no
arity the old system's variables carry moves (`dedLevel_relate`), and the four readings the run
needs are the step's own (`relate_readings`). -/
theorem arity_eq_or_xSar_lt_relate [Nonempty ι] [Subsingleton ι]
    {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    {Δ Δ' : XSystem S α ι} {ρ₀ : Subst S α α} {ρ : Ren S α} {V' : Set (Sigma α)}
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) (hstrat : XStrat Γ)
    (hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hwfΓ₁ : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hwfΔ : XSysWF Δ)
    (hok : XNoUnifOk ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α))
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hagree : ∀ p ∈ xVars (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]), p ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
      ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y') :
    (∀ p ∈ xVarStarFinset Γ, dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel Γ p) ∨
      xSar Δ' < xSar Γ := by
  obtain ⟨hfresh, hsub0, -, -, hded0, -⟩ := relate_readings hrule hX₀
  exact arity_eq_or_xSar_lt_of_run hwfΓ₁ hwfΔ hok hdis hagree
    (fun υ Y t hit hV => hpreΓ υ Y t (hded0 υ Y t hit hV)) hpreΔ hnodupΔ
    (hcov_of_relate_readings hrule hX₀ hstrat hok) hfresh hsub0 hded0
    fun p hp => le_of_eq
      (dedLevel_relate hX₀ (mem_xVars_of_mem_xVarFinset (xVarStarFinset_subset _ hp)))

end Context2Qadd

/-! ## `lem:term_princ`'s `Relate` case, assembled

The case (procedure.tex:6982–7040) is `Σ ⟹_Relate Σ₁ ⟹* Σ'` with the tail made of priority
rules. Its seven components are now all in place: the first five from the step's own bundle and the
tail's (`xTermPreStep_relate`, `xTermPreStep_of_prioStar`), the sixth from `xQadd_le_relate`, and
the seventh from the dichotomy — whose first branch is where the endgame lives. So the case comes
out as the cascade plus one call to the subsumption, and what it concludes is the thesis'
alternative: either the measure drops, or `Σ ≥ Σ₂`, which the derivation's stopping condition
forbids.
-/

section RelateDedList

/-- **The constraints `Relate` leaves**: the ones it was given, and its own at the end. -/
theorem xDedList_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} :
    xDedList (Γ ++ [XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
      XItem.norm t₀]) = xDedList Γ ++ [(⟨τ, X₀⟩ : Sigma α)] := by
  rw [xDedList_append, xDedList_cons_ded, xDedList_cons_of_none rfl,
    xDedList_cons_of_none rfl]
  rfl

end RelateDedList

section RelatePrinc

variable [DecidableEq (Sigma α)]

/-- **And its own comes last in its zone**, vacuously: it comes last in the list. -/
theorem xDedAfter_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} :
    XDedAfter (xDedList Γ) (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) := by
  intro p hp q hq hqK _
  rw [xDedList_relate] at hq ⊢
  obtain rfl : q = (⟨τ, X₀⟩ : Sigma α) := by
    rcases List.mem_append.mp hq with hc | hc
    · exact absurd hc hqK
    · simpa using hc
  exact (List.singleton_sublist.mpr hp).append (List.Sublist.refl _)

/-- **The arity hypothesis the subsumption reads, from the dichotomy's first branch.** The branch is
stated at `var*(Σ)` and at the phase's end; the subsumption wants it at the run's own constraints
and at the run's end, and the two are the same reading — the `Discard` phase moves no arity
(`dedLevel_of_discardStar`) and neither does the `Relate` step (`dedLevel_relate`). -/
theorem lev_of_arity_eq_relate [Kinds S] [Fintype ι] {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} {ρ₀ : Subst S α α} {ρ : Ren S α}
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) (hdis : XDiscardStar Δ Δ')
    (hagree : ∀ p ∈ xVars (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]),
      p ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
      ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (harity : ∀ p ∈ xVarStarFinset Γ,
      dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel Γ p) :
    ∀ p ∈ xDedList Γ, ∀ x : α p.1, ρ₀ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) p := by
  intro p hp x hx
  have hpd : p ∈ xDed Γ := mem_xDedList.mp hp
  have hpΓ : p ∈ xVars Γ :=
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpd))
  have hpV : p ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) := fun hc => hX₀ (by
    rw [← Set.mem_singleton_iff.mp hc]
    exact hpΓ)
  have hag := hagree p (xVars_mono (fun it hit => List.mem_append_left _ hit) hpΓ) hpV
  obtain rfl : x = ρ p.1 p.2 := by
    have he := hx.symm.trans hag
    rwa [Term.var.injEq] at he
  rw [dedLevel_relate hX₀ hpΓ, ← dedLevel_of_discardStar hdis]
  exact harity p (mem_xVarStarFinset_of_mem_xDed hpd)

/-- **`lem:term_princ`'s `Relate` case** (procedure.tex:6982–7040): either the measure drops across
the step and its priority phase, or the system the phase first makes pre-resolved is **subsumed** by
the one the step started from — which the stopping condition of a standard derivation forbids, so
in a standard derivation the measure drops.

The seven components, in order: the first five are the step's own bundle composed with the tail's
(`xTermPreStep_relate`, `xTermPreStep_of_prioStar`), the sixth is `xQadd_le_relate`, and the seventh
is the dichotomy (`arity_eq_or_xSar_lt_relate`), whose first branch feeds the subsumption
(`xSubsumes_of_noUnifOk`) and whose second drops `sar`. The cascade is
`measT_lt_or_eq_of_narr … _of_qadd`. -/
theorem measT_lt_or_subsumes_relate [Kinds S] [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) {R : Rules S α} (hR : R.Finite)
    (hsubt : SubtermProperty R) {Z : (q : Sigma (Hole S α)) → α q.1}
    {Cst : (τ' : S.Srt) → Term S α τ'} (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hresΓ : XPreResolved Γ)
    (hwfΓ₁ : XSysWF (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hstratΓ₁ : XStrat (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hokΓ₁ : XNpsOk (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hphase : XPreStar (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]),
      p ∉ xDed (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉ xVars (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) ∧ p ∉ xVars Δ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i ∨ XSubsumes Γ Δ := by
  have hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΓ.varRhs _ hit
  have hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΔ.varRhs _ hit
  have hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y' :=
    fun _ _ _ _ h h' => eq_of_ded_of_preResolved hresΔ h h'
  -- a constraint of the step's target outside `𝒞₁` is one of the system it started from
  have hded0 : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ),
      XItem.ded Y t ∈ Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀] →
      (⟨υ, Y⟩ : Sigma α) ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
      XItem.ded Y t ∈ Γ := by
    intro υ Y t hit hV
    rcases List.mem_append.mp hit with hc | hc
    · exact hc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with heq | heq | heq
      · refine absurd (Set.mem_singleton_iff.mpr ?_) hV
        injection heq with e₁ e₂
        subst e₁
        obtain rfl := eq_of_heq e₂
        rfl
      · exact absurd heq (by simp)
      · exact absurd heq (by simp)
  -- the branch's data, got once from the fifth component's equality
  have hdata : xNres Δ' = xNres Γ → ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α)
      (V' : Set (Sigma α)), XNoUnifStar (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) ρ₀ Δ ∧
      XNoUnifOk ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]),
        p ∉ ({(⟨τ, X₀⟩ : Sigma α)} : Set (Sigma α)) →
        ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
    intro hr
    have h1 := (xTermPre_relate (R := R) (i := i) X₀ hrule).nres
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    exact exists_noUnif_data i hwfΓ₁ hphase (by omega) hded0 hresΓ
  have hmain : XTermMain R i Γ Δ' :=
    (xTermPreStep_relate i hR X₀ hrule hwf hwfΓ₁ hstrat hX₀).toMain.trans
      (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁
        (hphase.toPrioStar.trans hdis.toPrioStar)).toMain
  refine measT_lt_or_subsumes_of_main (Z := Z) (Cst := Cst) i hmain (fun _ _ _ _ hr => ?_)
    fun _ _ _ _ hr => ?_
  · obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hr
    exact xQadd_le_relate i hR hsubt hC hrule hX₀ hstrat hpreΓ hwfΓ₁ hwfΔ hrun hok hdis hpreΔ
      hnodupΔ hsep hZres hRres
  obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hr
  refine (arity_eq_or_xSar_lt_relate hrule hX₀ hstrat hpreΓ hwfΓ₁ hwfΔ hok hdis hagree hpreΔ
    hnodupΔ).imp_left fun harity => ?_
  refine xSubsumes_of_noUnifOk hwfΓ₁ hwfΔ hrun hok ?_ ?_ ?_ xDedAfter_relate ?_
      hpreΔ hnodupΔ (hcov_of_relate_readings hrule hX₀ hstrat hok)
      (lev_of_arity_eq_relate hX₀ hdis hagree harity) ?_ ?_
      (fun it hit => List.mem_append_left _ hit)
  · rw [xDedList_relate]
    exact List.sublist_append_left _ _
  · intro p hp hc
    exact hX₀ (by
      rw [← Set.mem_singleton_iff.mp hc]
      exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
        (xDed_subset_xBound _ (mem_xDedList.mp hp))))
  · intro p hp hpV
    rw [xDedList_relate] at hp
    rcases List.mem_append.mp hp with hd | hd
    · exact hd
    · exact absurd (Set.mem_singleton_iff.mpr (by simpa using hd)) hpV
  · intro υ Y t hit hV
    rcases List.mem_append.mp hit with hd | hd
    · exact hpreΓ υ Y t hd
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with heq | heq | heq
      · refine absurd (Set.mem_singleton_iff.mpr ?_) hV
        injection heq with e₁ e₂
        subst e₁
        obtain rfl := eq_of_heq e₂
        rfl
      · exact absurd heq (by simp)
      · exact absurd heq (by simp)
  · refine xKeptList_eq_dropSlack_relate (fun hc => hX₀ ?_) fun p hp => hp
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (mem_xDedList.mp hc)))
  · intro p hp hc
    exact hX₀ (by
      rw [← Set.mem_singleton_iff.mp hc]
      exact hp)

end RelatePrinc

/-! ## `lem:term_princ`'s `Context-2` case: the subsumption its first branch builds

The case has the same shape as `Relate`'s, and the only piece that is its own is the subsumption:
the step inserts a block, and what `≥` compares has to come out of the comparison. The block's
constraints are `𝒞₁` here — the set `V` the run's invariant is indexed by — and they are gone from
`Σ₂` by the counting, which is the endgame's list equality at this rule.
-/

section Context2Princ

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **`Context-2`'s subsumption**, in the branch where every arity is kept: the system the phase
first makes pre-resolved is subsumed by the one the step started from. -/
theorem xSubsumes_context₂ [Nonempty ι] [Fintype ι] {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {ρ₀ : Subst S α α} {ρ : Ren S α}
    {V' : Set (Sigma α)}
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsub0 : ∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
    (hcov6 : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ),
      XItem.ded X t ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
      ∀ q ∈ Val.vars t, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2))
    (hded0 : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ),
      XItem.ded Y t ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, Y⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → XItem.ded Y t ∈ Γ₁ ++ Γ₂)
    (hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y)
    (hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y')
    (hagree : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (harity : ∀ p ∈ xVarStarFinset (Γ₁ ++ Γ₂),
      dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel (Γ₁ ++ Γ₂) p) :
    XSubsumes (Γ₁ ++ Γ₂) Δ := by
  -- the tracked constraints are the old system's, and the block's are `𝒞₁`
  have hvars : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), p ∈ xVars (Γ₁ ++ Γ₂) := fun p hp =>
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (mem_xDedList.mp hp)))
  have hfresh : ∀ p ∈ xVars (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} := by
    intro p hp hc
    obtain ⟨q, hq, hqe⟩ := hc
    exact hYnew q (List.mem_append_left _ hq) (by rw [← hqe]; exact hp)
  have hKV : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} :=
    fun p hp => hfresh p (hvars p hp)
  refine xSubsumes_of_noUnifOk hwfΓ₁ hwfΔ hrun hok ?_ hKV ?_
    (xDedAfter_context₂ d hYnew hzone) ?_ hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) ?_ ?_ hfresh hsub0
  · rw [xDedList_context₂, xDedList_append, List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
  · intro p hp hpV
    rw [xDedList_context₂] at hp
    rw [xDedList_append]
    rcases List.mem_append.mp hp with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact List.mem_append_left _ hd
      · obtain ⟨jt, hjt, hdv⟩ := List.mem_filterMap.mp hd
        obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hdv
        exact absurd ⟨q, hq, rfl⟩ hpV
    · exact List.mem_append_right _ hc
  · exact fun υ Y t hit hV => hpreΓ υ Y t (hded0 υ Y t hit hV)
  · -- the arity hypothesis, read at the run's own constraints and the run's end
    intro p hp x hx
    have hpΓ : p ∈ xVars (Γ₁ ++ Γ₂) := hvars p hp
    have hag := hagree p (xVars_mono hsub0 hpΓ) (hfresh p hpΓ)
    obtain rfl : x = ρ p.1 p.2 := by
      have he := hx.symm.trans hag
      rwa [Term.var.injEq] at he
    rw [dedLevel_context₂ d hYnew hpΓ, ← dedLevel_of_discardStar hdis]
    exact harity p (mem_xVarStarFinset_of_mem_xDed (mem_xDedList.mp hp))
  · refine xKeptList_eq_dropSlack_context₂ (fun q hq hc => ?_) hμ fun p hp => hp
    exact hYnew q (List.mem_append_left _ hq) (hvars _ hc)

/-- **`Context-2`'s case of `lem:term_princ` with the step's rule taken from the closure.** The
measure, the reservations and the finiteness all stay at `ℛ`; only the rule the step fired at moves.
-/
theorem measT_lt_or_subsumes_context₂_renClosureInj [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ∧ p ∉ xVars Δ)
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i ∨ XSubsumes (Γ₁ ++ Γ₂) Δ := by
  have hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΓ.varRhs _ hit
  have hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΔ.varRhs _ hit
  have hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y' :=
    fun _ _ _ _ h h' => eq_of_ded_of_preResolved hresΔ h h'
  have hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂) := fun q hq hc =>
    hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  -- the step's and the tail's bundles, so that the step's own fourth-component equality can be
  -- read off the phase's — which is what the convention the fifth component rests on is behind
  have hstepb := xTermMain_context₂_renClosureInj
      i hR d hproper hRmem hwf hwfΓ₁ hstrat hYnewDed hnorm
    hqfresh hsuppl hrules hunif
  have htailb := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁
    (hphase.toPrioStar.trans hdis.toPrioStar)).toMain
  have himg : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2 := by
    intro hn hm hr
    have h1 := hstepb.narr
    have h2 := htailb.narr
    have h3 := hstepb.nmatch (by omega)
    have h4 := htailb.nmatch (by omega)
    have hnarrstep : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
        = xNarr R (Γ₁ ++ Γ₂) i := by omega
    rcases hsuppl (exists_matcher_context₂_renClosureInj
        i hR d hproper hRmem hnorm hrules hunif hnarrstep
        (by omega)) with hs | hlt
    · exact himg_of_supp_lsVars d i hs hqfresh hrules hunif
    · -- the step dropping the fifth component is the other branch of the unifier's dichotomy, and
      -- the phase cannot raise it back: so this branch is empty here
      exfalso
      have h5 := xNres_le_of_preStar i hphase
      have h6 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
      omega
  -- in the branch where the fifth component has not moved, the step's unifier fixes every variable
  -- the system's own values mention: this is where the `hμnres` reading comes from, and it is
  -- what the step's five readings take as their input
  have hμnres : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro hn hm hr p hp
    have h1 := xNres_le_context₂ (Ys := Ys) (rcp := rcp) (ctx' := ctx') (xs := xs)
      d (himg hn hm hr) hrules hunif
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    exact fix_of_xNres_le_context₂ (Ys := Ys) (ctx' := ctx') (xs := xs) d (himg hn hm hr) hrules
      hunif (by omega) hp
  -- the branch's data, got once from the fifth component's equality
  have hdata : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α)
      (V' : Set (Sigma α)), XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ ∧
      XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
    intro hn hm hr
    have h1 := xNres_le_context₂ (Ys := Ys) (rcp := rcp) (ctx' := ctx') (xs := xs)
      d (himg hn hm hr) hrules hunif
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    obtain ⟨-, -, -, -, hded0, -⟩ :=
      context₂_readings d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hm hr)
    exact exists_noUnif_data i hwfΓ₁ hphase (by omega) hded0 hresΓ
  refine measT_lt_or_subsumes_of_main (Z := Z) (Cst := Cst) i (hstepb.trans htailb)
    (fun hn _ _ hm hr => ?_) fun hn _ _ hm hr => ?_
  · obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hm hr
    exact xQadd_le_context₂ i hR hsubt hC d hrules hunif hsupp hxs hqfresh hYnew
      (hμnres hn hm hr) hpreΓ hwfΓ₁ hwfΔ hrun hok hdis hpreΔ hnodupΔ hstrat hsep hZres hRres
  obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hm hr
  obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh (hμnres hn hm hr)
  obtain ⟨-, hsub0, -, -, hded0, hcov6⟩ :=
    context₂_readings d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hm hr)
  exact (arity_eq_or_xSar_lt_context₂ d hrules hunif hsupp hxs hqfresh hYnew
    (hμnres hn hm hr) hpreΓ
    hwfΓ₁ hwfΔ hok hdis hagree hpreΔ hnodupΔ hstrat).imp_left fun harity =>
    xSubsumes_context₂ d hwfΓ₁ hwfΔ hrun hok hdis hYnew hzone hμ hstrat hrules
      hsub0 hcov6 hded0 hpreΓ hpreΔ hnodupΔ hagree harity


/-- **`lem:term_princ`'s `Context-2` case** (procedure.tex:7346–7352, "similaire" to `Context-1`'s):
either the measure drops across the step and its priority phase, or the system the phase first makes
pre-resolved is subsumed by the one the step started from, which a standard derivation's stopping
condition forbids.

The four arguments the shared skeleton asks for: the five main components (`xTermMain_context₂`
composed with the tail's bundle), the sixth (`xQadd_le_context₂`, whose condition on the added rule
is vacuous here), the seventh's dichotomy (`arity_eq_or_xSar_lt_context₂`), and the subsumption its
first branch builds (`xSubsumes_context₂`). The step's own readings — that the unifier fixes
everything the system had, and what its block contributes — are read off its premises by
`context₂_insert_data` and `context₂_readings`, so they are not hypotheses here. -/
theorem measT_lt_or_subsumes_context₂ [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ∧ p ∉ xVars Δ)
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i ∨ XSubsumes (Γ₁ ++ Γ₂) Δ := by
  have hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΓ.varRhs _ hit
  have hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      ∃ y : α υ, t = fun _ => Term.var y := fun _ _ _ hit => hresΔ.varRhs _ hit
  have hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (t : Val S α ι υ), XItem.ded Y t ∈ Δ →
      XItem.ded Y' t ∈ Δ → Y = Y' :=
    fun _ _ _ _ h h' => eq_of_ded_of_preResolved hresΔ h h'
  have hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂) := fun q hq hc =>
    hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  -- the step's and the tail's bundles, so that the step's own fourth-component equality can be
  -- read off the phase's — which is what the convention the fifth component rests on is behind
  have hstepb := xTermMain_context₂ i hR d hproper hRmem hwf hwfΓ₁ hstrat hYnewDed hnorm
    hqfresh hsuppl hrules hunif
  have htailb := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁
    (hphase.toPrioStar.trans hdis.toPrioStar)).toMain
  have himg : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2 := by
    intro hn hm hr
    have h1 := hstepb.narr
    have h2 := htailb.narr
    have h3 := hstepb.nmatch (by omega)
    have h4 := htailb.nmatch (by omega)
    have hnarrstep : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
        = xNarr R (Γ₁ ++ Γ₂) i := by omega
    rcases hsuppl (exists_matcher_context₂ i hR d hproper hRmem hnorm hrules hunif hnarrstep
        (by omega)) with hs | hlt
    · exact himg_of_supp_lsVars d i hs hqfresh hrules hunif
    · -- the step dropping the fifth component is the other branch of the unifier's dichotomy, and
      -- the phase cannot raise it back: so this branch is empty here
      exfalso
      have h5 := xNres_le_of_preStar i hphase
      have h6 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
      omega
  -- in the branch where the fifth component has not moved, the step's unifier fixes every variable
  -- the system's own values mention: this is where the `hμnres` reading comes from, and it is
  -- what the step's five readings take as their input
  have hμnres : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro hn hm hr p hp
    have h1 := xNres_le_context₂ (Ys := Ys) (rcp := rcp) (ctx' := ctx') (xs := xs)
      d (himg hn hm hr) hrules hunif
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    exact fix_of_xNres_le_context₂ (Ys := Ys) (ctx' := ctx') (xs := xs) d (himg hn hm hr) hrules
      hunif (by omega) hp
  -- the branch's data, got once from the fifth component's equality
  have hdata : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α)
      (V' : Set (Sigma α)), XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ ∧
      XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
    intro hn hm hr
    have h1 := xNres_le_context₂ (Ys := Ys) (rcp := rcp) (ctx' := ctx') (xs := xs)
      d (himg hn hm hr) hrules hunif
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    obtain ⟨-, -, -, -, hded0, -⟩ :=
      context₂_readings d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hm hr)
    exact exists_noUnif_data i hwfΓ₁ hphase (by omega) hded0 hresΓ
  refine measT_lt_or_subsumes_of_main (Z := Z) (Cst := Cst) i (hstepb.trans htailb)
    (fun hn _ _ hm hr => ?_) fun hn _ _ hm hr => ?_
  · obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hm hr
    exact xQadd_le_context₂ i hR hsubt hC d hrules hunif hsupp hxs hqfresh hYnew
      (hμnres hn hm hr) hpreΓ hwfΓ₁ hwfΔ hrun hok hdis hpreΔ hnodupΔ hstrat hsep hZres hRres
  obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hm hr
  obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh (hμnres hn hm hr)
  obtain ⟨-, hsub0, -, -, hded0, hcov6⟩ :=
    context₂_readings d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hm hr)
  exact (arity_eq_or_xSar_lt_context₂ d hrules hunif hsupp hxs hqfresh hYnew
    (hμnres hn hm hr) hpreΓ
    hwfΓ₁ hwfΔ hok hdis hagree hpreΔ hnodupΔ hstrat).imp_left fun harity =>
    xSubsumes_context₂ d hwfΓ₁ hwfΔ hrun hok hdis hYnew hzone hμ hstrat hrules
      hsub0 hcov6 hded0 hpreΓ hpreΔ hnodupΔ hagree harity

end Context2Princ

/-! ## `lem:subst_phiN`'s second half along a phase

`Context-1`'s fourth component needs the rules of `Φ'^{𝒩'}` pulled back to rules of `Φ^𝒩`, and the
thesis gets that from the **first** component alone: "comme nous avons supposé
`narr(Σ₂)=narr(Σ₁)=narr(Σ)`, on a `(Φσ₂)^{𝒩₂} ⊆ (Φ₂)^{𝒩₂} ⊆ (Φ^𝒩)σ₂`" (procedure.tex:7240–7251).
What the development had instead was a pullback along the *unification-free* run, which is a cleaner
statement but needs the **fifth** component's equality — and the cascade reads the fourth before the
fifth.

So here is the pullback the thesis uses: along one pre-resolution step, and then along a whole
priority phase, conditional on the first component only. A step carries two substitutions — its
record, which moves the recipes, and its unifier, which moves the values — and both compose along
the run, which is why they are produced as data rather than quantified inside.
-/

section RulePull

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A `Discard` step creates no rule either**, and moves neither recipe nor value: it removes one
rule and records an equation, and `𝒩` is untouched. -/
theorem exists_xRule_of_discardStep {Γ Δ : XSystem S α ι} (hstep : XDiscardStep Γ Δ)
    (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ) (hr : XRule Δ M t)
    (hnb : XNormBased R Δ t) : XRule Γ M t ∧ XNormBased R Γ t :=
  ⟨mem_know_of_discardStar ((XDiscardStar.refl Γ).tail hstep) hr,
    (xNormBased_congr (xNormVals_of_discardStep hstep)).mp hnb⟩

section RulePullRun

variable [Subsingleton ι]

/-- **A pre-resolution step creates no rule of `Φ^𝒩`**: every rule of the system it reaches whose
value is a node of `𝒩` is a rule of the system it started from — recipe read through the step's
record, value through its unifier — and the value is a node of `𝒩` there too.

`Coalesce` and `Imitate` apply no unifier at all, so for them the value is unmoved and `𝒩` is the
same set; `Project` is the case with content, and it is exactly `lem:subst_phiN`'s second half,
whose hypothesis is that the first component has not moved. What makes the narrowable terms of the
new system the narrowed ones is §4.1's convention on the unifier (`XMguClosed`), which enters as
`hcl`. -/
theorem exists_xRule_of_xStep (i : ι) {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ))
    (heq : xNarr R Δ i = xNarr R Γ i) :
    ∃ ρ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      XRule Δ M t → XNormBased R Δ t →
      ∃ (M₀ : Term S α υ) (t₀ : Val S α ι υ), XRule Γ M₀ t₀ ∧ XNormBased R Γ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag ν) t₀ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine ⟨oneSubst X₂ (Term.var X₁), Term.idSubst, fun υ M v hr hnb => ?_⟩
    obtain ⟨M₀, hr₀, rfl⟩ := exists_know_of_noUnifStep (.coalesce hne) hr
    exact ⟨M₀, v, hr₀, (xNormBased_congr (xNormVals_of_noUnifStep (.coalesce hne))).mp hnb,
      rfl, (isubst_diag_id v).symm⟩
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine ⟨oneSubst X (Term.app f hf fun k => Term.var (Xs k)), Term.idSubst,
      fun υ M v hr hnb => ?_⟩
    obtain ⟨M₀, hr₀, rfl⟩ :=
      exists_know_of_noUnifStep (.imitate hf hpub Xs ts hXs hXsnd) hr
    exact ⟨M₀, v, hr₀,
      (xNormBased_congr (xNormVals_of_noUnifStep (.imitate hf hpub Xs ts hXs hXsnd))).mp hnb,
      rfl, (isubst_diag_id v).symm⟩
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
      hxsfresh hμimg hμvars hmgu =>
    refine ⟨oneSubst X M, μ, fun υ M' v hr hnb => ?_⟩
    rcases List.mem_append.mp hr with hc | hc
    · obtain ⟨v₀, hr₀, rfl⟩ := mem_know_of_mem_xSubstFo hc
      obtain ⟨M₀, hr₁, rfl⟩ := mem_know_of_mem_xSubstSo hr₀
      have hmem : XItem.know M₀ v₀ ∈
          Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun k => ts k j) :: Γ₂ := by
        rcases List.mem_append.mp hr₁ with hd | hd
        · exact List.mem_append_left _ hd
        · rcases List.mem_cons.mp hd with heqd | hd'
          · exact absurd heqd (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hd')
      refine ⟨M₀, v₀, hmem, ?_, rfl, rfl⟩
      refine xNormBased_of_substFo_of_xNarr_eq i
        (xNarrSet_subset_project (xMguClosed_of_project hrule hmgu)) heq ?_ hnb
      exact mem_xSt_of_mem_measVals hmem
        (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
    · obtain ⟨p, -, hp⟩ := List.mem_map.mp hc
      exact absurd hp (by simp)

/-- **And so does a whole priority phase**: every rule of `Φ'^{𝒩'}` at its end is a rule of `Φ^𝒩`,
its recipe read through the phase's composite record and its value through the phase's composite
unifier. This is the form the thesis uses (procedure.tex:7240–7251), conditional on the **first**
component alone — which is what lets `Context-1`'s fourth component be read before the fifth. -/
theorem exists_xRule_of_prioStar (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hok : XNpsOk Γ)
    (hrun : XPrioStar Γ Δ) (heq : xNarr R Δ i = xNarr R Γ i) :
    ∃ ρ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ),
      XRule Δ M t → XNormBased R Δ t →
      ∃ (M₀ : Term S α υ) (t₀ : Val S α ι υ), XRule Γ M₀ t₀ ∧ XNormBased R Γ t₀ ∧
        M = M₀.subst ρ ∧ t = Val.isubst (diag ν) t₀ := by
  have : Finite ι := Finite.of_subsingleton
  revert heq
  induction hrun with
  | refl =>
    exact fun _ => ⟨Term.idSubst, Term.idSubst, fun υ M t hr hnb =>
      ⟨M, t, hr, hnb, (Term.subst_id M).symm, (isubst_diag_id t).symm⟩⟩
  | @tail Θ Λ hrun hstep ih =>
    intro heq
    -- the first component never rises, so it has not moved at either end of the split
    have h1 := (xTermPreStep_of_prioStar i hR hwf hstrat hok hrun).pre.narr
    have h2 := (xTermPreStep_of_prioStep i hR (xSysWF_of_prioStar hwf hrun)
      (xStrat_of_prioStar hwf hstrat hrun) (xNpsOk_of_prioStar hok hrun)
      hstep).pre.narr
    obtain ⟨ρ₀, ν₀, hpull⟩ := ih (by omega)
    cases hstep with
    | pre hs =>
      obtain ⟨ρ₁, ν₁, hstp⟩ :=
        exists_xRule_of_xStep (R := R) i hs (by omega)
      refine ⟨compSo ρ₀ ρ₁, compSo ν₀ ν₁, fun υ M t hr hnb => ?_⟩
      obtain ⟨M₁, t₁, hr₁, hnb₁, rfl, rfl⟩ := hstp υ M t hr hnb
      obtain ⟨M₀, t₀, hr₀, hnb₀, rfl, rfl⟩ := hpull υ M₁ t₁ hr₁ hnb₁
      exact ⟨M₀, t₀, hr₀, hnb₀, (Term.subst_compSo M₀).symm, (isubst_diag_compSo t₀).symm⟩
    | discard hded hN hprec =>
      refine ⟨ρ₀, ν₀, fun υ M t hr hnb => ?_⟩
      obtain ⟨hr₁, hnb₁⟩ := exists_xRule_of_discardStep (.mk hded hN hprec) υ M t hr hnb
      exact hpull υ M t hr₁ hnb₁

/-- **A pre-resolution step maps the frame list**: the parameters, the rules and the equality and
disequality constraints are the old ones, their recipes substituted by the step's record and their
values by its unifier — the constraints and records the step inserts and deletes are not frame
items — and, the first component not having moved, a rule's value norm-based after the step was
norm-based before (`xNormBased_of_substFo_of_xNarr_eq`, `lem:subst_phiN`'s second half). -/
theorem xFrameList_of_xStep (i : ι) {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ))
    (heq : xNarr R Δ i = xNarr R Γ i) :
    ∃ ρ ν : Subst S α α, xFrameList Δ = xSubstFo ν (xSubstSo ρ (xFrameList Γ)) ∧
      ∀ (υ : S.Srt) (M₀ : Term S α υ) (v₀ : Val S α ι υ), XItem.know M₀ v₀ ∈ Γ →
        XNormBased R Δ (Val.isubst (diag ν) v₀) → XNormBased R Γ v₀ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    refine ⟨oneSubst X₂ (Term.var X₁), Term.idSubst, ?_, fun υ M₀ v₀ _ hnb => ?_⟩
    · rw [xSubstFo_id]
      exact xFrameList_of_noUnifStep (.coalesce hne)
    · rw [isubst_diag_id] at hnb
      exact (xNormBased_congr (xNormVals_of_noUnifStep (.coalesce hne))).mp hnb
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine ⟨oneSubst X (Term.app f hf fun k => Term.var (Xs k)), Term.idSubst, ?_,
      fun υ M₀ v₀ _ hnb => ?_⟩
    · rw [xSubstFo_id]
      exact xFrameList_of_noUnifStep (.imitate hf hpub Xs ts hXs hXsnd)
    · rw [isubst_diag_id] at hnb
      exact (xNormBased_congr
        (xNormVals_of_noUnifStep (.imitate hf hpub Xs ts hXs hXsnd))).mp hnb
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
      hxsfresh hμimg hμvars hmgu =>
    refine ⟨oneSubst X M, μ, ?_, fun υ M₀ v₀ hmem hnb => ?_⟩
    · rw [xFrameList_append, xFrameList_xRecordsFo, List.append_nil, xFrameList_xSubstFo,
        xFrameList_xSubstSo]
      congr 2
      simp only [xFrameList_append,
        xFrameList_cons_slack (rfl : XItem.isSlack (XItem.solSo X M) = true), xFrameList_cons_ded]
    · refine xNormBased_of_substFo_of_xNarr_eq i
        (xNarrSet_subset_project (xMguClosed_of_project hrule hmgu)) heq ?_ hnb
      exact mem_xSt_of_mem_measVals hmem
        (by rw [XItem.measVals]; exact List.mem_singleton_self _) i

/-- **And so does a whole pre-resolution run**, through its composite record and unifier, the first
component not having moved across it. -/
theorem xFrameList_of_preStar (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ)
    (hstrat : XStrat Γ) (hok : XNpsOk Γ) (hrun : XPreStar Γ Δ)
    (heq : xNarr R Δ i = xNarr R Γ i) :
    ∃ ρ ν : Subst S α α, xFrameList Δ = xSubstFo ν (xSubstSo ρ (xFrameList Γ)) ∧
      ∀ (υ : S.Srt) (M₀ : Term S α υ) (v₀ : Val S α ι υ), XItem.know M₀ v₀ ∈ Γ →
        XNormBased R Δ (Val.isubst (diag ν) v₀) → XNormBased R Γ v₀ := by
  have : Finite ι := Finite.of_subsingleton
  revert heq
  induction hrun with
  | refl =>
    exact fun _ => ⟨Term.idSubst, Term.idSubst, by rw [xSubstSo_id, xSubstFo_id],
      fun υ M₀ v₀ _ hnb => by rwa [isubst_diag_id] at hnb⟩
  | @tail Θ Λ hrun hstep ih =>
    intro heq
    have h1 : xNarr R Θ i ≤ xNarr R Γ i :=
      (xTermPreStep_of_prioStar i hR hwf hstrat hok hrun.toPrioStar).pre.narr
    have h2 : xNarr R Λ i ≤ xNarr R Θ i :=
      (xTermPreStep_of_prioStep i hR (xSysWF_of_prioStar hwf hrun.toPrioStar)
        (xStrat_of_prioStar hwf hstrat hrun.toPrioStar) (xNpsOk_of_prioStar hok hrun.toPrioStar)
        (.pre hstep)).pre.narr
    obtain ⟨ρ₀, ν₀, hfr₀, hnb₀⟩ := ih (by omega)
    obtain ⟨ρ₁, ν₁, hfr₁, hnb₁⟩ := xFrameList_of_xStep (R := R) i hstep (by omega)
    refine ⟨compSo ρ₀ ρ₁, compSo ν₀ ν₁, ?_, fun υ M₀ v₀ hmem hnb => ?_⟩
    · rw [hfr₁, hfr₀, xSubstSo_xSubstFo, xSubstFo_xSubstFo, xSubstSo_xSubstSo]
    · rw [isubst_diag_compSo] at hnb
      refine hnb₀ υ M₀ v₀ hmem (hnb₁ υ (M₀.subst ρ₀) (Val.isubst (diag ν₀) v₀) ?_ hnb)
      refine xFrameList_subset ?_
      rw [hfr₀]
      exact List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨_, mem_xFrameList_of_know hmem, rfl⟩, rfl⟩

end RulePullRun

end RulePull

/-! ## The rule a `Context-1` step inserts, found again at the phase's end

The block a `Context-1` step inserts holds one frame item, the rule it adds; the pre-resolution
rules create and remove constraints and records only, so the frame list of the pre-resolved system
the phase reaches is the frame list of the step's target substituted (`xFrameList_of_preStar`), and
the rule stands where the block was: after as many frame items as the cut had. That position is
what the search computes, what clause (3) of the thesis' standard derivations orders the `Discard`
run by (`XPolicyRun`), and what pins the rule in **every** pre-run — a unification-free one or not.
With the rule discardable there and discarded first, every rule the phase ends with is the image of
a rule the step started from, which is what the fourth and sixth components spend of the thesis'
"`(M'σ₂ ▷ rσ₂) ∈ Φσ₂`, ou bien la règle est éliminée par `Discard` à la prochaine transition"
(procedure.tex:7212–7217).
-/

section FramePos

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **The frame list of a `Context-1` step's target**: the source's frame items on either side of
the block, substituted by the unifier, and the block's one rule between them. -/
theorem xFrameList_context₁ {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} :
    xFrameList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xSubstFo μ (xFrameList Γ₁) ++
        XItem.know (d.ctx.subst rcp') (Val.isubst (diag μ) (fun _ : ι => r)) ::
          xSubstFo μ (xFrameList Γ₂) := by
  have hcons : xFrameList (d.constraints (ι := ι) Ys) = [] := by
    refine xFrameList_eq_nil fun it hit => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    exact Or.inr rfl
  have hnorms : xFrameList (d.norms (ι := ι)) = [] := by
    refine xFrameList_eq_nil fun it hit => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
    exact Or.inl rfl
  rw [xFrameList_append, xFrameList_xRecordsFo, List.append_nil, xFrameList_xSubstFo,
    xFrameList_append, xFrameList_append, Decomp.block₁, xFrameList_append, xFrameList_append,
    hcons, hnorms, xFrameList_cons_frame rfl, xFrameList_cons_slack rfl]
  simp only [xFrameList, List.filter_nil, List.append_nil, List.nil_append, List.append_assoc,
    List.singleton_append, xSubstFo, List.map_append, List.map_cons, XItem.substFo]

/-- **The inserted rule stands where the block was, whatever the pre-run substituted**: the
pre-resolved system the phase reaches is cut at its image after as many frame items as the cut the
step was made at, the rest being the images of the source's frame items; and a rule's value
norm-based there was norm-based at the step's target. -/
theorem exists_cut_frame_context₁ [Subsingleton ι] (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ Δ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (heq : xNarr R Δ i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i) :
    ∃ (ρ ν : Subst S α α) (Λ₁ Λ₂ : XSystem S α ι),
      Δ = Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂ ∧
      (xFrameList Λ₁).length = (xFrameList Γ₁).length ∧
      xFrameList (Λ₁ ++ Λ₂) = xSubstFo ν (xSubstSo ρ (xSubstFo μ (xFrameList (Γ₁ ++ Γ₂)))) ∧
      ∀ (υ : S.Srt) (M₀ : Term S α υ) (v₀ : Val S α ι υ),
        XItem.know M₀ v₀ ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ →
        XNormBased R Δ (Val.isubst (diag ν) v₀) →
        XNormBased R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) v₀ := by
  obtain ⟨ρ, ν, hfr, hnb⟩ :=
    xFrameList_of_preStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hphase heq
  rw [xFrameList_context₁] at hfr
  have hfr' : xFrameList Δ = xSubstFo ν (xSubstSo ρ (xSubstFo μ (xFrameList Γ₁))) ++
      XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) ::
      xSubstFo ν (xSubstSo ρ (xSubstFo μ (xFrameList Γ₂))) := by
    rw [hfr]
    simp only [xSubstSo, xSubstFo, List.map_append, List.map_cons, XItem.substSo, XItem.substFo]
  obtain ⟨Λ₁, Λ₂, hΔ, hΛ₁, hΛ₂⟩ := exists_cut_of_frameList_eq rfl hfr'
  refine ⟨ρ, ν, Λ₁, Λ₂, hΔ, ?_, ?_, hnb⟩
  · rw [hΛ₁]
    simp only [xSubstFo, xSubstSo, List.length_map]
  · rw [xFrameList_append, hΛ₁, hΛ₂]
    simp only [xFrameList_append, xSubstFo, xSubstSo, List.map_append]

/-- **Every rule the phase ends with is the image of a rule the step started from**, once the
`Discard` run respects clause (3) at the block's cut and the rule standing there — the inserted
one, by `exists_cut_frame_context₁` — can be discarded: the run removes it first, a `Discard` run
removes rules only, and what is left of the frame are the source's items substituted. The value's
norm-basedness pulls back to the step's target along the run, the first component unmoved. -/
theorem exists_rules_context₁_of_policy [Subsingleton ι] (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (heq : xNarr R Δ i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N) :
    ∃ ρ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
      XItem.know M v ∈ Δ' →
      ∃ (M₀ : Term S α υ) (v₀ : Val S α ι υ), XItem.know M₀ v₀ ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ ∧
        v = Val.isubst (diag ν) (Val.isubst (diag μ) v₀) ∧
        (XNormBased R Δ' v →
          XNormBased R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
            (Val.isubst (diag μ) v₀)) := by
  obtain ⟨ρ, ν, Λ₁, Λ₂, hΔ, hlen, hfr, hnb⟩ :=
    exists_cut_frame_context₁ i hR d hwfΓ₁ hstratΓ₁ hokΓ₁ hphase heq
  have hnv : ∀ y : α τ₀, (d.ctx.subst rcp').subst ρ ≠ Term.var y :=
    Term.subst_ne_var_of_ne_var (Term.subst_ne_var_of_ne_var hproper)
  obtain ⟨N, hN⟩ := hdisc Λ₁ Λ₂ τ₀ _ _ hΔ hlen
  obtain ⟨N', -, hrun'⟩ := hpol.2 Λ₁ Λ₂ τ₀ _ _ hΔ hlen hnv ⟨N, hN⟩
  refine ⟨ρ, ν, fun υ M v hmem => ?_⟩
  have hmem₂ : XItem.know M v ∈ Λ₁ ++ Λ₂ := by
    have hmem₁ := mem_know_of_discardStar hrun' hmem
    simp only [List.mem_append, List.mem_cons] at hmem₁ ⊢
    rcases hmem₁ with h | h | h
    · exact Or.inl h
    · exact absurd h (by simp)
    · exact Or.inr h
  have hmem₃ := mem_xFrameList_of_know hmem₂
  rw [hfr] at hmem₃
  simp only [xSubstFo, xSubstSo, List.map_map, List.mem_map, Function.comp] at hmem₃
  obtain ⟨it₃, hit₃, hit⟩ := hmem₃
  cases it₃ with
  | know M₀ v₀ =>
    simp only [XItem.substFo, XItem.substSo, XItem.know.injEq] at hit
    obtain ⟨rfl, hM, hv⟩ := hit
    obtain rfl := eq_of_heq hM
    obtain rfl := eq_of_heq hv
    have hold : XItem.know M₀ v₀ ∈ Γ₁ ++ Γ₂ := xFrameList_subset hit₃
    refine ⟨M₀, v₀, hold, rfl, rfl, fun hnb' => ?_⟩
    refine hnb _ M₀ (Val.isubst (diag μ) v₀) ?_
      ((xNormBased_congr (xNormVals_of_discardStar hpol.1)).mp hnb')
    refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.know M₀ v₀, ?_, rfl⟩)
    rcases List.mem_append.mp hold with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  | _ => simp [XItem.substFo, XItem.substSo] at hit

/-- **The same along a unification-free run**, whose record is the one substitution and whose
values do not move: every rule the phase ends with is an old rule's image under the record, its
value the old value under the step's unifier. This is what the sixth component and the size clause
read, where the phase is known to unify nothing. -/
theorem exists_rules_context₁_of_policy_noUnif {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    (hproper : d.Proper) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {ρ₀ : Subst S α α}
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      ρ₀ Δ)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N) :
    ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ), XItem.know M v ∈ Δ' →
      ∃ (M₀ : Term S α υ) (v₀ : Val S α ι υ), XItem.know M₀ v₀ ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀ ∧
        v = Val.isubst (diag μ) v₀ := by
  have hfr := xFrameList_of_noUnifStar hrun
  rw [xFrameList_context₁] at hfr
  have hfr' : xFrameList Δ = xSubstSo ρ₀ (xSubstFo μ (xFrameList Γ₁)) ++
      XItem.know ((d.ctx.subst rcp').subst ρ₀) (Val.isubst (diag μ) (fun _ : ι => r)) ::
      xSubstSo ρ₀ (xSubstFo μ (xFrameList Γ₂)) := by
    rw [hfr]
    simp only [xSubstSo, xSubstFo, List.map_append, List.map_cons, XItem.substSo]
  obtain ⟨Λ₁, Λ₂, hΔ, hΛ₁, hΛ₂⟩ := exists_cut_of_frameList_eq rfl hfr'
  have hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length := by
    rw [hΛ₁]
    simp only [xSubstFo, xSubstSo, List.length_map]
  have hnv : ∀ y : α τ₀, (d.ctx.subst rcp').subst ρ₀ ≠ Term.var y :=
    Term.subst_ne_var_of_ne_var (Term.subst_ne_var_of_ne_var hproper)
  obtain ⟨N, hN⟩ := hdisc Λ₁ Λ₂ τ₀ _ _ hΔ hlen
  obtain ⟨N', -, hrun'⟩ := hpol.2 Λ₁ Λ₂ τ₀ _ _ hΔ hlen hnv ⟨N, hN⟩
  intro υ M v hmem
  have hmem₂ : XItem.know M v ∈ Λ₁ ++ Λ₂ := by
    have hmem₁ := mem_know_of_discardStar hrun' hmem
    simp only [List.mem_append, List.mem_cons] at hmem₁ ⊢
    rcases hmem₁ with h | h | h
    · exact Or.inl h
    · exact absurd h (by simp)
    · exact Or.inr h
  have hfrLL : xFrameList (Λ₁ ++ Λ₂) = xSubstSo ρ₀ (xSubstFo μ (xFrameList (Γ₁ ++ Γ₂))) := by
    rw [xFrameList_append, hΛ₁, hΛ₂]
    simp only [xFrameList_append, xSubstFo, xSubstSo, List.map_append]
  have hmem₃ := mem_xFrameList_of_know hmem₂
  rw [hfrLL] at hmem₃
  simp only [xSubstFo, xSubstSo, List.map_map, List.mem_map, Function.comp] at hmem₃
  obtain ⟨it₃, hit₃, hit⟩ := hmem₃
  cases it₃ with
  | know M₀ v₀ =>
    simp only [XItem.substFo, XItem.substSo, XItem.know.injEq] at hit
    obtain ⟨rfl, hM, hv⟩ := hit
    obtain rfl := eq_of_heq hM
    obtain rfl := eq_of_heq hv
    exact ⟨M₀, v₀, xFrameList_subset hit₃, rfl, rfl⟩
  | _ => simp [XItem.substFo, XItem.substSo] at hit

/-- **`Context-1`'s rule pullback at the phase's end**, once the first component has not moved
across the phase and the `Discard` run respects clause (3) at the block's cut: every norm-based rule
value the phase ends with is an old rule's value under the step's unifier then the phase's
substitution, norm-based at the source — the shape the fourth component (`xNmatch_le_of_rules`) and
the branch data (`exists_matcher_context₁`) read. The first leg is
`exists_rules_context₁_of_policy`, the second the step's own pullback of norm-basedness
(`xNormBased_of_substFo_of_xNarr_eq`). -/
theorem exists_pull_context₁ [Subsingleton ι] (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heqs : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (heq : xNarr R Δ i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N) :
    ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
      XRule Δ' M v → XNormBased R Δ' v →
      ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
        XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν) := by
  obtain ⟨ρ, ν, hF⟩ := exists_rules_context₁_of_policy i hR d hproper hwfΓ₁ hstratΓ₁ hokΓ₁
    hphase heq hpol hdisc
  refine ⟨ν, fun υ M v hru hnb => ?_⟩
  obtain ⟨M₀, v₀, hold, -, rfl, hnb₀⟩ := hF υ M v hru
  refine ⟨M₀, v₀, hold, ?_, ?_⟩
  · refine xNormBased_of_substFo_of_xNarr_eq i hsub heqs ?_ (hnb₀ hnb)
    exact mem_xSt_of_mem_measVals hold
      (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
  · rw [isubst_diag_apply, isubst_diag_apply, Term.subst_compSo]

end FramePos

/-! ## `lem:term_princ`'s `Context-1` case: the subsumption at the `Discard`'s target

`Context-1` differs from `Context-2` in one item — the rule it derives — and that difference is
where its case is built: not at `Σ₂` but at the **one-step target of the `Discard` that takes that
rule away again**, spent exactly once. The splice needs the rule's **position** and not merely the
item: deleting one occurrence of the same item at two positions of a list gives two different lists,
and a `know` item binds nothing, so well-formedness does not make the rules distinct. The position
enters as a length.
-/

section Cuts

/-- **A non-slack item of the non-slack list is an item of the system**, the two sides of the list
being the non-slack parts of the two sides of the system. -/
theorem exists_cut_of_dropSlack_eq {it : XItem S α ι} (hit : it.isSlack = false) :
    ∀ {Δ A B : XSystem S α ι}, xDropSlack Δ = A ++ it :: B →
      ∃ Λ₁ Λ₂ : XSystem S α ι, Δ = Λ₁ ++ it :: Λ₂ ∧ xDropSlack Λ₁ = A ∧ xDropSlack Λ₂ = B
  | [], _, _, h => by simp [xDropSlack] at h
  | jt :: Δ, A, B, h => by
    by_cases hs : jt.isSlack = true
    · rw [xDropSlack_cons_slack hs] at h
      obtain ⟨Λ₁, Λ₂, rfl, h₁, h₂⟩ := exists_cut_of_dropSlack_eq hit h
      exact ⟨jt :: Λ₁, Λ₂, rfl, by rw [xDropSlack_cons_slack hs, h₁], h₂⟩
    · rw [Bool.not_eq_true] at hs
      rw [xDropSlack_cons_not_slack hs] at h
      cases A with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨[], Δ, rfl, rfl, h⟩
      | cons a A =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨Λ₁, Λ₂, rfl, h₁, h₂⟩ := exists_cut_of_dropSlack_eq hit h
        exact ⟨jt :: Λ₁, Λ₂, rfl, by rw [xDropSlack_cons_not_slack hs, h₁], h₂⟩

/-- **Subsumption survives a slack item inserted on the subsumed side.** -/
theorem xSubsumes_cons_slack_mid {Γ A B : XSystem S α ι} (h : XSubsumes Γ (A ++ B))
    {it : XItem S α ι} (hit : it.isSlack = true) : XSubsumes Γ (A ++ it :: B) := by
  obtain ⟨ρ, σ, hinv, hdrop, hslack⟩ := h
  refine ⟨ρ, σ, hinv, ?_, fun jt hjt hs => ?_⟩
  · rw [xDropSlack_append, xDropSlack_cons_slack hit, ← xDropSlack_append]
    exact hdrop
  · rcases List.mem_append.mp (hslack jt hjt hs) with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)

end Cuts

section MainCascadeP

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **The cascade with the endgame's alternative left open**: `measT_lt_or_subsumes_of_main` with
whatever the endgame hands back in place of the subsumption — for `Context-1`, the cut it produces
rather than the subsumption at a given cut. -/
theorem measT_lt_or_of_main (i : ι) {P : Prop} {Γ Δ' : XSystem S α ι}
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
  rcases hend hn hc hl hm hr with hP | hsar
  · exact Or.inr hP
  · exact Or.inl (measT_lt_of_sar hn hc hl hm hr hq hsar)

/-- **The five main components with the fourth and fifth read only once the first three agree**,
which is the order the cascade reads them in. `Context-1`'s bound on its fourth component rests on
the rule it adds being gone by the phase's end, and the thesis has that only in the branch where
`narr`, `c` and `ℓ` have not moved — so that is where the search is asked for it. -/
structure XTermMainW (R : Rules S α) (i : ι) (Γ Δ : XSystem S α ι) : Prop where
  /-- `narr(Σ') ≤ narr(Σ)`. -/
  narr : xNarr R Δ i ≤ xNarr R Γ i
  /-- `c(Σ') = c(Σ)`. -/
  c : cCount Δ = cCount Γ
  /-- `ℓ(Σ') ≤ ℓ(Σ)`, once the first component has not moved. -/
  level : xNarr R Δ i = xNarr R Γ i → xLevelSum R Δ ≤ xLevelSum R Γ
  /-- `nmatch(Σ') ≤ nmatch(Σ)`, once the first three have not moved. -/
  nmatch : xNarr R Δ i = xNarr R Γ i → cCount Δ = cCount Γ → xLevelSum R Δ = xLevelSum R Γ →
    xNmatch R Δ i ≤ xNmatch R Γ i
  /-- `nres(Σ') ≤ nres(Σ)`, once the first four have not moved. -/
  nres : xNarr R Δ i = xNarr R Γ i → cCount Δ = cCount Γ → xLevelSum R Δ = xLevelSum R Γ →
    xNmatch R Δ i = xNmatch R Γ i → xNres Δ ≤ xNres Γ

/-- **The cascade, run once on the weak bundle.** -/
theorem measT_lt_or_eq_of_mainW (i : ι) {Γ Δ : XSystem S α ι} (h : XTermMainW R i Γ Δ)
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
  rcases measT_lt_or_eq_of_nmatch (Z := Z) (C := Cst) hn hc hl (h.nmatch hn hc hl) with hlt | hm
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_nres (Z := Z) (C := Cst) hn hc hl hm (h.nres hn hc hl hm) with
    hlt | hr
  · exact Or.inl hlt
  rcases measT_lt_or_eq_of_qadd hn hc hl hm hr (hqadd hn hc hl hm hr) with hlt | hq
  · exact Or.inl hlt
  exact Or.inr ⟨hn, hc, hl, hm, hr, hq⟩

/-- **And with the endgame's alternative left open**, on the weak bundle. -/
theorem measT_lt_or_of_mainW (i : ι) {P : Prop} {Γ Δ' : XSystem S α ι}
    (hmain : XTermMainW R i Γ Δ')
    (hqadd : xNarr R Δ' i = xNarr R Γ i → cCount Δ' = cCount Γ →
      xLevelSum R Δ' = xLevelSum R Γ → xNmatch R Δ' i = xNmatch R Γ i → xNres Δ' = xNres Γ →
      xQadd R Z Cst Δ' ≤ xQadd R Z Cst Γ)
    (hend : xNarr R Δ' i = xNarr R Γ i → cCount Δ' = cCount Γ →
      xLevelSum R Δ' = xLevelSum R Γ → xNmatch R Δ' i = xNmatch R Γ i → xNres Δ' = xNres Γ →
      P ∨ xSar Δ' < xSar Γ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i ∨ P := by
  rcases measT_lt_or_eq_of_mainW i hmain hqadd with h | ⟨hn, hc, hl, hm, hr, hq⟩
  · exact Or.inl h
  rcases hend hn hc hl hm hr with hP | hsar
  · exact Or.inr hP
  · exact Or.inl (measT_lt_of_sar hn hc hl hm hr hq hsar)

end MainCascadeP

section Context1Princ

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- **`Context-1`'s branch data**: in the branch where the first *and* the fourth components have
not moved, each `tᵢ` is an instance of `lᵢ`. Same two components as at `Context-2`
(`exists_matcher_context₂`), read at the **phase's end**, which is where this rule's fourth
component is read at all — so the substitution the pullback goes through is the step's unifier
**then** the phase's, and the identity `tᵢμ = lᵢμ` survives being substituted again. -/
theorem exists_matcher_context₁ [Subsingleton ι] (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) {Γ₁ Γ₂ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heqs : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hpull : ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
      XRule Δ' M v → XNormBased R Δ' v →
      ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
        XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν))
    (hnm : xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i) :
    ∀ q ∈ d.ls, ∃ ν₀ : Subst S α α, (q.2).subst ν₀ = tv q.1 q.2 i := by
  have : Finite ι := Finite.of_subsingleton
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₁ Ys rcp rcp' r :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  obtain ⟨ν, hpull⟩ := hpull
  intro q hq
  refine exists_matcher_of_nmatch_eq i hR hpull hnm (hrules q hq)
    (xNormBased_of_mem_ls i hB hsub heqs hrules hunif hq)
    ⟨⟨τ₀, l, r⟩, hRmem, d.isProperSubterm_of_mem_pars hproper
      (List.mem_append_left _ (List.mem_append_left _ hq))⟩
    ⟨compSo μ ν, (?_ : (tv q.1 q.2 i).subst (compSo μ ν) = (q.2).subst (compSo μ ν)).symm⟩
  rw [Term.subst_compSo, Term.subst_compSo, subst_val_eq_of_mem_ls hunif hq]

/-- **`Context-1`'s branch data with the step's rule taken from the closure.** The same decoupling
as at `Context-2`, at the **phase's** end, which is where this rule's fourth component is read at
all. -/
theorem exists_matcher_context₁_renClosureInj [Subsingleton ι] (i : ι) (hR : R.Finite) {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R) {Γ₁ Γ₂ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heqs : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hpull : ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
      XRule Δ' M v → XNormBased R Δ' v →
      ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
        XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν))
    (hnm : xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i) :
    ∀ q ∈ d.ls, ∃ ν₀ : Subst S α α, (q.2).subst ν₀ = tv q.1 q.2 i := by
  have : Finite ι := Finite.of_subsingleton
  have hB : ∀ it ∈ d.norms (ι := ι), it ∈ d.block₁ Ys rcp rcp' r :=
    fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)
  obtain ⟨ν, hpull⟩ := hpull
  intro q hq
  refine exists_matcher_of_nmatch_eq_renClosureInj i hR hpull hnm (hrules q hq)
    (xNormBased_of_mem_ls i hB hsub heqs hrules hunif hq)
    ⟨⟨τ₀, l, r⟩, hRmem, d.isProperSubterm_of_mem_pars hproper
      (List.mem_append_left _ (List.mem_append_left _ hq))⟩
    ⟨compSo μ ν, (?_ : (tv q.1 q.2 i).subst (compSo μ ν) = (q.2).subst (compSo μ ν)).symm⟩
  rw [Term.subst_compSo, Term.subst_compSo, subst_val_eq_of_mem_ls hunif hq]

/-- **`Context-1`'s five main components with the step's rule taken from the closure.** The rule's
membership is read twice here — at the third component, through the node its right-hand side
contributes, and at the branch data — so both go to their closure variants. -/
theorem xTermMain_context₁_renClosureInj [Subsingleton ι] [Finite ι] (i : ι) (hR : R.Finite)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hproper : d.Proper)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂))
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (hwf'₀ : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hnorm₀ : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (heq₀ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hpull : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
        XRule Δ' M v → XNormBased R Δ' v →
        ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
          XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν))
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hprio : XPrioStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ') :
    XTermMainW R i (Γ₁ ++ Γ₂) Δ' := by
  have htailpre := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre
  have htail : XTermMain R i (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ' :=
    (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).toMain
  have hnarr₁ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ≤ xNarr R (Γ₁ ++ Γ₂) i :=
    xNarr_le_of_context₁ d Ys rcp rcp' hr hnorm
  have hmid : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i ∧
      xNarr R Δ' i = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i := by
    intro heq
    have h1 := htail.narr
    omega
  refine ⟨htail.narr.trans hnarr₁, htail.c.trans (cCount_context₁ d Ys rcp rcp' r μ xs),
    fun heq => le_trans (htail.level (hmid heq).2)
      (xLevelSum_le_context₁_renClosureInj i hR d hRmem hr hrules hsame hunif hwf hwf'₀
        hstrat hYnewDed hnorm₀ (heq₀ (hmid heq).1)),
    fun heq hc hl => (hpull heq hc hl).elim fun ν hν => xNmatch_le_of_rules (μ := compSo μ ν) hR hν,
    fun heq hc hl hnm => ?_⟩
  rcases hsuppl (exists_matcher_context₁_renClosureInj i hR hproper hRmem hrules hunif hsub
      (hmid heq).1 (hpull heq hc hl) hnm) with hs | hlt
  · exact htailpre.nres.trans (xNres_le_context₁ d
      (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif hr)
  · exact le_of_lt (lt_of_le_of_lt htailpre.nres hlt)


/-- **`Context-1`'s five main components**, for the step **and its phase** together — which is where
they have to be read, the fourth one not holding at the step at all: the rule the step adds puts a
pair into `Nmatch`, and only the `Discard` that takes the rule away again brings it back down. The
other four compose as everywhere else, the step's with the tail's, and the third goes through the
thesis' detour `Σ₁'` — the block cut at its rule — which is why its three hypotheses are read
there. -/
theorem xTermMain_context₁ [Subsingleton ι] [Finite ι] (i : ι) (hR : R.Finite)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hproper : d.Proper)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂))
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (hwf'₀ : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hnorm₀ : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (heq₀ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hpull : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
        XRule Δ' M v → XNormBased R Δ' v →
        ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
          XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν))
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hprio : XPrioStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ') :
    XTermMainW R i (Γ₁ ++ Γ₂) Δ' := by
  have htailpre := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre
  have htail : XTermMain R i (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ' :=
    (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).toMain
  have hnarr₁ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ≤ xNarr R (Γ₁ ++ Γ₂) i :=
    xNarr_le_of_context₁ d Ys rcp rcp' hr hnorm
  have hmid : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i ∧
      xNarr R Δ' i = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i := by
    intro heq
    have h1 := htail.narr
    omega
  refine ⟨htail.narr.trans hnarr₁, htail.c.trans (cCount_context₁ d Ys rcp rcp' r μ xs),
    fun heq => le_trans (htail.level (hmid heq).2)
      (xLevelSum_le_context₁ i hR d hRmem hr hrules hsame hunif hwf hwf'₀ hstrat hYnewDed
        hnorm₀ (heq₀ (hmid heq).1)),
    fun heq hc hl => (hpull heq hc hl).elim fun ν hν => xNmatch_le_of_rules (μ := compSo μ ν) hR hν,
    fun heq hc hl hnm => ?_⟩
  rcases hsuppl (exists_matcher_context₁ i hR hproper hRmem hrules hunif hsub (hmid heq).1
      (hpull heq hc hl) hnm) with hs | hlt
  · exact htailpre.nres.trans (xNres_le_context₁ d
      (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif hr)
  · exact le_of_lt (lt_of_le_of_lt htailpre.nres hlt)

/-- **`Context-1`'s subsumption**, in the branch where every arity is kept: the pre-resolved
system the phase reaches is the system the step started from — up to a renaming and more normality
conditions — with the rule the step added inserted at the block's position, so that cutting that
rule out leaves a system the step's source subsumes. The cut is **produced** here, the position of
the rule being the number of non-slack items before the block, which is what a search reads
(`PLAN-TOOL.md`, layer 6f). -/
theorem exists_cut_xSubsumes_context₁ [Nonempty ι] [Fintype ι] {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {ρ₀ : Subst S α α} {ρ : Ren S α}
    {V' : Set (Sigma α)}
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsub0 : ∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ)
    (hcov6 : ∀ (υ : S.Srt) (X : α υ) (v : Val S α ι υ),
      XItem.ded X v ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
      ∀ q ∈ Val.vars v, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2))
    (hded0 : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ),
      XItem.ded Y v ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, Y⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → XItem.ded Y v ∈ Γ₁ ++ Γ₂)
    (hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, v = fun _ => Term.var y)
    (hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      ∃ y : α υ, v = fun _ => Term.var y)
    (hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      XItem.ded Y' v ∈ Δ → Y = Y')
    (hagree : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (harity : ∀ p ∈ xVarStarFinset (Γ₁ ++ Γ₂),
      dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel (Γ₁ ++ Γ₂) p) :
    ∃ (Λ₁ Λ₂ : XSystem S α ι) (υ₀ : S.Srt) (M : Term S α υ₀) (t : Val S α ι υ₀),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = (xFrameList Γ₁).length ∧
      XSubsumes (Γ₁ ++ Γ₂) (Λ₁ ++ Λ₂) := by
  have hvars : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), p ∈ xVars (Γ₁ ++ Γ₂) := fun p hp =>
    mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
      (xDed_subset_xBound _ (mem_xDedList.mp hp)))
  have hfresh : ∀ p ∈ xVars (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} := by
    intro p hp hc
    obtain ⟨q, hq, hqe⟩ := hc
    exact hYnew q (List.mem_append_left _ hq) (by rw [← hqe]; exact hp)
  have hKV : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} :=
    fun p hp => hfresh p (hvars p hp)
  have hK : (xDedList (Γ₁ ++ Γ₂)).Sublist (xDedList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ)) := by
    rw [xDedList_context₁, xDedList_append, List.append_assoc]
    exact (List.Sublist.refl _).append (List.sublist_append_right _ _)
  have hKall : ∀ p ∈ xDedList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ), p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
      p ∈ xDedList (Γ₁ ++ Γ₂) := by
    intro p hp hpV
    rw [xDedList_context₁] at hp
    rw [xDedList_append]
    rcases List.mem_append.mp hp with hc | hc
    · rcases List.mem_append.mp hc with hd | hd
      · exact List.mem_append_left _ hd
      · obtain ⟨jt, hjt, hdv⟩ := List.mem_filterMap.mp hd
        obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hdv
        exact absurd ⟨q, hq, rfl⟩ hpV
    · exact List.mem_append_right _ hc
  have hlev : ∀ p ∈ xDedList (Γ₁ ++ Γ₂), ∀ x : α p.1, ρ₀ p.1 p.2 = Term.var x →
      dedLevel Δ (⟨p.1, x⟩ : Sigma α) = dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) p := by
    intro p hp x hx
    have hpΓ : p ∈ xVars (Γ₁ ++ Γ₂) := hvars p hp
    have hag := hagree p (xVars_mono hsub0 hpΓ) (hfresh p hpΓ)
    obtain rfl : x = ρ p.1 p.2 := by
      have he := hx.symm.trans hag
      rwa [Term.var.injEq] at he
    rw [dedLevel_context₁ d hYnew hpΓ, ← dedLevel_of_discardStar hdis]
    exact harity p (mem_xVarStarFinset_of_mem_xDed (mem_xDedList.mp hp))
  -- the run's list equality, with the step's own reading of what it compares
  have heq := xDropSlack_eq_of_noUnifOk hwfΓ₁ hwfΔ hrun hok hK hKV hKall
    (xDedAfter_context₁ d hYnew hzone)
    (fun υ Y v hit hV => hpreΓ υ Y v (hded0 υ Y v hit hV)) hpreΔ hnodupΔ
    (hcov_of_readings hstrat hrules hYnew hsub0 hcov6 hok) hlev
  rw [xKeptList_eq_dropSlack_context₁ (d := d) (fun q hq hc => hYnew q
      (List.mem_append_left _ hq) (hvars _ hc)) hμ
    (fun p hp => by rw [xDedList_append]; exact List.mem_append_left _ hp)
    (fun p hp => by rw [xDedList_append]; exact List.mem_append_right _ hp)] at heq
  -- the record is the identity on the system the step started from
  have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), ρ₀ p.1 p.2 = Term.var p.2 := fun p hp =>
    fix_of_noUnifOk_of_mem_xVars hwfΓ₁ hrun hok hK hKV hKall
      (xDedAfter_context₁ d hYnew hzone) hlev hfresh hsub0 hp
  have hfix₁ : xSubstSo ρ₀ (xDropSlack Γ₁) = xDropSlack Γ₁ :=
    xSubstSo_eq_self_of_fix fun p hp => hfix p (xVars_mono
      (fun jt hjt => List.mem_append_left _ (xDropSlack_subset hjt)) hp)
  have hfix₂ : xSubstSo ρ₀ (xDropSlack Γ₂) = xDropSlack Γ₂ :=
    xSubstSo_eq_self_of_fix fun p hp => hfix p (xVars_mono
      (fun jt hjt => List.mem_append_right _ (xDropSlack_subset hjt)) hp)
  rw [xSubstSo, List.map_append, List.map_cons, ← xSubstSo, ← xSubstSo, hfix₁, hfix₂] at heq
  -- the equality puts one rule where the block was, and that is the cut
  obtain ⟨Λ₁, Λ₂, hΔ, hΛ₁, hΛ₂⟩ := exists_cut_of_dropSlack_eq rfl heq
  refine ⟨Λ₁, Λ₂, _, _, _, hΔ, by rw [xFrameList_eq_of_dropSlack_eq hΛ₁], ?_⟩
  refine xSubsumes_of_dropSlack (ρ := ρ₀) ?_ hfix fun jt hjt hs => ?_
  · rw [xDropSlack_append, hΛ₁, hΛ₂, ← xDropSlack_append, xSubstSo_eq_self_of_fix
      (Γ := xDropSlack (Γ₁ ++ Γ₂)) fun p hp => hfix p (xVars_mono xDropSlack_subset hp)]
  · have h1 : jt ∈ Δ := mem_of_slack_of_noUnifOk hok hsub0 hfix hjt hs
    rw [hΔ] at h1
    rcases List.mem_append.mp h1 with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hs (by simp [XItem.isSlack, XItem.substSo, XItem.substFo])
      · exact List.mem_append_right _ hc'

/-- **And the target of the `Discard` that removes the rule the step added is subsumed by the
system the step started from**, the cut being the one the equality produces. -/
theorem xSubsumes_context₁ [Nonempty ι] [Fintype ι] {τ₀ : S.Srt} {l r : Term S α τ₀}
    (d : Decomp l) {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {ρ₀ : Subst S α α} {ρ : Ren S α}
    {V' : Set (Sigma α)} {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hwfΔ : XSysWF Δ)
    (hrun : XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ)
    (hok : XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V')
    (hdis : XDiscardStar Δ Δ')
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsub0 : ∀ it ∈ Γ₁ ++ Γ₂, it ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ)
    (hcov6 : ∀ (υ : S.Srt) (X : α υ) (v : Val S α ι υ),
      XItem.ded X v ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, X⟩ : Sigma α) ∈ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
      ∀ q ∈ Val.vars v, ∃ p' ∈ d.ls, q ∈ Val.vars (tv p'.1 p'.2))
    (hded0 : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ),
      XItem.ded Y v ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ →
      (⟨υ, Y⟩ : Sigma α) ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → XItem.ded Y v ∈ Γ₁ ++ Γ₂)
    (hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, v = fun _ => Term.var y)
    (hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      ∃ y : α υ, v = fun _ => Term.var y)
    (hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      XItem.ded Y' v ∈ Δ → Y = Y')
    (hagree : ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} → ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2))
    (harity : ∀ p ∈ xVarStarFinset (Γ₁ ++ Γ₂),
      dedLevel Δ' (⟨p.1, ρ p.1 p.2⟩ : Sigma α) = dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    XSubsumes (Γ₁ ++ Γ₂) Δ'' := by
  obtain ⟨Λ₁', Λ₂', υ', M', t', hΔ, hlen', hsub'⟩ := exists_cut_xSubsumes_context₁ d hwfΓ₁ hwfΔ
    hrun hok hdis hYnew hzone hμ hstrat hrules hsub0 hcov6 hded0 hpreΓ hpreΔ hnodupΔ hagree harity
  obtain ⟨rfl, -, rfl⟩ := cut_unique_frame rfl rfl (hcut.symm.trans hΔ) (hlen.trans hlen'.symm)
  rw [hcut']
  exact xSubsumes_cons_slack_mid hsub' rfl

/-- **And `Context-1`'s, over the closure, with the cut produced**: either the measure drops across
the step and the phase that follows it, or the pre-resolved system the phase reaches carries the
rule the step added at the block's position and the system the step started from subsumes that
system with the rule cut out. The second branch is what a search tests, at a position it computes
(`PLAN-TOOL.md`, layer 6f); the thesis' form, at the target of the `Discard` that removes the rule,
is the corollary below. -/
theorem measT_lt_or_cut_context₁_renClosureInj [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (hwf'₀ : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hnorm₀ : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (heq₀ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧ p ∉ xVars Δ)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i ∨
      (xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i ∧ cCount Δ' = cCount (Γ₁ ++ Γ₂) ∧
        xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) ∧
        ∃ (Λ₁ Λ₂ : XSystem S α ι) (υ₀ : S.Srt) (M : Term S α υ₀) (t : Val S α ι υ₀),
          Δ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = (xFrameList Γ₁).length ∧
          XSubsumes (Γ₁ ++ Γ₂) (Λ₁ ++ Λ₂)) := by
  have hprio : XPrioStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ' :=
    hphase.toPrioStar.trans hdis.toPrioStar
  have hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, v = fun _ => Term.var y := fun _ _ _ hit => hresΓ.varRhs _ hit
  have hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      ∃ y : α υ, v = fun _ => Term.var y := fun _ _ _ hit => hresΔ.varRhs _ hit
  have hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      XItem.ded Y' v ∈ Δ → Y = Y' :=
    fun _ _ _ _ h h' => eq_of_ded_of_preResolved hresΔ h h'
  have hrw : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms) ∨ r.varFinset = ∅ := by
    rcases hr with ⟨q, hq, hmem, -⟩ | ⟨hcl, -⟩
    · exact Or.inl ⟨q, hq, hmem⟩
    · exact Or.inr hcl
  have hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂) := fun q hq hc =>
    hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  -- the rules the phase ends with, read through clause (3): the rule the step added is removed
  -- first, so every rule left is an old one's image — norm-based values pulling back to the
  -- source along the phase (`hpull`), and the recipes being the record's images where the phase
  -- unifies nothing (`hknow'`)
  have hpull : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
        XRule Δ' M v → XNormBased R Δ' v →
        ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
          XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν) := by
    intro hn hcc hl
    have h1 := xNarr_le_of_context₁ (R := R) (i := i) d Ys rcp rcp' hr hnorm
    have h2 : xNarr R Δ i ≤ xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i :=
      (xTermPreStep_of_preStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hphase).pre.narr
    have h3 : xNarr R Δ' i ≤ xNarr R Δ i := (xTermPre_of_discardStar (R := R) (i := i) hdis).narr
    exact exists_pull_context₁ i hR d hproper hsub (by omega) hwfΓ₁ hstratΓ₁ hokΓ₁ hphase
      (by omega) hpol (hdisc hn hcc hl)
  have hknow' : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → ∀ ρ₀ : Subst S α α,
      XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ →
      (∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) →
      ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
        ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀ := by
    intro hn hcc hl ρ₀ hrun hμ τ M t hmem
    obtain ⟨M₀, v₀, hold, hM, rfl⟩ :=
      exists_rules_context₁_of_policy_noUnif d hproper hrun hpol (hdisc hn hcc hl) τ M t hmem
    refine ⟨M₀, ?_, hM⟩
    rwa [Val.isubst_diag_eq_self fun p hp =>
      hμ p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hold hp))]
  -- the convention the fifth component rests on, in the branch the thesis takes it: once the
  -- fourth has not moved either, the unifier's support is inside the `lᵢ` and `himg` follows
  have himg : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2 := by
    intro hn hcc hl hnm hres
    have h1 := xNarr_le_of_context₁ (R := R) (i := i) d Ys rcp rcp' hr hnorm
    have h2 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.narr
    rcases hsuppl (exists_matcher_context₁_renClosureInj i hR hproper hRmem hrules hunif hsub
        (by omega) (hpull hn hcc hl) hnm) with hs | hlt
    · exact himg_of_supp_lsVars d i hs hqfresh hrules hunif
    · -- the step dropping the fifth component is the unifier's other branch, which the phase
      -- cannot raise back: so this branch is empty here
      exfalso
      have h3 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.nres
      omega
  -- in the branch where the fifth component has not moved, the step is a pure insertion
  have hμnres : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro hn hcc hl hnm hres p hp
    have h1 := xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr
    have h2 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.nres
    exact fix_of_xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr (by omega) hp
  -- and the unification-free run, its invariant and its renaming come with it
  have hdata : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) → ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α)
      (V' : Set (Sigma α)), XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ ∧
      XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
        p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
    intro hn hcc hl hnm hres
    have h1 := xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    obtain ⟨-, -, hded0, -⟩ :=
      context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hcc hl hnm hres)
    exact exists_noUnif_data i hwfΓ₁ hphase (by omega) hded0 hresΓ
  refine measT_lt_or_of_mainW (Z := Z) (Cst := Cst) i
    (xTermMain_context₁_renClosureInj
        i hR d hRmem hr hrules hsame hunif hproper hqfresh hsuppl hwf hstrat
      hYnewDed hnorm hsub hwf'₀ hnorm₀ heq₀ hpull hwfΓ₁ hstratΓ₁ hokΓ₁ hprio)
    (fun hn hcc hl hnm hres => ?_) fun hn hcc hl hnm hres => ?_
  · obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hcc hl hnm hres
    obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh
      (hμnres hn hcc hl hnm hres)
    exact xQadd_le_context₁ i hR hsubt hC d hrules hunif hsupp hxs hqfresh hYnew
      (hμnres hn hcc hl hnm hres) hrw (hknow' hn hcc hl ρ₀ hrun hμ) hpreΓ
      hwfΓ₁ hwfΔ hrun hok hdis hpreΔ hnodupΔ hstrat hsep hZres hRres
  obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hcc hl hnm hres
  obtain ⟨-, hsub0, hded0, hcov6⟩ :=
    context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hcc hl hnm hres)
  obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh
    (hμnres hn hcc hl hnm hres)
  exact (arity_eq_or_xSar_lt_context₁ d hrules hunif hsupp hxs hqfresh hYnew
    (hμnres hn hcc hl hnm hres) hpreΓ
    hwfΓ₁ hwfΔ hok hdis hagree hpreΔ hnodupΔ hstrat).imp_left fun harity =>
    ⟨hn, hcc, hl, exists_cut_xSubsumes_context₁ d hwfΓ₁ hwfΔ hrun hok hdis hYnew hzone hμ
      hstrat hrules hsub0 hcov6 hded0 hpreΓ hpreΔ hnodupΔ hagree harity⟩


/-- **The thesis' form**, at the target of the `Discard` that removes the rule the step added:
the cut is given rather than produced, and it is the produced one. -/
theorem measT_lt_or_subsumes_context₁_renClosureInj [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (hwf'₀ : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hnorm₀ : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (heq₀ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧ p ∉ xVars Δ)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i ∨
      (xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i ∧ cCount Δ' = cCount (Γ₁ ++ Γ₂) ∧
        xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) ∧ XSubsumes (Γ₁ ++ Γ₂) Δ'') := by
  rcases measT_lt_or_cut_context₁_renClosureInj i hR hsubt hC d hproper hRmem hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hresΓ hwf hstrat hnorm hsub hwf'₀ hnorm₀
      heq₀ hwfΓ₁ hstratΓ₁ hokΓ₁ hphase hdis hwfΔ hresΔ hsep hZres hRres hzone with
    hlt | ⟨hn, hc, hl, Λ₁', Λ₂', υ', M', t', hΔ, hlen', hsub'⟩
  · exact Or.inl hlt
  · obtain ⟨rfl, -, rfl⟩ := cut_unique_frame rfl rfl (hcut.symm.trans hΔ) (hlen.trans hlen'.symm)
    rw [hcut']
    exact Or.inr ⟨hn, hc, hl, xSubsumes_cons_slack_mid hsub' rfl⟩

/-- **`lem:term_princ`'s `Context-1` case** (procedure.tex:7066–7345), the case the thesis spends
two pages on: either the measure drops across the step and its priority phase, or the target of the
`Discard` that removes the rule the step added is subsumed by the system the step started from —
which a standard derivation's stopping condition forbids.

The four arguments the shared skeleton asks for are `xTermMain_context₁` (whose fourth component is
read across the step *and* its phase), `xQadd_le_context₁`, `arity_eq_or_xSar_lt_context₁` and
`xSubsumes_context₁`. The `Discard` the subsumption is built at enters as its decomposition and the
position of the rule it removes (a length), spent exactly once.

Like the other two cases this reads at **derivation** level: the phase enters as it is (`XPreStar`
to a pre-resolved system, then `XDiscardStar`), and the unification-free run, its invariant and its
renaming are derived inside the branch that has them — the one where the fifth component has not
moved (`exists_noUnif_data`). The pullback above is what had to be built for the fourth component to
come before that branch. -/
theorem measT_lt_or_subsumes_context₁ [Nonempty ι] [Subsingleton ι] [Fintype ι]
    [∀ τ' : S.Srt, Infinite (α τ')] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ' : S.Srt) → Term S α τ'}
    (hC : ∀ τ' : S.Srt, (Cst τ').varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hnorm : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (hwf'₀ : XSysWF (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hnorm₀ : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈ xStNorm (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i)
    (heq₀ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i →
      xNarr R (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) ++ Γ₂)
      ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i)
    (hwfΓ₁ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hstratΓ₁ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hokΓ₁ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') (hwfΔ : XSysWF Δ) (hresΔ : XPreResolved Δ)
    (hsep : ∀ p ∈ xValVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
      p ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hZres : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉
        xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧
      (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Δ)
    (hRres : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset,
      p ∉ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ∧ p ∉ xVars Δ)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i ∨
      (xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i ∧ cCount Δ' = cCount (Γ₁ ++ Γ₂) ∧
        xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) ∧ XSubsumes (Γ₁ ++ Γ₂) Δ'') := by
  have hprio : XPrioStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ' :=
    hphase.toPrioStar.trans hdis.toPrioStar
  have hpreΓ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Γ₁ ++ Γ₂ →
      ∃ y : α υ, v = fun _ => Term.var y := fun _ _ _ hit => hresΓ.varRhs _ hit
  have hpreΔ : ∀ (υ : S.Srt) (Y : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      ∃ y : α υ, v = fun _ => Term.var y := fun _ _ _ hit => hresΔ.varRhs _ hit
  have hnodupΔ : ∀ (υ : S.Srt) (Y Y' : α υ) (v : Val S α ι υ), XItem.ded Y v ∈ Δ →
      XItem.ded Y' v ∈ Δ → Y = Y' :=
    fun _ _ _ _ h h' => eq_of_ded_of_preResolved hresΔ h h'
  have hrw : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms) ∨ r.varFinset = ∅ := by
    rcases hr with ⟨q, hq, hmem, -⟩ | ⟨hcl, -⟩
    · exact Or.inl ⟨q, hq, hmem⟩
    · exact Or.inr hcl
  have hYnewDed : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∉ xDed (Γ₁ ++ Γ₂) := fun q hq hc =>
    hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
      (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  -- the rules the phase ends with, read through clause (3): the rule the step added is removed
  -- first, so every rule left is an old one's image — norm-based values pulling back to the
  -- source along the phase (`hpull`), and the recipes being the record's images where the phase
  -- unifies nothing (`hknow'`)
  have hpull : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
        XRule Δ' M v → XNormBased R Δ' v →
        ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
          XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν) := by
    intro hn hcc hl
    have h1 := xNarr_le_of_context₁ (R := R) (i := i) d Ys rcp rcp' hr hnorm
    have h2 : xNarr R Δ i ≤ xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i :=
      (xTermPreStep_of_preStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hphase).pre.narr
    have h3 : xNarr R Δ' i ≤ xNarr R Δ i := (xTermPre_of_discardStar (R := R) (i := i) hdis).narr
    exact exists_pull_context₁ i hR d hproper hsub (by omega) hwfΓ₁ hstratΓ₁ hokΓ₁ hphase
      (by omega) hpol (hdisc hn hcc hl)
  have hknow' : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → ∀ ρ₀ : Subst S α α,
      XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ρ₀ Δ →
      (∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2) →
      ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ' →
        ∃ M₀ : Term S α τ, XItem.know M₀ t ∈ Γ₁ ++ Γ₂ ∧ M = M₀.subst ρ₀ := by
    intro hn hcc hl ρ₀ hrun hμ τ M t hmem
    obtain ⟨M₀, v₀, hold, hM, rfl⟩ :=
      exists_rules_context₁_of_policy_noUnif d hproper hrun hpol (hdisc hn hcc hl) τ M t hmem
    refine ⟨M₀, ?_, hM⟩
    rwa [Val.isubst_diag_eq_self fun p hp =>
      hμ p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hold hp))]
  -- the convention the fifth component rests on, in the branch the thesis takes it: once the
  -- fourth has not moved either, the unifier's support is inside the `lᵢ` and `himg` follows
  have himg : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2 := by
    intro hn hcc hl hnm hres
    have h1 := xNarr_le_of_context₁ (R := R) (i := i) d Ys rcp rcp' hr hnorm
    have h2 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.narr
    rcases hsuppl (exists_matcher_context₁ i hR hproper hRmem hrules hunif hsub (by omega)
        (hpull hn hcc hl) hnm) with hs | hlt
    · exact himg_of_supp_lsVars d i hs hqfresh hrules hunif
    · -- the step dropping the fifth component is the unifier's other branch, which the phase
      -- cannot raise back: so this branch is empty here
      exfalso
      have h3 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.nres
      omega
  -- in the branch where the fifth component has not moved, the step is a pure insertion
  have hμnres : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i → xNres Δ' = xNres (Γ₁ ++ Γ₂) →
      ∀ p ∈ xNresSet (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 := by
    intro hn hcc hl hnm hres p hp
    have h1 := xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr
    have h2 := (xTermPreStep_of_prioStar i hR hwfΓ₁ hstratΓ₁ hokΓ₁ hprio).pre.nres
    exact fix_of_xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr (by omega) hp
  -- and the unification-free run, its invariant and its renaming come with it
  have hdata : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i →
      xNres Δ' = xNres (Γ₁ ++ Γ₂) → ∃ (ρ₀ : Subst S α α) (ρ σ : Ren S α)
      (V' : Set (Sigma α)), XNoUnifStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ ∧
      XNoUnifOk {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩}
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) ρ₀ Δ V' ∧ RenInv ρ σ ∧
      ∀ p ∈ xVars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ),
        p ∉ {p : Sigma α | ∃ q ∈ d.ys, p = ⟨q.1, Ys q⟩} →
        ρ₀ p.1 p.2 = Term.var (ρ p.1 p.2) := by
    intro hn hcc hl hnm hres
    have h1 := xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
      d (himg hn hcc hl hnm hres) hrules hunif hr
    have h2 := xNres_le_of_preStar i hphase
    have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
    obtain ⟨-, -, hded0, -⟩ :=
      context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hcc hl hnm hres)
    exact exists_noUnif_data i hwfΓ₁ hphase (by omega) hded0 hresΓ
  refine measT_lt_or_of_mainW (Z := Z) (Cst := Cst) i
    (xTermMain_context₁ i hR d hRmem hr hrules hsame hunif hproper hqfresh hsuppl hwf hstrat
      hYnewDed hnorm hsub hwf'₀ hnorm₀ heq₀ hpull hwfΓ₁ hstratΓ₁ hokΓ₁ hprio)
    (fun hn hcc hl hnm hres => ?_) fun hn hcc hl hnm hres => ?_
  · obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hcc hl hnm hres
    obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh
      (hμnres hn hcc hl hnm hres)
    exact xQadd_le_context₁ i hR hsubt hC d hrules hunif hsupp hxs hqfresh hYnew
      (hμnres hn hcc hl hnm hres) hrw (hknow' hn hcc hl ρ₀ hrun hμ) hpreΓ
      hwfΓ₁ hwfΔ hrun hok hdis hpreΔ hnodupΔ hstrat hsep hZres hRres
  obtain ⟨ρ₀, ρ, σ, V', hrun, hok, hinv, hagree⟩ := hdata hn hcc hl hnm hres
  obtain ⟨-, hsub0, hded0, hcov6⟩ :=
    context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew (hμnres hn hcc hl hnm hres)
  obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh
    (hμnres hn hcc hl hnm hres)
  exact (arity_eq_or_xSar_lt_context₁ d hrules hunif hsupp hxs hqfresh hYnew
    (hμnres hn hcc hl hnm hres) hpreΓ
    hwfΓ₁ hwfΔ hok hdis hagree hpreΔ hnodupΔ hstrat).imp_left fun harity =>
    ⟨hn, hcc, hl, xSubsumes_context₁ d hwfΓ₁ hwfΔ hrun hok hdis hYnew hzone hμ hstrat hrules
      hsub0 hcov6 hded0 hpreΓ hpreΔ hnodupΔ hagree harity hcut hcut' hlen⟩

end Context1Princ

end Procedure
