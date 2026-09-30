import Procedure.Relate

/-!
# §4.4's `Imitate`, `Project` and `Constrain`: the rules a record or a unifier settles

`Imitate` and `Project` replace a constraint `X ⊩ t` by a record `X := M` and apply it — `Imitate`
with `M` the public symbol applied to fresh variables, `Project` with `M` an environment rule's
recipe. What both ask of the assignment is that it read the record as an equation already,
`θ(X) = Mθ`, which is how the step was guessed: `Procedure/Witness.lean`'s `xDed_ded_cases` splits a
constraint's derivation between the two, handing `Imitate` the recipes of the fresh variables and
`Project` the rule. `Constrain` solves an equality constraint by unification, and what it asks is
the same in the first-order direction: the assignment absorbs the unifier.

So the assignment does not move, and what is left is the bookkeeping the other rules' lemmas do:
the step applies, the assignment survives it, and the measure does not rise — for `Constrain` it
*drops*, on the fourth component, there being one equality constraint fewer. The two inclusions the
third component asks for are `Procedure/Reduce.lean`'s.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Imitate

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The thesis' `Imitate` lemma**: the step applies, the assignment survives it, and the measure
does not rise. The assignment does not move — the record is one it already reads as an equation
(`hX`), which is how the step was guessed — and the new constraints' own conditions are what the
derivation's inversion hands over (`hnew`). -/
theorem comp_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (hX : rc τ X = Term.app f hf fun i => rc _ (Xs i))
    (hnew : ∀ i, XItemOk E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) Γ₁
      (XItem.ded (Xs i) (ts i)))
    (hnorm : ∀ j : ι,
      Normal R ((Val.isubst lv (fun j => Term.app f hf fun i => ts i j) : Val S α ι τ) j))
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat' : XTotStratSys (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
    (hsat : XSatBy E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) ∧
      XSatBy E R false rc lv (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) ∧
      MeasLe R (measOf R rc lv
          (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)))
        (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) ∧
      rFun (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) rc lv
        ≤ rFun (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv := by
  -- the record is one the assignment reads as an equation
  have hrcabs : compSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) rc = rc := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hy
      obtain rfl : y = X := by simpa using hy
      rw [compSo, oneSubst_self, Term.subst_app, hX]
      exact congrArg _ (funext fun i => Term.subst_var ..)
    · rw [compSo, oneSubst_of_ne X _ y hy, Term.subst_var]
  -- the resolved variable is not a parameter, so the record fixes the parameters
  have hXd : (⟨τ, X⟩ : Sigma α)
      ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hparsmod : xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)
      = xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
    rw [xPars_eq_of_par_none (it := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) rfl
        (Γ₁ ++ List.ofFn fun i => XItem.ded (Xs i) (ts i)) Γ₂,
      xPars_eq_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl Γ₁ Γ₂,
      xPars_append, xPars_append,
      xPars_eq_empty (Γ := List.ofFn fun i => XItem.ded (Xs i) (ts i)) (fun it hit => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
        rfl),
      Set.union_empty]
    exact (xPars_append ..).symm
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
      XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂),
      oneSubst X (Term.app f hf fun i => Term.var (Xs i)) p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine oneSubst_of_ne X _ p.2 fun hc => hwf.not_mem_xDed ?_ hXd
    rw [← hparsmod]
    exact hc ▸ hp
  refine ⟨.imitate hf hpub Xs ts hXs hXsnd,
    XSatBy.imitate hf (fun p _ => rfl) hX hnew hsat,
    measLe_imitate hnorm hfin hfin' hstrat hstrat' hlev hrcabs
      (xFactsStrat_imitate hstrat hparsρ) (fun _ _ _ _ h => eqn_mem_imitate h), ?_⟩
  exact rFun_le_of_step hlev hfin hfin' hrcabs rfl
    (xFactsStrat_imitate hstrat hparsρ) fun _ _ _ _ h => eqn_mem_imitate h

end Imitate

/-! ## Project -/

section Project

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- **The thesis' `Project` lemma**: the step applies, the assignment survives it, and the measure
does not rise. The rule's premises are its own — they are the thesis' side conditions and §4.1's
conventions on the unifier — and what the lemma asks beyond them is that the assignment read the
record as an equation (`hXrec`), which is what the derivation's inversion gives when the constraint
is met by a rule, and that it absorb the unifier (`hlv`). -/
theorem comp_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j))
    (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs,
      p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hXrec : rc τ X = M.subst rc) (hlv : compFo μ lv = lv)
    (hfin : RFinite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hstrat' : XTotStratSys (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ))
    (hlev : XLevelsOk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ))
    (hsat : XSatBy E R false rc lv
      (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)) ∧
      XSatBy E R false rc lv (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ) ∧
      MeasLe R (measOf R rc lv
          (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
            ++ xRecordsFo xs μ))
        (measOf R rc lv (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) ∧
      rFun (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
            ++ xRecordsFo xs μ) rc lv
        ≤ rFun (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) rc lv := by
  -- the record is one the assignment reads as an equation
  have hrcabs : compSo (oneSubst X M) rc = rc := by
    funext υ y
    by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ, X⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hy
      obtain rfl : y = X := by simpa using hy
      rw [compSo, oneSubst_self, hXrec]
    · rw [compSo, oneSubst_of_ne X M y hy, Term.subst_var]
  -- the resolved variable is not a parameter, so the record fixes the parameters
  have hXd : (⟨τ, X⟩ : Sigma α)
      ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
    List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  have hparsmod : xPars (Γ₁ ++ XItem.solSo X M :: Γ₂)
      = xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
    rw [xPars_eq_of_par_none (it := XItem.solSo X M) rfl Γ₁ Γ₂,
      xPars_eq_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl Γ₁ Γ₂]
  have hparsρ : ∀ p ∈ xPars (Γ₁ ++ XItem.solSo X M :: Γ₂),
      oneSubst X M p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine oneSubst_of_ne X M p.2 fun hc => hwf.not_mem_xDed ?_ hXd
    rw [← hparsmod]
    exact hc ▸ hp
  refine ⟨.project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars,
    XSatBy.project xs hXrec hlv hμ hsat,
    measLe_project hlv hrcabs hfin hfin' hstrat hstrat' hlev
      (xFactsStrat_project hstrat hparsρ) (fun _ _ _ _ h => eqn_mem_project h), ?_⟩
  exact rFun_le_of_step hlev hfin hfin' hrcabs hlv
    (xFactsStrat_project hstrat hparsρ) fun _ _ _ _ h => eqn_mem_project h

end Project

/-! ## Constrain -/

section Constrain

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- **The thesis' `Constrain` lemma**: the step applies, the assignment survives it, and the
measure *drops* — one equality constraint fewer, the first three components not rising. What the
lemma asks beyond the rule's own premises is that the assignment absorb the unifier (`hlv`), which
is how the step was guessed, and that the value it normalises be normal under it (`hnorm`). -/
theorem comp_constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {xs : List (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hlv : compFo μ lv = lv) (hnorm : ∀ i : ι, Normal R (Val.isubst lv u i))
    (hfin : RFinite (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv)
    (hfin' : RFinite (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv)
    (hstrat : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hstrat' : XTotStratSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XMainStep R (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
        (measOf R rc lv (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      rFun (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv
        ≤ rFun (Γ₁ ++ XItem.eq u v :: Γ₂) rc lv :=
  ⟨.constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars,
    XSatBy.constrain xs hlv hμ hnorm hsat,
    measLt_constrain hlv hfin hfin' hstrat hstrat' (xFactsStrat_constrain hstrat)
      (fun _ _ _ _ h => eqn_mem_constrain h),
    rFun_le_of_step xLevelsOk_constrain hfin hfin' rfl hlv (xFactsStrat_constrain hstrat)
      fun _ _ _ _ h => eqn_mem_constrain h⟩

end Constrain

end Procedure
