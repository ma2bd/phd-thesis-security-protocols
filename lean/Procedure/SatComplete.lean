import Procedure.Complete

/-!
# Satisfiability completeness without `Relate` or `Context-2`

When the question is **satisfiability** alone (rather than preserving a fixed solution `θ` modulo
`Ψ` for S-equivalence), neither `Relate` nor `Context-2` is needed (`PLAN-CH4.md`, §4a):

* **`Relate`** exists in `lem:comp_prio` solely to discharge `rSet = ∅` so that `Coalesce` and
  `Context` can establish `XLinkStep` (`XEqv` modulo `Ψ`). Satisfiability drops `XLinkStep`
  entirely, so `rSet`, `rFun`, `rStar`, `XTotStratEqns`, and `SoAvoids` disappear from the
  completeness argument.
* **`Context-2`** adds no environment rule (`xPars_block₂ = ∅`, `xFacts_block₂ = ∅`). When
  `decomp_rule_cases` lands in the `Context-2` branch (`r = ctx'[d.pars]`), the public context
  `ctx'` over the holes' existing sub-contexts already derives `rσ` from the **unchanged** system
  `Γ`, so `exists_xSatBy_context` at `Γf := Γ` produces a new solution `(rc', lv')` of `Γ` itself
  with strictly smaller `tMulti` — a zero-step semantic move, just like `comp_norm_free_vars`.

The completeness proof therefore runs on a **two-component** lexicographic measure
`(tMulti R lv Γ, cCount Γ)` using only the **three** main rules `Constrain`, `Narrowing`, and
`Context-1` (plus pending-set pre-resolution `PreSweepSpec` and `Discard` with clause (3)).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The two-component measure and invariant -/

/-- **Two-component semantic measure** for satisfiability completeness: `(tMulti, cCount)`. -/
noncomputable def satMeasOf [Fintype ι] (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : Multiset (STerm S α) × ℕ :=
  (tMulti R lv Γ, cCount Γ)

/-- Strict lexicographic order on `(tMulti, cCount)`. -/
def SatMeasLt (R : Rules S α) (m₁ m₂ : Multiset (STerm S α) × ℕ) : Prop :=
  MultiLt R m₁.1 m₂.1 ∨ (m₁.1 = m₂.1 ∧ m₁.2 < m₂.2)

theorem wellFounded_satMeasLt {R : Rules S α} (hsub : SubtermProperty R) :
    WellFounded (SatMeasLt R) := by
  refine Subrelation.wf (r := Prod.Lex (MultiLt R) (· < ·)) ?_
    (WellFounded.prod_lex (wellFounded_multiLt hsub) wellFounded_lt)
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ (h | ⟨rfl, h⟩)
  · exact Prod.Lex.left _ _ h
  · exact Prod.Lex.right _ h

section MeasureAndInv

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **Invariant carried by satisfiability completeness**: `XPhaseOkBut` without `avoids`. -/
structure XSatOk (Γ : XSystem S α ι) (rc : Subst S α α) : Prop where
  /-- Well-formedness of the extended system (`def:SCE`). -/
  wf : XSysWF Γ
  /-- Stratification invariant (`prop:inv_strat`). -/
  strat : XStrat Γ
  /-- First-order variables occurring in values are disjoint from introduced second-order names. -/
  sep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ
  /-- Non-parameter subterm invariant (`lem:nps`). -/
  nps : XNpsOk Γ
  /-- Every value term in `Γ` is well-formed with respect to its prefix. -/
  vals : XValsOk Γ
  /-- Each deduction variable's witness recipe respects its deduction level. -/
  levels : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p

theorem XSatOk.sigma {Γ : XSystem S α ι} {rc : Subst S α α} (h : XSatOk Γ rc) : XSigmaOk Γ :=
  xSigmaOk_of_vals h.wf h.vals

theorem XSatOk.ofPhaseOk {Γ : XSystem S α ι} {rc : Subst S α α} (h : XPhaseOk Γ rc) :
    XSatOk Γ rc :=
  ⟨h.wf, h.strat, h.sep, h.nps, h.vals, h.levels⟩

theorem XSatOk.step {Γ Δ : XSystem S α ι} {rc rc' : Subst S α α} (h : XSatOk Γ rc)
    (hstep : XStep Γ (some Δ))
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) : XSatOk Δ rc' :=
  ⟨xSysWF_of_step h.wf hstep, xStrat_of_step h.wf h.strat hstep, sep_of_step hstep h.sep,
    xNpsOk_of_step hstep h.nps,
    xValsOk_of_step h.vals (XTrans.pre (R := (∅ : Rules S α)) hstep), hlevels⟩

theorem XSatOk.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} {rc rc' : Subst S α α} (h : XSatOk (Γ₁ ++ XItem.know M t :: Γ₂) rc)
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M)
    (hmaxpar : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc p.1 p.2)) :
    XSatOk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) rc' := by
  have hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := h.wf.discard hN
  refine ⟨hwf', h.strat.discard, ?_, xNpsOk_discard h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α)) (.discard hded hN hprec)), ?_⟩
  · refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h.sep
    · rcases List.mem_append.mp hjt with hj | hj
      · exact valVars_subset_xValVars (List.mem_append_left _ hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · simp [XItem.valVars]
        · exact valVars_subset_xValVars (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · rcases List.mem_append.mp hjt with hj | hj
      · exact mem_xIntro_of_mem (List.mem_append_left _ hj) hp
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [XItem.intro_eqn] at hp; exact absurd hp (by simp)
        · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) hp
  · intro p hp
    have hpΓ : p ∈ xDed (Γ₁ ++ XItem.know M t :: Γ₂) := by
      rwa [xDed_eq_of_dedVar_none rfl Γ₁ Γ₂, ← xDed_eq_of_dedVar_none (it := XItem.eqn [] N M)
        rfl Γ₁ Γ₂]
    have hlev : XLevelsOk (Γ₁ ++ XItem.know M t :: Γ₂) (Γ₁ ++ XItem.eqn [] N M :: Γ₂) :=
      xLevelsOk_discard
    refine le_trans (hmaxpar p) ?_
    rw [maxpar_congr_levels hlev, hlev.2 p hpΓ hp]
    exact h.levels p hpΓ

theorem XSatOk.narrowing {R : Rules S α} {Γ Δ : XSystem S α ι} {rc : Subst S α α}
    (h : XSatOk Γ rc) (hstep : XNarrowStep R Γ Δ) : XSatOk Δ rc := by
  cases hstep with
  | mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    have hwf' := xSysWF_narrowing hrvars hunif hnar hnorm hxsnd hxsfresh h.nps h.wf
    refine ⟨hwf', xStrat_narrowing hrvars hunif hnar hnorm h.nps h.strat,
      sep_narrowing hrvars hnar hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hlfresh
        (fun p hp => xPhiVars_subset_xValVars _ (ht₀vars p hp)) h.sep,
      xNpsOk_narrowing hl hunif hnar hsupp hxs hnorm h.nps,
      xValsOk_of_step h.vals (XTrans.main (.narrowing hR hl hrvars hunif hnar hμ hsupp hxs
        hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars hμvars hmgu ht₀st)),
      fun p hp => ?_⟩
    have hpΓ := mem_xDed_narrowing hnar hp
    rw [maxpar_congr_levels (xLevelsOk_narrowing hnar), dedLevel_narrowing hnar hpΓ]
    exact h.levels p hpΓ

theorem XSatOk.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} {rc : Subst S α α}
    (h : XSatOk (Γ₁ ++ XItem.eq u v :: Γ₂) rc)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    XSatOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc := by
  have hstep : XMainStep (∅ : Rules S α) (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) :=
    .constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu
  refine ⟨h.wf.constrain hxsnd hxsfresh, xStrat_constrain h.strat,
    sep_constrain hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h.sep,
    xNpsOk_constrain hunif hsupp hxs h.nps,
    xValsOk_of_step h.vals (XTrans.main hstep), fun p hp => ?_⟩
  have hlev : XLevelsOk (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := xLevelsOk_constrain
  have hpΓ : p ∈ xDed (Γ₁ ++ XItem.eq u v :: Γ₂) := by
    rw [xDed_append, xDed_substFo, xDed_append, xDed_append] at hp
    rw [xDed_eq_of_dedVar_none (it := XItem.eq u v) rfl Γ₁ Γ₂, xDed_append]
    rcases hp with ((hp | hp) | hp) | hp
    · exact Or.inl hp
    · exact Or.inr hp
    · simp [xDed, XItem.dedVar] at hp
    · obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hp
      exact absurd hdv (dedVar_ne_of_mem_records _ jt hjt).2
  rw [maxpar_congr_levels hlev, hlev.2 p hpΓ hp]
  exact h.levels p hpΓ

theorem XSatOk.context₁ {R : Rules S α} {Γ Δ : XSystem S α ι} {rc rc' : Subst S α α}
    (h : XSatOk Γ rc) (hstep : XContext₁Step R Γ Δ)
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) : XSatOk Δ rc' := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    have hrvars : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hr
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew' : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnew q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnew q hq (Or.inl (Or.inr hc))
    have hwf' := xSysWF_context₁ (μ := μ) h.wf hrvars hsame hfresh
      (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hleg hunif hcovls hYnew' hYinj hxsnd hxsfresh
    exact ⟨hwf',
      xStrat_context₁ d hproper (by obtain ⟨q, hq, hsub, -⟩ := hr; exact ⟨q, hq, hsub⟩)
        hrules hsame hunif hYnew' h.strat,
      sep_context₁ d (fun p hp => by
          obtain ⟨q, hq, hsub, -⟩ := hr
          exact Set.mem_biUnion hq (Finset.mem_coe.mpr
            (Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hp))))
        hrules hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hYnew hqfresh h.sep,
      xNpsOk_context₁ hunif hsupp hxs h.nps,
      xValsOk_of_step h.vals (XTrans.main (.context₁ hR d hproper hr rcp rcp' zc Ys hrules
        hfresh hsame hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh
        hμimg hqfo hqfresh hμvars hmgu hμfix)),
      hlevels⟩

/-- **Away-frame data for satisfiability pre-resolution**: total stratification away from an
optional excused recipe (from `Context-1`), the away-ok condition, and the arity bound on
non-pre-resolved variables. No `rSet`, `XEqnsOk`, or `P` class is needed. -/
structure XSatPreData (k : ℕ) (exc : Option ((ν : S.Srt) × Term S α ν))
    (Γ : XSystem S α ι) : Prop where
  tot : XTotStratBut Γ exc
  away : XAwayOk Γ exc
  arity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k

end MeasureAndInv

/-! ## `cCount` invariance across pre-resolution and `Discard` -/

section CCountInv

theorem cCount_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    [DecidableEq (Sigma α)] :
    cCount (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) =
      cCount (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  rw [cCount_xSubstSo]
  simp only [cCount_append, cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.ded X₁ t) = false),
    cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.solSo X₂ (Term.var X₁)) = false),
    cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.ded X₂ t) = false)]

theorem cCount_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} [DecidableEq (Sigma α)] :
    cCount (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) =
      cCount (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
  have hof : cCount (List.ofFn fun i => XItem.ded (Xs i) (ts i)) = 0 := by
    rw [cCount, List.countP_eq_zero]
    intro it hit
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
    simp [XItem.isEq]
  rw [cCount_xSubstSo]
  simp only [cCount_append, hof, add_zero,
    cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.solSo X _) = false),
    cCount_cons_of_not_isEq (rfl : XItem.isEq (XItem.ded X _) = false)]

theorem cCount_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {M : Term S α τ}
    {t : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)} [DecidableEq (Sigma α)] :
    cCount (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) =
      cCount (Γ₁ ++ XItem.ded X t :: Γ₂) := by
  rw [cCount_append, cCount_xRecordsFo, add_zero, cCount_xSubstFo, cCount_xSubstSo]
  exact cCount_replace rfl

theorem cCount_constrain_lt {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} :
    cCount (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) <
      cCount (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  rw [cCount_append, cCount_xRecordsFo, add_zero, cCount_xSubstFo, cCount_append, cCount_append,
    cCount_append]
  have hnorm : cCount ([XItem.norm u] : XSystem S α ι) = 0 := rfl
  have heq : cCount (XItem.eq u v :: Γ₂) = cCount Γ₂ + 1 := by
    rw [cCount, List.countP_cons]; rfl
  rw [hnorm, add_zero, heq]
  omega

end CCountInv

/-! ## Pending-set pre-resolution for satisfiability -/

section SatPreSweep

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

omit [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **`Coalesce` step for satisfiability**: no `rSet` or `XLinkStep` needed. -/
theorem exists_sat_coalesce {Γ Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} {k : ℕ} {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hinv : XSatOk Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XSatPreData k exc Γ) :
    let Δ := xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
    ∃ rc' : Subst S α α, XStep Γ (some Δ) ∧ XSatOk Δ rc' ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧
      XSatPreData k (eSubst (oneSubst X₂ (Term.var X₁)) exc) Δ ∧
      MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧ cCount Δ = cCount Γ := by
  subst hdec
  set Γ := Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
  set Δ := xSubstSo (oneSubst X₂ (Term.var X₁))
    (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
  have hitX₁ : XItem.ded X₁ t ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ :=
    List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hstep : XStep Γ (some Δ) := .coalesce hne
  have hlev : XLevelsOk Γ Δ := xLevelsOk_coalesce hinv.wf
  have hbuild : ∃ rc' : Subst S α α, RcOk rc' Γ ∧ XSatBy E R false rc' lv Γ ∧
      rc' τ X₂ = rc' τ X₁ ∧ ∀ p : Sigma α, maxpar Γ (rc' p.1 p.2) ≤ maxpar Γ (rc p.1 p.2) := by
    rcases coalesce_cases Γ (rc τ X₁) (rc τ X₂) with heq | ⟨hmax, hnot⟩ | ⟨hmax, hnot⟩
    · exact ⟨rc, hrc, hsat, heq.symm, fun _ => le_rfl⟩
    · obtain ⟨rc', hrc', hsat', heq', -, hmaxpar, -, -, -⟩ :=
        exists_xSatBy_replace_recipe (Xa := X₂) (Xb := X₁) hinv.wf hinv.strat hrc hitX₂ hitX₁
          hmax hnot hsat
      exact ⟨rc', hrc', hsat', heq', hmaxpar⟩
    · obtain ⟨rc', hrc', hsat', heq', -, hmaxpar, -, -, -⟩ :=
        exists_xSatBy_replace_recipe (Xa := X₁) (Xb := X₂) hinv.wf hinv.strat hrc hitX₁ hitX₂
          hmax hnot hsat
      exact ⟨rc', hrc', hsat', heq'.symm, hmaxpar⟩
  obtain ⟨rc', hrc', hsat', hXeq, hmaxpar⟩ := hbuild
  have hwf' : XSysWF Δ := xSysWF_of_step hinv.wf hstep
  have hpars : xPars Δ = xPars Γ := by
    simp only [Δ, Γ, xPars_substSo, xPars_append,
      xPars_cons_of_par_none (rfl : XItem.par (XItem.ded X₁ t) = none),
      xPars_cons_of_par_none (rfl : XItem.par (XItem.solSo X₂ (Term.var X₁)) = none),
      xPars_cons_of_par_none (rfl : XItem.par (XItem.ded X₂ t) = none)]
  have hlevels' : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p := by
    intro p hp
    obtain ⟨hpΓ, hpX₂⟩ := mem_xDed_coalesce hinv.wf hp
    rw [maxpar_congr_levels hlev, dedLevel_coalesce hpX₂]
    exact le_trans (hmaxpar p) (hinv.levels p hpΓ)
  refine ⟨rc', hstep, hinv.step hstep hlevels', fun p hp => hrc' p (hpars ▸ hp),
    XSatBy.coalesce hXeq hsat',
    ⟨xTotStratBut_coalesce' hinv.wf hwf' hdata.tot,
      xAwayOk_coalesce' hinv.wf hwf' hdata.away,
      dedLevel_le_of_step hinv.wf hwf' hinv.strat hstep hdata.arity⟩,
    MultiLe.of_le tMulti_le_coalesce, cCount_coalesce⟩

omit [Subsingleton ι] in
/-- **Application step (`Imitate` or `Project`) for satisfiability**: no `rSet` or `XLinkStep`. -/
theorem exists_sat_app {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {k : ℕ} {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hinv : XSatOk Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XSatPreData k exc Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : PreCovAt Γ₁ Γ₂ X hf ts lv QP Cov) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (exc' : Option ((ν : S.Srt) × Term S α ν)),
      XStep Γ (some Δ) ∧ Cov Γ Δ ∧ XSatOk Δ rc' ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ XSatPreData k exc' Δ ∧
      MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧ cCount Δ = cCount Γ := by
  subst hdec
  set t₀ : Val S α ι τ := fun j => Term.app f hf fun i => ts i j
  set Γ := Γ₁ ++ XItem.ded X t₀ :: Γ₂
  have hit : XItem.ded X t₀ ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have hnps : (⟨τ, t₀⟩ : XVal S α ι) ∈ xNps Γ :=
    Or.inl ⟨X, hit, fun y hy => by
      have h1 := congrFun hy (Classical.arbitrary ι)
      exact absurd h1 (by simp [t₀])⟩
  have hdedF : ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ X ∧
      Val.isubst lv w = Val.isubst lv t₀ ∧ XDed (xFactsAway Γ k exc) N w := by
    cases exc with
    | none =>
      exact exists_xDed_restricted (xTotStratSys_of_but_none hinv.wf hdata.tot) hrc hsat hinv.levels
        hit (hdata.arity ⟨τ, X⟩ (mem_xVnps.mpr ⟨t₀, hit, Or.inl hnps⟩))
    | some _ =>
      exact exists_dedF_of_xVnps hinv.wf hdata.tot hrc hsat hinv.levels hdata.away hdata.arity
        τ X t₀ hit hnps
  obtain ⟨N₀, w₀, hN₀, hw₀, hded₀⟩ := hdedF
  rcases xDed_away_cases hN₀ hw₀ hded₀ with ⟨M, t, hmem, hXrc, heq⟩ |
    ⟨hpub, Ns, hNs, ss, hss, hdeds⟩
  · -- `Project`
    have hrule : XRule Γ M t := xRule_of_mem_xFactsStrat hmem.1
    obtain ⟨μ, xs, hQ, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ := hspec.unifier heq
    obtain ⟨hleg, hXM, hcovt, hμ, hfresh, himgsol⟩ :=
      project_data_of_unifier hinv.wf hinv.strat hrc hsat hinv.sep hrule
        (xTotStrat_of_mem_xFactsStrat hmem.1) hXrc hsupp hxs himg hvars
    set Δ := xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo xs μ
    have hstep : XStep Γ (some Δ) :=
      .project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hnd hfresh himgsol hvars hmgu
    have hwf' : XSysWF Δ := xSysWF_of_step hinv.wf hstep
    have hlevels' : ∀ p ∈ xDed Δ, maxpar Δ (rc p.1 p.2) ≤ dedLevel Δ p := by
      intro p hp
      obtain ⟨hpΓ, hpX⟩ := mem_xDed_project hinv.wf hp
      rw [maxpar_project (t₀ := t₀) (xs := xs), dedLevel_project (t₀ := t₀) hpX]
      exact hinv.levels p hpΓ
    refine ⟨Δ, rc, eSubst (oneSubst X M) exc, hstep,
      hspec.project hQ hrule hleg hXM hcovt hsupp himg hfresh
        (fun p hp q hq => (himgsol p hp q hq).2) hμ,
      hinv.step hstep hlevels', ?_, XSatBy.project xs hXrc hlv hμ hsat,
      ⟨xTotStratBut_project hinv.wf hwf' hleg (xLevelsOk_project hinv.wf) hdata.tot,
        xAwayOk_of_record (xLevelsOk_project hinv.wf)
          (xRecordOk_project hinv.wf hwf' hleg (xLevelsOk_project hinv.wf))
          (xPrecOf_xVnps_project hinv.wf hwf' hinv.strat hrule hsupp hxs hvars) hdata.away,
        dedLevel_le_of_step hinv.wf hwf' hinv.strat hstep hdata.arity⟩,
      MultiLe.of_le (tMulti_le_project hlv), cCount_project⟩
    intro p hp
    rw [xPars_project (t₀ := t₀)] at hp
    exact hrc p hp
  · -- `Imitate`
    obtain ⟨Xs, hXs, hXsnd⟩ := exists_fresh_family (fun i => S.argSort f i) (xVars_finite Γ)
    have hsub : xFactsAway Γ k exc ⊆ xFacts Term.idSubst (dsubstVars S α ι) Γ := by
      rintro q ⟨⟨it, hit', -, hfact⟩, -, -⟩
      exact List.mem_map.mpr ⟨it, hit', hfact⟩
    have hded : ∀ i, XDed (xFacts rc lv Γ) ((Ns i).subst rc) (Val.isubst lv (ts i)) := by
      intro i
      rw [← hss i]
      exact xDed_inst_of_syn hrc ((hdeds i).mono hsub)
    obtain ⟨rc₁, hagree, hmove, hrc₁, hX, hnew⟩ :=
      exists_imitate_data hrc hsat hXs hXsnd hNs hded
    set Δ := xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)
    have hstep : XStep Γ (some Δ) := .imitate hf hpub Xs ts hXs hXsnd
    have hwf' : XSysWF Δ := xSysWF_of_step hinv.wf hstep
    have hlev : XLevelsOk Γ Δ := xLevelsOk_imitate hinv.wf hXs
    have hlevels' : ∀ p ∈ xDed Δ, maxpar Δ (rc₁ p.1 p.2) ≤ dedLevel Δ p := by
      intro p hp
      rw [maxpar_congr_levels hlev]
      rcases mem_xDed_imitate hinv.wf hp with ⟨hpΓ, hpX⟩ | ⟨i, rfl⟩
      · have hpv : p ∈ xVars Γ :=
          mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))
        rw [hagree p hpv, dedLevel_imitate hpX (fun i hc => hXs i (hc ▸ hpv))]
        exact hinv.levels p hpΓ
      · rw [dedLevel_imitate_fresh hinv.wf hXs i]
        have hXd : (⟨τ, X⟩ : Sigma α) ∈ xDed Γ := List.mem_map.mpr ⟨_, hit, rfl⟩
        have hle : maxpar Γ (rc₁ (S.argSort f i) (Xs i)) ≤ maxpar Γ (rc τ X) := by
          have hmem : (⟨S.argSort f i, rc₁ (S.argSort f i) (Xs i)⟩ : STerm S α) ∈
              (rc τ X).subterms := by
            rw [← hagree ⟨τ, X⟩
              (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hXd))), hX]
            exact mem_subterms_of_isProperSubterm
              (IsProperSubterm.direct hf (fun j => rc₁ (S.argSort f j) (Xs j)) i)
          exact maxpar_le_of_mem_subterms hmem
        exact le_trans hle (hinv.levels ⟨τ, X⟩ hXd)
    refine ⟨Δ, rc₁, eSubst (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) exc, hstep,
      hspec.imitate hpub hXs hXsnd, hinv.step hstep hlevels', ?_,
      XSatBy.imitate hf hagree hX hnew hsat,
      ⟨xTotStratBut_imitate hinv.wf hwf' hXs hlev hdata.tot,
        xAwayOk_of_record hlev (xRecordOk_imitate hinv.wf hXs hlev)
          (xPrecOf_xVnps_imitate hinv.wf hwf') hdata.away,
        dedLevel_le_of_step hinv.wf hwf' hinv.strat hstep hdata.arity⟩,
      tMulti_le_imitate, cCount_imitate⟩
    intro p hp
    rw [xPars_substSo, xPars_imitate] at hp
    exact hrc₁ p hp

/-- **Pending-set pre-resolution sweep for satisfiability**: drives `(Γ, P)` to a pre-resolved
system `Λ` using `PreSweepSpec`, keeping `XSatOk`, `XSatBy`, `MultiLe`, and `cCount Λ = cCount Γ`.
-/
theorem exists_satPendResolved (Γ : XSystem S α ι) (P : Finset (Sigma α)) (rc : Subst S α α)
    {k : ℕ} {exc : Option ((ν : S.Srt) × Term S α ν)}
    (hP : XPendInv Γ P) (hinv : XSatOk Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XSatPreData k exc Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP PCov nextP PRun) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α),
      XPreStar Γ Λ ∧ PRun Γ P Λ ∧ XPreResolved Λ ∧ XSatOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      cCount Λ = cCount Γ := by
  classical
  let Rlt := Prod.Lex (InvImage (Prod.Lex (· < ·) (· < ·)) (preMeas (S := S) (α := α) (ι := ι)))
    (· < · : ℕ → ℕ → Prop)
  refine (WellFounded.prod_lex (wellFounded_preMeas (S := S) (α := α) (ι := ι))
      wellFounded_lt).induction
    (C := fun m : XSystem S α ι × ℕ =>
      ∀ (P₀ : Finset (Sigma α)) (rc₀ : Subst S α α)
        (exc₀ : Option ((ν : S.Srt) × Term S α ν)),
        P₀.card = m.2 → XPendInv m.1 P₀ → XSatOk m.1 rc₀ → RcOk rc₀ m.1 →
        XSatBy E R false rc₀ lv m.1 → XSatPreData k exc₀ m.1 →
        ∃ (Λ : XSystem S α ι) (rc' : Subst S α α),
          XPreStar m.1 Λ ∧ PRun m.1 P₀ Λ ∧ XPreResolved Λ ∧ XSatOk Λ rc' ∧ RcOk rc' Λ ∧
          XSatBy E R false rc' lv Λ ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv m.1) ∧
          cCount Λ = cCount m.1)
    (Γ, P.card) ?_ P rc exc rfl hP hinv hrc hsat hdata
  rintro ⟨Θ, n⟩ ih P₀ rc₀ exc₀ rfl hP₀ hinv₀ hrc₀ hsat₀ hdata₀
  cases hfp : findPending Θ P₀ with
  | none =>
    have hpre : XPreResolved Θ := xPreResolved_of_findPending_none hP₀ hfp
    exact ⟨Θ, rc₀, .refl Θ, hspec.done Θ P₀ hfp hpre, hpre, hinv₀, hrc₀, hsat₀, MultiLe.refl, rfl⟩
  | some s =>
    obtain ⟨Θ₁, it, Θ₂⟩ := s
    obtain ⟨hdec, ⟨τ, X, t, rfl, hXP⟩, -⟩ := findPending_eq_some hfp
    rcases partner_trichotomy Θ₁ Θ₂ X t with ⟨A, B, X', hpart⟩ | ⟨B, C, X', hpart⟩ | hno
    · -- Left partner: `Coalesce`
      have hdec' : Θ = A ++ XItem.ded X' t :: (B ++ XItem.ded X t :: Θ₂) := by
        rw [hdec, hpart.1, List.append_assoc, List.cons_append]
      set Δ := xSubstSo (oneSubst X (Term.var X'))
        (A ++ XItem.ded X' t :: (B ++ XItem.solSo X (Term.var X') :: Θ₂))
      obtain ⟨rc₁, hstep, hinv₁, hrc₁, hsat₁, hdata₁, ht₁, hc₁⟩ :=
        exists_sat_coalesce hdec' hpart.2.1 hinv₀ hrc₀ hsat₀ hdata₀
      have hP₁ : XPendInv Δ (nextP Θ Δ P₀) := hP₀.of_next hinv₁.wf (hspec.next P₀ hstep)
      have hlt : Rlt (Δ, (nextP Θ Δ P₀).card) (Θ, P₀.card) :=
        Prod.Lex.left _ _ (preMeas_lt_of_xStep hstep)
      obtain ⟨Λ, rc₂, hrun, hrunc, hpre, hinv₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
        ih (Δ, (nextP Θ Δ P₀).card) hlt (nextP Θ Δ P₀) rc₁ _ rfl hP₁ hinv₁ hrc₁ hsat₁ hdata₁
      exact ⟨Λ, rc₂, .head hstep hrun, hspec.head hstep (hspec.coalLeft hfp hpart) hrunc,
        hpre, hinv₂, hrc₂, hsat₂, MultiLe.trans ht₂ ht₁, hc₂.trans hc₁⟩
    · -- Right partner: `Coalesce`
      have hdec' : Θ = Θ₁ ++ XItem.ded X t :: (B ++ XItem.ded X' t :: C) := by
        rw [hdec, hpart.1]
      set Δ := xSubstSo (oneSubst X' (Term.var X))
        (Θ₁ ++ XItem.ded X t :: (B ++ XItem.solSo X' (Term.var X) :: C))
      obtain ⟨rc₁, hstep, hinv₁, hrc₁, hsat₁, hdata₁, ht₁, hc₁⟩ :=
        exists_sat_coalesce hdec' hpart.2.1.symm hinv₀ hrc₀ hsat₀ hdata₀
      have hP₁ : XPendInv Δ (nextP Θ Δ P₀) := hP₀.of_next hinv₁.wf (hspec.next P₀ hstep)
      have hlt : Rlt (Δ, (nextP Θ Δ P₀).card) (Θ, P₀.card) :=
        Prod.Lex.left _ _ (preMeas_lt_of_xStep hstep)
      obtain ⟨Λ, rc₂, hrun, hrunc, hpre, hinv₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
        ih (Δ, (nextP Θ Δ P₀).card) hlt (nextP Θ Δ P₀) rc₁ _ rfl hP₁ hinv₁ hrc₁ hsat₁ hdata₁
      exact ⟨Λ, rc₂, .head hstep hrun, hspec.head hstep (hspec.coalRight hfp hpart) hrunc,
        hpre, hinv₂, hrc₂, hsat₂, MultiLe.trans ht₂ ht₁, hc₂.trans hc₁⟩
    · -- No partner: bare variable drops from `P₀`; application fires `Imitate`/`Project`
      have ht := val_eq_diag t (Classical.arbitrary ι)
      cases hd : t (Classical.arbitrary ι) with
      | var x =>
        have htx : t = fun _ => Term.var x := by rw [ht, hd]
        subst htx
        have hP₁ : XPendInv Θ (P₀.erase ⟨τ, X⟩) := hP₀.erase_of_noPartner hdec hinv₀.wf hno
        have hlt : Rlt (Θ, (P₀.erase ⟨τ, X⟩).card) (Θ, P₀.card) :=
          Prod.Lex.right _ (Finset.card_erase_lt_of_mem hXP)
        obtain ⟨Λ, rc₂, hrun, hrunc, hpre, hinv₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
          ih _ hlt (P₀.erase ⟨τ, X⟩) rc₀ exc₀ rfl hP₁ hinv₀ hrc₀ hsat₀ hdata₀
        exact ⟨Λ, rc₂, hrun, hspec.drop hfp hno hrunc, hpre, hinv₂, hrc₂, hsat₂, ht₂, hc₂⟩
      | app f hf args =>
        have hta : t = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
          rw [ht, hd]
        subst hta
        obtain ⟨Δ, rc₁, exc₁, hstep, hcov, hinv₁, hrc₁, hsat₁, hdata₁, ht₁, hc₁⟩ :=
          exists_sat_app hdec hinv₀ hrc₀ hsat₀ hdata₀ (hspec.atApp hfp hno)
        have hP₁ : XPendInv Δ (nextP Θ Δ P₀) := hP₀.of_next hinv₁.wf (hspec.next P₀ hstep)
        have hlt : Rlt (Δ, (nextP Θ Δ P₀).card) (Θ, P₀.card) :=
          Prod.Lex.left _ _ (preMeas_lt_of_xStep hstep)
        obtain ⟨Λ, rc₂, hrun, hrunc, hpre, hinv₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
          ih _ hlt (nextP Θ Δ P₀) rc₁ exc₁ rfl hP₁ hinv₁ hrc₁ hsat₁ hdata₁
        exact ⟨Λ, rc₂, .head hstep hrun, hspec.head hstep hcov hrunc,
          hpre, hinv₂, hrc₂, hsat₂, MultiLe.trans ht₂ ht₁, hc₂.trans hc₁⟩

end SatPreSweep

/-! ## `Discard` saturation for satisfiability -/

section SatDiscard

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

omit [Nonempty ι] [Subsingleton ι] in
theorem exists_sat_step_discard {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {M₀ N : Term S α τ₀} {t₀ : Val S α ι τ₀} (hdec : Γ = Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hN : XDiscardable Γ₁ M₀ t₀ Γ₂ N)
    (hM₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ N.varFinset) :
    ∃ rc' : Subst S α α, XSatOk (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) rc' ∧
      XTotStratSys (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      RcOk rc' (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      XSatBy E R false rc' lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) ∧
      MultiLe R (tMulti R lv (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂)) (tMulti R lv Γ) ∧
      cCount (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) = cCount Γ := by
  subst hdec
  obtain ⟨hded, hopen, hprec⟩ := hN
  obtain ⟨X₀, hX₀⟩ := exists_fresh_sigma (xVars_finite (Γ₁ ++ XItem.know M₀ t₀ :: Γ₂)) τ₀
  obtain ⟨rc', hrc', hsat', -, hmaxpar, -, -, -⟩ :=
    exists_xSatBy_discard (X₀ := X₀) hinv.wf hinv.strat hrc hX₀ hopen hprec hM₀ hded hsat
  have hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M₀ :: Γ₂) := hinv.wf.discard hopen
  exact ⟨rc', hinv.discard hded hopen hprec hmaxpar, xTotStratSys_discard hinv.wf hwf' htot,
    hrc', hsat', MultiLe.of_le tMulti_le_discard, cCount_replace rfl⟩

omit [Subsingleton ι] in
theorem exists_satDiscarded (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Γ Λ ∧ XPrioResolved Λ ∧
      XSatOk Λ rc' ∧ XTotStratSys Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ cCount Λ = cCount Γ := by
  refine (InvImage.wf (xKnowSize (S := S) (α := α) (ι := ι)) wellFounded_lt).induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, XSatOk Θ rc₀ → XTotStratSys Θ → XPreResolved Θ →
      RcOk rc₀ Θ → XSatBy E R false rc₀ lv Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Θ Λ ∧ XPrioResolved Λ ∧
        XSatOk Λ rc' ∧ XTotStratSys Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Θ) ∧ cCount Λ = cCount Θ)
    Γ ?_ rc hinv htot hpre hrc hsat
  intro Θ ih rc₀ hinvΘ htotΘ hpreΘ hrcΘ hsatΘ
  by_cases hres : XPrioResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hres, hinvΘ, htotΘ, hrcΘ, hsatΘ, MultiLe.refl, rfl⟩
  obtain ⟨τ₀, M₀, t₀, hit, x₀, rfl⟩ :
      ∃ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XItem.know M₀ t₀ ∈ Θ ∧
        ∃ y : α τ₀, t₀ = fun _ => Term.var y := by
    by_contra hc
    exact hres ⟨hpreΘ, fun τ M t hit y hy => hc ⟨τ, M, t, hit, y, hy⟩⟩
  obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨X, hX, hN, hprec, hM₀⟩ := exists_discard_data hdec hinvΘ.wf hinvΘ.strat hpreΘ
  have hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) (Term.var X : Term S α τ₀)
      (fun _ => Term.var x₀ : Val S α ι τ₀) :=
    .fact (mem_xFactsSyn_iff.mpr (Or.inr ⟨X, rfl, List.mem_append_left _ hX⟩))
  have hstep : XDiscardStep Θ (Γ₁ ++ XItem.eqn [] (Term.var X) M₀ :: Γ₂) :=
    hdec ▸ XDiscardStep.mk hded hN (hdec ▸ hprec)
  obtain ⟨rc₁, hinv₁, htot₁, hrc₁, hsat₁, ht₁, hc₁⟩ :=
    exists_sat_step_discard hdec hinvΘ htotΘ hrcΘ hsatΘ ⟨hded, hN, hdec ▸ hprec⟩ hM₀
  have hpre₁ : XPreResolved (Γ₁ ++ XItem.eqn [] (Term.var X) M₀ :: Γ₂) :=
    xPreResolved_discard hstep hpreΘ
  obtain ⟨Λ, rc₂, hrun, hresΛ, hinvΛ, htotΛ, hrcΛ, hsatΛ, ht₂, hc₂⟩ :=
    ih _ (xKnowSize_of_xDiscardStep hstep) rc₁ hinv₁ htot₁ hpre₁ hrc₁ hsat₁
  exact ⟨Λ, rc₂, XDiscardStar.head hstep hrun, hresΛ, hinvΛ, htotΛ, hrcΛ, hsatΛ,
    MultiLe.trans ht₂ ht₁, hc₂.trans hc₁⟩

omit [Subsingleton ι] in
theorem exists_satDiscarded_policy (kc : ℕ) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPolicyRun kc Γ Λ ∧ XPrioResolved Λ ∧
      XSatOk Λ rc' ∧ XTotStratSys Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ cCount Λ = cCount Γ := by
  classical
  by_cases hcut : ∃ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ)
      (N : Term S α τ), Γ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = kc ∧
        (∀ y : α τ, M ≠ Term.var y) ∧ XDiscardable Λ₁ M t Λ₂ N
  · obtain ⟨Λ₁, Λ₂, τ, M, t, N, hdec, hlen, hnv, hN⟩ := hcut
    obtain ⟨rc₁, hinv₁, htot₁, hrc₁, hsat₁, ht₁, hc₁⟩ :=
      exists_sat_step_discard hdec hinv htot hrc hsat hN fun y hy => absurd hy (hnv y)
    have hpre₁ : XPreResolved (Λ₁ ++ XItem.eqn [] N M :: Λ₂) :=
      xPreResolved_discard (hdec ▸ hN.toStep) hpre
    obtain ⟨Λ, rc₂, hrun, hres, hinv₂, htot₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
      exists_satDiscarded _ rc₁ hinv₁ htot₁ hpre₁ hrc₁ hsat₁
    exact ⟨Λ, rc₂, xPolicyRun_of_step hdec hlen hN hrun, hres, hinv₂, htot₂, hrc₂, hsat₂,
      MultiLe.trans ht₂ ht₁, hc₂.trans hc₁⟩
  · obtain ⟨Λ, rc', hrun, hres, hinv', htot', hrc', hsat', ht, hc⟩ :=
      exists_satDiscarded Γ rc hinv htot hpre hrc hsat
    exact ⟨Λ, rc', xPolicyRun_of_not hcut hrun, hres, hinv', htot', hrc', hsat', ht, hc⟩

end SatDiscard

/-! ## `Context` for satisfiability: `Context-2` is a zero-step semantic move, `Context-1` fires -/

section SatContext

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The `Context` case for satisfiability**: at the data `exists_context_data` hands over,
either `decomp_rule_cases` lands in the `Context-2` branch — in which case `(rc, lv)` moves on the
**unchanged** system `Γ` with strictly smaller `tMulti` — or it lands in the `Context-1` branch and
fires a covered `Context-1` step. No `rSet`, `XTotStratEqns`, or `XLinkStep` is needed. -/
theorem exists_sat_context_of_data {Γ : XSystem S α ι} (i₀ : ι)
    (hsubp : SubtermProperty R) (hterm : Terminating R)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XSatOk Γ rc) (hres : XPreResolved Γ) (htot : XTotStratSys Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} (hit : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ)
    (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    {C : Term S α τ₀} {rcp : Subst S α α} {vv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {υ₁ : S.Srt} {f : S.Op} (hf : S.resSort f = υ₁)
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {l r : Term S α υ₁} {σ : Subst S α α} (d : Decomp l)
    (hC : PubTerm C)
    (hCrec : (C.subst rcp).subst rc = rc τ₀ X₀) (hCval : Val.isubst lv (dsubst vv C) = lv τ₀ x₀)
    (hrules : ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2))
    (hmemC : (⟨υ₁, Term.app f hf Cs⟩ : (ν : S.Srt) × Term S α ν) ∈ C.subterms)
    (hR : (⟨υ₁, l, r⟩ : Rule S α) ∈ R) (hproper : d.Proper)
    (hmatch : l.subst σ = (Term.app f hf Cs).subst (fun υ y => Val.isubst lv (vv υ y) i₀))
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hrvars : ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hnormpars : ∀ q ∈ d.pars, Normal R ((q.2).subst σ))
    (hholes : ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
      ∃ c : Term S α q.1, PubTerm c ∧
        ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
        (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
        c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
        (q ∈ d.ls → ∃ w : α q.1, c = Term.var w))
    (Q : (∀ τ : S.Srt, Term S α τ → Val S α ι τ) → Subst S α α → List (Sigma α) → Prop)
    (hunifier : ∀ {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (∀ q ∈ d.ls, Val.isubst lv' (tv' q.1 q.2) = Val.isubst lv' (fun _ => q.2)) →
      (∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv' q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
        p ∉ xIntro Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv' q.1 q.2), p ∈ xVars Γ) →
      ∃ (μ' : Subst S α α) (xs' : List (Sigma α)), Q tv' μ' xs' ∧
        (∀ q ∈ d.ls, Val.isubst (diag μ') (tv' q.1 q.2)
          = Val.isubst (diag μ') (fun _ => q.2)) ∧
        (∀ p : Sigma α, p ∉ xs' → μ' p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs', ∃ q ∈ d.ls, p ∈ Val.vars (tv' q.1 q.2) ∪ ↑(q.2).varFinset) ∧ xs'.Nodup ∧
        (∀ p ∈ xs', p ∉ xIntro Γ) ∧
        (∀ p ∈ xs', ∀ q ∈ (μ' p.1 p.2).varFinset, q ∉ xs' ∧ q ∉ xSolved Γ) ∧
        (∀ p ∈ xs', ∀ w ∈ (μ' p.1 p.2).varFinset,
          ∃ q ∈ d.ls, w ∈ Val.vars (tv' q.1 q.2) ∪ ↑(q.2).varFinset) ∧
        (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
          (∀ q ∈ d.ls, Val.isubst lv₂ (tv' q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
            compFo μ' lv₂ = lv₂) ∧
        (∀ i : ι, Mgu μ' (d.ls.map fun q => (⟨q.1, tv' q.1 q.2 i, q.2⟩ : Rule S α))) ∧
        ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv' q.1 q.2 i) →
          ∀ p ∈ xVars Γ, μ' p.1 p.2 = Term.var p.2)
    (Cov₁ : XSystem S α ι → XSystem S α ι → XSystem S α ι → Prop)
    (hcov₁ : ∀ {Γ₁' Γ₂' : XSystem S α ι} {rcp₀ rcp₁ : Subst S (Hole S α) α} {zc₀ : Subst S α α}
      {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys' : (q : Sigma (Hole S α)) → α q.1}
      {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₁Prem R Γ₁' Γ₂' (r := r) d rcp₀ rcp₁ zc₀ tv' Ys' μ' xs' →
      Cov₁ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₁ Ys' rcp₀ rcp₁ r ++ Γ₂') ++ xRecordsFo xs' μ')) :
    (∃ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XSatOk Γ rc' ∧ RcOk rc' Γ ∧ XSatBy E R false rc' lv' Γ ∧
        MultiLt R (tMulti R lv' Γ) (tMulti R lv Γ)) ∨
    (∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XContext₁Step R Γ Δ ∧ XSatOk Δ rc' ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧
        (∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
          XSatPreData (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) (some ⟨ν₀, M₀⟩) Δ) ∧
        ∃ Γ₁ Γ₂ : XSystem S α ι, Γ = Γ₁ ++ Γ₂ ∧ Cov₁ Γ₁ Γ₂ Δ) := by
  classical
  have hwf := hinv.wf; have hstrat := hinv.strat; have hsep := hinv.sep
  have hsig := hinv.sigma; have hlevel := hinv.levels
  obtain ⟨Γ₁, Γ₂, hsplit⟩ := List.append_of_mem hit
  subst hsplit
  subst hf
  set Γz : XSystem S α ι := Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂
  have hlegvv : ∀ p ∈ C.varFinset,
      XRecipeOpen Γ₁ (rcp p.1 p.2) ∧ Val.vars (vv p.1 p.2) ⊆ xCovered Γ₁ :=
    fun p hp => xRecipeOpen_of_pub_ctx hwf hstrat htot hrc hsat hCrec hrules hp
  have hvarsC : ∀ p ∈ (Term.app f rfl Cs).varFinset, p ∈ C.varFinset :=
    fun p hp => Term.varFinset_subset_of_mem_subterms hmemC hp
  have htotholes : ∀ q : Sigma (Hole S α), ∃ c : Term S α q.1,
      HoleIn q d.ctx → PubTerm c ∧
        (↑c.varFinset : Set (Sigma α)) ⊆ ↑(Term.app f rfl Cs).varFinset ∧
        (⟨q.1, c⟩ : (ν : S.Srt) × Term S α ν) ∈ (Term.app f rfl Cs).subterms ∧
        c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
        (q ∈ d.ls → ∃ w : α q.1, c = Term.var w) := by
    intro q
    by_cases hq : HoleIn q d.ctx
    · obtain ⟨c, h1, h2, h3, h4, h5⟩ := hholes q hq
      exact ⟨c, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨Term.var (Classical.arbitrary (α q.1)), fun hc => absurd hc hq⟩
  choose cf hcf using htotholes
  have hcfproper : ∀ q ∈ d.pars, IsProperSubterm (cf q) (Term.app f rfl Cs) := fun q hq =>
    isProperSubterm_of_hole_ctx d hproper hmatch hq
      (hcf q (d.holeIn_of_mem_pars hq)).2.2.1 (hcf q (d.holeIn_of_mem_pars hq)).2.2.2.1
  have hlsp : ∀ q ∈ d.ls, q ∈ d.pars := fun q hq => by
    rw [Decomp.pars]; exact List.mem_append_left _ (List.mem_append_left _ hq)
  have hlsdata : ∀ q ∈ d.ls, ∃ (M : Term S α q.1) (t : Val S α ι q.1),
      XRule Γz M t ∧ XRecipeOpen Γ₁ M ∧ Val.vars t ⊆ xCovered Γ₁ ∧
        Val.isubst lv t i₀ = (q.2).subst σ ∧
        (fun (q' : Sigma (Hole S α)) (M' : Term S α q'.1) => M' = (cf q').subst rcp) q M := by
    intro q hq
    obtain ⟨w, hcfw⟩ := (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.2 hq
    have hwmem : (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset :=
      Finset.mem_coe.mp ((hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.1 (Finset.mem_coe.mpr (by
        rw [hcfw, Term.varFinset_var]; exact Finset.mem_singleton_self _)))
    refine ⟨(cf q).subst rcp, dsubst vv (cf q), ?_, ?_, ?_, ?_, rfl⟩
    · rw [hcfw, Term.subst_var, dsubst_var]; exact hrules _ (hvarsC _ hwmem)
    · rw [hcfw, Term.subst_var]; exact (hlegvv _ (hvarsC _ hwmem)).1
    · rw [hcfw, dsubst_var]; exact (hlegvv _ (hvarsC _ hwmem)).2
    · have h1 : Val.isubst lv (dsubst vv (cf q)) i₀ =
          (cf q).subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        rw [Val.isubst, dsubst, Term.subst_subst]; rfl
      rw [h1]; exact (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.1
  have hVfin : (xVars Γz ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α))).Finite :=
    (xVars_finite _).union
      (Set.Finite.biUnion d.pars.finite_toSet fun q' _ => (q'.2).varFinset.finite_toSet)
  obtain ⟨rp, rp', zc, tv, Ys, hrulesls, hYfresh, hsameH, hzpub, hzc, hzfix, hlegls, hcovls,
    hmatchls, hPls, hYnew, hYinj⟩ :=
    exists_hole_data (P := fun (q' : Sigma (Hole S α)) (M' : Term S α q'.1) =>
        M' = (cf q').subst rcp) i₀ d hcst hlsdata hVfin
  obtain ⟨lv₁, hlv₁Γ, hlv₁V, hlv₁m⟩ := exists_lv_match lv σ l.varFinset hlfresh
  have hholevars : ∀ q ∈ d.pars, (↑(q.2).varFinset : Set (Sigma α)) ⊆ ↑l.varFinset :=
    fun q hq => d.varFinset_subset_of_mem_pars hq
  have htvΓ : ∀ q ∈ d.ls, Val.isubst lv₁ (tv q.1 q.2) = Val.isubst lv (tv q.1 q.2) :=
    fun q hq => isubst_congr_of_vars fun p hp => hlv₁Γ p
      (mem_xVars_of_mem_xCovered (by rw [xCovered_append]; exact Or.inl (hcovls q hq hp)))
  have hunif₀ : ∀ q ∈ d.ls, Val.isubst lv₁ (tv q.1 q.2)
      = Val.isubst lv₁ (fun _ => q.2 : Val S α ι q.1) := by
    intro q hq
    rw [htvΓ q hq, hlv₁m (q.2) (hholevars q (hlsp q hq)),
      val_eq_diag (Val.isubst lv (tv q.1 q.2)) i₀, hmatchls q hq]
  have hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro Γz := by
    intro q hq p hp
    rcases hp with hp | hp
    · exact hsep p (mem_xValVars_of_mem_xCovered
        (by rw [xCovered_append]; exact Or.inl (hcovls q hq hp)))
    · exact fun hc => hlfresh p (Finset.mem_coe.mp (hholevars q (hlsp q hq) hp))
        (mem_xVars_of_mem_xIntro hc)
  have hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γz :=
    fun q hq p hp => hlfresh p (Finset.mem_coe.mp (hholevars q (hlsp q hq) (Finset.mem_coe.mpr hp)))
  have htvsys : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), p ∈ xVars Γz :=
    fun q hq p hp => mem_xVars_of_mem_xCovered
      (by rw [xCovered_append]; exact Or.inl (hcovls q hq hp))
  obtain ⟨μ, xs, hQ, hunif, hsupp, hxs, hxsnd, hxsfresh, hμimg, hμvars, habs⟩ :=
    hunifier hunif₀ hintro hlsfresh htvsys
  have hYΓ : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars Γz :=
    fun q hq hc => hYnew q hq (Or.inl hc)
  obtain ⟨rc₁, hrc₁, hrc₁off, hrc₁Y⟩ :=
    exists_rc_fam hrc (n := {q : Sigma (Hole S α) // q ∈ d.ys})
      (fun k => k.1.1) (fun k => Ys k.1) (fun k => ((cf k.1).subst rcp).subst rc)
      (fun k k' h => Subtype.ext (hYinj k.1 (List.mem_append_left _ k.2) k'.1
        (List.mem_append_left _ k'.2) h))
      (fun k hc => hYΓ k.1 (List.mem_append_left _ k.2)
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))))
  have hrc₁Γ : ∀ p ∈ xVars Γz, rc₁ p.1 p.2 = rc p.1 p.2 :=
    fun p hp => hrc₁off p fun k hc => hYΓ k.1 (List.mem_append_left _ k.2) (hc ▸ hp)
  have hdedΓ : ∀ p ∈ xDed Γz, p ∈ xVars Γz :=
    fun p hp => mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
  have hlevel₁ : ∀ p ∈ xDed Γz, maxpar Γz (rc₁ p.1 p.2) ≤ dedLevel Γz p := by
    intro p hp; rw [hrc₁Γ p (hdedΓ p hp)]; exact hlevel p hp
  have hrecvars : ∀ p ∈ C.varFinset, ∀ q ∈ (rcp p.1 p.2).varFinset, q ∈ xVars Γz := by
    intro p hp q hq
    rcases (hwf.xRecipeOpen_of_xRule (hrules p hp)).2 (Finset.mem_coe.mpr hq) with hc | hc
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
  have hCrec₁ : (C.subst rcp).subst rc₁ = rc₁ τ₀ X₀ := by
    rw [hrc₁Γ (⟨τ₀, X₀⟩ : Sigma α) (hdedΓ _ (List.mem_map.mpr ⟨_, hit, rfl⟩)), ← hCrec]
    refine Term.subst_congr fun q hq => ?_
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    exact hrc₁Γ q (hrecvars p hp q hq)
  have hsat₁ : XSatBy E R false rc₁ lv Γz := hsat.congr_rc hrc₁Γ
  obtain ⟨W, hWfresh⟩ := exists_fresh_sigma ((xVars_finite Γz).union C.varFinset.finite_toSet)
    (S.resSort f)
  obtain ⟨hh, hhfresh⟩ := exists_fresh_sigma ((xVars_finite Γz).union l.varFinset.finite_toSet)
    (S.resSort f)
  obtain ⟨c, hcsub, hcsubVal, hholeocc⟩ :=
    exists_ctxHole (Cs := Cs) (W := W) (h := hh) hwf hstrat hres hrc₁ hlevel₁ hC hCrec₁ hCval
      hrules hmemC (fun hc => hWfresh (Or.inl hc))
      (fun hc => hWfresh (Or.inr (Finset.mem_coe.mpr hc))) (fun hc => hhfresh (Or.inl hc))
  have hhne : ∀ p ∈ l.varFinset, p ≠ (⟨S.resSort f, hh⟩ : Sigma α) :=
    fun p hp hc => hhfresh (Or.inr (Finset.mem_coe.mpr (hc ▸ hp)))
  have hlv₂Γ : ∀ p ∈ xVars Γz, updSubst lv₁ hh c.subVal p.1 p.2 = lv p.1 p.2 := fun p hp => by
    rw [updSubst_of_ne _ _ _ _ (fun hc => hhfresh (Or.inl (hc ▸ hp)))]; exact hlv₁Γ p hp
  have hlv₂l : ∀ p ∈ l.varFinset, updSubst lv₁ hh c.subVal p.1 p.2 = fun _ => σ p.1 p.2 :=
    fun p hp => by rw [updSubst_of_ne _ _ _ _ (hhne p hp)]; exact hlv₁V p hp
  have hlv₂m : ∀ {τ : S.Srt} (m : Term S α τ), ↑m.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) →
      Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => m : Val S α ι τ) = fun _ => m.subst σ := by
    intro τ m hm; funext i; rw [Val.isubst]
    exact Term.subst_congr fun p hp => congrFun (hlv₂l p (Finset.mem_coe.mp (hm hp))) i
  have hmonoΓ₁ : xPars Γ₁ ∪ xDed Γ₁ ⊆ xPars Γz ∪ xDed Γz := by
    simp only [Γz, xPars_append, xDed_append]; intro p hp; simp only [Set.mem_union] at hp ⊢; tauto
  have hnorm₀ : ∀ p ∈ l.varFinset, ∀ i : ι, Normal R (updSubst lv₁ hh c.subVal p.1 p.2 i) := by
    intro p hp i; rw [hlv₂l p hp]
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset (θ := fun _ m => m) d.ctx
      (by rw [d.inst]; exact hp)
    exact normal_of_mem_subterms (hnormpars q (d.mem_pars_of_holeIn hq))
      (q := ⟨p.1, σ p.1 p.2⟩) (mem_subterms_of_mem_varFinset hpq)
  have hkey₀ : ∀ i : ι, Relation.ReflTransGen (Step R)
      (l.subst fun ν z => updSubst lv₁ hh c.subVal ν z i)
      (r.subst fun ν z => updSubst lv₁ hh c.subVal ν z i) := by
    intro i
    change Relation.ReflTransGen (Step R)
      (Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => l) i)
      (Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => r) i)
    rw [congrFun (hlv₂m l (fun p hp => hp)) i, congrFun (hlv₂m r hrvars) i]
    exact Relation.ReflTransGen.single (Step.rule σ hR)
  have hyzp : ∀ q ∈ d.ys ++ d.zs, q ∈ d.pars := fun q hq => by
    rw [Decomp.pars]
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  have hYrc₁ : ∀ q ∈ d.ys, rc₁ q.1 (Ys q) = ((cf q).subst rcp).subst rc₁ := by
    intro q hq; rw [hrc₁Y ⟨q, hq⟩]
    refine Term.subst_congr fun z hz => ?_
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact (hrc₁Γ z (hrecvars p (hvarsC p ((hcf q (d.holeIn_of_mem_pars
      (hyzp q (List.mem_append_left _ hq)))).2.1 (Finset.mem_coe.mpr hp))) z hz)).symm
  have hsubl : ∀ i : ι, c.subVal i = l.subst σ := by
    intro i
    have h1 : c.subVal i = (Term.app f rfl Cs).subst (fun υ y => Val.isubst lv (vv υ y) i) := by
      rw [hcsubVal, Val.isubst, dsubst, Term.subst_subst]; rfl
    rw [h1, Subsingleton.elim i i₀, ← hmatch]
  have hpars' : ∀ q ∈ d.pars, q ∈ d.ls ++ d.ys ++ d.zs := fun q hq => by
    rw [Decomp.pars] at hq; exact hq
  have hunif₂ : ∀ q ∈ d.ls, Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2)
      = Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2 : Val S α ι q.1) := by
    intro q hq
    have h1 : Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) = Val.isubst lv₁ (tv q.1 q.2) :=
      isubst_congr_of_vars fun p hp => updSubst_of_ne _ _ _ _ fun hceq =>
        hhfresh (Or.inl (hceq ▸ mem_xVars_of_mem_xCovered
          (by rw [xCovered_append]; exact Or.inl (hcovls q hq hp))))
    have h2 : Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2 : Val S α ι q.1)
        = Val.isubst lv₁ (fun _ => q.2) := by
      refine isubst_congr_of_vars fun p hp => ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact updSubst_of_ne _ _ _ _ (hhne p (Finset.mem_coe.mp (hholevars q (hlsp q hq)
        (Finset.mem_coe.mpr (by simpa using hi)))))
    rw [h1, h2]; exact hunif₀ q hq
  have hx₀Γ : (⟨τ₀, x₀⟩ : Sigma α) ∈ xVars Γz :=
    mem_xVars_of_mem_xValVars (Set.mem_biUnion hit (by
      rw [XItem.valVars]
      exact Set.mem_iUnion.mpr ⟨i₀, by
        rw [Finset.mem_coe, Term.varFinset_var]; exact Finset.mem_singleton_self _⟩))
  have hnosol : ∀ p ∈ xPars Γz ∪ xDed Γz, ∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γz := by
    intro p hp M hM
    have hsolSo : p ∈ xSolvedSo Γz := List.mem_map.mpr ⟨XItem.solSo p.2 M, hM, rfl⟩
    rcases hp with hc | hc
    · exact hwf.not_mem_xSolvedSo hc hsolSo
    · obtain ⟨it, hit', hdv⟩ := List.mem_map.mp hc; exact hsig.deds it hit' p hdv hsolSo
  have hparsΓ₁ : xPars Γ₁ ⊆ xPars Γz := by rw [xPars_append]; exact Set.subset_union_left
  have hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γz :=
    fun q hq p hp => hlfresh p (Finset.mem_coe.mp (hholevars q hq (Finset.mem_coe.mpr hp)))
  have hcfopen : ∀ q ∈ d.pars, XRecipeOpen Γ₁ ((cf q).subst rcp) := fun q hq =>
    recipeIn_subst (hcf q (d.holeIn_of_mem_pars hq)).1 fun p hp =>
      (hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hq)).2.1 hp))).1
  have hYrecipe : ∀ q ∈ d.ys, XRecipe Γz (rc₁ q.1 (Ys q)) := fun q hq => by
    rw [hrc₁Y ⟨q, hq⟩]
    exact xRecipe_subst hrc hsat
      (RecipeIn.mono hmonoΓ₁ (hcfopen q (hyzp q (List.mem_append_left _ hq))))
  have hdisp : ∀ p ∈ xPars Γz ∪ xDed Γz, p ∈ xDed Γz ∨ RecipeIn (xPars Γz) (rc₁ p.1 p.2) := by
    intro p hp
    rcases hp with hc | hc
    · refine Or.inr ?_
      rw [hrc₁Γ p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))),
        hrc p hc]
      refine ⟨pubTerm_var _, fun z hz => ?_⟩
      obtain rfl : z = p := by simpa using hz
      exact hc
    · exact Or.inl hc
  have hNvarsOf : ∀ {τ : S.Srt} (D : Term S (Hole S α) τ) (rr : Subst S (Hole S α) α),
      (∀ q : Sigma (Hole S α), HoleIn q D → q ∈ d.pars) →
      (∀ q ∈ d.ls, rr q.1 q.2 = rp q.1 q.2) →
      (∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rr q.1 q.2).varFinset,
        p ∈ xDed Γz ∨ RecipeIn (xPars Γz) (rc₁ p.1 p.2)) →
      ∀ p ∈ (D.subst rr).varFinset, p ∈ xDed Γz ∨ RecipeIn (xPars Γz) (rc₁ p.1 p.2) := by
    intro τ D rr hD hlseq hyzeq p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset D hp
    rcases List.mem_append.mp (hpars' q (hD q hq)) with h | h
    · rcases List.mem_append.mp h with h | h
      · rw [hlseq q h] at hpq; exact hdisp p (hmonoΓ₁ ((hlegls q h).2 (Finset.mem_coe.mpr hpq)))
      · exact hyzeq q (List.mem_append_left _ h) p hpq
    · exact hyzeq q (List.mem_append_right _ h) p hpq
  have hrp' : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rp' q.1 q.2).varFinset, p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro q hq p hp
    rcases List.mem_append.mp hq with h | h
    · rw [hsameH q (List.mem_append_right _ h), hYfresh q (List.mem_append_left _ h),
        Term.varFinset_var, Finset.mem_singleton] at hp; exact hp
    · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
      exact absurd hp (Finset.notMem_empty p)
  have hYnotin : ∀ q ∈ d.ys,
      (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ q.1 (Ys q)).subterms := by
    intro q hq; rw [hcsub, hYrc₁ q hq]
    exact not_mem_subterms_of_isProperSubterm
      (((hcfproper q (hyzp q (List.mem_append_left _ hq))).subst rcp).subst rc₁)
  have hcfnotin : ∀ q ∈ d.pars, ∀ z ∈ ((cf q).subst rcp).varFinset,
      (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ z.1 z.2).subterms := by
    intro q hq z hz; rw [hcsub]
    exact not_mem_subterms_of_isProperSubterm
      (isProperSubterm_rc_of_hole (hcf q (d.holeIn_of_mem_pars hq)).2.1 hz)
  have hdvΓ : ∀ q ∈ d.pars, ∀ p ∈ Val.vars (dsubst vv (cf q)), p ∈ xVars Γz := by
    intro q hq p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [Finset.mem_coe, dsubst, Term.varFinset_subst, Finset.mem_biUnion] at hi
    obtain ⟨z, hz, hi⟩ := hi
    exact mem_xVars_of_mem_xValVars (Set.mem_biUnion
      (hrules z (hvarsC z ((hcf q (d.holeIn_of_mem_pars hq)).2.1 hz)))
      (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hi⟩))
  have hdvσ : ∀ q ∈ d.pars,
      Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q)) = fun _ => (q.2).subst σ := by
    intro q hq
    have h1 : Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))
        = Val.isubst lv (dsubst vv (cf q)) :=
      isubst_congr_of_vars fun p hp => hlv₂Γ p (hdvΓ q hq p hp)
    rw [h1]; funext i
    have h2 : Val.isubst lv (dsubst vv (cf q)) i
        = (cf q).subst fun υ z => Val.isubst lv (vv υ z) i := by
      rw [Val.isubst, dsubst, Term.subst_subst]; rfl
    rw [h2, Subsingleton.elim i i₀, (hcf q (d.holeIn_of_mem_pars hq)).2.2.2.1]
  have hPlsw : ∀ q ∈ d.ls, ∃ w : α q.1,
      (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset ∧ rp q.1 q.2 = rcp q.1 w := by
    intro q hq
    obtain ⟨w, hcfw⟩ := (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.2 hq
    refine ⟨w, Finset.mem_coe.mp ((hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.1
      (Finset.mem_coe.mpr (by rw [hcfw, Term.varFinset_var]; exact Finset.mem_singleton_self _))),
      ?_⟩
    rw [hPls q hq, hcfw, Term.subst_var]
  rcases decomp_rule_cases hsubp hR d with hctx2 | hrsub
  · -- **`Context-2` branch**: zero-step semantic move on the unchanged system `Γz`!
    left
    obtain ⟨ctx', hctx'pub, hctx'inst, hctx'vars⟩ := hctx2
    have hlegf : XRulesLegal Γz := xRulesLegal_of_wf hwf hstrat
    have hstratf : ∀ (ν : S.Srt) (M : Term S α ν) (t : Val S α ι ν), XRule Γz M t →
        XRuleOkOn Γz M t := fun _ _ _ hrule =>
      ⟨(hstrat _ hrule).1, fun x hx _ => (hstrat _ hrule).2 x hx⟩
    have hΓext : ∀ it ∈ Γz, ∀ q ∈ XItem.recipeVars it, ∀ M : Term S α q.1,
        XItem.solSo q.2 M ∉ Γz := fun it hit' q hq M hM =>
      hsig.recipes it hit' q hq (List.mem_map.mpr ⟨_, hM, rfl⟩)
    obtain ⟨rpc, hrpc⟩ : ∃ rr : Subst S (Hole S α) α,
        ∀ q : Sigma (Hole S α), rr q.1 q.2 = (cf q).subst rcp :=
      ⟨fun υ m => (cf ⟨υ, m⟩).subst rcp, fun _ => rfl⟩
    have hrpcls : ∀ q ∈ d.ls, rpc q.1 q.2 = rp q.1 q.2 :=
      fun q hq => (hrpc q).trans (hPls q hq).symm
    have hNpub : PubTerm (ctx'.subst rpc) :=
      (recipeIn_subst_holes (V := Set.univ) hctx'pub (allHoles_iff.mpr fun q hq =>
        ⟨by rw [hrpc]; exact (hcfopen q (hctx'vars q hq)).1, fun _ _ => Set.mem_univ _⟩)).1
    have hNvars := hNvarsOf ctx' rpc hctx'vars hrpcls (fun q hq p hp => by
      rw [hrpc] at hp
      exact hdisp p (hmonoΓ₁ ((hcfopen q (hyzp q hq)).2 (Finset.mem_coe.mpr hp))))
    have hcmp := not_mem_subterms_and_subset_of_isProperSubterm
      (isProperSubterm_rc_ctx (rr := rpc) (rc' := rc₁) (D := ctx') d hctx'vars
        (fun q hq => by rw [hrpcls q hq]; exact hPlsw q hq)
        (fun q hq p hp => by
          rw [hrpc] at hp
          exact isProperSubterm_rc_of_hole
            (hcf q (d.holeIn_of_mem_pars (hyzp q hq))).2.1 hp))
    have hMN : ∀ p ∈ (ctx'.subst rpc).varFinset,
        (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms :=
      fun p hp => by rw [hcsub]; exact hcmp.1 p hp
    have hmaxN : ∀ {ι' : Type} {Δ : XSystem S α ι'},
        maxpar Δ ((ctx'.subst rpc).subst rc₁) ≤ maxpar Δ (c.sub.subst rc₁) := fun {_ _} => by
      rw [hcsub, maxpar, maxpar]; exact Finset.sup_mono hcmp.2
    have hNded : ∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        RcOk rc'' Γz →
        (∀ p : Sigma α,
          (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms →
            rc'' p.1 p.2 = rc₁ p.1 p.2) →
        XDed (xFacts rc'' lv'' Γz) ((ctx'.subst rpc).subst rc'')
          (Val.isubst lv'' (dsubstH (fun q => dsubst vv (cf q)) ctx')) := by
      intro rc'' lv'' hrc'' _
      rw [Term.subst_subst, isubst_dsubstH]
      refine xDed_subst_holes_of_pub hctx'pub (allHoles_iff.mpr fun q hq => ?_)
      have hqp := hctx'vars q hq
      rw [hrpc q]
      exact xDed_pub_ctx_of_xRules (hcf q (d.holeIn_of_mem_pars hqp)).1
        (fun p hp => hrules p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hqp)).2.1 hp))) rc'' lv''
        hrc''
    have huvσ : Val.isubst (updSubst lv₁ hh c.subVal)
        (dsubstH (fun q => dsubst vv (cf q)) ctx') = fun _ => r.subst σ := by
      rw [isubst_dsubstH]; funext i
      have h1 : dsubstH
            (fun q => Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))) ctx' i
          = ctx'.subst fun υ m =>
              Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf ⟨υ, m⟩)) i := rfl
      have h2 : ctx'.subst (fun υ (m : Hole S α υ) =>
            Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf ⟨υ, m⟩)) i)
          = ctx'.subst fun υ (m : Hole S α υ) => m.subst σ :=
        Term.subst_congr_holes (allHoles_iff.mpr fun q hq =>
          congrFun (hdvσ q (hctx'vars q hq)) i)
      rw [h1, h2, ← hctx'inst, Term.subst_subst]
    have hmove : ∀ i : ι, c.subVal i ≠ Val.isubst (updSubst lv₁ hh c.subVal)
        (dsubstH (fun q => dsubst vv (cf q)) ctx') i := fun i hceq => by
      rw [hsubl i, huvσ] at hceq
      exact (hterm (S.resSort f)).irrefl (hceq ▸ Step.rule σ hR)
    have hredex : ∀ i : ι, Relation.ReflTransGen (Step R) (c.subVal i)
        (Val.isubst (updSubst lv₁ hh c.subVal)
          (dsubstH (fun q => dsubst vv (cf q)) ctx') i) := fun i => by
      rw [hsubl i, huvσ]; exact Relation.ReflTransGen.single (Step.rule σ hR)
    obtain ⟨rc₂, lv', hrc₂, hrun', -, hred', -, -, hrcmax, -, -, hmoved⟩ :=
      exists_xSatBy_context (Γf := Γz) (N := ctx'.subst rpc)
        (uv := dsubstH (fun q => dsubst vv (cf q)) ctx') (pat := l) (tgt := r)
        (lv₁ := updSubst lv₁ hh c.subVal) c hwf hstrat hres hrc₁ htot hlevel₁ (fun _ h => h) hlegf
        Set.Subset.rfl hstratf hΓext hsat₁ hRE hsolnorm (fun hc => hWfresh (Or.inl hc))
        (fun hc => hhfresh (Or.inl hc)) hit hNpub hNvars hMN hmaxN hNded hredex hterm hholeocc
        hmove hlv₂Γ (updSubst_self lv₁ hh c.subVal) hnorm₀ hkey₀
        (fun p hp => hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp))))
    have hlevel₂ : ∀ p ∈ xDed Γz, maxpar Γz (rc₂ p.1 p.2) ≤ dedLevel Γz p := fun p hp => by
      refine le_trans (hrcmax p fun M hM => not_mem_xSolvedSo_of_mem_xDed hwf hp
        (List.mem_map.mpr ⟨_, hM, rfl⟩)) ?_
      rw [hrc₁Γ p (hdedΓ p hp)]; exact hlevel p hp
    have hstrict : MultiLt R (tMulti R lv' Γz) (tMulti R lv Γz) := by
      obtain ⟨j, hj⟩ := hmoved
      have hcon : tMulti R (updSubst lv₁ hh c.subVal) Γz = tMulti R lv Γz := by
        refine tMulti_congr_lv fun q hq => isubst_congr_of_vars fun p hp => ?_
        obtain ⟨it', hit', hq'⟩ := List.mem_flatMap.mp hq
        exact hlv₂Γ p (mem_xVars_of_mem_xValVars
          (Set.mem_biUnion hit' (vars_subset_valVars_of_mem_measVals hq' hp)))
      rw [← hcon]
      refine multiLt_tMulti_context hred' ⟨j, ?_, ?_⟩
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j]; exact hj
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j, Subsingleton.elim j i₀]; exact hnn
    exact ⟨rc₂, lv', ⟨hwf, hstrat, hsep, hinv.nps, hinv.vals, hlevel₂⟩, hrc₂, hrun', hstrict⟩
  · -- **`Context-1` branch**: fires a covered `Context-1` step
    right
    set Γf := Γ₁ ++ d.block₁ Ys rp rp' r ++
      (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂
    have hΓsub : ∀ it ∈ Γz, it ∈ Γf := fun it hit' => by
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    have hlegf : XRulesLegal Γf :=
      xRulesLegal_context₁ d hproper hsameH hYfresh
        (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hlegls hwf hstrat
    have hparsf : xPars Γf ⊆ xPars Γz := by
      simp only [Γf, Γz, xPars_append, Decomp.xPars_block₁]
      intro p hp; simp only [Set.mem_union, Set.mem_empty_iff_false, or_false] at hp ⊢; tauto
    have hrcov : ∀ p ∈ r.varFinset, p ∉ xCovered Γz := fun p hp hc =>
      hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp))) (mem_xVars_of_mem_xCovered hc)
    have hstratf := xRuleOkOn_context₁ (Γ₁ := Γ₁)
      (Γ₂ := (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rcp := rp) (rcp' := rp')
      (Ys := Ys) d hproper hrcov hstrat
    have hΓext := solSo_not_mem_context₁ (r := r) d hsameH hYfresh
      (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2) hlegls hYΓ hwf hsig
    have hNpub : PubTerm (d.ctx.subst rp') :=
      (recipeIn_ctx (V := Set.univ) d
        (fun q hq => ⟨by rw [hsameH q (List.mem_append_left _ hq)]; exact (hlegls q hq).1,
          fun _ _ => Set.mem_univ _⟩)
        (fun q hq => ⟨by
            rw [hsameH q (List.mem_append_right _ hq), hYfresh q (List.mem_append_left _ hq)]
            exact pubTerm_var _, fun _ _ => Set.mem_univ _⟩)
        (fun q hq => ⟨(hzpub q hq).1, fun _ _ => Set.mem_univ _⟩)).1
    have hNvars := hNvarsOf d.ctx rp' (fun q hq => d.mem_pars_of_holeIn hq)
      (fun q hq => hsameH q (List.mem_append_left _ hq)) (fun q hq p hp => by
        rcases List.mem_append.mp hq with h | h
        · obtain rfl := hrp' q hq p hp; exact Or.inr (hYrecipe q h)
        · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
          exact absurd hp (Finset.notMem_empty p))
    have hPls' : ∀ q ∈ d.ls, ∃ w : α q.1,
        (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset ∧ rp' q.1 q.2 = rcp q.1 w := by
      intro q hq; obtain ⟨w, hw, hrp⟩ := hPlsw q hq
      exact ⟨w, hw, by rw [hsameH q (List.mem_append_left _ hq), hrp]⟩
    have hcmp := not_mem_subterms_and_subset_of_isProperSubterm
      (isProperSubterm_rc_ctx (rr := rp') (rc' := rc₁) (D := d.ctx) d
        (fun q hq => d.mem_pars_of_holeIn hq) hPls' (fun q hq p hp => by
          rcases List.mem_append.mp hq with h | h
          · obtain rfl := hrp' q hq p hp; rw [hYrc₁ q h]
            exact ((hcfproper q (hyzp q hq)).subst rcp).subst rc₁
          · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
            exact absurd hp (Finset.notMem_empty p)))
    have hMN : ∀ p ∈ (d.ctx.subst rp').varFinset,
        (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms :=
      fun p hp => by rw [hcsub]; exact hcmp.1 p hp
    have hmaxN : ∀ {ι' : Type} {Δ : XSystem S α ι'},
        maxpar Δ ((d.ctx.subst rp').subst rc₁) ≤ maxpar Δ (c.sub.subst rc₁) := fun {_ _} => by
      rw [hcsub, maxpar, maxpar]; exact Finset.sup_mono hcmp.2
    have hredex : ∀ i : ι, Relation.ReflTransGen (Step R) (c.subVal i)
        (Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => r : Val S α ι (S.resSort f)) i) := by
      intro i
      rw [hsubl i, congrFun (hlv₂m r hrvars) i]
      exact Relation.ReflTransGen.single (Step.rule σ hR)
    have hrnormσ : Normal R (r.subst σ) := normal_subst_of_rsub d hnormpars hrsub
    have hmove : ∀ i : ι, c.subVal i
        ≠ Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => r : Val S α ι (S.resSort f)) i := by
      intro i hceq
      rw [hsubl i, congrFun (hlv₂m r hrvars) i] at hceq
      exact (hterm (S.resSort f)).irrefl (hceq ▸ Step.rule σ hR)
    obtain ⟨rc₂, lv', hrc₂, hrun', hoff', hred', hrcsame, -, hrcmax, -, -, hmoved⟩ :=
      exists_xSatBy_context (Γf := Γf) (N := d.ctx.subst rp') (uv := fun _ => r) (pat := l)
        (tgt := r) (lv₁ := updSubst lv₁ hh c.subVal) c hwf hstrat hres hrc₁ htot hlevel₁ hΓsub
        hlegf hparsf hstratf hΓext hsat₁ hRE hsolnorm (fun hc => hWfresh (Or.inl hc))
        (fun hc => hhfresh (Or.inl hc)) hit hNpub hNvars hMN hmaxN
        (fun rc'' lv'' _ _ => xDed_offered_context₁ d Ys rp rp' rc'' lv'') hredex hterm hholeocc
        hmove hlv₂Γ (updSubst_self lv₁ hh c.subVal) hnorm₀ hkey₀
        (fun p hp => hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp))))
    have hsolv : ∀ p ∈ xSolved Γf, p ∈ xSolved Γz := by
      intro p hp
      obtain ⟨it, hit', hsv⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hit' with h | h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_map.mpr ⟨it, List.mem_append_left _ h, hsv⟩
        · exfalso; rw [Decomp.block₁] at h
          rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; exact absurd hsv (by simp [XItem.solvedVar])
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h; exact absurd hsv (by simp [XItem.solvedVar])
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd hsv (by simp [XItem.solvedVar])
            · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (d.ctx.subst rp') := by
                simpa using h
              exact absurd hsv (by simp [XItem.solvedVar])
      · exact List.mem_map.mpr ⟨it, List.mem_append_right _ h, hsv⟩
    have hμ : FoOk μ Γf := fun p hp =>
      hsupp p fun hc => hxsfresh p hc (xSolved_subset_xIntro _ (hsolv p hp))
    have hlv'l : ∀ p ∈ l.varFinset, lv' p.1 p.2 = fun _ => σ p.1 p.2 := fun p hp => by
      rw [hoff' p.1 p.2 fun X hX => hlfresh p hp (mem_xVars_of_ded hX)]; exact hlv₂l p hp
    have hunif' : ∀ q ∈ d.ls, Val.isubst lv' (tv q.1 q.2)
        = Val.isubst lv' (fun _ => q.2 : Val S α ι q.1) := by
      intro q hq
      have hnq : ∀ i : ι, Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) i) := by
        intro i; rw [hunif₂ q hq, congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]
        exact hnormpars q (hlsp q hq)
      have h1 : Val.isubst lv' (tv q.1 q.2) =
          Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) :=
        isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hnq
      have h2 : Val.isubst lv' (fun _ => q.2 : Val S α ι q.1)
          = Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2) := by
        refine isubst_congr_of_vars fun p hp => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        have hpl : p ∈ l.varFinset :=
          Finset.mem_coe.mp (hholevars q (hlsp q hq) (Finset.mem_coe.mpr (by simpa using hi)))
        rw [hlv'l p hpl, hlv₂l p hpl]
      rw [h1, h2, hunif₂ q hq]
    have hlv'abs : compFo μ lv' = lv' := habs.1 lv' hunif'
    have hysnorm : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun ν z => lv' ν z i) := by
      intro q hq i
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      have h1 : (q.2).subst (fun ν z => lv' ν z i) = (q.2).subst σ :=
        Term.subst_congr fun p hp =>
          congrFun (hlv'l p (Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr hp)))) i
      rw [h1]; exact hnormpars q hqp
    have hrnorm : ∀ i : ι, Normal R (r.subst fun ν z => lv' ν z i) := by
      intro i
      have h1 : r.subst (fun ν z => lv' ν z i) = r.subst σ :=
        Term.subst_congr fun p hp =>
          congrFun (hlv'l p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp)))) i
      rw [h1]; exact hrnormσ
    have hstrict : MultiLt R (tMulti R lv' Γz) (tMulti R lv Γz) := by
      obtain ⟨j, hj⟩ := hmoved
      have hcon : tMulti R (updSubst lv₁ hh c.subVal) Γz = tMulti R lv Γz := by
        refine tMulti_congr_lv fun q hq => isubst_congr_of_vars fun p hp => ?_
        obtain ⟨it', hit', hq'⟩ := List.mem_flatMap.mp hq
        exact hlv₂Γ p (mem_xVars_of_mem_xValVars
          (Set.mem_biUnion hit' (vars_subset_valVars_of_mem_measVals hq' hp)))
      rw [← hcon]
      refine multiLt_tMulti_context hred' ⟨j, ?_, ?_⟩
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j]; exact hj
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j, Subsingleton.elim j i₀]; exact hnn
    have hrcfix : ∀ q ∈ d.ys, ∀ z ∈ ((cf q).subst rcp).varFinset, rc₂ z.1 z.2 = rc₁ z.1 z.2 := by
      intro q hq z hz
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      refine hrcsame z (fun M hM => ?_) (hcfnotin q hqp z hz)
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hz
      obtain ⟨p, hp, hz'⟩ := hz
      exact hnosol z (hmonoΓ₁ ((hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hqp)).2.1
        (Finset.mem_coe.mpr hp)))).1.2 (Finset.mem_coe.mpr hz'))) M hM
    have hrc₂Y : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = rc₁ q.1 (Ys q) := fun q hq =>
      hrcsame (⟨q.1, Ys q⟩ : Sigma α)
        (fun M hM => hYΓ q (List.mem_append_left _ hq)
          (mem_xVars_of_mem_xIntro (Set.mem_biUnion hM (by simp))))
        (hYnotin q hq)
    have hrun₁ : XRunsFrom E R false rc₂ lv' Γf [] Γ₁ := (XRunsFrom_append _ _ _ _).mp hrun' |>.1
    have hys : ∀ q ∈ d.ys, XItemOk E R false rc₂ lv' Γf Γ₁
        (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι) := by
      intro q hq
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      have hcfq := hcf q (d.holeIn_of_mem_pars hqp)
      obtain ⟨y, hy⟩ := d.exists_var_of_mem (List.mem_append_left _ hq)
      have hopen : XRecipeOpen Γ₁ ((cf q).subst rcp) :=
        recipeIn_subst hcfq.1 fun p hp => (hlegvv p (hvarsC p (hcfq.2.1 hp))).1
      have hrcY : rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := by
        rw [hrc₂Y q hq, hYrc₁ q hq]
        exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
      have hyl : (⟨q.1, y⟩ : Sigma α) ∈ l.varFinset :=
        Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr (by
          rw [hy, Term.varFinset_var]; exact Finset.mem_singleton_self _)))
      have hdvold : Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))
          = fun _ => σ q.1 y := by rw [hdvσ q hqp, hy, Term.subst_var]
      have hnσ : Normal R (σ q.1 y) := by have h4 := hnormpars q hqp; rwa [hy, Term.subst_var] at h4
      have hval : Val.isubst lv' (dsubst vv (cf q)) = lv' q.1 y := by
        have hn : ∀ i : ι,
            Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q)) i) :=
          fun _ => by rw [hdvold]; exact hnσ
        rw [isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hn, hdvold,
          hlv'l (⟨q.1, y⟩ : Sigma α) hyl]
      rw [hy]
      refine xItemOk_ded_hole (c := cf q) (ρ := rcp) (vs := vv) hcfq.1
        (fun p hp => hΓsub _ (hrules p (hvarsC p (hcfq.2.1 hp))))
        (RcOk.mono hparsf hrc₂) hrcY ?_ hval
      rw [hrcY]; exact xRecipe_subst (RcOk.mono hparsΓ₁ hrc₂) hrun₁ hopen
    have hls' : ∀ q ∈ d.ls, XItemOk E R false rc₂ lv' Γf Γ₁
        (XItem.norm (fun _ => q.2) : XItem S α ι) := fun q hq =>
      xItemOk_norm_hole (lv := updSubst lv₁ hh c.subVal) (fun p _ i => hred' p.1 p.2 i) fun i => by
        rw [congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]; exact hnormpars q (hlsp q hq)
    have hsatnew := xSatBy_block₁ hrun' hys hls'
    have hYnewf : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars Γz ∪ {p : Sigma α | p ∈ xs} ∪
          ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) := by
      intro q hq hc
      rcases hc with (hc | hc) | hc
      · exact hYnew q hq (Or.inl hc)
      · obtain ⟨q', hq', hp'⟩ := hxs _ hc
        rcases hp' with hp' | hp'
        · exact hYnew q hq (Or.inl (mem_xVars_of_mem_xCovered
            (by rw [xCovered_append]; exact Or.inl (hcovls q' hq' hp'))))
        · exact hYnew q hq (Or.inr (Set.mem_biUnion (hlsp q' hq') hp'))
      · exact hYnew q hq (Or.inr hc)
    have hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved Γz :=
      fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xIntro (xSolved_subset_xIntro _ hc))
    obtain ⟨-, hrcokf, hsatf, hltf⟩ :=
      comp_context₁ hR d hproper hrsub rp rp' zc Ys hrulesls hYfresh hsameH hzpub hzc hzfix
        hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hrc₂ (fun _ _ => rfl) hlv'abs hsatnew hysnorm hrnorm habs.2.1 habs.2.2
        hstrict
    have hfrΓ : ∀ jt ∈ d.block₁ (ι := ι) Ys rp rp' r, ∀ p : Sigma α,
        XItem.dedVar jt = some p → p ∉ xDed Γz := by
      intro jt hjt p hp
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
      exact fun hc => hYnewf q (List.mem_append_left _ hq) (Or.inl (Or.inl
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))))
    have hrvarsls : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      obtain ⟨q, hq, hsub, -⟩ := hrsub
      exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
    have hYnew'f : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro Γz ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnewf q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnewf q hq (Or.inl (Or.inr hc))
    have hwfΔ := xSysWF_context₁ (μ := μ) (xs := xs) (d := d) hwf hrvarsls hsameH hYfresh
      (fun q hq => pubClosed_of_pubCst (hzpub q hq))
      hlegls hunif hcovls hYnew'f hYinj hxsnd hxsfresh
    set Δz := xSubstFo μ Γf ++ xRecordsFo xs μ
    have hdedinv : ∀ p : Sigma α, p ∈ xDed Δz →
        p ∈ xDed Γz ∨ ∃ q ∈ d.ys, p = (⟨q.1, Ys q⟩ : Sigma α) := by
      intro p hp
      rw [xDed_append, xDed_substFo] at hp
      rcases hp with hp | hp
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hit' with hj | hj
        · rcases List.mem_append.mp hj with hj | hj
          · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hj, hd⟩)
          · exact Or.inr (dedVar_of_mem_block₁ d it hj p hd)
        · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hj, hd⟩)
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit'
        exact absurd hd (by simp [XItem.dedVar])
    have hlevel₂ : ∀ p ∈ xDed Γz, maxpar Γz (rc₂ p.1 p.2) ≤ dedLevel Γz p := fun p hp => by
      refine le_trans (hrcmax p fun M hM => not_mem_xSolvedSo_of_mem_xDed hwf hp
        (List.mem_map.mpr ⟨_, hM, rfl⟩)) ?_
      rw [hrc₁Γ p (hdedΓ p hp)]; exact hlevel p hp
    have hrcYo : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := fun q hq => by
      rw [hrc₂Y q hq, hYrc₁ q hq]; exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
    have hboundY : ∀ q ∈ d.ys, maxpar Γz (rc₂ q.1 (Ys q)) ≤ nPars Γ₁ := by
      intro q hq; rw [hrcYo q hq, maxpar_subst]
      refine Finset.sup_le fun z hz => ?_
      rcases (hcfopen q (hyzp q (List.mem_append_left _ hq))).2 (Finset.mem_coe.mpr hz) with h | h
      · rw [hrc₂ z (hparsΓ₁ h), maxpar_var, parLevel_append_of_mem Γ₁ _ z h]
        exact parLevel_le_nPars Γ₁ z
      · refine le_trans (hlevel₂ z (by rw [xDed_append]; exact Or.inl h)) ?_
        rw [dedLevel_append_of_mem Γ₁ _ z h]; exact dedLevel_le_nPars Γ₁ z
    have hlevelsΔ : ∀ p ∈ xDed Δz, maxpar Δz (rc₂ p.1 p.2) ≤ dedLevel Δz p := by
      intro p hp
      rw [maxpar_insert_substFo (par_eq_none_of_mem_block₁ d)]
      rcases hdedinv p hp with hpΓ | ⟨q, hq, rfl⟩
      · rw [dedLevel_insert_substFo (par_eq_none_of_mem_block₁ d) hfrΓ hpΓ]
        exact hlevel₂ p hpΓ
      · rw [dedLevel_substFo_records, dedLevel_append_block (par_eq_none_of_mem_block₁ d)
          (fun hc => hYΓ q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
            (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc)))))
          (List.mem_map.mpr ⟨XItem.ded (Ys q) (fun _ => q.2), List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), rfl⟩)]
        exact hboundY q hq
    have hstep₁ : XContext₁Step R Γz Δz :=
      .mk hR d hproper hrsub rp rp' zc Ys hrulesls hYfresh hsameH hzpub hzc hzfix
        hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
        habs.2.1 habs.2.2
    refine ⟨Δz, rc₂, lv', hstep₁, hinv.context₁ hstep₁ hlevelsΔ, hrcokf, hsatf, hltf,
      ⟨_, d.ctx.subst rp',
        ⟨xTotStratBut_context₁ d hYnew'f hwf hwfΔ htot,
         xAwayOk_context₁ d hproper hres hstrat hfrΓ hrulesls hsameH hYfresh hsupp hxs hμvars
           (fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xValVars hc)),
         dedLevel_xVnps_le_context₁ d hres hstrat hwf hrulesls hsameH hYfresh
           (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
           hlegls hYΓ hsupp hxs hμvars
           (fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xValVars hc))⟩⟩,
      Γ₁, _, rfl, hcov₁ hQ ⟨hR, hproper, hrsub, hrulesls, hYfresh, hsameH, hzpub, hzc, hzfix,
        hunif, hμ, hsupp, hxs, hlegls, hcovls, hYnewf, hYinj, hxsnd, hxsfresh, hμimg, hqfo,
        hqfresh, hμvars, habs.2.1, habs.2.2⟩⟩

end SatContext

/-! ## Three-rule satisfiability completeness (`Constrain`, `Narrowing`, `Context-1`) -/

section SatComplete

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Reporting bundle for 3-rule satisfiability completeness**: only `Constrain`, `Narrowing`,
and the pending-set pre-resolution sweep (no `Relate`, no `Context-2`). -/
structure XSatSpec (E R : Rules S α)
    (QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop)
    (PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop)
    (nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α))
    (MCov : XSystem S α ι → XSystem S α ι → Prop)
    (PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop)
    (Std : XSystem S α ι → XSystem S α ι → Prop) : Prop where
  preSweep : ∀ (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ),
    PreSweepSpec lv₂ QP PCov nextP PRun
  stdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ
  stdTrans : ∀ {Θ Δ Λ : XSystem S α ι}, Std Θ Δ → Std Δ Λ → Std Θ Λ
  stdStart : ∀ {Θ Λ : XSystem S α ι}, XDiscardStar Θ Λ → Std Θ Λ
  stdPhase : ∀ {Θ Δ Λ₁ Λ : XSystem S α ι}, XOpen E R Θ → XMainStep R Θ Δ →
    ¬ XDiscardStep Θ Δ → MCov Θ Δ → PRun Δ (xDedVars Δ) Λ₁ → XPreResolved Λ₁ →
    XDiscardStar Λ₁ Λ → Std Θ Λ
  covConstrain : ∀ {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {w₁ w₂ : Val S α ι υ}
    {μ : Subst S α α} {zs : List (Sigma α)},
    (∀ jt ∈ Γ₁, ¬ XItem.IsEq jt) → QP w₁ w₂ μ zs →
    (∀ i : ι, Mgu μ [(⟨υ, w₁ i, w₂ i⟩ : Rule S α)]) →
    (∀ p : Sigma α, p ∉ zs → μ p.1 p.2 = Term.var p.2) →
    (∀ p ∈ zs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ zs) →
    (∀ p ∈ zs, p ∉ xIntro (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)) →
    (∀ p ∈ zs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)) →
    FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) →
    MCov (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) ++ xRecordsFo zs μ)
  covNarrow : ∀ {Θ : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
    {μ : Subst S α α} {xs : List (Sigma α)} {Δ : XSystem S α ι},
    QP (fun _ => Term.app ρ.head rfl ρ.args : Val S α ι (S.resSort ρ.head)) (fun _ => l) μ xs →
    XNarrowPrem R Θ Δ ρ l μ xs →
    MCov Θ (xSubstFo μ (Δ ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ)

/-- **What the `Context` branch delivers for satisfiability**: either a zero-step move (`Context-2`
shape) or a covered `Context-1` phase, strictly lowering `(tMulti, cCount)`. -/
def XSatContextPhase (E R : Rules S α) (i₀ : ι) (Γ : XSystem S α ι)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Std : XSystem S α ι → XSystem S α ι → Prop) : Prop :=
  XOpen E R Γ → ∀ (τ₀ : S.Srt) (X₀ x₀ : α τ₀), XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ →
    ¬ Normal R (lv τ₀ x₀ i₀) →
    (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) →
    (∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) →
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XSatOk Λ rc' ∧ XTotStratSys Λ ∧ XPrioResolved Λ ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ ∧
      SatMeasLt R (satMeasOf R lv' Λ) (satMeasOf R lv Γ)

/-- **One `Context-1` phase for satisfiability** (with `Context-2` handled as a zero-step move). -/
theorem exists_satPhase_of_context₁ {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {k k₁ : ℕ} {ν₀ : S.Srt} {M₀ : Term S α ν₀}
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ)
    (hstep : XContext₁Step R Γ Δ) (hinvΔ : XSatOk Δ rc') (hrc' : RcOk rc' Δ)
    (hsat' : XSatBy E R false rc' lv' Δ)
    (hlt : MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ))
    (hdata : XSatPreData k (some ⟨ν₀, M₀⟩) Δ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    {MCov₁ : ℕ → XSystem S α ι → XSystem S α ι → Prop} (hcov : MCov₁ k₁ Γ Δ)
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι} {k : ℕ}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov₁ k Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XPolicyRun k Λ₁ Λ → Std Γ' Λ) :
    ∃ (Λ : XSystem S α ι) (rc₂ : Subst S α α) (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XSatOk Λ rc₂ ∧ XTotStratSys Λ ∧ XPrioResolved Λ ∧
      RcOk rc₂ Λ ∧ XSatBy E R false rc₂ lv₂ Λ ∧
      SatMeasLt R (satMeasOf R lv₂ Λ) (satMeasOf R lv Γ) := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, ht₁, -⟩ :=
    exists_satPendResolved Δ (xDedVars Δ) rc' (xPendInv_all Δ) hinvΔ hrc' hsat' hdata
      (hpreSweep lv')
  have htot₁ : XTotStratSys Λ₁ := hstep.totStratSys hinv.wf hinv.strat htot hrun hpre₁
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, htot₂, hrc₂, hsat₂, ht₂, -⟩ :=
    exists_satDiscarded_policy k₁ Λ₁ rc₁ hinv₁ htot₁ hpre₁ hrc₁ hsat₁
  exact ⟨Λ, rc₂, lv', .phase (.refl Γ) hpre.pre hstep.toMainStep hrun hpre₁ hdisc.toStar,
    hstdPhase hopen hstep.toMainStep (not_discardStep_of_context₁Step hstep) hcov hrunc hpre₁ hdisc,
    hinv₂, htot₂, hres, hrc₂, hsat₂, Or.inl ((ht₂.trans ht₁).trans_lt hlt)⟩

/-- **One phase of the 3-rule satisfiability progression** (`Constrain`, `Narrowing`, `Context-1`,
or a zero-step semantic move for free variables / `Context-2`). -/
theorem exists_satPhase_of_cases_cov {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ) (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ)
    (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hnotres : ¬ XResolved E R Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XSatSpec E R QP PCov nextP MCov PRun Std)
    (hcontext : XSatContextPhase E R i₀ Γ lv Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XSatOk Λ rc' ∧ XTotStratSys Λ ∧ XPrioResolved Λ ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ ∧
      SatMeasLt R (satMeasOf R lv' Λ) (satMeasOf R lv Γ) := by
  classical
  have hopen : XOpen E R Γ := xOpen_of_satBy hpre.pre hrc hsat hnotres
  by_cases hz : tMulti R lv Γ = 0
  · -- **Case 1**: every term is normal, so `Constrain` fires and strictly lowers `cCount`
    obtain ⟨Γ₁, Γ₂, υ, u, v, rfl, hnoEq, hnu, heq⟩ :=
      exists_eq_isubst_of_not_resolved hER hconf hsat hpre.pre hnotres hz
    obtain ⟨μ, xs, hQ, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
      (hspec.preSweep lv).unifier heq
    obtain ⟨hfo, hfresh', hμimg, hstep, hrc₁, hsat₁, -, -⟩ :=
      exists_constrain_of_unifier hinv.wf hrc htot hinv.sep i₀ hsat hnu hunif hsupp hxs hnd himg
        hvars hlv hmgu
    set Δ := xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ
    have hinvΔ : XSatOk Δ rc :=
      hinv.constrain hunif hfo hsupp hxs hnd hfresh' hμimg hvars hmgu
    have htotΔ : XTotStratSys Δ := xTotStratSys_constrain hinv.wf hinvΔ.wf htot
    have hdata : XSatPreData ((xVnps Δ).sup (dedLevel Δ)) none Δ :=
      ⟨htotΔ.but, by simp [XAwayOk], fun p hp => Finset.le_sup hp⟩
    obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁', hsat₁', ht₁, hc₁⟩ :=
      exists_satPendResolved Δ (xDedVars Δ) rc (xPendInv_all Δ) hinvΔ hrc₁ hsat₁ hdata
        (hspec.preSweep lv)
    have htot₁ : XTotStratSys Λ₁ := xTotStratSys_of_preStar hinvΔ.wf hinvΔ.strat hrun htotΔ
    obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, htot₂, hrc₂, hsat₂, ht₂, hc₂⟩ :=
      exists_satDiscarded Λ₁ rc₁ hinv₁ htot₁ hpre₁ hrc₁' hsat₁'
    have hndisc : ¬ XDiscardStep (Γ₁ ++ XItem.eq u v :: Γ₂) Δ :=
      not_discardStep_of_xKnowSize_le xKnowSize_le_constrain
    have htΔ : MultiLe R (tMulti R lv Δ) (tMulti R lv (Γ₁ ++ XItem.eq u v :: Γ₂)) :=
      MultiLe.of_le (tMulti_le_constrain hlv)
    have htΛ : tMulti R lv Λ = 0 := by
      have hle := (ht₂.trans ht₁).trans htΔ
      rw [hz] at hle
      rcases hle with heq0 | hlt0
      · exact heq0
      · obtain ⟨X, Y, Z, hZ, -, h0, -⟩ := hlt0
        exact absurd (add_eq_zero.mp h0.symm).2 hZ
    refine ⟨Λ, rc₂, lv, .phase (.refl _) hpre.pre hstep hrun hpre₁ hdisc,
      hspec.stdPhase hopen hstep hndisc
        (hspec.covConstrain hnoEq hQ hmgu hsupp himg hfresh'
          (fun p hp q hq => (hμimg p hp q hq).2) hfo)
        hrunc hpre₁ hdisc,
      hinv₂, htot₂, hres, hrc₂, hsat₂, Or.inr ⟨by simp only [satMeasOf, htΛ, hz], ?_⟩⟩
    change cCount Λ < cCount (Γ₁ ++ XItem.eq u v :: Γ₂)
    rw [hc₂, hc₁]
    exact cCount_constrain_lt
  · -- **Case 2**: some term still reduces; dispatch on the minimal redex
    rcases exists_mem_xSt_min_cases i₀ hz with ⟨f, ws, hst, hred, hminw⟩ | hvar
    · -- Non-variable minimal redex: `Narrowing`
      obtain ⟨q, hq, hoccur⟩ := Set.mem_iUnion₂.mp hst
      obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
      have hargs : ∀ i, Normal R ((ws i).subst fun υ y => lv υ y i₀) := by
        intro i
        refine hminw ⟨S.argSort f i, ws i⟩ ?_ ?_
        · exact mem_xSt_of_mem_subterms hst (by
            rw [Term.subterms_app]
            exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩))
        · change IsProperSubterm ((ws i).subst fun υ y => lv υ y i₀)
            ((Term.app f rfl ws).subst fun υ y => lv υ y i₀)
          rw [Term.subst_app]
          exact IsProperSubterm.direct rfl (fun j => (ws j).subst fun υ y => lv υ y i₀) i
      obtain ⟨Δ, lv', hstep, hcov, hrc₁, hsat₁, hlt, -⟩ :=
        exists_narrowing_of_redex_cov i₀ hsub hRE hRvar hfresh hinv.wf hinv.strat htot hpre.pre
          hrc hinv.nps hinv.levels hsat hinv.sep hit hqit hoccur hargs hred
          (fun lv₂ => (hspec.preSweep lv₂).unifier) hspec.covNarrow
      have hinvΔ : XSatOk Δ rc := hinv.narrowing hstep
      have htotΔ : XTotStratSys Δ := by
        cases hstep with
        | mk _ _ _ _ hnar => exact xTotStratSys_narrowing hnar hinv.wf hinvΔ.wf htot
      have hdata : XSatPreData ((xVnps Δ).sup (dedLevel Δ)) none Δ :=
        ⟨htotΔ.but, by simp [XAwayOk], fun p hp => Finset.le_sup hp⟩
      obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁', hsat₁', ht₁, -⟩ :=
        exists_satPendResolved Δ (xDedVars Δ) rc (xPendInv_all Δ) hinvΔ hrc₁ hsat₁ hdata
          (hspec.preSweep lv')
      have htot₁ : XTotStratSys Λ₁ := xTotStratSys_of_preStar hinvΔ.wf hinvΔ.strat hrun htotΔ
      obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, htot₂, hrc₂, hsat₂, ht₂, -⟩ :=
        exists_satDiscarded Λ₁ rc₁ hinv₁ htot₁ hpre₁ hrc₁' hsat₁'
      exact ⟨Λ, rc₂, lv', .phase (.refl Γ) hpre.pre hstep.toMainStep hrun hpre₁ hdisc,
        hspec.stdPhase hopen hstep.toMainStep (not_discardStep_of_narrowStep hstep) hcov
          hrunc hpre₁ hdisc,
        hinv₂, htot₂, hres, hrc₂, hsat₂, Or.inl ((ht₂.trans ht₁).trans_lt hlt)⟩
    · obtain ⟨τ₀, x₀, hst, hnn, hminw, hsame⟩ := hvar
      by_cases hded : ∃ X₀ : α τ₀, XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ
      · obtain ⟨X₀, hit⟩ := hded
        exact hcontext hopen τ₀ X₀ x₀ hit hnn hminw hsame
      · -- Free variable: zero-step semantic move
        have hfree : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ), XItem.ded X t ∈ Γ →
            (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t := by
          intro υ X t hmem hc
          obtain ⟨y, rfl⟩ := hpre.pre.varRhs _ hmem
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
          have hy : (⟨τ₀, x₀⟩ : Sigma α) = ⟨υ, y⟩ := by simpa using hi
          have hυ : υ = τ₀ := (congrArg Sigma.fst hy).symm
          subst hυ
          have hxy : y = x₀ := by simpa using hy.symm
          subst hxy
          exact hded ⟨X, hmem⟩
        have hmem : ∃ it ∈ Γ, ∃ q ∈ XItem.measVals it, (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars q.2 := by
          obtain ⟨q, hq, hoccur⟩ := Set.mem_iUnion₂.mp hst
          obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
          refine ⟨it, hit, q, hqit, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
          refine Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hoccur ?_)
          rw [Term.varFinset_var]; exact Finset.mem_singleton_self _
        obtain ⟨lv', hsat', hlt⟩ :=
          comp_norm_free_vars hRE hterm hinv.strat hinv.nps hpre.pre hsat hfree hmem i₀ hnn
        exact ⟨Γ, rc, lv', .refl Γ, hspec.stdRefl Γ, hinv, htot, hpre, hrc, hsat', Or.inl hlt⟩

set_option linter.unusedFintypeInType false in
/-- **Three-rule satisfiability completeness from any `XPrioResolved` system**: by well-founded
induction on `(tMulti, cCount)`. -/
theorem exists_satResolved_of_cases_cov {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hpre : XPrioResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XSatSpec E R QP PCov nextP MCov PRun Std)
    (hcontext : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
      (Θ : XSystem S α ι), XStdStar R Γ Θ → XSatOk Θ rc₀ → XTotStratSys Θ → XPrioResolved Θ →
      RcOk rc₀ Θ → XSatBy E R false rc₀ lv₀ Θ → XSatContextPhase E R i₀ Θ lv₀ Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ := by
  refine (wellFounded_satMeasLt hsub).induction
    (C := fun m => ∀ (Θ : XSystem S α ι) (rc₀ : Subst S α α)
      (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ), satMeasOf R lv₀ Θ = m →
      XStdStar R Γ Θ → XSatOk Θ rc₀ → XTotStratSys Θ → XPrioResolved Θ →
      RcOk rc₀ Θ → XSatBy E R false rc₀ lv₀ Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Θ Λ ∧ Std Θ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
        XSatBy E R false rc' lv' Λ)
    (satMeasOf R lv Γ) ?_ Γ rc lv rfl (.refl Γ) hinv htot hpre hrc hsat
  intro m ih Θ rc₀ lv₀ hm hstdΘ hinvΘ htotΘ hpreΘ hrcΘ hsatΘ
  by_cases hres : XResolved E R Θ
  · exact ⟨Θ, rc₀, lv₀, .refl Θ, hspec.stdRefl Θ, hres, hrcΘ, hsatΘ⟩
  obtain ⟨Λ, rc₁, lv₁, hrun, hstd, hinvΛ, htotΛ, hpreΛ, hrcΛ, hsatΛ, hlt⟩ :=
    exists_satPhase_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar (hfresh Θ hstdΘ) hinvΘ htotΘ
      hpreΘ hrcΘ hsatΘ hres hspec (hcontext rc₀ lv₀ Θ hstdΘ hinvΘ htotΘ hpreΘ hrcΘ hsatΘ)
  obtain ⟨Λ', rc₂, lv₂, hrun', hstd', hres', hrc', hsat'⟩ :=
    ih (satMeasOf R lv₁ Λ) (hm ▸ hlt) Λ rc₁ lv₁ rfl (hstdΘ.trans hrun) hinvΛ htotΛ hpreΛ hrcΛ hsatΛ
  exact ⟨Λ', rc₂, lv₂, hrun.trans hrun', hspec.stdTrans hstd hstd', hres', hrc', hsat'⟩

set_option linter.unusedFintypeInType false in
/-- **Three-rule satisfiability completeness from an initial system over `renClosureInj R`**:
only `Constrain`, `Narrowing`, `Context-1`, pending-set pre-resolution, and `Discard` fire. -/
theorem exists_satResolved_of_initial_renClosureInj_cov (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} {θ : Subst S α α} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XSatSpec E (renClosureInj R) QP PCov nextP MCov PRun Std)
    (hcontext : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
      (Θ : XSystem S α ι), XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Θ →
      XSatOk Θ rc₀ → XTotStratSys Θ → XPrioResolved Θ → RcOk rc₀ Θ →
      XSatBy E (renClosureInj R) false rc₀ lv₀ Θ →
      XSatContextPhase E (renClosureInj R) i₀ Θ lv₀ Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Λ ∧ Std (ofCSystemW W Γ₀) Λ ∧
      XResolved E (renClosureInj R) Λ ∧ RcOk rc' Λ ∧
      XSatBy E (renClosureInj R) false rc' lv' Λ := by
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ₀ →
      θ τ x = rcOfSol Γ₀ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  have hpar : ∀ p ∈ csPars Γ₀, rcOfSol Γ₀ θ p.1 p.2 = Term.var p.2 := fun p hp =>
    rcOk_rcOfSol p (by rw [xPars_ofCSystem]; exact hp)
  have hpar' : ∀ p ∈ csPars Γ₀, rcW W (rcOfSol Γ₀ θ) p.1 p.2 = Term.var p.2 := fun p hp =>
    rcOk_rcW hW (rcOfSol Γ₀ θ) p (by rw [xPars_ofCSystemW]; exact hp)
  have hsat₀ : XSatBy E (renClosureInj R) false (rcOfSol Γ₀ θ) (fo (rcOfSol Γ₀ θ) Γ₀)
      (ofCSystem Γ₀) :=
    xSatBy_ofCSystem hwf rcOk_rcOfSol ((Sol_congr hagree).mp hsol)
  have hsat : XSatBy E (renClosureInj R) false (rcW W (rcOfSol Γ₀ θ)) (fo (rcOfSol Γ₀ θ) Γ₀)
      (ofCSystemW W Γ₀) :=
    xSatBy_ofCSystemW (fun τ x => rcW_apply hW.inj _ x) hpar hpar' hsat₀
  have hinit : XPhaseOk (ofCSystemW W Γ₀) (rcW W (rcOfSol Γ₀ θ)) :=
    xPhaseOk_ofCSystemW hW hwf hsat
  obtain ⟨Λ₀, rc₀, hdisc, hres₀, hinv₀, htot₀, hrc₀, hsat₀', -, -⟩ :=
    exists_satDiscarded (ofCSystemW W Γ₀) (rcW W (rcOfSol Γ₀ θ)) (XSatOk.ofPhaseOk hinit) hinit.tot
      (xPreResolved_ofCSystemW hW hwf) (rcOk_rcW hW (rcOfSol Γ₀ θ)) hsat
  obtain ⟨Λ, rc', lv', hrun, hstd, hresΛ, hrcΛ, hsatΛ⟩ :=
    exists_satResolved_of_cases_cov i₀ (subtermProperty_renClosureInj hsub)
      (conv_of_mem_renClosureInj hRE) (fun p hp => conv_renClosureInj_iff.mpr (hER p hp))
      (confluent_renClosureInj_iff.mpr hconf) (terminating_renClosureInj_iff.mpr hterm)
      (lhs_ne_var_renClosureInj hRvar)
      (fun Θ _ => xRulesFresh_renClosureInj_of_subtermProperty hsub Θ)
      hinv₀ htot₀ hres₀ hrc₀ hsat₀' hspec
      (fun rc₁ lv₁ Θ h => hcontext rc₁ lv₁ Θ ((XStdStar.start hdisc).trans h))
  exact ⟨Λ, rc', lv', (XStdStar.start hdisc).trans hrun,
    hspec.stdTrans (hspec.stdStart hdisc) hstd, hresΛ, hrcΛ, hsatΛ⟩

end SatComplete

end Procedure
