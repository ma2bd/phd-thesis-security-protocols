import Preliminaires.RuleRenaming
import Procedure.TotStrat

/-!
# Parameter-free recipes have closed public values

`lem:term_princ`'s `Context-1` case needs the rule the step added to be discardable once the first
three components of the measure have not moved (`PLAN-TOOL.md`, layer 6e). Where the added recipe
mentions no parameter, the only recipes `⪯` it are closed, and the one closed recipe that can derive
its value is the value itself read as a recipe — which it is exactly when that value is a closed
**public** term. The thesis does not have this: §2.2 drops the first paper's restriction that the
symbols of a closed right-hand side be public, and with a private symbol there the claim is false
(`PLAN-CH4.md`, finding 164). So the development takes the restriction back as a hypothesis on `ℛ`
(`PubRhs`, which the tool decides) and carries the invariant it yields along derivations: **a rule
whose recipe mentions no parameter has a closed public value in normal form** (`XParFreePub`).

The invariant holds at initial systems, every recipe there being a parameter; the pre-resolution
rules and the five main rules that add no rule keep it, a record never removing a parameter and a
closed value being fixed by every unifier and no redex for `Narrowing`; and `Context-1` keeps it
because a parameter-free `M' = D[M₁,…,Mₙ,Y,cst]` has parameter-free `Mᵢ`, hence closed public `tᵢ`,
so that `rμ ∈ st(lᵢμ) = st(tᵢ)` when `r` sits inside an `lᵢ`, and `r` itself is closed and public
otherwise.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The hypothesis on the rules -/

section PubRhs

variable [Kinds S] {R : Rules S α}

/-- **Every closed right-hand side of `ℛ` is a public term**: the restriction of the first paper
that §2.2 dropped, taken back because `lem:term_princ` needs it (`PLAN-CH4.md`, finding 164). -/
def PubRhs [DecidableEq (Sigma α)] (R : Rules S α) : Prop :=
  ∀ p ∈ R, p.rhs.varFinset = ∅ → PubTerm p.rhs

/-- A variable is a public term, having no symbol. -/
theorem pubTerm_var {τ : S.Srt} (x : α τ) : PubTerm (Term.var x : Term S α τ) :=
  fun _ h => by cases h

/-- A renaming keeps a term public. -/
theorem PubTerm.subst_isRen {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) {ρ : Subst S α α}
    (hρ : IsRen ρ) : PubTerm (t.subst ρ) :=
  ht.subst fun υ w => by
    obtain ⟨y, hy⟩ := hρ υ w
    rw [hy]
    exact pubTerm_var y

/-- **The fresh copies of the rules have public closed right-hand sides too**: a renamed closed
term is the renaming of a closed one. -/
theorem pubRhs_renClosureInj [DecidableEq (Sigma α)] (h : PubRhs R) :
    PubRhs (renClosureInj R) := by
  rintro ⟨τ, a, b⟩ hq hb
  obtain ⟨l, r, ρ, hR, hren, -, rfl, rfl⟩ := mem_renClosureInj_iff.mp hq
  have hr : r.varFinset = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    obtain ⟨y, hy⟩ := hren x.1 x.2
    have hmem : (⟨x.1, y⟩ : Sigma α) ∈ (r.subst ρ).varFinset := by
      rw [Term.varFinset_subst, Finset.mem_biUnion]
      exact ⟨x, hx, by rw [hy, Term.varFinset_var]; exact Finset.mem_singleton_self _⟩
    rw [hb] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  exact PubTerm.subst_isRen (h _ hR hr) hren

end PubRhs

/-! ## The invariant -/

section Narrows

/-- A narrowing keeps an item's parameter. -/
theorem XItem.Narrows.par {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) : XItem.par jt = XItem.par it := by
  cases h <;> rfl

/-- So it keeps the system's parameters. -/
theorem xPars_of_forall₂_narrows {ρ : ElemRepl S α} {Γ Γ' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') : xPars Γ' = xPars Γ := by
  induction hnar with
  | nil => rfl
  | @cons a b l₁ l₂ h _ ih =>
    ext p
    rw [Set.ext_iff] at ih
    have hp := ih p
    simp only [xPars, Set.mem_ofPred_eq] at hp
    simp only [xPars, Set.mem_ofPred_eq, List.map_cons, List.mem_cons, h.par, hp]

end Narrows

section ParFree

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A rule whose recipe mentions no parameter has a closed public value in normal form.** -/
def XParFreePub (R : Rules S α) (Γ : XSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t →
    (∀ p ∈ M.varFinset, p ∉ xPars Γ) → Val.Closed t ∧ ∀ i, PubTerm (t i) ∧ Normal R (t i)

/-- **The invariant travels by a record and a unifier**: when every rule of the new system is an
old rule's recipe under a record that fixes the parameters, with the old value substituted. A
parameter-free image comes from a parameter-free recipe, and a closed value is fixed by the
unifier. -/
theorem xParFreePub_of_subst {Γ Δ : XSystem S α ι} {ρ μ : Subst S α α}
    (hpars : xPars Δ = xPars Γ) (hfix : ∀ p ∈ xPars Γ, ρ p.1 p.2 = Term.var p.2)
    (hknow : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t →
      ∃ (M₀ : Term S α τ) (t₀ : Val S α ι τ), XRule Γ M₀ t₀ ∧ M = M₀.subst ρ ∧
        t = Val.isubst (diag μ) t₀)
    (h : XParFreePub R Γ) : XParFreePub R Δ := by
  intro τ M t hrule hfree
  obtain ⟨M₀, t₀, hr₀, rfl, rfl⟩ := hknow τ M t hrule
  have hfree₀ : ∀ p ∈ M₀.varFinset, p ∉ xPars Γ := by
    intro p hp hpar
    refine hfree p ?_ (by rw [hpars]; exact hpar)
    rw [Term.varFinset_subst, Finset.mem_biUnion]
    exact ⟨p, hp, by rw [hfix p hpar, Term.varFinset_var]; exact Finset.mem_singleton_self _⟩
  obtain ⟨hcl, hpn⟩ := h τ M₀ t₀ hr₀ hfree₀
  rw [Val.isubst_closed hcl]
  exact ⟨hcl, hpn⟩

/-- **And by a step that keeps the rules and the parameters.** -/
theorem xParFreePub_of_rules {Γ Δ : XSystem S α ι} (hpars : xPars Δ = xPars Γ)
    (hknow : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XRule Δ M t → XRule Γ M t)
    (h : XParFreePub R Γ) : XParFreePub R Δ :=
  xParFreePub_of_subst (ρ := Term.idSubst) (μ := Term.idSubst) hpars (fun _ _ => rfl)
    (fun τ M t hr => ⟨M, t, hknow τ M t hr, (Term.subst_id M).symm, (isubst_diag_id t).symm⟩) h

/-- **A pre-resolution step keeps it**: the three rules apply a record that fixes the parameters
and a unifier to the values, and create no rule. -/
theorem XParFreePub.step {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ) (h : XParFreePub R Γ)
    (hstep : XStep Γ (some Δ)) : XParFreePub R Δ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hX₂ : (⟨τ, X₂⟩ : Sigma α) ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..))))
    refine xParFreePub_of_subst (ρ := oneSubst X₂ (Term.var X₁)) (μ := Term.idSubst) ?_
      (fun p hp => ?_) (fun υ M u hr => ?_) h
    · simp only [xPars_substSo, xPars_append, xPars_cons_of_par_none (it := XItem.ded X₁ t) rfl,
        xPars_cons_of_par_none (it := XItem.ded X₂ t) rfl,
        xPars_cons_of_par_none (it := XItem.solSo X₂ (Term.var X₁)) rfl]
    · exact oneSubst_of_ne X₂ _ p.2 fun hc =>
        hwf.not_mem_xDed hp (((Sigma.eta p).symm.trans hc) ▸ hX₂)
    · obtain ⟨M₀, hmem, rfl⟩ := mem_know_of_mem_xSubstSo hr
      refine ⟨M₀, u, ?_, rfl, (isubst_diag_id u).symm⟩
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact List.mem_append_left _ hmem
      · rcases List.mem_cons.mp hmem with hmem | hmem
        · exact absurd hmem (by simp)
        · rcases List.mem_append.mp hmem with hmem | hmem
          · exact List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))
          · rcases List.mem_cons.mp hmem with hmem | hmem
            · exact absurd hmem (by simp)
            · exact List.mem_append_right _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ hmem)))
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hX : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    refine xParFreePub_of_subst (ρ := oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (μ := Term.idSubst) ?_ (fun p hp => ?_) (fun υ M u hr => ?_) h
    · have hofn : xPars (List.ofFn fun i => XItem.ded (ι := ι) (Xs i) (ts i)) = ∅ :=
        xPars_eq_empty fun jt hjt => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
          rfl
      simp only [xPars_substSo, xPars_append, hofn, Set.union_empty,
        xPars_cons_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl,
        xPars_cons_of_par_none (it := XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) rfl]
    · exact oneSubst_of_ne X _ p.2 fun hc =>
        hwf.not_mem_xDed hp (((Sigma.eta p).symm.trans hc) ▸ hX)
    · obtain ⟨M₀, hmem, rfl⟩ := mem_know_of_mem_xSubstSo hr
      refine ⟨M₀, u, ?_, rfl, (isubst_diag_id u).symm⟩
      rcases List.mem_append.mp hmem with hmem | hmem
      · rcases List.mem_append.mp hmem with hmem | hmem
        · exact List.mem_append_left _ hmem
        · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
          exact absurd hi (by simp)
      · rcases List.mem_cons.mp hmem with hmem | hmem
        · exact absurd hmem (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu =>
    have hXd : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      mem_xDed_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    refine xParFreePub_of_subst (ρ := oneSubst X M) (μ := μ) ?_ (fun p hp => ?_)
      (fun υ M' u hr => ?_) h
    · simp only [xPars_append, xPars_substFo, xPars_substSo, xPars_xRecordsFo, Set.union_empty,
        xPars_cons_of_par_none (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl,
        xPars_cons_of_par_none (it := XItem.solSo X M) rfl]
    · exact oneSubst_of_ne X _ p.2 fun hc =>
        hwf.not_mem_xDed hp (((Sigma.eta p).symm.trans hc) ▸ hXd)
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨u₀, hmem₁, rfl⟩ := mem_know_of_mem_xSubstFo hr
        obtain ⟨M₀, hmem₂, rfl⟩ := mem_know_of_mem_xSubstSo hmem₁
        refine ⟨M₀, u₀, ?_, rfl, rfl⟩
        rcases List.mem_append.mp hmem₂ with hmem | hmem
        · exact List.mem_append_left _ hmem
        · rcases List.mem_cons.mp hmem with hmem | hmem
          · exact absurd hmem (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
      · obtain ⟨p, -, hp⟩ := List.mem_map.mp hr
        exact absurd hp (by simp)

/-- **And a `Discard` step**, which removes a rule. -/
theorem XParFreePub.discardStep {Γ Δ : XSystem S α ι} (h : XParFreePub R Γ)
    (hstep : XDiscardStep Γ Δ) : XParFreePub R Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
    refine xParFreePub_of_rules ?_ (fun υ M' u hr => ?_) h
    · simp only [xPars_append, xPars_cons_of_par_none (it := XItem.know M t) rfl,
        xPars_cons_of_par_none (it := XItem.eqn [] N M) rfl]
    · simp only [XRule, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hr ⊢
      tauto

theorem XParFreePub.preStar {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ) (h : XParFreePub R Γ)
    (hrun : XPreStar Γ Δ) : XParFreePub R Δ := by
  induction hrun with
  | refl => exact h
  | tail hrun hstep ih => exact ih.step (xSysWF_of_preStar hwf hrun) hstep

theorem XParFreePub.discardStar {Γ Δ : XSystem S α ι} (h : XParFreePub R Γ)
    (hrun : XDiscardStar Γ Δ) : XParFreePub R Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.discardStep hstep

/-- **A main rule keeps it**, `Context-1` through the hypothesis on the rules. -/
theorem XParFreePub.mainStep {Γ Δ : XSystem S α ι} (hpub : PubRhs R) (h : XParFreePub R Γ)
    (hstep : XMainStep R Γ Δ) : XParFreePub R Δ := by
  cases hstep with
  | @narrowing Γ Γ' ρ l μ xs hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg
      hvfo hlfresh ht₀vars hμvars hmgu ht₀st =>
    have hpars : xPars (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) = xPars Γ := by
      simp only [xPars_append, xPars_substFo, xPars_xRecordsFo, xPars_xNorms, Set.union_empty,
        xPars_of_forall₂_narrows hnar]
    intro τ M t hrule hfree
    rcases List.mem_append.mp hrule with hr | hr
    · obtain ⟨t₁, hmem₁, rfl⟩ := mem_know_of_mem_xSubstFo hr
      rcases List.mem_append.mp hmem₁ with hmem | hmem
      · obtain ⟨it, hit, hN⟩ := exists_mem_of_forall₂_right hnar hmem
        cases hN with
        | @know _ _ t₂ _ hrep =>
          have hfree₀ : ∀ p ∈ M.varFinset, p ∉ xPars Γ := by rwa [← hpars]
          obtain ⟨hcl, hpn⟩ := h τ M t₂ hit hfree₀
          -- a closed value in normal form holds no redex, so the replacement leaves it alone
          have ht₁ : t₁ = t₂ := funext fun i => eq_of_synReplaces (hrep i) fun hmem => by
            have hclr : (Term.app ρ.head rfl ρ.args).varFinset = ∅ := by
              have hsub := Term.varFinset_subset_of_mem_subterms hmem
              rw [hcl i] at hsub
              exact Finset.subset_empty.mp hsub
            have hstep : Step R (Term.app ρ.head rfl ρ.args) (ρ.target.subst μ) := by
              have h1 := Step.rule (R := R) μ hR
              rw [← hunif, Term.subst_eq_self_of_closed hclr] at h1
              exact h1
            exact normal_of_mem_subterms (hpn i).2 hmem _ hstep
          rw [ht₁, Val.isubst_closed hcl]
          exact ⟨hcl, hpn⟩
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        exact absurd hi (by simp)
    · obtain ⟨p, -, hp⟩ := List.mem_map.mp hr
      exact absurd hp (by simp)
  | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    refine xParFreePub_of_subst (ρ := Term.idSubst) (μ := μ) ?_ (fun _ _ => rfl)
      (fun υ M t hr => ?_) h
    · simp only [xPars_append, xPars_substFo, xPars_xRecordsFo, Set.union_empty,
        xPars_cons_of_par_none (it := XItem.eq u v) rfl,
        xPars_eq_empty (Γ := [XItem.norm (ι := ι) u])
          fun jt hjt => by rw [List.mem_singleton] at hjt; rw [hjt]; rfl]
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t₀, hmem, rfl⟩ := mem_know_of_mem_xSubstFo hr
        refine ⟨M, t₀, ?_, (Term.subst_id M).symm, rfl⟩
        rcases List.mem_append.mp hmem with hmem | hmem
        · rcases List.mem_append.mp hmem with hmem | hmem
          · exact List.mem_append_left _ hmem
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hmem)
        · rw [List.mem_singleton] at hmem
          exact absurd hmem (by simp)
      · obtain ⟨p, -, hp⟩ := List.mem_map.mp hr
        exact absurd hp (by simp)
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      hmgu hμfix =>
    have hpars : xPars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
        = xPars (Γ₁ ++ Γ₂) := by
      simp only [xPars_append, xPars_substFo, xPars_xRecordsFo, Set.union_empty,
        Decomp.xPars_block₁]
    intro τ M t hrule hfree
    rw [hpars] at hfree
    rcases List.mem_append.mp hrule with hmem₀ | hmem₀
    · obtain ⟨t₀, hmem, rfl⟩ := mem_know_of_mem_xSubstFo hmem₀
      rcases List.mem_append.mp hmem with hmem | hmem
      · rcases List.mem_append.mp hmem with hmem | hmem
        · -- an old rule
          obtain ⟨hcl, hpn⟩ := h τ M t₀ (List.mem_append_left _ hmem) hfree
          rw [Val.isubst_closed hcl]
          exact ⟨hcl, hpn⟩
        · -- the block: constraints, normality conditions, the rule the step adds, the equation
          rw [Decomp.block₁] at hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · rcases List.mem_append.mp hmem with hmem | hmem
            · rw [Decomp.constraints] at hmem
              obtain ⟨q, -, hq⟩ := List.mem_map.mp hmem
              exact absurd hq (by simp)
            · rw [Decomp.norms] at hmem
              obtain ⟨q, -, hq⟩ := List.mem_map.mp hmem
              exact absurd hq (by simp)
          rcases List.mem_cons.mp hmem with hq | hmem
          swap
          · rw [List.mem_singleton] at hmem
            exact absurd hmem (by simp)
          · simp only [XItem.know.injEq] at hq
            obtain ⟨rfl, hM, ht⟩ := hq
            obtain rfl := eq_of_heq hM
            obtain rfl := eq_of_heq ht
            -- the value `rμ`, from the matched rules in case A and from the rule itself in case B
            have hval : Val.Closed (fun _ : ι => r.subst μ) ∧
                ∀ i : ι, PubTerm (r.subst μ) ∧ Normal R (r.subst μ) := by
              rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, hnf⟩
              · -- `Mᵢ` is parameter-free with `M'`, so `tᵢ` is closed and public, and
                -- `rμ ∈ st(lᵢμ) = st(tᵢμ) = st(tᵢ)`
                have hhole : HoleIn q d.ctx :=
                  (d.mem_pars q).mpr (List.mem_append_left _ (List.mem_append_left _ hq))
                have hfreeq : ∀ p ∈ (rcp q.1 q.2).varFinset, p ∉ xPars (Γ₁ ++ Γ₂) := by
                  intro p hp
                  refine hfree p ?_
                  rw [← hsame q (List.mem_append_left _ hq)] at hp
                  exact mem_varFinset_subst_of_holeIn hhole hp
                obtain ⟨hcl, hpn⟩ := h q.1 _ _ (hrules q hq) hfreeq
                have hmem : ∀ i : ι, (⟨_, r.subst μ⟩ : (υ : S.Srt) × Term S α υ)
                    ∈ (tv q.1 q.2 i).subterms := by
                  intro i
                  have h1 := congrFun (hunif q hq) i
                  rw [isubst_diag_apply, isubst_diag_apply, Term.subst_eq_self_of_closed (hcl i)]
                    at h1
                  rw [h1]
                  exact Term.mem_subterms_subst μ hsub
                refine ⟨fun i => ?_, fun i => ⟨fun f hf => (hpn i).1 f ?_, ?_⟩⟩
                · have hsub' := Term.varFinset_subset_of_mem_subterms (hmem i)
                  rw [hcl i] at hsub'
                  exact Finset.subset_empty.mp hsub'
                · exact Term.occurs_of_mem_subterms (hmem i) hf
                · exact normal_of_mem_subterms (hpn i).2 (hmem i)
              · rw [Term.subst_eq_self_of_closed hcl]
                exact ⟨fun _ => hcl, fun _ => ⟨hpub _ hR hcl, hnf⟩⟩
            have heq : Val.isubst (diag μ) (fun _ : ι => r) = fun _ : ι => r.subst μ :=
              funext fun i => isubst_diag_apply μ _ i
            rw [heq]
            exact hval
      · -- an old rule after the block
        obtain ⟨hcl, hpn⟩ := h τ M t₀ (List.mem_append_right _ hmem) hfree
        rw [Val.isubst_closed hcl]
        exact ⟨hcl, hpn⟩
    · obtain ⟨p, -, hp⟩ := List.mem_map.mp hmem₀
      exact absurd hp (by simp)
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    refine xParFreePub_of_subst (ρ := Term.idSubst) (μ := μ) ?_ (fun _ _ => rfl)
      (fun υ M t hr => ?_) h
    · simp only [xPars_append, xPars_substFo, xPars_xRecordsFo, Set.union_empty,
        Decomp.xPars_block₂]
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t₀, hmem, rfl⟩ := mem_know_of_mem_xSubstFo hr
        refine ⟨M, t₀, ?_, (Term.subst_id M).symm, rfl⟩
        rcases List.mem_append.mp hmem with hmem | hmem
        · rcases List.mem_append.mp hmem with hmem | hmem
          · exact List.mem_append_left _ hmem
          · exact absurd hmem (not_mem_know_block₂ d)
        · exact List.mem_append_right _ hmem
      · obtain ⟨p, -, hp⟩ := List.mem_map.mp hr
        exact absurd hp (by simp)
  | @relate Γ τ X₀ M₀ t₀ hrule hX₀ =>
    refine xParFreePub_of_rules ?_ (fun υ M t hr => ?_) h
    · rw [xPars_append, xPars_eq_empty
        (Γ := [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) fun jt hjt => ?_,
        Set.union_empty]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
      rcases hjt with rfl | rfl | rfl <;> rfl
    · rcases List.mem_append.mp hr with hr | hr
      · exact hr
      · simp at hr
  | @discard Γ₁ Γ₂ τ M N t hded hN hprec =>
    exact h.discardStep (.mk hded hN hprec)

end ParFree

end Procedure
