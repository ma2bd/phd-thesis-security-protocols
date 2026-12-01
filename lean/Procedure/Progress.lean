import Procedure.ContextStep
import Procedure.PreSweep
import Procedure.RuleFresh

/-!
# §4.4's conclusion: `prop:completude` by well-founded induction on `>_c`

The chapter's completeness proof has two layers. The lower one is §4.4's ten per-rule lemmas and the
two progression lemmas, which say that a satisfied system that is not resolved admits a **phase** —
a main rule on a pre-resolved system followed by pre-resolution to the end — carrying the solution
along and lowering the measure. The upper one is one line of the thesis: "sachant que `>_c` est bien
fondé, on conclut". That line is this file.

What it takes as a hypothesis is exactly the progression lemma's conclusion, with the invariants the
cases need left abstract (`Inv`): from a pre-resolved satisfied system that is not resolved, a
standard derivation to a pre-resolved satisfied system of strictly smaller measure. What it returns
is `prop:completude` for derivations respecting the priorities, which in this encoding is what
`XStdStar` records (`Procedure/Vnps.lean` says why the rest of §4.4's order belongs with §4.5): a
**resolved** system, reachable by a standard derivation, that the solution still satisfies. The
stopping condition — the thesis' `lem:comp_std` — is what turns that into a derivation standard in
the full sense, and it is a separate argument on the *length* of the derivation, not on the measure.

The proof is `wellFounded_measLt`'s induction, so it needs the one hypothesis that makes the measure
well founded: `R` has the subterm property (§4.4's `SubtermProperty`, which a subterm-convergent
system has).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Composing standard derivations -/

section Standard

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **Two standard derivations compose.** A phase is appended to whatever precedes it, which is how
`XStdStar` is built, so this is an induction on the second one. -/
theorem XStdStar.trans {Γ Δ Θ : XSystem S α ι} (h : XStdStar R Γ Δ) (h' : XStdStar R Δ Θ) :
    XStdStar R Γ Θ := by
  induction h' with
  | start hdisc => exact h.tailDiscard hdisc
  | phase _ hpre hstep hrun hres hdisc ih => exact .phase ih hpre hstep hrun hres hdisc

end Standard

/-! ## `lem:comp_prio`'s third case, the `Narrowing` branch

A term of the system still reduces and it is no variable, so it occurs in an environment rule or in
an equality constraint, and `Narrowing` guesses the reduction. The invariant comes through by the
`*_narrowing` lemmas of §4.3; `Narrowing` records no equation, so `prop:total_strat_equations`
travels with the rest of it.
-/

section Narrowing

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {rc : Subst S α α}

/-- **A `Narrowing` step keeps the whole invariant.** Eight of the nine conditions are the
`*_narrowing` lemmas of §4.3; the ninth, the arity bound on the recipes, holds because the step
neither publishes a parameter nor touches a constraint — the levels are the levels
(`dedLevel_narrowing`) and the record is untouched. -/
theorem XPhaseOk.narrowing {Γ Δ : XSystem S α ι} (h : XPhaseOk Γ rc)
    (hstep : XNarrowStep R Γ Δ) : XPhaseOk Δ rc := by
  cases hstep with
  | mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    have hwf' := xSysWF_narrowing hrvars hunif hnar hnorm hxsnd hxsfresh h.nps h.wf
    refine ⟨⟨hwf', xStrat_narrowing hrvars hunif hnar hnorm h.nps h.strat,
      sep_narrowing hrvars hnar hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hlfresh
        (fun p hp => xPhiVars_subset_xValVars _ (ht₀vars p hp)) h.sep,
      xNpsOk_narrowing hl hunif hnar hsupp hxs hnorm h.nps,
      xValsOk_of_step h.vals (XTrans.main (.narrowing hR hl hrvars hunif hnar hμ hsupp hxs
        hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars hμvars hmgu ht₀st)),
      fun p hp => ?_, fun Zs υ A B hmem => h.avoids Zs υ A B (eqn_mem_of_narrowing hnar hmem)⟩,
      xTotStratSys_narrowing hnar h.wf hwf' h.tot,
      xTotStratEqns_narrowing hnar h.wf hwf' h.toteqn⟩
    have hpΓ := mem_xDed_narrowing hnar hp
    rw [maxpar_congr_levels (xLevelsOk_narrowing hnar), dedLevel_narrowing hnar hpΓ]
    exact h.levels p hpΓ

end Narrowing

/-! ## `lem:comp_prio`'s third case, dispatched on the minimal term

The case picks a term of the system whose instance still reduces and is **minimal** for the subterm
order, and reads the rule off its shape: a non-variable term is a redex at the root and `Narrowing`
fires there (`exists_narrowing_of_redex`); a variable that no constraint asks for may simply be
normalised (`comp_norm_free_vars`); and a variable some constraint asks for is where the `Context`
rules fire, which is the one branch this file takes as a hypothesis, its data chain being
`Procedure/ContextStep.lean`'s. The dichotomy that makes the dispatch sound is
`exists_mem_xSt_min_cases`: minimising the instance's size and *then* asking whether a non-variable
term attains the minimum, so that in the variable branch no non-variable term of the system computes
the same value. -/

section Case3

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The third case of the progression lemma**: a system some of whose terms still reduce admits a
main step, or a move of the assignment alone, that keeps the solution and lowers the measure. The
`Context` branch is `exists_context_step`; `hfresh` is §4.1's renaming convention and `hsep` the
separation of the kinds of variable. -/
theorem exists_progress_of_tMulti_ne_zero {Γ : XSystem S α ι} (i₀ : ι)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (htot : XTotStratSys Γ)
    (hsig : XSigmaOk Γ) (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p) (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ y : α υ, t ≠ fun _ => Term.var y)
    (htoteqn : XTotStratEqns Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    (hne : tMulti R lv Γ ≠ 0) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      (Δ = Γ ∨ XMainStep R Γ Δ) ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  classical
  rcases exists_mem_xSt_min_cases i₀ hne with ⟨f, ws, hst, hred, hminw⟩ | hvar
  · -- a non-variable term: `Narrowing` at the redex it carries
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
    obtain ⟨Δ, lv', hstep, hrc', hsat', hlt, -⟩ :=
      exists_narrowing_of_redex i₀ hsub hRE hRvar hfresh hwf hstrat htot hres hrc hnps hlevel
        hsat hsep hit hqit hoccur hargs hred
    exact ⟨Δ, rc, lv', Or.inr hstep.toMainStep, hrc', hsat', hlt, hstep.linkStep⟩
  obtain ⟨τ₀, x₀, hst, hnn, hminw, hsame⟩ := hvar
  by_cases hded : ∃ X₀ : α τ₀, XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ
  · -- a variable a constraint asks for: the `Context` rules
    obtain ⟨X₀, hit⟩ := hded
    obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
      exists_context_step i₀ hsub hterm hRvar hfresh hcst hwf hstrat hres htot hsig hrc hlevel
        hoff hsat hRE hsep
        (fun υ y t hit' i => normal_of_mem_solFo hsat hnps
          (fun u _ j k => by rw [Subsingleton.elim j k]) hit' i) htoteqn hempty hrulesnv hit hnn
        hminw hsame
    exact ⟨Δ, rc', lv', Or.inr (hstep.elim (·.1.toMainStep) (·.1.toMainStep)), hrc', hsat',
      hlt, hlink⟩
  · -- a variable no constraint asks for: normalise its value, the system not moving
    have hfree : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ), XItem.ded X t ∈ Γ →
        (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t := by
      intro υ X t hmem hc
      obtain ⟨y, rfl⟩ := hres.varRhs _ hmem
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
      rw [Term.varFinset_var]
      exact Finset.mem_singleton_self _
    obtain ⟨lv', hsat', hlt⟩ :=
      comp_norm_free_vars hRE hterm hstrat hnps hres hsat hfree hmem i₀ hnn
    exact ⟨Γ, rc, lv', Or.inl rfl, hrc, hsat', hlt, XLinkStep.refl _ _⟩

end Case3

/-! ## The three cases together

`lem:comp_prio` opens on three questions in turn: is some closed reduced value **missing an
equation** (then `Relate`), are all the system's first-order terms already **reduced** (then an
equality constraint is left and `Constrain` solves it), or does some term still reduce (then the
third case's dispatch). This is that case analysis, with the `Context` branch still a hypothesis.

What the thesis does *after* this — run the priority rules to saturation, which needs their
termination (§4.5) and the `ℝ`-emptiness this step leaves below the value it fired at — is what
separates this from `lem:comp_prio` itself. -/

section Cases

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A satisfied system that is not resolved admits a main step, or a move of the assignment, that
keeps the solution and lowers the measure.** The three cases of `lem:comp_prio` are `Relate` at a
value missing an equation, `Constrain` at the equality constraint a reduced system still owes, and
the third case's dispatch. -/
theorem exists_main_of_not_resolved {Γ : XSystem S α ι} (i₀ : ι)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p) (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsig : XSigmaOk Γ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ y : α υ, t ≠ fun _ => Term.var y)
    (htoteqn : XTotStratEqns Γ) (hnotres : ¬ XResolved E R Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      (Δ = Γ ∨ XMainStep R Γ Δ) ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        (MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ) ∨
          MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ)) ∧ XLinkStep rc Γ rc' Δ := by
  classical
  by_cases hmiss : ∃ q : SVal S α ι, (∀ i, Normal R (q.2 i)) ∧ (rSet Γ rc lv q.2).Nonempty
  · -- **case 1**: a reduced value misses an equation, and `Relate` retires the quadruple it misses
    obtain ⟨υ, X₀, M₀, t₀, rc', hstep, hrc', hsat', hlt, -, hX₀, hrcne, -, -⟩ :=
      exists_relate_of_rSet_nonempty i₀ hwf hrc htot hsat hmiss
    exact ⟨_, rc', lv, Or.inr hstep, hrc', hsat', Or.inl hlt, xLinkStep_relate hX₀ hrcne⟩
  have hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅ := by
    intro q hq
    by_contra hc
    exact hmiss ⟨q, hq, Set.nonempty_iff_ne_empty.mpr hc⟩
  by_cases hz : tMulti R lv Γ = 0
  · -- **case 2**: everything is reduced, so what is left is an equality constraint
    obtain ⟨Γ₁, Γ₂, υ, w₁, w₂, μ, zs, rfl, -, -, -, -, -, -, -, -, -, hstep, hrc', hsat',
        hlt, -⟩ :=
      exists_constrain_of_not_resolved hER hconf hwf hrc htot hsep i₀ hsat hres hnotres hz
    exact ⟨_, rc, lv, Or.inr hstep, hrc', hsat', Or.inl hlt, xLinkStep_constrain⟩
  · -- **case 3**: some term still reduces, and the dispatch picks the rule
    obtain ⟨Δ, rc', lv', hmove, hrc', hsat', hlt, hlink⟩ :=
      exists_progress_of_tMulti_ne_zero i₀ hsub hRE hterm hRvar hfresh hwf hstrat hres htot
        hsig hrc hnps hlevel hoff hsat hsep hcst hrulesnv htoteqn hempty hz
    exact ⟨Δ, rc', lv', hmove, hrc', hsat', Or.inr hlt, hlink⟩

end Cases

/-! ## `prop:completude`, modulo the progression lemma -/

section Complete

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`prop:completude` for derivations respecting the priorities**: a solution of a pre-resolved
system is a solution of a *resolved* one reachable from it by a standard derivation. The content is
the hypothesis — one phase, lowering the measure, which is `lem:comp_prio` — and what this adds is
the induction that iterates it, `>_c` being well founded. `Inv` stands for whatever the cases of
`lem:comp_prio` ask of the system, the assignment and the values besides pre-resolvedness: it is
carried, never read. -/
theorem exists_resolved_of_phase
    {Inv : XSystem S α ι → Subst S α α → (∀ τ : S.Srt, α τ → Val S α ι τ) → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ)
    (hstdTrans : ∀ {Γ' Δ' Λ' : XSystem S α ι}, Std Γ' Δ' → Std Δ' Λ' → Std Γ' Λ')
    (hsub : SubtermProperty R)
    (hphase : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      Inv Γ₀ rc₀ lv₀ → XPrioResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Λ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Γ₀ Λ ∧ Std Γ₀ Λ ∧ Inv Λ rc₁ lv₁ ∧ XPrioResolved Λ ∧ RcOk rc₁ Λ ∧
        XSatBy E R false rc₁ lv₁ Λ ∧ MeasLt R (measOf R rc₁ lv₁ Λ) (measOf R rc₀ lv₀ Γ₀) ∧
        XLinkStep rc₀ Γ₀ rc₁ Λ)
    {Γ : XSystem S α ι} (hinv : Inv Γ rc lv) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep rc Γ rc' Λ ∧ Inv Λ rc' lv' := by
  refine (wellFounded_measLt (ι := ι) hsub).induction
    (C := fun m => ∀ (Δ : XSystem S α ι) (rc₀ : Subst S α α)
      (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ), measOf R rc₀ lv₀ Δ = m → Inv Δ rc₀ lv₀ →
      XPrioResolved Δ →
      RcOk rc₀ Δ → XSatBy E R false rc₀ lv₀ Δ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Δ Λ ∧ Std Δ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
        XSatBy E R false rc' lv' Λ ∧ XLinkStep rc₀ Δ rc' Λ ∧ Inv Λ rc' lv')
    (measOf R rc lv Γ) ?_ Γ rc lv rfl hinv hpre hrc hsat
  intro m ih Δ rc₀ lv₀ hm hinvΔ hpreΔ hrcΔ hsatΔ
  by_cases hres : XResolved E R Δ
  · exact ⟨Δ, rc₀, lv₀, .refl Δ, hstdRefl Δ, hres, hrcΔ, hsatΔ, XLinkStep.refl _ _, hinvΔ⟩
  obtain ⟨Λ, rc₁, lv₁, hstd, hstdc, hinvΛ, hpreΛ, hrcΛ, hsatΛ, hlt, hlink⟩ :=
    hphase rc₀ lv₀ Δ hinvΔ hpreΔ hrcΔ hsatΔ hres
  obtain ⟨Λ', rc₂, lv₂, hstd', hstdc', hresΛ', hrcΛ', hsatΛ', hlink', hinvΛ'⟩ :=
    ih (measOf R rc₁ lv₁ Λ) (hm ▸ hlt) Λ rc₁ lv₁ rfl hinvΛ hpreΛ hrcΛ hsatΛ
  exact ⟨Λ', rc₂, lv₂, hstd.trans hstd', hstdTrans hstdc hstdc', hresΛ', hrcΛ', hsatΛ',
    hlink.trans hlink', hinvΛ'⟩

end Complete

/-! ## What a phase reports

The five cases below each ask for the same four parameters and the same closure facts, and the
chapter has no use for any of them: it is the search's completeness that reads a derivation as
*steps the enumerators make*, and reads them one rule at a time. One bundle carries the lot, as
`PreCovSpec` carries the pre-resolution rules' own clauses, so the two lemmas below take one
hypothesis where the cases take eight — and the chapter's own callers pass `xStdSpec_trivial`.
-/

section Spec

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **What a phase of a standard derivation reports, and what reporting it buys.** -/
structure XStdSpec (E R : Rules S α)
    (QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop)
    (PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop)
    (nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α))
    (MCov : XSystem S α ι → XSystem S α ι → Prop)
    (PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop)
    (Std : XSystem S α ι → XSystem S α ι → Prop) : Prop where
  /-- What the pending-set pre-resolution sweep reports, and what it asks of the caller. -/
  preSweep : ∀ (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ),
    PreSweepSpec lv₂ QP PCov nextP PRun
  /-- An empty standard derivation is reported. -/
  stdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ
  /-- Two reported ones compose. -/
  stdTrans : ∀ {Θ Δ Λ : XSystem S α ι}, Std Θ Δ → Std Δ Λ → Std Θ Λ
  /-- The opening run of `Discard` is reported. -/
  stdStart : ∀ {Θ Λ : XSystem S α ι}, XDiscardStar Θ Λ → Std Θ Λ
  /-- And so is one phase: a covered main step, then a reported pre-resolution run and `Discard`. -/
  stdPhase : ∀ {Θ Δ Λ₁ Λ : XSystem S α ι}, XOpen E R Θ → XMainStep R Θ Δ →
    ¬ XDiscardStep Θ Δ → MCov Θ Δ → PRun Δ (xDedVars Δ) Λ₁ → XPreResolved Λ₁ →
    XDiscardStar Λ₁ Λ → Std Θ Λ
  /-- `Relate`'s step is covered: the rule invents one name and records no list, so its clause
  asks for nothing but the environment rule and the name's freshness. -/
  covRelate : ∀ {Θ : XSystem S α ι} {υ : S.Srt} {X : α υ} {M : Term S α υ}
    {t : Val S α ι υ}, XRule Θ M t → (⟨υ, X⟩ : Sigma α) ∉ xVars Θ →
    MCov Θ (Θ ++ [XItem.ded X t, XItem.eqn [] (Term.var X) M, XItem.norm t])
  /-- `Constrain`'s is, its problem being the two values the solution makes equal. -/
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
  /-- And `Narrowing`'s, its problem being the redex and the fresh rule's left-hand side. -/
  covNarrow : ∀ {Θ : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
    {μ : Subst S α α} {xs : List (Sigma α)} {Δ : XSystem S α ι},
    QP (fun _ => Term.app ρ.head rfl ρ.args : Val S α ι (S.resSort ρ.head)) (fun _ => l) μ xs →
    XNarrowPrem R Θ Δ ρ l μ xs →
    MCov Θ (xSubstFo μ (Δ ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ)

/-- **The trivial reading of the bundle**: nothing is reported, and the unifier each clause reads is
the abstract one `exists_mgu` builds. This is what the chapter's own callers pass, so that §4.4's
statements stay as they were. -/
theorem xStdSpec_trivial [Nonempty ι] [Subsingleton ι] (E R : Rules S α) :
    XStdSpec (ι := ι) E R (fun _ _ _ _ => True) (fun _ _ _ => True) (fun _ Δ _ => xDedVars Δ)
      (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) where
  preSweep lv₂ := PreSweepSpec.ofPreCovSpec (fun _ => trivial) (fun _ _ _ => trivial)
    (fun Θ => preCovSpec_trivial Θ lv₂)
  stdRefl _ := trivial
  stdTrans _ _ := trivial
  stdStart _ := trivial
  stdPhase _ _ _ _ _ _ _ := trivial
  covRelate _ _ := trivial
  covConstrain _ _ _ _ _ _ _ _ := trivial
  covNarrow _ _ := trivial

/-- **The reading §4.5 asks for**: nothing is reported of the *unifiers*, and what the derivation
records is that no phase takes `Discard` as its main rule — which is one of the four conditions
`exists_finite_cover_stdStar` assumes of a derivation, and the one the construction can discharge,
none of `lem:comp_prio`'s five rules dropping the number of environment rules. -/
theorem xStdSpec_noDisc [Nonempty ι] [Subsingleton ι] (E R : Rules S α) :
    XStdSpec (ι := ι) E R (fun _ _ _ _ => True) (fun _ _ _ => True) (fun _ Δ _ => xDedVars Δ)
      (fun _ _ => True) (fun Θ _ Λ => XPreStar Θ Λ) (XStdNoDisc R) where
  preSweep lv₂ := PreSweepSpec.ofPreCovSpec XPreStar.refl
    (fun hstep _ hrun => XPreStar.head hstep hrun) (fun Θ => preCovSpec_trivial Θ lv₂)
  stdRefl := XStdNoDisc.refl
  stdTrans := XStdNoDisc.trans
  stdStart := XStdNoDisc.start
  stdPhase hopen hstep hnd _ hrun hres hdisc :=
    (XStdNoDisc.refl _).phase hopen.pre hstep hnd hrun hres hdisc
  covRelate _ _ := trivial
  covConstrain _ _ _ _ _ _ _ _ := trivial
  covNarrow _ _ := trivial

end Spec

/-! ## `lem:comp_prio`, assembled from its two halves

A phase is a main rule on a pre-resolved system and then the pre-resolution rules to the end, so the
progression lemma is the main step (`exists_main_of_not_resolved`) followed by the run
(`exists_preResolved_of_steps`). What the composition needs beyond the two is the transitivity of
`>_c`, the main step being strict and the run only non-increasing — and the observation that a step
which moves the assignment and not the system leaves the phase empty, the system being pre-resolved
already. -/

section Prio

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **One phase**, in exactly the shape `exists_resolved_of_phase` asks for. `Inv` is whatever the
two halves ask of the system, the assignment and the values besides pre-resolvedness: the main step
reads it, the run carries it.

The main step offers its drop in one of two readings, and the run is read to match. Either it lowers
the measure outright — `Relate` and `Constrain`, which publish no recipe, so the whole of `≥_c`
survives the run that follows — or it lowers the **first** component strictly, which is where
`Narrowing` and the two `Context` rules drop it, and then all the run has to promise is not to raise
that component, the lexicographic order reading it first. The second reading is what a phase a
`Context-1` step opens needs: the rule it publishes joins the frame the third component counts over
as soon as the run makes it totally stratified, so the third component may rise there, and no
reading of `≥_c` per step would survive. -/
theorem exists_phase_of_main_of_step
    {Inv Data : XSystem S α ι → Subst S α α → (∀ τ : S.Srt, α τ → Val S α ι τ) → Prop}
    {MCov PRun Std : XSystem S α ι → XSystem S α ι → Prop}
    (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ →
      Std Γ' Λ)
    (hmain : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      Inv Γ₀ rc₀ lv₀ → XPrioResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Δ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        (Δ = Γ₀ ∨ (XMainStep R Γ₀ Δ ∧ ¬ XDiscardStep Γ₀ Δ ∧ MCov Γ₀ Δ)) ∧
          Inv Δ rc₁ lv₁ ∧ Data Δ rc₁ lv₁ ∧
          RcOk rc₁ Δ ∧ XSatBy E R false rc₁ lv₁ Δ ∧
          (MeasLt R (measOf R rc₁ lv₁ Δ) (measOf R rc₀ lv₀ Γ₀) ∨
            MultiLt R (tMulti R lv₁ Δ) (tMulti R lv₀ Γ₀)) ∧ XLinkStep rc₀ Γ₀ rc₁ Δ)
    (hphase : ∀ (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Δ : XSystem S α ι) (rc₁ : Subst S α α),
      Inv Δ rc₁ lv₀ → Data Δ rc₁ lv₀ → RcOk rc₁ Δ → XSatBy E R false rc₁ lv₀ Δ →
      ∃ (Λ₁ Λ : XSystem S α ι) (rc₂ : Subst S α α), XPreStar Δ Λ₁ ∧ PRun Δ Λ₁ ∧
        XPreResolved Λ₁ ∧
        XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ Inv Λ rc₂ lv₀ ∧ RcOk rc₂ Λ ∧
        XSatBy E R false rc₂ lv₀ Λ ∧ MeasLe R (measOf R rc₂ lv₀ Λ) (measOf R rc₁ lv₀ Δ) ∧
        MultiLe R (tMulti R lv₀ Λ) (tMulti R lv₀ Δ) ∧ XLinkStep rc₁ Δ rc₂ Λ)
    (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι)
    (hinv : Inv Γ₀ rc₀ lv₀) (hpre : XPrioResolved Γ₀) (hrc : RcOk rc₀ Γ₀)
    (hsat : XSatBy E R false rc₀ lv₀ Γ₀) (hnotres : ¬ XResolved E R Γ₀) :
    ∃ (Λ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ₀ Λ ∧ Std Γ₀ Λ ∧ Inv Λ rc₁ lv₁ ∧ XPrioResolved Λ ∧ RcOk rc₁ Λ ∧
      XSatBy E R false rc₁ lv₁ Λ ∧ MeasLt R (measOf R rc₁ lv₁ Λ) (measOf R rc₀ lv₀ Γ₀) ∧
      XLinkStep rc₀ Γ₀ rc₁ Λ := by
  obtain ⟨Δ, rc₁, lv₁, hmove, hinvΔ, hdataΔ, hrcΔ, hsatΔ, hdrop, hlinkΔ⟩ :=
    hmain rc₀ lv₀ Γ₀ hinv hpre hrc hsat hnotres
  rcases hmove with rfl | ⟨hstepΔ, hndΔ, hcovΔ⟩
  · -- the assignment moved and the system did not, so the phase is empty
    refine ⟨Δ, rc₁, lv₁, .refl Δ, hstdRefl Δ, hinvΔ, hpre, hrcΔ, hsatΔ, ?_, hlinkΔ⟩
    rcases hdrop with hlt | hlt
    · exact hlt
    · exact measLt_of_t hlt
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hresΛ, hinvΛ, hrcΛ, hsatΛ, hleΛ, htΛ,
      hlinkΛ⟩ :=
    hphase lv₁ Δ rc₁ hinvΔ hdataΔ hrcΔ hsatΔ
  refine ⟨Λ, rc₂, lv₁, .phase (.refl Γ₀) hpre.pre hstepΔ hrun hpre₁ hdisc,
    hstdPhase (xOpen_of_satBy hpre.pre hrc hsat hnotres) hstepΔ hndΔ hcovΔ hrunc hpre₁ hdisc, hinvΛ,
    hresΛ, hrcΛ,
    hsatΛ, ?_, hlinkΔ.trans hlinkΛ⟩
  rcases hdrop with hlt | hlt
  · exact MeasLe.trans_lt hleΛ hlt
  · exact measLt_of_t (MultiLe.trans_lt htΛ hlt)

/-- **`prop:completude` for derivations respecting the priorities, from the two steps**: a solution
of a pre-resolved system is a solution of a resolved one a standard derivation reaches. -/
theorem exists_resolved_of_main_of_step
    {Inv Data : XSystem S α ι → Subst S α α → (∀ τ : S.Srt, α τ → Val S α ι τ) → Prop}
    {MCov PRun Std : XSystem S α ι → XSystem S α ι → Prop}
    (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ)
    (hstdTrans : ∀ {Γ' Δ' Λ' : XSystem S α ι}, Std Γ' Δ' → Std Δ' Λ' → Std Γ' Λ')
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ →
      Std Γ' Λ)
    (hsub : SubtermProperty R)
    (hmain : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      Inv Γ₀ rc₀ lv₀ → XPrioResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Δ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        (Δ = Γ₀ ∨ (XMainStep R Γ₀ Δ ∧ ¬ XDiscardStep Γ₀ Δ ∧ MCov Γ₀ Δ)) ∧
          Inv Δ rc₁ lv₁ ∧ Data Δ rc₁ lv₁ ∧
          RcOk rc₁ Δ ∧ XSatBy E R false rc₁ lv₁ Δ ∧
          (MeasLt R (measOf R rc₁ lv₁ Δ) (measOf R rc₀ lv₀ Γ₀) ∨
            MultiLt R (tMulti R lv₁ Δ) (tMulti R lv₀ Γ₀)) ∧ XLinkStep rc₀ Γ₀ rc₁ Δ)
    (hphase : ∀ (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Δ : XSystem S α ι) (rc₁ : Subst S α α),
      Inv Δ rc₁ lv₀ → Data Δ rc₁ lv₀ → RcOk rc₁ Δ → XSatBy E R false rc₁ lv₀ Δ →
      ∃ (Λ₁ Λ : XSystem S α ι) (rc₂ : Subst S α α), XPreStar Δ Λ₁ ∧ PRun Δ Λ₁ ∧
        XPreResolved Λ₁ ∧
        XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ Inv Λ rc₂ lv₀ ∧ RcOk rc₂ Λ ∧
        XSatBy E R false rc₂ lv₀ Λ ∧ MeasLe R (measOf R rc₂ lv₀ Λ) (measOf R rc₁ lv₀ Δ) ∧
        MultiLe R (tMulti R lv₀ Λ) (tMulti R lv₀ Δ) ∧ XLinkStep rc₁ Δ rc₂ Λ)
    {Γ : XSystem S α ι} (hinv : Inv Γ rc lv) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep rc Γ rc' Λ :=
  let ⟨Λ, rc', lv', h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := exists_resolved_of_phase hstdRefl hstdTrans hsub
    (fun rc₀ lv₀ Γ₀ h₁ h₂ h₃ h₄ h₅ =>
      exists_phase_of_main_of_step hstdRefl hstdPhase hmain hphase rc₀ lv₀ Γ₀ h₁ h₂ h₃ h₄ h₅)
    hinv hpre hrc hsat
  ⟨Λ, rc', lv', h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- **`prop:completude` for derivations respecting the priorities, from the main rule alone.** The
phase after the step is a theorem (`exists_prioResolved_seq_of_preData`), so what the induction
still asks for is one main step on a system saturated for the four priority rules: it must carry the
invariant the four lemmas read (`XPhaseOk`), hand the phase a **class** of values with no quadruple
missing an equation and holding of everything the system leaves not pre-resolved (`SubClosed`,
`XPreData`), and lower the measure, outright or on the first component.

Which class is what separates `lem:comp_prio`'s cases: the `R`-reduced values where `Relate` has
been run to exhaustion, and `sst(t₀)` where it has just fired. -/
theorem exists_resolved_of_main [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i₀ : ι)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov MCov PRun Std : XSystem S α ι → XSystem S α ι → Prop}
    (hpreRefl : ∀ Θ : XSystem S α ι, PRun Θ Θ)
    (hpreHead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → PCov Θ Δ → PRun Δ Λ → PRun Θ Λ)
    (hpreSpec : ∀ (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Θ : XSystem S α ι),
      PreCovSpec Θ lv₂ QP PCov)
    (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ)
    (hstdTrans : ∀ {Γ' Δ' Λ' : XSystem S α ι}, Std Γ' Δ' → Std Δ' Λ' → Std Γ' Λ')
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ →
      Std Γ' Λ)
    (hsub : SubtermProperty R)
    (hmain : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      XPhaseOk Γ₀ rc₀ → XPrioResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Δ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        (Δ = Γ₀ ∨ (XMainStep R Γ₀ Δ ∧ ¬ XDiscardStep Γ₀ Δ ∧ MCov Γ₀ Δ)) ∧ XPhaseOk Δ rc₁ ∧
          (∃ (P : SVal S α ι → Prop) (k : ℕ), SubClosed i₀ P ∧
            XPreRun P k Δ rc₁ lv₁ True) ∧
          RcOk rc₁ Δ ∧
          XSatBy E R false rc₁ lv₁ Δ ∧
          (MeasLt R (measOf R rc₁ lv₁ Δ) (measOf R rc₀ lv₀ Γ₀) ∨
            MultiLt R (tMulti R lv₁ Δ) (tMulti R lv₀ Γ₀)) ∧ XLinkStep rc₀ Γ₀ rc₁ Δ)
    {Γ : XSystem S α ι} (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep rc Γ rc' Λ := by
  refine exists_resolved_of_main_of_step
    (Inv := fun Θ rc₀ _ => XPhaseOk Θ rc₀)
    (Data := fun Θ rc₀ lv₀ =>
      ∃ (P : SVal S α ι → Prop) (k : ℕ), SubClosed i₀ P ∧ XPreRun P k Θ rc₀ lv₀ True)
    hstdRefl hstdTrans hstdPhase
    hsub hmain (fun lv₀ Δ rc₁ hinvΔ hdataΔ hrcΔ hsatΔ => ?_) hinv hpre hrc hsat
  obtain ⟨P, k, hP, hdata⟩ := hdataΔ
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hokΛ, hrcΛ, hsatΛ, -, hmeas, ht,
      hlink⟩ :=
    exists_prioResolved_seq_of_preData i₀ hP Δ rc₁ hinvΔ.toXPhaseOkBut hrcΔ hsatΔ hdata
      (fun _ hrun' _ => xTotStratSys_of_preStar hinvΔ.wf hinvΔ.strat hrun' hinvΔ.tot)
      (fun _ hrun' _ => xTotStratEqns_of_preStar hinvΔ.wf hinvΔ.strat hrun' hinvΔ.toteqn)
      hpreRefl hpreHead (hpreSpec lv₀)
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hokΛ, hrcΛ, hsatΛ,
    (hmeas trivial).1, ht, hlink⟩

/-! ## `lem:comp_prio`'s first case, whole

A reduced value misses an equation, `Relate` retires it, and the priority phase that follows runs
inside `sst(t₀)`. Every piece of that is now a theorem: the step and the minimality
(`exists_relate_of_rSet_nonempty`), what the step leaves (`single_of_relate`), the invariant bar
`prop:total_strat_equations` and the equations it inherits (`XPhaseOkBut.relate`, `xEqnsOk_relate`),
the phase itself (`exists_prioResolved_seq_of_single`), and `prop:total_strat_equations` at the
pre-resolved end (`xTotStratEqns_relate`). Property (a) is read at *every* rule of the frame, one
index at a time, which since the split of the `pub` item is `XPrioResolved.rules` with the index
quantified inside the inequality instead of outside — and `ι` is a subsingleton.
-/

section Relate

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The progression lemma's first case, whole**: a reduced value misses an equation, so a
subterm-minimal one does, `Relate` retires the quadruple it misses, and the four priority rules run
to saturation inside `sst(t₀)` — keeping the solution, the invariant and property (a), and lowering
the measure. -/
theorem exists_phase_of_relate (i₀ : ι) {Γ : XSystem S α ι} (hinv : XPhaseOk Γ rc)
    (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hmiss : ∃ q : SVal S α ι, (∀ i, Normal R (q.2 i)) ∧ (rSet Γ rc lv q.2).Nonempty)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XDiscardStar Λ₁ Λ → Std Γ' Λ)
    (hcovRelate : ∀ {Γ' : XSystem S α ι} {υ : S.Srt} {X : α υ} {M : Term S α υ}
      {t : Val S α ι υ}, XRule Γ' M t → (⟨υ, X⟩ : Sigma α) ∉ xVars Γ' →
      MCov Γ' (Γ' ++ [XItem.ded X t, XItem.eqn [] (Term.var X) M, XItem.norm t])) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧
      XPrioResolved Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLt R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  obtain ⟨υ, X₀, M₀, t₀, rc₁, hstep, hrc₁, hsat₁, hlt, hrule, hX₀, hrcne, hrecipe, hempty⟩ :=
    exists_relate_of_rSet_nonempty i₀ hinv.wf hrc hinv.tot hsat hmiss
  -- property (a) read one index at a time: with a single index the two readings agree
  have hrules : ∀ (ν : S.Srt) (M : Term S α ν) (u : Val S α ι ν), XRule Γ M u →
      ∀ (i : ι) (y : α ν), u i ≠ Term.var y := fun ν M u hr i y hc =>
    hpre.rules ν M u hr y (funext fun j => by rw [Subsingleton.elim j i]; exact hc)
  obtain ⟨hsingle, hone, hΦ'⟩ := single_of_relate rfl hpre.pre hrule hrules
  have hokΔ := hinv.toXPhaseOkBut.relate hrule hX₀ hrcne (xRecipe_open hrecipe)
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hle, -, -,
      hlink₂⟩ :=
    exists_pendPrio_seq_of_single i₀ _ (Γ.filter XItem.isEqn) rc₁ hokΔ
      (xTotStratSys_relate hinv.wf hokΔ.wf hinv.tot)
      (xEqnsOk_relate hinv.wf hX₀ hinv.toteqn) hrc₁ hsat₁
      (fun p hp => Finset.le_sup hp)
      (fun ν u hu hun => Set.subset_eq_empty (rStar_mono_facts fun r hr => hr.1)
        (hempty ν u hun hu)) hsingle hone hΦ'
      (fun _ hrun' _ => xTotStratSys_of_preStar hokΔ.wf hokΔ.strat hrun'
        (xTotStratSys_relate hinv.wf hokΔ.wf hinv.tot))
      (fun _ hrun' hpre' => xTotStratEqns_relate hrule hinv.wf hinv.tot hinv.toteqn
        hokΔ.wf hokΔ.strat hrun' hpre')
      (hpreSweep lv)
  exact ⟨Λ, rc₂, .phase (.refl Γ) hpre.pre hstep hrun hpre₁ hdisc,
    hstdPhase hopen hstep (not_discardStep_of_xKnowSize_le xKnowSize_le_relate)
      (hcovRelate hrule hX₀) hrunc hpre₁ hdisc,
    hinv₂, hres, hrc₂, hsat₂, MeasLe.trans_lt hle hlt, (xLinkStep_relate hX₀ hrcne).trans hlink₂⟩

end Relate

/-! ## `lem:comp_prio`'s second case, whole

Every first-order term of the system is reduced, so what a satisfied but unresolved system still
owes is an equality constraint; `Constrain` solves it by syntactic unification, and the phase that
follows runs on the whole class of `R`-reduced values — the class the complement of the first case
hands over. `Constrain` records no equation, so `prop:total_strat_equations` travels with the rest
of the invariant and the phase needs nothing extra (`XPhaseOk.constrain`).
-/

section Constrain

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The progression lemma's second case, whole**: `Constrain` solves the equality constraint a
reduced system still owes, and the four priority rules then run to saturation — keeping the
solution, the invariant and property (a), and lowering the measure. -/
theorem exists_phase_of_constrain (i₀ : ι) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) {Γ : XSystem S α ι} (hinv : XPhaseOk Γ rc)
    (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    (hopen : XOpen E R Γ) (hz : tMulti R lv Γ = 0)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XDiscardStar Λ₁ Λ → Std Γ' Λ)
    (hcovConstrain : ∀ {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {w₁ w₂ : Val S α ι υ}
      {μ : Subst S α α} {zs : List (Sigma α)},
      (∀ jt ∈ Γ₁, ¬ XItem.IsEq jt) → QP w₁ w₂ μ zs →
      (∀ i : ι, Mgu μ [(⟨υ, w₁ i, w₂ i⟩ : Rule S α)]) →
      (∀ p : Sigma α, p ∉ zs → μ p.1 p.2 = Term.var p.2) →
      (∀ p ∈ zs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ zs) →
      (∀ p ∈ zs, p ∉ xIntro (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)) →
      (∀ p ∈ zs, ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∉ xSolved (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)) →
      FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) →
      MCov (Γ₁ ++ XItem.eq w₁ w₂ :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) ++ xRecordsFo zs μ)) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧
      XPrioResolved Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLt R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  obtain ⟨Γ₁, Γ₂, υ, w₁, w₂, rfl, hnoEq, hnu, heq⟩ :=
    exists_eq_isubst_of_not_resolved hER hconf hsat hpre.pre hopen.notRes hz
  obtain ⟨μ, zs, hQ, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
    (hpreSweep lv).unifier heq
  obtain ⟨hfo, hfresh, hμimg, hstep, hrc', hsat', hlt, hle⟩ :=
    exists_constrain_of_unifier hinv.wf hrc hinv.tot hinv.sep i₀ hsat hnu hunif hsupp hxs hnd
      himg hvars hlv hmgu
  have hinv' := hinv.constrain hunif hfo hsupp hxs hnd hfresh hμimg hvars hmgu
  set Γ' := xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm w₁]) ++ xRecordsFo zs μ with hΓ'
  have hdata : XPreRun (fun q : SVal S α ι => ∀ i, Normal R (q.2 i))
      ((xVnps Γ').sup (dedLevel Γ')) Γ' rc lv True := by
    refine ⟨_, none, ⟨xEqnsOk_self hinv'.toteqn, hinv'.tot.but, by simp [XAwayOk],
      fun p hp => Finset.le_sup hp, fun _ q hq => ?_, fun q hq i => ?_⟩, fun _ => rfl⟩
    · rw [rStar_filter_isEqn]
      exact Set.subset_eq_empty (rStar_mono_facts fun r hr => hr.1)
        (rSet_eq_empty_of_rFun_le (rFinite_all i₀ _ rc lv) (rFinite_all i₀ _ rc lv) hle
          (hempty q hq))
    · exact normal_of_mem_xNps hsat' hinv'.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hq i
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hmeas₂, -,
      hlink₂⟩ :=
    exists_pendPrio_seq_of_preData i₀ (subClosed_normal i₀ R) _ rc hinv'.toXPhaseOkBut hrc'
      hsat' hdata
      (fun _ hrun' _ => xTotStratSys_of_preStar hinv'.wf hinv'.strat hrun' hinv'.tot)
      (fun _ hrun' _ => xTotStratEqns_of_preStar hinv'.wf hinv'.strat hrun' hinv'.toteqn)
      (hpreSweep lv)
  exact ⟨Λ, rc₂, .phase (.refl _) hpre.pre hstep hrun hpre₁ hdisc,
    hstdPhase hopen hstep (not_discardStep_of_xKnowSize_le xKnowSize_le_constrain)
      (hcovConstrain hnoEq hQ hmgu hsupp himg hfresh (fun p hp q hq => (hμimg p hp q hq).2) hfo)
      hrunc hpre₁ hdisc,
    hinv₂, hres, hrc₂, hsat₂, MeasLe.trans_lt (hmeas₂ trivial).1 hlt,
    xLinkStep_constrain.trans hlink₂⟩

end Constrain

/-! ## `lem:comp_prio`'s third case, the `Narrowing` branch, whole

A term of the system still reduces and is not a variable, so it occurs in an environment rule or in
an equality constraint and `Narrowing` guesses the reduction. What the phase that follows runs on is
the **restricted** frame: the step rewrites the values, so a rule whose value held the redex is no
longer the image of the rule it came from, and `cor:appl_narrowing` is what keeps those rules out.
Its three conclusions are `xNps_of_narrowing`, `sup_dedLevel_lt_maxpar_narrowing` and
`rStar_eq_empty_narrowing`, and the one new thing the step costs is that the assignment *moves*: the
restricted frame is exactly the part of the system where it does not.
-/

section NarrowPhase

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The progression lemma's third case, in the `Narrowing` branch**: the step guesses the
reduction and the four priority rules then run to saturation, keeping the solution, the invariant
and property (a), and lowering the measure's first component. -/
theorem exists_phase_of_narrowing (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    {Γ : XSystem S α ι} {it : XItem S α ι} {f : S.Op}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {υ₀ : S.Srt} {w : Val S α ι υ₀}
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hit : it ∈ Γ) (hq : (⟨υ₀, w⟩ : (τ : S.Srt) × Val S α ι τ) ∈ XItem.measVals it)
    (hoccur : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ (w i₀).subterms)
    (hargs : ∀ i, Normal R ((ws i).subst fun υ y => lv υ y i₀))
    (hred : ¬ Normal R ((Term.app f rfl ws).subst fun υ y => lv υ y i₀))
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XDiscardStar Λ₁ Λ → Std Γ' Λ)
    (hcovNarrow : ∀ {Γ' : XSystem S α ι} {ρ : ElemRepl S α}
      {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {xs : List (Sigma α)}
      {Γ'' : XSystem S α ι},
      QP (fun _ => Term.app ρ.head rfl ρ.args : Val S α ι (S.resSort ρ.head))
        (fun _ => l) μ xs →
      XNarrowPrem R Γ' Γ'' ρ l μ xs →
      MCov Γ' (xSubstFo μ (Γ'' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ)) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Δ, lv', hstep, hcovΔ, hrcΔ, hsatΔ, hlt, htr⟩ :=
    exists_narrowing_of_redex_cov i₀ hsub hRE hRvar hfresh hinv.wf hinv.strat hinv.tot hpre.pre
      hrc hinv.nps hinv.levels hsat hinv.sep hit hq hoccur hargs hred
      (fun lv₂ _ _ _ heq => (hpreSweep lv₂).unifier heq) hcovNarrow
  have hinvΔ : XPhaseOk Δ rc := hinv.narrowing hstep
  have hdata : XPreRun (fun q : SVal S α ι => ∀ i, Normal R (q.2 i))
      ((xVnps Δ).sup (dedLevel Δ)) Δ rc lv' True := by
    refine ⟨_, none, ⟨xEqnsOk_self hinvΔ.toteqn, hinvΔ.tot.but, by simp [XAwayOk],
      fun p hp => Finset.le_sup hp, fun hres q hq' => ?_, fun q hq' i => ?_⟩, fun _ => rfl⟩
    · refine htr (Γ.filter XItem.isEqn) (fun Zs ν A B h => (List.mem_filter.mp h).1) hres
        q.1 q.2 ?_
      rw [rStar_filter_isEqn]
      exact hempty q hq'
    · exact normal_of_mem_xNps hsatΔ hinvΔ.nps
        (fun u _ j l => by rw [Subsingleton.elim j l]) hq' i
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hmeas₂, -,
      hlink₂⟩ :=
    exists_pendPrio_seq_of_preData i₀ (subClosed_normal i₀ R) Δ rc hinvΔ.toXPhaseOkBut hrcΔ
      hsatΔ hdata
      (fun _ hrun' _ => xTotStratSys_of_preStar hinvΔ.wf hinvΔ.strat hrun' hinvΔ.tot)
      (fun _ hrun' _ => xTotStratEqns_of_preStar hinvΔ.wf hinvΔ.strat hrun' hinvΔ.toteqn)
      (hpreSweep lv')
  exact ⟨Λ, rc₂, lv', .phase (.refl Γ) hpre.pre hstep.toMainStep hrun hpre₁ hdisc,
    hstdPhase hopen hstep.toMainStep (not_discardStep_of_narrowStep hstep) hcovΔ hrunc
      hpre₁ hdisc, hinv₂, hres,
    hrc₂, hsat₂, MeasLe.trans_lt (hmeas₂ trivial).1 (measLt_of_t hlt),
    hstep.linkStep.trans hlink₂⟩

end NarrowPhase

/-! ## `lem:comp_prio`'s third case, the branch that moves no item

A term of the system still reduces, and the rule to fire is read off the shape of a minimal such
term. Where that term is a **variable no constraint asks for**, nothing is published and nothing is
resolved: only the assignment of values moves, by normalising it there. So the phase has length
zero — the system is the one it was, still saturated for the four priority rules — and the invariant
comes through untouched, reading as it does the system and the recipes but never the values.
-/

section FreeVars

variable [Subsingleton ι]

/-- **The progression lemma's third case, in the branch where the term that still reduces is a
variable no constraint asks for**: a phase of length zero, lowering the first component. -/
theorem exists_phase_of_norm_free_vars (i₀ : ι) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hterm : Terminating R) {Γ : XSystem S α ι} (hinv : XPhaseOk Γ rc)
    (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    {τ₀ : S.Srt} {x₀ : α τ₀}
    (hfree : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ), XItem.ded X t ∈ Γ →
      (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t)
    (hmem : ∃ it ∈ Γ, ∃ q ∈ XItem.measVals it, (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars q.2)
    (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    {Std : XSystem S α ι → XSystem S α ι → Prop} (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨lv', hsat', hlt⟩ :=
    comp_norm_free_vars hRE hterm hinv.strat hinv.nps hpre.pre hsat hfree hmem i₀ hnn
  exact ⟨Γ, rc, lv', .refl Γ, hstdRefl Γ, hinv, hpre, hrc, hsat', measLt_of_t hlt,
    XLinkStep.refl _ _⟩

end FreeVars

/-! ## `lem:comp_prio`'s third case, the `Context-2` branch, whole

The step is taken, and what the phase after it runs on is the frame cut at the **designated
constraint's own arity** — the thesis' `Φ₁ = {(M ▷ t) ∈ Φ | maxpar(M) ≤ ar(X₀)}`. Everything the
pre-resolution run then needs of the step is what `exists_context_step` hands out with it: the two
conditions of the invariant that read the pair, `cor:appl_context`'s bound at the cut, and the
`Rfun*` transfer, which for this branch is a *congruence* and so closes at the equations the system
already carried. `prop:total_strat_equations` comes back at the pre-resolved end, where the
constraint the step created is resolved.
-/

section ContextPhase

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The progression lemma's third case, in the `Context-2` branch**: the step is given with what
`exists_context_step` proves of it, and the four priority rules then run to saturation — keeping
the solution, the invariant and property (a), and lowering the measure's first component. -/
theorem exists_phase_of_context₂ (i₀ : ι) {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {k : ℕ}
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ)
    (hstep : XContext₂Step R Γ Δ)
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs)
    (harity : ∀ p ∈ xVnps Δ, dedLevel Δ p ≤ k)
    (htr : ∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
      ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
        rStar Δ rc' lv' (xFactsBelow Δ k) Ψ u = ∅)
    (hrc' : RcOk rc' Δ) (hsat' : XSatBy E R false rc' lv' Δ) (hlink : XLinkStep rc Γ rc' Δ)
    (hlt : MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ))
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hcov : MCov Γ Δ)
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XDiscardStar Λ₁ Λ → Std Γ' Λ) :
    ∃ (Λ : XSystem S α ι) (rc₂ : Subst S α α) (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc₂ ∧ XPrioResolved Λ ∧ RcOk rc₂ Λ ∧
      XSatBy E R false rc₂ lv₂ Λ ∧ MeasLt R (measOf R rc₂ lv₂ Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc₂ Λ := by
  have hinvΔ : XPhaseOkBut Δ rc' := hinv.toXPhaseOkBut.context₂ hstep hlevels havoids
  have hdata : XPreRun (fun q : SVal S α ι => ∀ i, Normal R (q.2 i)) k Δ rc' lv' True := by
    refine ⟨Γ.filter XItem.isEqn, none, ⟨hstep.eqnsOk hinv.wf hinv.toteqn,
      (hstep.totStratSys hinv.wf hinv.strat hinv.tot (.refl Δ)).but, by simp [XAwayOk], harity,
      fun _ q hq => ?_, fun q hq i => ?_⟩, fun _ => rfl⟩
    · refine htr (Γ.filter XItem.isEqn) (fun it hit => (List.mem_filter.mp hit).1)
        (fun Zs υ A B hit => hinv.toteqn _ (List.mem_filter.mp hit).1) q.1 q.2 ?_
      rw [rStar_filter_isEqn]
      exact hempty q hq
    · exact normal_of_mem_xNps hsat' hinvΔ.nps
        (fun u _ j l => by rw [Subsingleton.elim j l]) hq i
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hmeas₂, -,
      hlink₂⟩ :=
    exists_pendPrio_seq_of_preData i₀ (subClosed_normal i₀ R) Δ rc' hinvΔ hrc' hsat' hdata
      (fun _ hrun' _ => hstep.totStratSys hinv.wf hinv.strat hinv.tot hrun')
      (fun _ hrun' hpre' => hstep.totStratEqns hinv.wf hinv.strat hinv.tot hinv.toteqn hrun' hpre')
      (hpreSweep lv')
  exact ⟨Λ, rc₂, lv', .phase (.refl Γ) hpre.pre hstep.toMainStep hrun hpre₁ hdisc,
    hstdPhase hopen hstep.toMainStep (not_discardStep_of_context₂Step hstep) hcov
      hrunc hpre₁ hdisc, hinv₂, hres,
    hrc₂, hsat₂, MeasLe.trans_lt (hmeas₂ trivial).1 (measLt_of_t hlt), hlink.trans hlink₂⟩

/-- **The progression lemma's third case, in the `Context-1` branch**: the same statement, with the
rule the step publishes excused throughout the phase. Its hypotheses are the `Context-2` ones with
that rule named: `prop:total_strat_regles` holds of the system the step builds only with the recipe
it published left out (`xTotStratBut_context₁`), what `cor:appl_relate` says about that recipe comes
with it (`xAwayOk_context₁`), and the `Rfun*` transfer is read over the frame that leaves it out
(`rStar_eq_empty_context₁_of_move`). Both propositions come back at the pre-resolved end
(`XContext₁Step.totStratSys`, `.totStratEqns`).

So the phase runs at `b := False` and is carried by the measure's **first** component alone, the
third being free to rise there — and that is all the statement needs, the step's own drop being in
`tMulti`.

The `Discard` run respects **clause (3)** at the cut `k₁` the caller names (`XPolicyRun`,
`exists_prioResolved_seq_policy`): the rule standing there is discarded first when it can be. The
covering `MCov₁` is indexed by that cut so that what is reported of the step carries the position
the clause is read at, and the phase is reported through `hstdPhase` with the run in that form. -/
theorem exists_phase_of_context₁ (i₀ : ι) {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} {k : ℕ} {ν₀ : S.Srt} {M₀ : Term S α ν₀}
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ)
    (hstep : XContext₁Step R Γ Δ)
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs)
    (harity : ∀ p ∈ xVnps Δ, dedLevel Δ p ≤ k)
    (hbut : XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)))
    (haway : XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)))
    (htr : ∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
      ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
        rStar Δ rc' lv' (xFactsAway Δ k (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅)
    (hrc' : RcOk rc' Δ) (hsat' : XSatBy E R false rc' lv' Δ) (hlink : XLinkStep rc Γ rc' Δ)
    (hlt : MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ))
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    {k₁ : ℕ} {MCov₁ : ℕ → XSystem S α ι → XSystem S α ι → Prop} (hcov : MCov₁ k₁ Γ Δ)
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι} {k : ℕ}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov₁ k Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XPolicyRun k Λ₁ Λ → Std Γ' Λ) :
    ∃ (Λ : XSystem S α ι) (rc₂ : Subst S α α) (lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc₂ ∧ XPrioResolved Λ ∧ RcOk rc₂ Λ ∧
      XSatBy E R false rc₂ lv₂ Λ ∧ MeasLt R (measOf R rc₂ lv₂ Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc₂ Λ := by
  have hinvΔ : XPhaseOkBut Δ rc' := hinv.toXPhaseOkBut.context₁ hstep hlevels havoids
  have hdata : XPreRun (fun q : SVal S α ι => ∀ i, Normal R (q.2 i)) k Δ rc' lv' False := by
    refine ⟨Γ.filter XItem.isEqn, some ⟨ν₀, M₀⟩,
      ⟨hstep.eqnsOk hinv.wf hinv.toteqn, hbut, haway, harity, fun _ q hq => ?_,
        fun q hq i => ?_⟩, fun hb => absurd hb not_false⟩
    · refine htr (Γ.filter XItem.isEqn) (fun it hit => (List.mem_filter.mp hit).1)
        (fun Zs υ A B hit => hinv.toteqn _ (List.mem_filter.mp hit).1) q.1 q.2 ?_
      rw [rStar_filter_isEqn]
      exact hempty q hq
    · exact normal_of_mem_xNps hsat' hinvΔ.nps
        (fun u _ j l => by rw [Subsingleton.elim j l]) hq i
  obtain ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, -, -, ht₂,
      hlink₂⟩ :=
    exists_pendPrio_seq_policy i₀ k₁ (subClosed_normal i₀ R) Δ rc' hinvΔ hrc' hsat' hdata
      (fun _ hrun' hpre' => hstep.totStratSys hinv.wf hinv.strat hinv.tot hrun' hpre')
      (fun _ hrun' hpre' => hstep.totStratEqns hinv.wf hinv.strat hinv.tot hinv.toteqn hrun'
        hpre')
      (hpreSweep lv')
  exact ⟨Λ, rc₂, lv', .phase (.refl Γ) hpre.pre hstep.toMainStep hrun hpre₁ hdisc.toStar,
    hstdPhase hopen hstep.toMainStep (not_discardStep_of_context₁Step hstep) hcov
      hrunc hpre₁ hdisc, hinv₂, hres,
    hrc₂, hsat₂, measLt_of_t (ht₂.trans_lt hlt), hlink.trans hlink₂⟩

end ContextPhase

/-! ## `lem:comp_prio`'s third case, dispatched

The case picks a term of the system whose instance still reduces and is **minimal** for the subterm
order, and reads the rule off its shape: a non-variable term is a redex at the root and `Narrowing`
fires there, a variable no constraint asks for may simply be normalised, and a variable some
constraint asks for is where the two `Context` rules fire — the one branch still taken as a
hypothesis, and the only thing `lem:comp_prio` is still missing.
-/

section Case3Phase

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **The progression lemma's third case, whole but for the `Context` rules**: a system some of
whose terms still reduce admits a phase of a standard derivation that keeps the solution, the
invariant and property (a), and lowers the measure. -/
theorem exists_phase_of_tMulti_ne_zero {Γ : XSystem S α ι} (i₀ : ι)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hopen : XOpen E R Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hstdRefl : ∀ Θ : XSystem S α ι, Std Θ Θ)
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → MCov Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ →
      XDiscardStar Λ₁ Λ → Std Γ' Λ)
    (hcovNarrow : ∀ {Γ' : XSystem S α ι} {ρ : ElemRepl S α}
      {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α} {xs : List (Sigma α)}
      {Γ'' : XSystem S α ι},
      QP (fun _ => Term.app ρ.head rfl ρ.args : Val S α ι (S.resSort ρ.head))
        (fun _ => l) μ xs →
      XNarrowPrem R Γ' Γ'' ρ l μ xs →
      MCov Γ' (xSubstFo μ (Γ'' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ))
    (hcontext : ∀ (τ₀ : S.Srt) (X₀ x₀ : α τ₀), XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ →
      ¬ Normal R (lv τ₀ x₀ i₀) →
      (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      (∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
        (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
        XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
        XLinkStep rc Γ rc' Λ)
    (hne : tMulti R lv Γ ≠ 0) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  classical
  rcases exists_mem_xSt_min_cases i₀ hne with ⟨f, ws, hst, hred, hminw⟩ | hvar
  · -- a non-variable term: `Narrowing` at the redex it carries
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
    exact exists_phase_of_narrowing i₀ hsub hRE hRvar hfresh hinv hpre hopen hrc hsat hit hqit
      hoccur hargs hred hempty hpreSweep hstdPhase hcovNarrow
  obtain ⟨τ₀, x₀, hst, hnn, hminw, hsame⟩ := hvar
  by_cases hded : ∃ X₀ : α τ₀, XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ
  · -- a variable a constraint asks for: the `Context` rules
    obtain ⟨X₀, hit⟩ := hded
    exact hcontext τ₀ X₀ x₀ hit hnn hminw hsame
  · -- a variable no constraint asks for: normalise its value, the system not moving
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
      rw [Term.varFinset_var]
      exact Finset.mem_singleton_self _
    exact exists_phase_of_norm_free_vars i₀ hRE hterm hinv hpre hrc hsat hfree hmem hnn hstdRefl

end Case3Phase

/-! ## `lem:comp_prio`, assembled from its cases

The three questions the lemma opens on — a reduced value **missing an equation**, a system whose
terms are all **reduced**, or a term that still reduces — are now three theorems and one hypothesis,
the `Context` branch. One condition is carried beside the invariant: §4.1's renaming convention,
which is a statement about the system reached rather than about a single step, so the induction of
`prop:completude` carries it as a hypothesis on the derivation. Property (a) is no longer among them
— since the split of the `pub` item a rule of the frame is a `know` item, so the condition is
`XPrioResolved.rules`, which every phase re-establishes.
-/

section Cases

variable [Nonempty ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **What the `Context` branch of the progression lemma has still to deliver**: at a variable some
constraint asks for whose value still reduces, minimally so, a phase of a standard derivation that
keeps the solution, the invariant and property (a), and lowers the measure. -/
def XContextPhase (E R : Rules S α) (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Std : XSystem S α ι → XSystem S α ι → Prop) : Prop :=
  XOpen E R Γ → ∀ (τ₀ : S.Srt) (X₀ x₀ : α τ₀), XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ →
    ¬ Normal R (lv τ₀ x₀ i₀) →
    (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) →
    (∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) →
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ

/-- **And the `Context` branch delivers it** (`lem:comp_context`, both halves): the step is taken
with everything `exists_context_step` proves of it, and whichever of the two rules fired, the four
priority rules then run to saturation — `exists_phase_of_context₂` where no rule is published,
`exists_phase_of_context₁` where one is, and there the phase runs with it excused throughout.

With this `lem:comp_prio` has no hypothesis left beyond the three §4.1 asks of the rules of `R` —
the subterm property, termination, and the renaming convention.

The side condition that the recipes keep clear of the equations' bound variables is **discharged
here**: the assignment is trimmed to the identity away from the four places the system reads it
(`exists_rcOff_of_satBy`), which changes neither the solution nor the arity bound nor the measure,
and the trimmed one satisfies the condition. That is the thesis' convention that `dom(λ)` is the
second-order variables the system has introduced, read off the encoding instead of assumed. -/
theorem xContextPhase_of_data {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hterm : Terminating R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hpreSweep : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      PreSweepSpec lv₂ QP PCov nextP PRun)
    (hstdPhase : ∀ {Γ' Θ Λ₁ Λ : XSystem S α ι}, XOpen E R Γ' → XMainStep R Γ' Θ →
      ¬ XDiscardStep Γ' Θ → PRun Θ (xDedVars Θ) Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ →
      Std Γ' Λ) :
    XContextPhase E R i₀ Γ rc lv Std := by
  intro hopen τ₀ X₀ x₀ hit hnn hmin hsame
  -- the assignment trimmed to where the system reads it, which the `Context` rules need
  obtain ⟨rc₀, hagree, hrc₀, hsat₀, hoff⟩ :=
    exists_rcOff_of_satBy hinv.wf hrc hsat hinv.avoids
  have hFvars : ∀ q ∈ xFactsStrat Γ, (↑(q.2.1).varFinset : Set (Sigma α)) ⊆ xPars Γ ∪ xDed Γ :=
    fun q hq => varFinset_subset_of_mem_xFactsStrat hinv.wf hq
  have hmeas : measOf R rc₀ lv Γ = measOf R rc lv Γ := measOf_congr_rc hFvars hagree
  have hinv₀ : XPhaseOk Γ rc₀ :=
    ⟨⟨hinv.wf, hinv.strat, hinv.sep, hinv.nps, hinv.vals,
      fun p hp => by rw [hagree p (mem_xRcDom_of_mem_xDed hp)]; exact hinv.levels p hp,
      fun Zs υ A B hmem => soAvoids_of_rcOff hoff fun p hpZ => Or.inr ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩⟩,
      hinv.tot, hinv.toteqn⟩
  have hempty₀ : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc₀ lv q.2 = ∅ :=
    fun q hq => by rw [rSet_congr_rc hFvars hagree]; exact hempty q hq
  -- the trimming keeps the link: the assignment moves only where the system does not read it
  have hlink₀ : XLinkStep rc Γ rc₀ Γ :=
    xLinkStep_of_agree hagree (fun _ _ _ _ h => List.mem_map.mpr ⟨_, h, rfl⟩) fun _ hp => hp
  obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
    exists_context_step i₀ hsub hterm hRvar hfresh hcst hinv.wf hinv.strat hpre.pre hinv.tot
      hinv.sigma hrc₀ hinv₀.levels hoff hsat₀ hRE hinv.sep
      (fun υ y t hit' i => normal_of_mem_solFo hsat₀ hinv.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hit' i)
      hinv.toteqn hempty₀ hpre.rules hit hnn hmin hsame
  rw [← hmeas]
  rcases hstep with ⟨hstep₂, hlevels, havoids, harity, htr⟩ |
    ⟨hstep₁, hlevels, havoids, harity, ν₀, M₀, hbut, haway, htr⟩
  · obtain ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hl⟩ :=
      exists_phase_of_context₂ i₀ hinv₀ hpre hopen hstep₂ hlevels havoids harity htr hrc' hsat'
        hlink hlt hempty₀ (MCov := fun _ _ => True) trivial hpreSweep
        (fun hpre' hstep' hnd' _ hrun' hres' hdisc' =>
          hstdPhase hpre' hstep' hnd' hrun' hres' hdisc')
    exact ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hlink₀.trans hl⟩
  · obtain ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hl⟩ :=
      exists_phase_of_context₁ i₀ hinv₀ hpre hopen hstep₁ hlevels havoids harity hbut haway htr
        hrc' hsat' hlink hlt hempty₀ (k₁ := 0) (MCov₁ := fun _ _ _ => True) trivial hpreSweep
        (fun hpre' hstep' hnd' _ hrun' hres' hdisc' =>
          hstdPhase hpre' hstep' hnd' hrun' hres' hdisc'.toStar)
    exact ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hlink₀.trans hl⟩

/-- **`lem:comp_prio`, assembled, with what the phase reports**: a satisfied system saturated for
the four priority rules and not resolved admits a phase of a standard derivation that keeps the
solution, the invariant and property (a), lowers the measure, **and is reported by the bundle**.
Four of the five branches read their clause off it; the fifth, the two `Context` rules, is a
hypothesis, because the choices those rules leave free are made at a *decomposition* the caller
lists and so cannot be read off a clause of the bundle (`exists_context_step_covered` is where the
search makes them).

What is left beside the invariant is **one** condition on the system reached rather than on a step,
§4.1's renaming convention: property (a) is `XPrioResolved.rules`, which the phase re-establishes,
and the recipes' keeping clear of the equations' binders is discharged inside the `Context`
branch. -/
theorem exists_phase_of_cases_cov {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ) (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hnotres : ¬ XResolved E R Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XStdSpec E R QP PCov nextP MCov PRun Std)
    (hcontext : (∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅) →
      XContextPhase E R i₀ Γ rc lv Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  classical
  have hopen : XOpen E R Γ := xOpen_of_satBy hpre.pre hrc hsat hnotres
  by_cases hmiss : ∃ q : SVal S α ι, (∀ i, Normal R (q.2 i)) ∧ (rSet Γ rc lv q.2).Nonempty
  · -- **case 1**: a reduced value misses an equation, and `Relate` retires the quadruple
    obtain ⟨Λ, rc', hrun, hstd, hinv', hres', hrc', hsat', hlt, hlink⟩ :=
      exists_phase_of_relate i₀ hinv hpre hopen hrc hsat hmiss hspec.preSweep hspec.stdPhase
        hspec.covRelate
    exact ⟨Λ, rc', lv, hrun, hstd, hinv', hres', hrc', hsat', hlt, hlink⟩
  have hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅ := by
    intro q hq
    by_contra hc
    exact hmiss ⟨q, hq, Set.nonempty_iff_ne_empty.mpr hc⟩
  by_cases hz : tMulti R lv Γ = 0
  · -- **case 2**: everything is reduced, so what is left is an equality constraint
    obtain ⟨Λ, rc', hrun, hstd, hinv', hres', hrc', hsat', hlt, hlink⟩ :=
      exists_phase_of_constrain i₀ hER hconf hinv hpre hrc hsat hempty hopen hz
        hspec.preSweep hspec.stdPhase hspec.covConstrain
    exact ⟨Λ, rc', lv, hrun, hstd, hinv', hres', hrc', hsat', hlt, hlink⟩
  · -- **case 3**: some term still reduces, and the dispatch picks the rule
    exact exists_phase_of_tMulti_ne_zero i₀ hsub hRE hterm hRvar hfresh hinv hpre hopen hrc hsat
      hempty hspec.stdRefl hspec.preSweep hspec.stdPhase
      hspec.covNarrow (hcontext hempty hopen) hz

/-- **`lem:comp_prio`, assembled**: the same statement with nothing reported, which is the chapter's
own reading — the `Context` branch is `xContextPhase_of_data` and the bundle is `xStdSpec_trivial`.
-/
theorem exists_phase_of_cases {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hfresh : XRulesFresh R Γ) (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hnotres : ¬ XResolved E R Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ XPhaseOk Λ rc' ∧ XPrioResolved Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ MeasLt R (measOf R rc' lv' Λ) (measOf R rc lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ, rc', lv', hrun, -, hinv', hres', hrc', hsat', hlt, hlink⟩ :=
    exists_phase_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar hfresh hinv hpre hrc hsat
      hnotres (xStdSpec_trivial E R)
      (fun hempty => xContextPhase_of_data i₀ hsub hterm hRE hRvar hfresh hcst hinv hpre hrc
        hsat hempty (Std := fun _ _ => True) (xStdSpec_trivial E R).preSweep
        (fun _ _ _ _ _ _ => trivial))
  exact ⟨Λ, rc', lv', hrun, hinv', hres', hrc', hsat', hlt, hlink⟩

set_option linter.unusedFintypeInType false in
/-- **`prop:completude` for derivations respecting the priorities, with what each phase reports**:
the induction of `exists_resolved_of_phase` run at `exists_phase_of_cases_cov`, so that the
derivation it builds carries whatever the bundle says a phase buys. The `Context` branch is a
hypothesis here as it is there, and it is read at every system the derivation reaches — which is
what the search's completeness needs, its own branch being an enumeration at the data.

The statement no longer mentions the measure — with the `Context` branch discharged, nothing in it
does — but the induction still runs on it, so `Fintype ι` remains a hypothesis of the proof and the
linter has to be told that this is deliberate. -/
theorem exists_resolved_of_cases_cov {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {PCov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {MCov : XSystem S α ι → XSystem S α ι → Prop}
    {PRun : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {Std : XSystem S α ι → XSystem S α ι → Prop}
    (hspec : XStdSpec E R QP PCov nextP MCov PRun Std)
    (hcontext : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ)
      (Θ : XSystem S α ι), XStdStar R Γ Θ → XPhaseOk Θ rc₀ → XPrioResolved Θ → RcOk rc₀ Θ →
      XSatBy E R false rc₀ lv₀ Θ →
      (∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Θ rc₀ lv₀ q.2 = ∅) →
      XContextPhase E R i₀ Θ rc₀ lv₀ Std) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ Std Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ ∧ XLinkStep rc Γ rc' Λ ∧ XPhaseOk Λ rc' :=
  let ⟨Λ, rc', lv', h₁, h₂, h₃, h₄, h₅, h₆, hinvΛ⟩ :=
    exists_resolved_of_phase (Inv := fun Θ rc₀ _ => XPhaseOk Θ rc₀ ∧ XStdStar R Γ Θ)
      hspec.stdRefl hspec.stdTrans hsub
      (fun rc₀ lv₀ Θ hinvΘ hpreΘ hrcΘ hsatΘ hnotresΘ => by
        obtain ⟨Λ, rc₁, lv₁, hrun, hstd, hinvΛ, hpreΛ, hrcΛ, hsatΛ, hlt, hlink⟩ :=
          exists_phase_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar (hfresh Θ hinvΘ.2)
            hinvΘ.1 hpreΘ hrcΘ hsatΘ hnotresΘ hspec
            (fun hempty => hcontext rc₀ lv₀ Θ hinvΘ.2 hinvΘ.1 hpreΘ hrcΘ hsatΘ hempty)
        exact ⟨Λ, rc₁, lv₁, hrun, hstd, ⟨hinvΛ, hinvΘ.2.trans hrun⟩, hpreΛ, hrcΛ, hsatΛ, hlt,
          hlink⟩)
      ⟨hinv, .refl Γ⟩ hpre hrc hsat
  ⟨Λ, rc', lv', h₁, h₂, h₃, h₄, h₅, h₆, hinvΛ.1⟩

set_option linter.unusedFintypeInType false in
/-- **`prop:completude` for derivations respecting the priorities**: a solution of a system
saturated for the four priority rules is a solution of a *resolved* one reachable from it by a
standard derivation. One condition is left beside the invariant, §4.1's renaming convention, and it
is read at every system the derivation reaches, which is what makes it a hypothesis about the
*derivation* and not about a step.

The statement no longer mentions the measure — with the `Context` branch discharged, nothing in it
does — but the induction still runs on it, so `Fintype ι` remains a hypothesis of the proof and the
linter has to be told that this is deliberate. -/
theorem exists_resolved_of_cases {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ, rc', lv', hrun, -, hres, hrc', hsat', hlink, -⟩ :=
    exists_resolved_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar hfresh hinv hpre hrc hsat
      (xStdSpec_trivial E R)
      (fun _ _ Θ hstd hinvΘ hpreΘ hrcΘ hsatΘ hempty =>
        xContextPhase_of_data i₀ hsub hterm hRE hRvar (hfresh Θ hstd) hcst hinvΘ hpreΘ hrcΘ
          hsatΘ hempty (Std := fun _ _ => True) (xStdSpec_trivial E R).preSweep
          (fun _ _ _ _ _ _ => trivial))
  exact ⟨Λ, rc', lv', hrun, hres, hrc', hsat', hlink⟩

set_option linter.unusedFintypeInType false in
/-- **`prop:completude` with no phase taking `Discard` as its main rule** — §4.5's own condition on
the derivations `lem:term_princ` is iterated along, read off `exists_resolved_of_cases_cov` at
`xStdSpec_noDisc`. The five rules `lem:comp_prio` fires are told apart from `Discard` by §4.1.3's
own measure for it: `Discard` turns an environment rule into an equation and so drops `xKnowSize`,
while `Relate`, `Constrain` and `Narrowing` leave it alone and the two `Context` rules can only add
to it.

This closes **for the derivations completeness builds** the open end a `Discard` phase leaves, that
being a legitimate reading of `XStdStar` — which is all §4.5 needs, the condition being one on the
derivation rather than on the rules. -/
theorem exists_resolved_of_cases_noDisc {Γ : XSystem S α ι} (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdNoDisc R Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ, rc', lv', -, hstd, hres, hrc', hsat', hlink, -⟩ :=
    exists_resolved_of_cases_cov i₀ hsub hRE hER hconf hterm hRvar hfresh hinv hpre hrc hsat
      (xStdSpec_noDisc E R)
      (fun _ _ Θ hstdΘ hinvΘ hpreΘ hrcΘ hsatΘ hempty =>
        xContextPhase_of_data i₀ hsub hterm hRE hRvar (hfresh Θ hstdΘ) hcst hinvΘ hpreΘ hrcΘ
          hsatΘ hempty (xStdSpec_noDisc E R).preSweep
          (fun hopen' hstep' hnd' hrun' hres' hdisc' =>
            (XStdNoDisc.refl _).phase hopen'.pre hstep' hnd' hrun' hres' hdisc'))
  exact ⟨Λ, rc', lv', hstd, hres, hrc', hsat', hlink⟩

end Cases

end Prio

end Procedure
