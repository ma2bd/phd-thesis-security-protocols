import Compute.Decide
import Compute.Enum
import Procedure.Resume

/-!
# §4.6's size bound at the derivations the enumerators make

`Procedure/Resume.lean` reads the size bound along a standard derivation and asks two conditions of
it: what the two `Context` rules owe (`XCtxSideOwed` — §4.5's readings of a `Context` step, which
include the position of its block) and that no phase takes `Discard` as its main rule. Neither is a
property of the rules, and neither is free; but the derivations **the enumerators make** have both,
and that is what this file proves.

The route is the one `Compute/TermSide.lean` opened: every enumerated step satisfies §4.5's
readings, the two `Context` rules' included, because the enumerators cut at zone ends only and
`Context-1`'s phase-level conditions are what the search supplies. What is between the two is the
**covering renaming**: `XStdEnum` carries, per phase, that the step's target is a renaming of an
enumerated step's target, so the reading has to travel back along that renaming — which it does,
the rule set being closed under renaming (`xTermSide_ren_of_closed`).
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section SideOfCovered

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **A covered step of one of the four has §4.5's readings.** The covering is read at the system
itself — `MainCovered₄` quantifies over every renaming of the source, and the identity is one — so
the enumerated step's target is `Θρ` for a renaming `ρ` fixing the source's variables. The reading
holds of the enumerated step at *any* pair of systems the phase goes on to
(`mainSteps₄_termSide`), so it holds at `Λ₁ρ` and `Λρ`, and travels back along `ρ⁻¹`
(`xTermSide_ren_of_closed`, the closure being closed under renaming): there the source and the two
are themselves again, the source because `ρ` fixes its variables. -/
theorem xTermSide_of_mainCovered₄ {R₀ : RuleList S α} (i : ι)
    (hsubt : SubtermProperty R₀.toRules) {Δ Θ : XSystem S α ι} (hcov : MainCovered₄ R₀ Δ Θ)
    (Λ₁ Λ : XSystem S α ι) : XTermSide (renClosureInj R₀.toRules) i Δ Θ Λ₁ Λ := by
  obtain ⟨Θ', hΘ', ρ, σ, hinv, hfix, hΘeq⟩ := hcov (xVars Δ) subset_rfl Δ (XRenEq.refl _ Δ)
  have hfixσ : ∀ p ∈ xVars Δ, σ p.1 p.2 = p.2 := by
    intro p hp
    have := hinv.left p.1 p.2
    rwa [hfix p hp] at this
  have hside := mainSteps₄_termSide i hsubt hΘ' (xRen ρ Λ₁) (xRen ρ Λ)
  have h := xTermSide_ren_of_closed (R := renClosureInj R₀.toRules) (i := i) hinv.symm
    (fun _ _ _ h => mem_renClosureInj_ren hinv.symm.injective h) hside
  rw [hΘeq, xRen_xRen hinv.left, xRen_xRen hinv.left, xRen_xRen hinv.left,
    xRen_eq_self_of_fix hfixσ] at h
  exact h

/-- **So a covered step of one of the four discharges what the count asks of a `Context`
phase.** `XCtxSideOwedW` is an implication whose conclusion the covering gives outright — the four
rules include `Context-2`, whose reading asks for nothing beyond the step and the position the
enumerator cut at — so the condition holds whether or not the step is a `Context` step. What is
left open is `Context-1`, where the enumerated step's reading is at the enumerator's own target and
has to travel along the covering's renaming, or else the step's own cut has to be identified with
the enumerator's (`PLAN-CH4.md`'s finding 167). -/
theorem xCtxSideOwedW_of_mainCovered₄ {R₀ : RuleList S α} (i : ι)
    (hsubt : SubtermProperty R₀.toRules) {Δ Θ : XSystem S α ι} (hcov : MainCovered₄ R₀ Δ Θ)
    (Λ₁ Λ : XSystem S α ι) : XCtxSideOwedW (renClosureInj R₀.toRules) i Δ Θ Λ₁ Λ :=
  fun _ => (xTermSide_of_mainCovered₄ i hsubt hcov Λ₁ Λ).toW

end SideOfCovered

/-! ## And at the derivations the construction builds

The search's phases were the easy half: there the step *is* the enumerated one. For an `XStdEnum`
derivation — what §4.4's construction produces (`exists_resolved_enum`) — the step is a *renaming*
of an enumerated one, and the two halves are carried by the two planks above: the four rules that
add no environment rule by the covering (`xTermSide_of_mainCovered₄`), and `Context-1` by what the
step now reports (`XCtxOwed₁`, which `exists_context_step_covered` hands over with the cut it made
its block at — finding 167's first route).
-/

section StdEnum

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α} {R₀ : RuleList S α}

omit [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **The invariants travel along an enumerated derivation**: the bundle, total stratification
(`prop:total_strat_regles`, restored at the pre-resolved system by every main rule) and the
parameter-free invariant, which every rule keeps. -/
theorem XStdEnum.inv {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (htot : XTotStratSys Γ)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ) (h : XStdEnum E R₀ Γ Λ) :
    XSysOk Λ ∧ XTotStratSys Λ ∧ XParFreePub (renClosureInj R₀.toRules) Λ := by
  induction h with
  | start hdisc =>
    exact ⟨hok.discardStar hdisc, xTotStratSys_of_discardStar hok.wf hdisc htot,
      hpf.discardStar hdisc⟩
  | phase _ hopen hstep _ hrun hres hdisc ih =>
    obtain ⟨hokΔ, htotΔ, hpfΔ⟩ := ih
    refine ⟨((hokΔ.mainStep hstep).preStar hrun.toPreStar).discardStar hdisc, ?_, ?_⟩
    · exact xTotStratSys_of_discardStar ((hokΔ.mainStep hstep).preStar hrun.toPreStar).wf hdisc
        (xTotStratSys_phase hokΔ htotΔ hstep hrun.toPreStar hres)
    · exact (((hpfΔ.mainStep hstep).preStar (hokΔ.mainStep hstep).wf
        hrun.toPreStar).discardStar hdisc)
  | phaseCtx₁ _ hopen hstep _ _ hrun hres hdisc ih =>
    obtain ⟨hokΔ, htotΔ, hpfΔ⟩ := ih
    refine ⟨((hokΔ.mainStep hstep).preStar hrun.toPreStar).discardStar hdisc.toStar, ?_, ?_⟩
    · exact xTotStratSys_of_discardStar ((hokΔ.mainStep hstep).preStar hrun.toPreStar).wf
        hdisc.toStar (xTotStratSys_phase hokΔ htotΔ hstep hrun.toPreStar hres)
    · exact (((hpfΔ.mainStep hstep).preStar (hokΔ.mainStep hstep).wf
        hrun.toPreStar).discardStar hdisc.toStar)

/-- **And every phase of one is a phase §4.6's count reads**, so the derivation is an opening run
of `Discard` and then a run of the count's own phases. -/
theorem exists_sizePhases_of_stdEnum (i : ι) (hsubt : SubtermProperty R₀.toRules)
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (htot : XTotStratSys Γ)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ) (h : XStdEnum E R₀ Γ Λ) :
    ∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧ XStdTermStar R₀.toRules i Δ₀ Λ := by
  induction h with
  | start hdisc => exact ⟨_, hdisc, .refl _⟩
  | @phase Δ Θ Λ₁ Λ hstd hopen hstep hcov hrun hres hdisc ih =>
    obtain ⟨Δ₀, hd, hrunT⟩ := ih
    refine ⟨Δ₀, hd, hrunT.tail ⟨Θ, Λ₁, hopen.pre, hstep, hrun.toPreStar, hres, hdisc, ?_⟩⟩
    exact (xTermSide_of_mainCovered₄ i hsubt hcov Λ₁ Λ).toW
  | @phaseCtx₁ Δ Θ Λ₁ Λ k hstd hopen hstep _ howed hrun hres hdisc ih =>
    obtain ⟨Δ₀, hd, hrunT⟩ := ih
    obtain ⟨hokΔ, htotΔ, hpfΔ⟩ := XStdEnum.inv hok htot hpf hstd
    refine ⟨Δ₀, hd, hrunT.tail ?_⟩
    exact xSizePhase_of_ctxOwed₁ i (List.finite_toSet R₀) howed hokΔ hopen.pre htotΔ
      (xParFreePub_renClosureInj_iff.mp hpfΔ) hstep hrun.toPreStar hres hdisc

/-- **The size bound along a derivation the construction builds**, every quantity read at the
input and at the input's rules. -/
theorem ncard_xStSys_le_of_stdEnum (i : ι) (hsubt : SubtermProperty R₀.toRules) {B σ P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (htot : XTotStratSys Γ)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ) (h : XStdEnum E R₀ Γ Λ)
    (hB : ((xStRules R₀.toRules).ncard + 2 * xNarr R₀.toRules Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R₀.toRules Γ i + cCount Γ + xLevelSum R₀.toRules Γ
      + xNarr R₀.toRules Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R₀.toRules).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R₀.toRules).ncard
      + (xStRules R₀.toRules).ncard ≤ Q) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R₀.toRules Γ i + ((σ + 1) * (P + Q + P * (xStRules R₀.toRules).ncard) + σ))
        * (xStRules R₀.toRules).ncard := by
  obtain ⟨Δ₀, hd, hrun⟩ := exists_sizePhases_of_stdEnum i hsubt hok htot hpf h
  exact ncard_xStSys_le_closed_of_run i (List.finite_toSet R₀) hok hd hrun hB hσ hPb hQb

omit [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op] [Fintype ι] in
/-- **`prop:resume`'s first clause, at any signature.** An initial system that has a solution has
one whose assignment uses only symbols the system or the rules have together with public constants,
and whose dag is bounded by an explicit polynomial in the encoding's own — with
**nothing assumed of the derivation**: `prop:completude` at the enumerators' data produces one
(`exists_resolved_enum`), its phases are the phases §4.6's count reads
(`exists_sizePhases_of_stdEnum`), so the size bound applies to the system it reaches, and §4.1.1's
construction there is the witness (`exists_xSatBy_small_of_derivation`). -/
theorem exists_small_sol_of_sol_enum [Nonempty S.Srt] (i₀ : ι) {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} {θ : Subst S α α} {B σ P Q : ℕ}
    (hinf : FreeConstsInfinite E) (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsubt : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R₀.toRules, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hsol : Sol E Γ₀ θ)
    (hB : ((xStRules R₀.toRules).ncard
        + 2 * xNarr R₀.toRules (ofCSystemW W Γ₀) i₀) * (nPars (ofCSystemW W Γ₀) + 1) ≤ B)
    (hσ : xNarr R₀.toRules (ofCSystemW W Γ₀) i₀ + cCount (ofCSystemW W Γ₀)
      + xLevelSum R₀.toRules (ofCSystemW W Γ₀)
      + xNarr R₀.toRules (ofCSystemW W Γ₀) i₀ * B ≤ σ)
    (hPb : (xKnowSize (ofCSystemW W Γ₀) + σ + 1) * (xStRules R₀.toRules).ncard ≤ P)
    (hQb : xNres (ofCSystemW W Γ₀) + ((σ + 1) * P + σ) * (xStRules R₀.toRules).ncard
      + (xStRules R₀.toRules).ncard ≤ Q) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (ofCSystem Γ₀) ∧
      XSatBy E (renClosureInj R₀.toRules) true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R₀.toRules, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      ∀ V : Set (Sigma α), V.Finite →
        (xLvSt lv V i₀).ncard ≤ (xStSys (ofCSystemW W Γ₀) i₀).ncard
          + (xNarr R₀.toRules (ofCSystemW W Γ₀) i₀
              + ((σ + 1) * (P + Q + P * (xStRules R₀.toRules).ncard) + σ))
            * (xStRules R₀.toRules).ncard + V.ncard := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Λ, -, -, hstd, hres, -, -, -⟩ :=
    exists_resolved_enum i₀ hvarsR hsubt hRE hER hconf hRvar hcst hW hwf hsol
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_xSatBy_small_of_derivation (E := E) (R := R₀.toRules) hinf
      renClosureInj_subset_renClosure hRE hRfree hW hwf hstd.toStdStar hres
  refine ⟨rc, lv, hrc, hsat, hsym, fun V hV => le_trans (hsize V hV i₀) ?_⟩
  refine Nat.add_le_add_right (ncard_xStSys_le_of_stdEnum i₀ hsubt
    (xSysOk_ofCSystemW hW hwf) ?_ (xParFreePub_ofCSystemW Γ₀) hstd hB hσ hPb hQb) _
  exact xTotStratSys_ofCSystemW (xSysOk_ofCSystemW hW hwf).wf

omit [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op] [Fintype ι] in
/-- **`prop:resume`'s first clause at any signature, with the polynomial given.** The four
arithmetic hypotheses of the statement above are discharged by the size bounds of
`Procedure/Resume.lean`, so what is left is the clause as the thesis states it: a satisfiable
initial system has a solution whose assignment uses only the alphabet the clause allows and whose
dag is at most `resumeBound (2|Σ₀|) |ℛ|_st` plus one vertex per variable read — **a polynomial in
the input's own size whose coefficients depend on `ℛ` only through `|ℛ|_st`**, and nothing assumed
of any derivation. -/
theorem exists_small_sol_of_sol_poly [Nonempty S.Srt] (i₀ : ι) {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    (hinf : FreeConstsInfinite E) (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsubt : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R₀.toRules, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hsol : Sol E Γ₀ θ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (ofCSystem Γ₀) ∧
      XSatBy E (renClosureInj R₀.toRules) true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R₀.toRules, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      ∀ V : Set (Sigma α), V.Finite →
        (xLvSt lv V i₀).ncard ≤ resumeBound (2 * cSize Γ₀) (xStRules R₀.toRules).ncard
          + V.ncard := by
  set Γ := ofCSystemW W Γ₀ with hΓ
  set n := xSize Γ i₀ with hn
  set r := (xStRules R₀.toRules).ncard with hr
  have hnarr : xNarr R₀.toRules Γ i₀ ≤ n := xNarr_le_xSize Γ i₀
  have hpars : nPars Γ ≤ n := nPars_le_xSize Γ i₀
  have hc : cCount Γ ≤ n := cCount_le_xSize Γ i₀
  have hknow : xKnowSize Γ ≤ n := xKnowSize_le_xSize Γ i₀
  have hnres : xNres Γ ≤ n := xNres_le_xSize Γ i₀
  have hlev : xLevelSum R₀.toRules Γ ≤ (n + 1) * n := xLevelSum_le_xSize Γ i₀
  have hB : (r + 2 * xNarr R₀.toRules Γ i₀) * (nPars Γ + 1) ≤ resumeB n r :=
    Nat.mul_le_mul (by omega) (by omega)
  have hσ : xNarr R₀.toRules Γ i₀ + cCount Γ + xLevelSum R₀.toRules Γ
      + xNarr R₀.toRules Γ i₀ * resumeB n r ≤ resumeSigma n r := by
    rw [resumeSigma]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnarr hc) hlev)
      (Nat.mul_le_mul_right _ hnarr)
  have hPb : (xKnowSize Γ + resumeSigma n r + 1) * r ≤ resumeP n r :=
    Nat.mul_le_mul_right _ (by omega)
  have hQb : xNres Γ + ((resumeSigma n r + 1) * resumeP n r + resumeSigma n r) * r + r
      ≤ resumeQ n r := by
    rw [resumeQ]
    omega
  obtain ⟨rc, lv, hrc, hsat, hsym, hsize⟩ :=
    exists_small_sol_of_sol_enum i₀ hinf hvarsR hsubt hRE hER hconf hRvar hRfree hcst hW hwf hsol
      hB hσ hPb hQb
  refine ⟨rc, lv, hrc, hsat, hsym, fun V hV => ?_⟩
  refine le_trans (le_trans (hsize V hV) ?_)
    (Nat.add_le_add_right (resumeBound_mono (xSize_ofCSystemW_le W Γ₀ i₀)) V.ncard)
  rw [resumeBound]
  exact Nat.add_le_add_right
    (Nat.add_le_add (ncard_xStSys_le_xSize Γ i₀) (Nat.mul_le_mul_right _
      (Nat.add_le_add_right hnarr _))) _

end StdEnum

/-! ## The size bound at the system the decision finds

The verdict carries its derivation as §4.6's count reads it (`decideSys_foundT`), so the size
bound applies to the system it exhibits with every quantity read at the input: the opening
`Discard` run lowers them all and leaves `k₀` alone (`le_of_discardStar`), and the run of phases
is the count's own. -/

section Found

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

omit [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **The size bound wherever the search's own claim is made.** `GoodT` carries the derivation as
§4.6's count reads it — an opening `Discard` run and then phases of `XSizePhase` — which is
exactly what the count consumes, so the bound applies to the system of *any* such claim: the one
the satisfiability decision exhibits and, since the leaves carry the same claim, every leaf of the
equivalence search (`LeafGood`). -/
theorem ncard_xStSys_le_of_goodT {E : RuleList S α} {hsubE : SubtermProperty E.toRules}
    {B σ P Q : ℕ} {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀) (h : GoodT E R₀ hsubE Γ₀ Λ)
    (hB : ((xStRules R₀.toRules).ncard + 2 * xNarr R₀.toRules Γ₀ default) * (nPars Γ₀ + 1) ≤ B)
    (hσ : xNarr R₀.toRules Γ₀ default + cCount Γ₀ + xLevelSum R₀.toRules Γ₀
      + xNarr R₀.toRules Γ₀ default * B ≤ σ)
    (hPb : (xKnowSize Γ₀ + σ + 1) * (xStRules R₀.toRules).ncard ≤ P)
    (hQb : xNres Γ₀ + ((σ + 1) * P + σ) * (xStRules R₀.toRules).ncard
      + (xStRules R₀.toRules).ncard ≤ Q) :
    (xStSys Λ default).ncard ≤ (xStSys Γ₀ default).ncard
      + (xNarr R₀.toRules Γ₀ default
          + ((σ + 1) * (P + Q + P * (xStRules R₀.toRules).ncard) + σ))
        * (xStRules R₀.toRules).ncard := by
  obtain ⟨⟨Δ₀, hd, hrun⟩, -⟩ := h
  exact ncard_xStSys_le_closed_of_run default (List.finite_toSet R₀) hok hd hrun hB hσ hPb hQb

/-- **The size bound at the system the decision exhibits.** The four hypotheses are the arithmetic
namings of `ncard_xStSys_le_closed_of_stdTermStar`, read at the input system and at the input's
rules. -/
theorem ncard_xStSys_le_of_decideSys_found (D : TermData R₀ F) (E : RuleList S α)
    {hsubE : SubtermProperty E.toRules} {B σ P Q : ℕ} {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀)
    (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀) (htot : XTotStratSys Γ₀)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (h : decideSys D E hsubE Γ₀ hok hav hpre htot hpf = .found Λ)
    (hB : ((xStRules R₀.toRules).ncard + 2 * xNarr R₀.toRules Γ₀ default) * (nPars Γ₀ + 1) ≤ B)
    (hσ : xNarr R₀.toRules Γ₀ default + cCount Γ₀ + xLevelSum R₀.toRules Γ₀
      + xNarr R₀.toRules Γ₀ default * B ≤ σ)
    (hPb : (xKnowSize Γ₀ + σ + 1) * (xStRules R₀.toRules).ncard ≤ P)
    (hQb : xNres Γ₀ + ((σ + 1) * P + σ) * (xStRules R₀.toRules).ncard
      + (xStRules R₀.toRules).ncard ≤ Q) :
    (xStSys Λ default).ncard ≤ (xStSys Γ₀ default).ncard
      + (xNarr R₀.toRules Γ₀ default
          + ((σ + 1) * (P + Q + P * (xStRules R₀.toRules).ncard) + σ))
        * (xStRules R₀.toRules).ncard := by
  exact ncard_xStSys_le_of_goodT hok (decideSys_foundT D E hok hav hpre htot hpf h) hB hσ hPb hQb

end Found

section ClauseTwo

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

-- The decidability of being public and of the two equalities, and the finiteness of the index,
-- are not read by the statement but are what `exists_resolved_enum` runs on, so they stay.
set_option linter.unusedDecidableInType false in
set_option linter.unusedFintypeInType false in
/-- **The derivation side of §4.6's second clause, discharged.** What
`Procedure.small_sol_alternative_of_derivation` asks of the leaf, this produces: a standard
derivation from the encoding to a resolved system, that system well formed with §4.1's kinds
separated, an assignment satisfying it with its recipes legal, the input's own solution **linked**
to that assignment, and the parameters unmoved. Only the chapter's hypotheses on `ℛ` go in, and the
derivation is the enumerators' own (`exists_resolved_enum`), so this is the half of the clause that
needs no condition on the test at all.

Two of them come out more cheaply than the tool's versions. The link is read at `xSoDom` of the
encoding rather than at the tool's `xKeep`, and there `XLinkStep.linked` gives it outright, with no
side condition: the tool's extra branch is about the *parameters*, which `xKeep` includes and
`xSoDom` does not, and that branch is exactly where the tool spends its block arithmetic. And the
kinds' separation travels as part of `XSysOk`, from `xSysOk_ofCSystemW` along `XSysOk.stdStar`. -/
theorem exists_leaf_linked_of_sol [Nonempty S.Srt] (i₀ : ι) {R₀ : RuleList S α}
    {W : ∀ υ : S.Srt, α υ → α υ} {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ (Λ : XSystem S α ι) (rc : Subst S α α) (lv : ∀ υ : S.Srt, α υ → Val S α ι υ),
      XStdStar (renClosureInj R₀.toRules) (ofCSystemW W Γ₀) Λ ∧
      XResolved E (renClosureInj R₀.toRules) Λ ∧
      XSysWF Λ ∧ (∀ p ∈ xValVars Λ, p ∉ xIntro Λ) ∧
      RcOk rc Λ ∧ XSatBy E (renClosureInj R₀.toRules) false rc lv Λ ∧
      XLinked (xSoDom (ofCSystemW W Γ₀)) (rcW W (rcOfSol Γ₀ θ)) rc Λ ∧
      xPars Λ = csPars Γ₀ := by
  obtain ⟨Λ, rc, lv, hstd, hres, hrc, hsat, hlink, -⟩ :=
    exists_resolved_enum i₀ hvarsR hsub hRE hER hconf hRvar hcst hW hwf hsol
  have hder := hstd.toStdStar
  have hok : XSysOk Λ := (xSysOk_ofCSystemW hW hwf).stdStar hder
  refine ⟨Λ, rc, lv, hder, hres, hok.wf, hok.sep, hrc, hsat,
    hlink.linked subset_rfl (xLinked_self _ _ _), ?_⟩
  rw [xPars_eq_of_derivation' hder.toTransStar, xPars_ofCSystemW]

end ClauseTwo

end Compute
