import Procedure.TermRefine
import Procedure.ClosureCover
import Procedure.Travel
import Procedure.DiscardPhase

/-!
# §4.6's size bound at a standard derivation (`prop:resume`, the first clause's last link)

`Procedure/TermRefine.lean` proves hypothesis (P) of the relation §4.5's termination is about:
`ncard_xStSys_le_closed_of_stdTermStar`, read along `XStdTermStar` — a run of phases each
satisfying §4.5's readings of its step and the two conventions §4.1 and §4.5 assume of the
derivation it sits in. What soundness, completeness and §4.6 speak of is `XStdStar`, the procedure's
own derivations, and the two are not the same relation: the bridge between them is the plank
`exists_stdTermPhases_of_stdStar_renClosureInj`, which reads a standard derivation as an **opening
run of `Discard`** followed by phases of the chain's own relation, given the four conditions the
derivation owes.

This file spends that plank, and spends a **weaker** one: the count never reads the two conventions
§4.5's phases carry — §4.1's reservations along the phase and the stopping condition, which are what
the *measure's* drop is proved from — so what it asks of a derivation is the two conditions left,
what the `Context` rules owe and that no phase takes `Discard` as its main rule. There are two
pieces: the plank's own induction, which reads a derivation as an opening run of `Discard` followed
by phases of `XSizePhase`, and the fact that the opening run **lowers every quantity the bound is
read at** — the dag, the first three components, the frame, the unresolved variables — and leaves
`k₀` where it was, so the four arithmetic hypotheses and the conclusion both travel from the
derivation's own start to the system that run reaches.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Resume

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **§4.5's own plank gives a run too.** `exists_stdTermPhases_of_stdStar_renClosureInj` returns
a chain of `XStdTermPhase`, which carries the two conventions and the invariants phase by phase;
the count's relation keeps neither — it derives the invariants from its start
(`XSysOk.stdTermStar`) and never reads the conventions (`XStdTermPhase.toSizePhase`) — so the
stronger plank's chain is a run of it as well. -/
theorem xStdTermStar_of_reflTransGen {Γ Λ : XSystem S α ι} {i : ι}
    (h : Relation.ReflTransGen
      (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase (renClosureInj R) R Z i Δ Λ') Γ Λ) :
    XStdTermStar R i Γ Λ := by
  induction h with
  | refl => exact .refl Γ
  | tail _ hph ih => exact ih.tail hph.2.toSizePhase

omit [Finite ι] [Nonempty ι] in
/-- **The plank the count actually needs**: a standard derivation over `renClosureInj ℛ` is an
opening run of `Discard` followed by phases of `XSizePhase`, given what the two `Context` rules owe
and that no phase takes `Discard` as its main rule. §4.1's reservations and the stopping condition
— the other two of the four conditions `prop:terminaison`(1) assumes — are **not** asked: they are
what the measure's drop is proved from, and the count does not drop the measure. What is asked of a
`Context` phase is the count's own reading (`XCtxSideOwedW`), weaker than
`prop:terminaison`(1)'s. -/
theorem exists_sizePhases_of_stdStar_renClosureInj [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hsubt : SubtermProperty R)
    {Γ Λ : XSystem S α ι}
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar (renClosureInj R) Γ Δ → XPreResolved Δ →
      XMainStep (renClosureInj R) Δ Θ → XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XCtxSideOwedW (renClosureInj R) i Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ)
    (h : XStdStar (renClosureInj R) Γ Λ) :
    ∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧ XStdTermStar R i Δ₀ Λ := by
  induction h with
  | @start Λ₀ hdisc => exact ⟨Λ₀, hdisc, .refl Λ₀⟩
  | @phase Δ Θ Λ₁ Λ' hstd hpre hstep hrun hres hdisc ih =>
    obtain ⟨Δ₀, hd₀, hchain⟩ := ih
    obtain ⟨hctx, hnd⟩ := hph Δ Θ Λ₁ Λ' hstd hpre hstep hrun hres hdisc
    rcases xTermSideW_or_discardStep_of_mainStep i (subtermProperty_renClosureInj hsubt) hstep
        hctx with hside | hdstep
    · exact ⟨Δ₀, hd₀, hchain.tail ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside⟩⟩
    · exact absurd hdstep hnd

omit [Nonempty ι] in
/-- **The opening `Discard` run lowers every quantity the bound names.** `Discard` is a priority
rule, so the four components it touches come from the priority bundle
(`xTermPreStep_of_prioStar`), the dag from `ncard_xStSys_le_of_prioStar`, the frame from
`xKnowSize_le_of_discardStar` — the rule takes a rule away — and `k₀` is unchanged, no rule
publishing a parameter (`nPars_of_prioStar`). -/
theorem le_of_discardStar (i : ι) (hR : R.Finite) {Γ Δ : XSystem S α ι} (hok : XSysOk Γ)
    (h : XDiscardStar Γ Δ) :
    (xStSys Δ i).ncard ≤ (xStSys Γ i).ncard ∧ xNarr R Δ i ≤ xNarr R Γ i ∧
      cCount Δ = cCount Γ ∧ xLevelSum R Δ ≤ xLevelSum R Γ ∧ xKnowSize Δ ≤ xKnowSize Γ ∧
      xNres Δ ≤ xNres Γ ∧ nPars Δ = nPars Γ := by
  have hpre : XTermPreStep R i Γ Δ :=
    xTermPreStep_of_prioStar i hR hok.wf hok.strat hok.nps h.toPrioStar
  exact ⟨ncard_xStSys_le_of_prioStar h.toPrioStar, hpre.pre.narr, hpre.pre.c, hpre.level,
    xKnowSize_le_of_discardStar h, hpre.pre.nres, nPars_of_prioStar h.toPrioStar⟩

/-- **§4.6's hypothesis (P) at a standard derivation of the procedure.** The systems a standard
derivation over `renClosureInj ℛ` reaches satisfy

```
|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(P + Q + P·|ℛ|_st) + σ)·|ℛ|_st
```

with `σ`, `B`, `P` and `Q` exactly as `ncard_xStSys_le_closed_of_stdTermStar` has them, every
quantity read at the derivation's own starting system and at the finite `ℛ`. What is assumed of the
derivation is **two** conditions, not the four `prop:terminaison`(1) asks of it: what the two
`Context` rules owe and that no phase takes `Discard` as its main rule. §4.1's reservations and the
stopping condition are what the measure's drop is proved from, and this count does not drop the
measure; and the condition on the `Context` rules is the count's own (`XCtxSideOwedW`), which drops
`Context-1`'s two unconditional premises about a `Discard` step out of the phase's pre-resolved
system — finding 167, and what `prop:terminaison`(1) asks instead is `XCtxSideOwed`. -/
theorem ncard_xStSys_le_closed_of_stdStar_renClosureInj [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R) {B σ P Q : ℕ} {Γ Λ : XSystem S α ι}
    (hok : XSysOk Γ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar (renClosureInj R) Γ Δ → XPreResolved Δ →
      XMainStep (renClosureInj R) Δ Θ → XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XCtxSideOwedW (renClosureInj R) i Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ)
    (h : XStdStar (renClosureInj R) Γ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := by
  obtain ⟨Δ₀, hd₀, hchain⟩ := exists_sizePhases_of_stdStar_renClosureInj i hsubt hph h
  obtain ⟨hst, hnarr, hc, hl, hk, hnres, hpars⟩ := le_of_discardStar i hR hok hd₀
  have hmulB : ((xStRules R).ncard + 2 * xNarr R Δ₀ i) * (nPars Δ₀ + 1) ≤ B := by
    refine le_trans (Nat.mul_le_mul ?_ ?_) hB
    · omega
    · omega
  have hmulσ : xNarr R Δ₀ i + cCount Δ₀ + xLevelSum R Δ₀ + xNarr R Δ₀ i * B ≤ σ := by
    have : xNarr R Δ₀ i * B ≤ xNarr R Γ i * B := Nat.mul_le_mul_right _ hnarr
    omega
  have hbound := ncard_xStSys_le_closed_of_stdTermStar i hR (hok.discardStar hd₀) hchain hmulB
    hmulσ
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hPb)
    (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hnres _) _) hQb)
  have hmul : (xNarr R Δ₀ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
      * (xStRules R).ncard
      ≤ (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := Nat.mul_le_mul_right _ (by omega)
  omega

omit [Nonempty ι] in
/-- **A phase's `Discard` run can be lengthened.** The four rules that do not read the phase's end
leave the reading alone; `Context-1` reads it twice, and both survive: the clause-(3) run speaks of
its first step (`XPolicyRun.trans`), and the conditional discardability is read at the end, so its
hypotheses have to come **back** along the extra run — which they do by monotonicity, the three
components not rising from the source to the phase's end nor along the extra `Discard` steps, so an
equality at the far end sandwiches one at the near end.

This is what a search that recurses into a phase's end needs: the claim it brings back is a run
from that end, and putting the phase in front of it absorbs whatever `Discard` steps separate the
two. -/
theorem XSizePhase.extend (i : ι) (hR : R.Finite) {Γ Δ Δ₀ : XSystem S α ι} (hok : XSysOk Γ)
    (h : XSizePhase (renClosureInj R) i Γ Δ) (hd : XDiscardStar Δ Δ₀) :
    XSizePhase (renClosureInj R) i Γ Δ₀ := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdis, hside⟩ := h
  have hat : XTermPhaseAt R i Γ Θ Λ₁ Δ :=
    ⟨hside, hok, hpre, hok.mainStep hstep, hrun, hres, hdis⟩
  have hokΔ : XSysOk Δ := ((hok.mainStep hstep).preStar hrun).discardStar hdis
  have htail : XTermPreStep R i Δ Δ₀ :=
    xTermPreStep_of_prioStar i hR hokΔ.wf hokΔ.strat hokΔ.nps hd.toPrioStar
  refine ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdis.trans hd, ?_⟩
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm => exact .narrowing hRmem hmgu hnar ht₀ hsupp hrm
  | constrain hmgu hsupp => exact .constrain hmgu hsupp
  | relate X₀ hrule hX₀ => exact .relate X₀ hrule hX₀
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact .context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone
  | @context₁ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame hunif
      hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone =>
    refine .context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl
      (hpol.trans hd) (fun hn hc hl => hdisc ?_ ?_ ?_) hzone
    · -- the first component: it does not rise to `Δ`, nor along the extra run
      have h1 := xNarr_le_of_phaseAt i hR hat
      have h2 := htail.pre.narr
      rw [xNarr_renClosureInj, xNarr_renClosureInj] at hn ⊢
      omega
    · -- the second is unchanged by the extra run
      have h2 := htail.pre.c
      omega
    · -- and the third does not rise either, once the first stands still
      have hn' : xNarr R Δ i = xNarr R (Γ₁ ++ Γ₂) i := by
        have h1 := xNarr_le_of_phaseAt i hR hat
        have h2 := htail.pre.narr
        rw [xNarr_renClosureInj, xNarr_renClosureInj] at hn
        omega
      have h1 := xLevelSum_le_of_phaseAt i hR hat hn'
      have h2 := htail.level
      rw [xLevelSum_renClosureInj, xLevelSum_renClosureInj] at hl ⊢
      omega

/-! ## What a `Context-1` step owes the count, as a report

`XCtxSideOwedW` is an implication about a step, and the only way to discharge it is to hold the
step's own data: its split of the source, the premise bundle at that split, and the position of its
block (finding 167). A step builder *has* those, so the honest form of the obligation is a
**report** — this is `XCtxOwed₁` — and with it the phase's reading follows from the invariants and
the clause-(3) run alone.
-/

/-- **What a `Context-1` step reports so that §4.6's count can read its phase**: the split it was
made at, with the block's position among the frame items, the target it produced, the zone-end
condition on the split and the rule's premises there. -/
def XCtxOwed₁ (R : Rules S α) (k : ℕ) (Δ Θ : XSystem S α ι) : Prop :=
  ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
    (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
    (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (μ : Subst S α α) (xs : List (Sigma α)),
    Δ = Γ₁ ++ Γ₂ ∧ (xFrameList Γ₁).length = k ∧
      Θ = xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ ∧
      (∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) ∧
      XContext₁Prem (renClosureInj R) Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs

omit [Nonempty ι] in
/-- **And then the phase is one the count reads.** Everything beyond the report is what travels
along a derivation: the invariants at the source, which the discardability is proved from
(`exists_xDiscardable_of_context₁Prem`), and the phase's own runs, the last of which respects
clause (3) at the block's cut — the cut the report names. -/
theorem xSizePhase_of_ctxOwed₁ (i : ι) (hR : R.Finite) {k : ℕ} {Δ Θ Λ₁ Λ : XSystem S α ι}
    (howed : XCtxOwed₁ R k Δ Θ) (hok : XSysOk Δ) (hres : XPreResolved Δ)
    (htot : XTotStratSys Δ) (hpf : XParFreePub R Δ)
    (hstep : XMainStep (renClosureInj R) Δ Θ) (hrun : XPreStar Θ Λ₁)
    (hresΛ : XPreResolved Λ₁) (hpol : XPolicyRun k Λ₁ Λ) :
    XSizePhase (renClosureInj R) i Δ Λ := by
  obtain ⟨Γ₁, Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, rfl, rfl, hzone, hprem⟩ := howed
  refine ⟨_, Λ₁, hres, hstep, hrun, hresΛ, hpol.toStar, ?_⟩
  refine xTermSideW_context₁_of_rule i d hprem.hproper hprem.hR hprem.hr hprem.hrules
    hprem.hsame hprem.hunif hprem.hsupp hprem.hxs hprem.hqfresh
    (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc))) hprem.hmgu hprem.hμfix hpol
    (fun hn _ hl => ?_) hzone
  refine (exists_xDiscardable_of_context₁Prem i hR hprem hok hres htot hpf
    (hok.mainStep hstep) hrun hresΛ hpol.toStar ?_ ?_).2
  · rwa [xNarr_renClosureInj, xNarr_renClosureInj] at hn
  · rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj] at hl

/-- **(P) along an opening `Discard` run and then a run of the count's phases**, which is the shape
every producer of such a derivation reports — the construction's (`exists_sizePhases_of_stdEnum`)
and the search's (`decideSys_foundT`) alike. The run lowers every quantity the bound names and
leaves `k₀` alone, so the four arithmetic hypotheses and the conclusion both travel across it. -/
theorem ncard_xStSys_le_closed_of_run (i : ι) (hR : R.Finite) {B σ P Q : ℕ}
    {Γ Δ₀ Λ : XSystem S α ι} (hok : XSysOk Γ) (hd : XDiscardStar Γ Δ₀)
    (hrun : XStdTermStar R i Δ₀ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := by
  obtain ⟨hst, hnarr, hc, hl, hk, hnres, hpars⟩ := le_of_discardStar i hR hok hd
  have hmulB : ((xStRules R).ncard + 2 * xNarr R Δ₀ i) * (nPars Δ₀ + 1) ≤ B := by
    refine le_trans (Nat.mul_le_mul ?_ ?_) hB
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hnarr) _
    · exact Nat.add_le_add_right (le_of_eq hpars) 1
  have hmulσ : xNarr R Δ₀ i + cCount Δ₀ + xLevelSum R Δ₀ + xNarr R Δ₀ i * B ≤ σ :=
    le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnarr (le_of_eq hc)) hl)
      (Nat.mul_le_mul_right _ hnarr)) hσ
  have hP' : (xKnowSize Δ₀ + σ + 1) * (xStRules R).ncard ≤ P :=
    le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right hk _) _)) hPb
  have hQ' : xNres Δ₀ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right hnres _) _) hQb
  exact le_trans (ncard_xStSys_le_closed_of_stdTermStar i hR (hok.discardStar hd) hrun hmulB
      hmulσ hP' hQ')
    (Nat.add_le_add hst (Nat.mul_le_mul_right _ (Nat.add_le_add_right hnarr _)))

/-! ## `prop:resume`'s first clause, with the bound evaluated

`Procedure/Criterion.lean`'s `exists_xSatBy_small_renClosureInj` is the clause with its last link
left open: a satisfiable initial system has a solution whose assignment uses only the alphabet the
clause allows and whose dag is at most that of **the system the derivation reaches**, plus one
vertex per variable read. The bound above says what that system's dag is, so the two compose into
the clause as the thesis states it — a bound read at the input alone.
-/

/-- **`prop:resume`'s first clause.** An initial constraint system that has a solution has one
whose assignment uses only symbols the system or the rewrite rules have together with public
constants, and whose **dag is bounded by an explicit polynomial in the input's own dag**:

```
|var¹(Σ₀)λ|_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(P + Q + P·|ℛ|_st) + σ)·|ℛ|_st + card(var¹(Σ₀))
```

with `σ`, `B`, `P` and `Q` as (P) has them, every quantity read at the encoding of the input system
and at `ℛ`. The last summand is the thesis' own "plus one vertex per variable read": the
construction gives each variable the derivation leaves unconstrained a constant of its own.

What is assumed besides the chapter's hypotheses on `ℛ` is what the two `Context` rules owe and
that no phase takes `Discard` as its main rule, quantified over the phases any
standard derivation from the encoding may take, and the four arithmetic hypotheses that name the
polynomial's pieces. -/
theorem exists_xSatBy_bounded [Nonempty S.Srt] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    {E : Rules S α} {W : ∀ τ : S.Srt, α τ → α τ} {Γ₀ : CSystem S α ι} {θ : Subst S α α}
    {B σ P Q : ℕ} (hR : R.Finite)
    (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι,
      XStdStar (renClosureInj R) (ofCSystemW W Γ₀) Δ → XPreResolved Δ →
      XMainStep (renClosureInj R) Δ Θ → XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XCtxSideOwedW (renClosureInj R) i₀ Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ)
    (hB : ((xStRules R).ncard + 2 * xNarr R (ofCSystemW W Γ₀) i₀) * (nPars (ofCSystemW W Γ₀) + 1)
      ≤ B)
    (hσ : xNarr R (ofCSystemW W Γ₀) i₀ + cCount (ofCSystemW W Γ₀)
      + xLevelSum R (ofCSystemW W Γ₀) + xNarr R (ofCSystemW W Γ₀) i₀ * B ≤ σ)
    (hPb : (xKnowSize (ofCSystemW W Γ₀) + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres (ofCSystemW W Γ₀) + ((σ + 1) * P + σ) * (xStRules R).ncard
      + (xStRules R).ncard ≤ Q)
    (hsol : Sol E Γ₀ θ) :
    ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc (ofCSystem Γ₀) ∧ XSatBy E (renClosureInj R) true rc lv (ofCSystem Γ₀) ∧
      (∀ f : S.Op, (∃ (τ : S.Srt) (x : α τ) (i : ι), Occurs f (lv τ x i)) →
        xValOccursOp f (ofCSystem Γ₀) ∨
        (∃ rule ∈ R, Occurs f rule.lhs ∨ Occurs f rule.rhs) ∨
        (Kinds.Pub f ∧ S.arity f = 0)) ∧
      ∀ V : Set (Sigma α), V.Finite → ∀ i : ι,
        (xLvSt lv V i).ncard ≤ (xStSys (ofCSystemW W Γ₀) i₀).ncard
          + (xNarr R (ofCSystemW W Γ₀) i₀
              + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ)) * (xStRules R).ncard
          + V.ncard := by
  obtain ⟨rc, lv, Λ, hrc, hsat, hsym, hder, hsize⟩ :=
    exists_xSatBy_small_renClosureInj i₀ hinf hsub hRE hER hconf hterm hRvar hRfree hcst hW hwf
      hsol
  refine ⟨rc, lv, hrc, hsat, hsym, fun V hV i => ?_⟩
  obtain rfl : i = i₀ := Subsingleton.elim i i₀
  refine le_trans (hsize V hV i) (Nat.add_le_add_right ?_ _)
  exact ncard_xStSys_le_closed_of_stdStar_renClosureInj i hR hsub
    (xSysOk_ofCSystemW hW hwf) hph hder hB hσ hPb hQb

end Resume

end Procedure
