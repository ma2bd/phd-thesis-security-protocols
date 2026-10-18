import Procedure.TermRefine
import Procedure.ClosureCover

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

This file spends that plank. There are two pieces: the chain of phases the plank returns *is* an
`XStdTermStar` (the plank carries `XSysOk` along, which the run relation derives from its start
instead), and the opening `Discard` run **lowers every quantity the bound is read at** — the dag,
the first three components, the frame, the unresolved variables — and leaves `k₀` where it was, so
the four arithmetic hypotheses and the conclusion both travel from the derivation's own start to
the system the opening run reaches.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Resume

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **The plank's chain of phases is a run of them.** `XStdTermStar` asks the invariants only at
the run's start, carrying them along itself (`XSysOk.stdTermStar`), where the plank hands them over
phase by phase — so the chain it returns is the run the count is read along. -/
theorem xStdTermStar_of_reflTransGen {Γ Λ : XSystem S α ι} {i : ι}
    (h : Relation.ReflTransGen
      (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase (renClosureInj R) R Z i Δ Λ') Γ Λ) :
    XStdTermStar R Z i Γ Λ := by
  induction h with
  | refl => exact .refl Γ
  | tail _ hph ih => exact ih.tail hph.2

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
derivation is the plank's four conditions — §4.1's reservations along each phase, the stopping
condition, what the two `Context` rules owe and that no phase takes `Discard` as its main rule —
which is what `exists_finite_cover_stdStar_renClosureInj` assumes of it for
`prop:terminaison`(1). -/
theorem ncard_xStSys_le_closed_of_stdStar_renClosureInj [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R) {B σ P Q : ℕ} {Γ Λ : XSystem S α ι}
    (hok : XSysOk Γ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar (renClosureInj R) Γ Δ → XPreResolved Δ →
      XMainStep (renClosureInj R) Δ Θ → XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XPhaseResvd R Z Θ Λ₁ Λ' ∧ (∀ Ξ : XSystem S α ι, XPrioStar Θ Ξ → ¬ XSubsumes Δ Ξ) ∧
        XCtxSideOwed (renClosureInj R) i Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ)
    (h : XStdStar (renClosureInj R) Γ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := by
  obtain ⟨Δ₀, hd₀, hchain⟩ := exists_stdTermPhases_of_stdStar_renClosureInj i hsubt hok hph h
  obtain ⟨hst, hnarr, hc, hl, hk, hnres, hpars⟩ := le_of_discardStar i hR hok hd₀
  have hmulB : ((xStRules R).ncard + 2 * xNarr R Δ₀ i) * (nPars Δ₀ + 1) ≤ B := by
    refine le_trans (Nat.mul_le_mul ?_ ?_) hB
    · omega
    · omega
  have hmulσ : xNarr R Δ₀ i + cCount Δ₀ + xLevelSum R Δ₀ + xNarr R Δ₀ i * B ≤ σ := by
    have : xNarr R Δ₀ i * B ≤ xNarr R Γ i * B := Nat.mul_le_mul_right _ hnarr
    omega
  have hbound := ncard_xStSys_le_closed_of_stdTermStar i hR (hok.discardStar hd₀)
    (xStdTermStar_of_reflTransGen hchain) hmulB hmulσ
    (le_trans (Nat.mul_le_mul_right _ (by omega)) hPb)
    (le_trans (Nat.add_le_add_right (Nat.add_le_add_right hnres _) _) hQb)
  have hmul : (xNarr R Δ₀ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
      * (xStRules R).ncard
      ≤ (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := Nat.mul_le_mul_right _ (by omega)
  omega

end Resume

end Procedure
