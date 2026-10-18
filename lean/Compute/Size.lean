import Compute.Decide
import Procedure.Resume

/-!
# §4.6's size bound at the derivations the enumerators make

`Procedure/Resume.lean` reads hypothesis (P) along a standard derivation and asks two conditions of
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

/-! ## Hypothesis (P) at the system the decision finds

The verdict carries its derivation as §4.6's count reads it (`decideSys_foundT`), so (P) applies to
the system it exhibits with every quantity read at the input: the opening `Discard` run lowers them
all and leaves `k₀` alone (`le_of_discardStar`), and the run of phases is the count's own.
-/

section Found

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

/-- **(P) at the system the decision exhibits.** The four hypotheses are the arithmetic namings of
`ncard_xStSys_le_closed_of_stdTermStar`, read at the input system and at the input's rules. -/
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
  obtain ⟨⟨Δ₀, hd, hrun⟩, -⟩ := decideSys_foundT D E hok hav hpre htot hpf h
  obtain ⟨hst, hnarr, hc, hl, hk, hnres, hpars⟩ :=
    le_of_discardStar default (List.finite_toSet R₀) hok hd
  have hmulB : ((xStRules R₀.toRules).ncard + 2 * xNarr R₀.toRules Δ₀ default)
      * (nPars Δ₀ + 1) ≤ B := by
    refine le_trans (Nat.mul_le_mul ?_ ?_) hB
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 hnarr) _
    · exact Nat.add_le_add_right (le_of_eq hpars) 1
  have hmulσ : xNarr R₀.toRules Δ₀ default + cCount Δ₀ + xLevelSum R₀.toRules Δ₀
      + xNarr R₀.toRules Δ₀ default * B ≤ σ :=
    le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hnarr (le_of_eq hc)) hl)
      (Nat.mul_le_mul_right _ hnarr)) hσ
  have hP' : (xKnowSize Δ₀ + σ + 1) * (xStRules R₀.toRules).ncard ≤ P :=
    le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right hk _) _)) hPb
  have hQ' : xNres Δ₀ + ((σ + 1) * P + σ) * (xStRules R₀.toRules).ncard
      + (xStRules R₀.toRules).ncard ≤ Q :=
    le_trans (Nat.add_le_add_right (Nat.add_le_add_right hnres _) _) hQb
  exact le_trans (ncard_xStSys_le_closed_of_stdTermStar default (List.finite_toSet R₀)
    (hok.discardStar hd) hrun hmulB hmulσ hP' hQ')
    (Nat.add_le_add hst (Nat.mul_le_mul_right _ (Nat.add_le_add_right hnarr _)))

end Found

end Compute
