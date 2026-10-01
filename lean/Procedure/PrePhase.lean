import Procedure.Fail
import Procedure.PreTerm

/-!
# The pre-resolution phase of a standard derivation

§4.1.3's termination (`Procedure/PreTerm.lean`) says the pre-resolution rules cannot run forever;
§4.4's three lemmas (`comp_coalesce`, `comp_imitate`, `comp_project`) say each of them keeps a
solution and does not raise the measure; and Lemma 4.8 (`xPreResolved_iff`) says a system no rule
applies to is pre-resolved. Put together: **a satisfied system reaches a pre-resolved one by a run
of the pre-resolution rules, keeping a solution and without raising the measure** — which is the
second half of every phase of a standard derivation, and what `lem:comp_prio` adds to the main rule
it opens with.

The per-step input is left as a hypothesis, as `exists_resolved_of_phase` leaves the phase: an
invariant `Inv` the step must carry, which is where the three lemmas' remaining conditions (the
system's well-formedness, the records' finiteness, the levels) will go once they are known to be
preserved. What this file contributes is the induction, on §4.1.3's measure rather than on `>_c` —
the pre-resolution rules do not lower `>_c`, which is exactly why the thesis measures them
separately.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] {E R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The pre-resolution phase.** From a step for every system that is not pre-resolved — the
dispatch of the three lemmas — a run to a pre-resolved system, with a solution and the measure not
raised. The assignment of values does not move: none of the three rules touches it. -/
theorem exists_preResolved_of_steps {Inv : XSystem S α ι → Prop}
    (hstep : ∀ (Γ : XSystem S α ι) (rc : Subst S α α), Inv Γ → RcOk rc Γ →
      XSatBy E R false rc lv Γ → ¬ XPreResolved Γ →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Inv Δ ∧ RcOk rc' Δ ∧
        XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv)
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : Inv Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧ Inv Λ ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv := by
  refine wellFounded_preMeas.induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, Inv Θ → RcOk rc₀ Θ → XSatBy E R false rc₀ lv Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Θ Λ ∧ XPreResolved Λ ∧ Inv Λ ∧
        RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv)
    Γ ?_ rc hinv hrc hsat
  intro Θ ih rc₀ hinvΘ hrcΘ hsatΘ
  by_cases hpre : XPreResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hpre, hinvΘ, hrcΘ, hsatΘ, MeasLe.refl _, le_refl _⟩
  obtain ⟨Δ, rc₁, hstepΔ, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ⟩ := hstep Θ rc₀ hinvΘ hrcΘ hsatΘ hpre
  obtain ⟨Λ, rc₂, hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, hleΛ, hrΛ⟩ :=
    ih Δ (preMeas_lt_of_xStep hstepΔ) rc₁ hinvΔ hrcΔ hsatΔ
  exact ⟨Λ, rc₂, XPreStar.head hstepΔ hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, MeasLe.trans hleΛ hleΔ,
    le_trans hrΛ hrΔ⟩

end Phase

end Procedure
