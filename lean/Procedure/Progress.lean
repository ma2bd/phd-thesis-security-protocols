import Procedure.FreeVars

/-!
# §4.4's conclusion: Proposition 4.30 by well-founded induction on `>_c`

The chapter's completeness proof has two layers. The lower one is §4.4's ten per-rule lemmas and the
two progression lemmas, which say that a satisfied system that is not resolved admits a **phase** —
a main rule on a pre-resolved system followed by pre-resolution to the end — carrying the solution
along and lowering the measure. The upper one is one line of the thesis: "sachant que `>_c` est bien
fondé, on conclut". That line is this file.

What it takes as a hypothesis is exactly the progression lemma's conclusion, with the invariants the
cases need left abstract (`Inv`): from a pre-resolved satisfied system that is not resolved, a
standard derivation to a pre-resolved satisfied system of strictly smaller measure. What it returns
is Proposition 4.30 for derivations respecting the priorities, which in this encoding is what
`XStdStar` records (`Procedure/Vnps.lean` says why the rest of Table 4.3's order belongs with §4.5):
a **resolved** system, reachable by a standard derivation, that the solution still satisfies. The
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
  | refl => exact h
  | phase _ hpre hstep hrun hres ih => exact .phase ih hpre hstep hrun hres

end Standard

/-! ## Proposition 4.30, modulo the progression lemma -/

section Complete

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Proposition 4.30 for derivations respecting the priorities**: a solution of a pre-resolved
system is a solution of a *resolved* one reachable from it by a standard derivation. The content is
the hypothesis — one phase, lowering the measure, which is `lem:comp_prio` — and what this adds is
the induction that iterates it, `>_c` being well founded. `Inv` stands for whatever the cases of
`lem:comp_prio` ask of the system besides pre-resolvedness: it is carried, never read. -/
theorem exists_resolved_of_phase {Inv : XSystem S α ι → Prop} (hsub : SubtermProperty R)
    (hphase : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      Inv Γ₀ → XPreResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Λ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Γ₀ Λ ∧ Inv Λ ∧ XPreResolved Λ ∧ RcOk rc₁ Λ ∧ XSatBy E R false rc₁ lv₁ Λ ∧
        MeasLt R (measOf R rc₁ lv₁ Λ) (measOf R rc₀ lv₀ Γ₀))
    {Γ : XSystem S α ι} (hinv : Inv Γ) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ := by
  refine (wellFounded_measLt (ι := ι) hsub).induction
    (C := fun m => ∀ (Δ : XSystem S α ι) (rc₀ : Subst S α α)
      (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ), measOf R rc₀ lv₀ Δ = m → Inv Δ → XPreResolved Δ →
      RcOk rc₀ Δ → XSatBy E R false rc₀ lv₀ Δ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Δ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ)
    (measOf R rc lv Γ) ?_ Γ rc lv rfl hinv hpre hrc hsat
  intro m ih Δ rc₀ lv₀ hm hinvΔ hpreΔ hrcΔ hsatΔ
  by_cases hres : XResolved E R Δ
  · exact ⟨Δ, rc₀, lv₀, .refl Δ, hres, hrcΔ, hsatΔ⟩
  obtain ⟨Λ, rc₁, lv₁, hstd, hinvΛ, hpreΛ, hrcΛ, hsatΛ, hlt⟩ :=
    hphase rc₀ lv₀ Δ hinvΔ hpreΔ hrcΔ hsatΔ hres
  obtain ⟨Λ', rc₂, lv₂, hstd', hresΛ', hrcΛ', hsatΛ'⟩ :=
    ih (measOf R rc₁ lv₁ Λ) (hm ▸ hlt) Λ rc₁ lv₁ rfl hinvΛ hpreΛ hrcΛ hsatΛ
  exact ⟨Λ', rc₂, lv₂, hstd.trans hstd', hresΛ', hrcΛ', hsatΛ'⟩

end Complete

end Procedure
