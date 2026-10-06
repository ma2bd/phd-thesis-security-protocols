import Procedure.Progress
import Procedure.KindsInv
import Procedure.Complete

/-!
# The procedure's criterion (§4.6's first paragraph)

"Les résultats obtenus (propositions 4.12, 4.30 et 4.33) fournissent d'ores et déjà un algorithme de
décision […] consistant à parcourir les systèmes de contraintes accessibles par une dérivation
standard à partir de chaque système initial, et à appliquer le critère du lemme 4.5"
(procedure.tex:7408–7414). This file states that criterion at the systems §4.1–§4.5 work with:

* **if the system has a solution, a standard derivation reaches a resolved one** — Proposition 4.30,
  read at an extended system with the invariants (`exists_resolved_of_cases`);
* **if a standard derivation reaches a resolved one, the system has a solution** — Proposition
  4.5(1) at the system reached (`xSatisfiable_of_resolved'`, whose constants exist because the
  invariants travel, `xSysWF_of_derivation'` and `xKindsOk_of_transStar`), carried back by
  Proposition 4.12 (`XReach.sound`).

The two are not quite converse, and the gap is the thesis': what the construction needs is a
solution, and what the backward half gives is a **weak** one (`XSatBy … true`), the rules being
correct for `▷^E` where they are complete for `▷`.

Both halves are read from an arbitrary system — not from the encoding of an initial one — because
that is what §4.6 needs: the derivations soundness and completeness speak of start from the encoding
with the fresh second-order names (`ofCSystemW`), and the invariant travels from wherever the
derivation starts (`XReach E R Γs Γ`, `xReach_of_derivation'`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Criterion

variable [DecidableEq (Sigma α)]

/-- **The two kinds of variable are disjoint as soon as the values and the introduced variables
are**, which is the form §4.3's invariant bundle carries it in. -/
theorem xKindsOk_of_sep {Γ : XSystem S α ι} (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) :
    XKindsOk Γ := by
  intro it hit τ X t hded
  refine Or.inl fun hc => hsep _ hc (xBound_subset_xIntro _ (xDed_subset_xBound _ ?_))
  exact List.mem_map.mpr ⟨it, hit, by rw [hded]; rfl⟩

variable [Kinds S] [Finite ι] [Nonempty ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {Γ : XSystem S α ι} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The procedure answers "satisfiable" whenever it should**: from a system the invariants hold of
and a solution, a standard derivation reaches a resolved system. This is Proposition 4.30 with the
data it produces beside the derivation dropped. -/
theorem exists_resolved_of_xSatBy [Subsingleton ι] (i₀ : ι) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R Γ Θ → XRulesFresh R Θ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ Λ : XSystem S α ι, XStdStar R Γ Λ ∧ XResolved E R Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨Λ, rc', lv', hrun, hres, -, -⟩ :=
    exists_resolved_of_cases i₀ hsub hRE hER hconf hterm hRvar hfresh hcst hinv hpre hrc hsat
  exact ⟨Λ, hrun, hres⟩

/-- **And it answers "satisfiable" only when it should**: a standard derivation that reaches a
resolved system says the system it started from has a weak solution. The invariants the resolved
system's own satisfiability needs — well-formedness, the records being a substitution, the two kinds
of variable disjoint — are not assumed of it but travel along the derivation, so what is asked is
only that the system the derivation **starts** from have them. -/
theorem xSatBy_of_resolved_stdStar [Nonempty S.Srt] (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hbase : XReach E R Γ Γ) (hwfs : XSysWF Γ)
    (hnps : XNpsOk Γ) (hvals : XValsOk Γ) (hkinds : XKindsOk Γ) {Λ : XSystem S α ι}
    (hder : XStdStar R Γ Λ) (hres : XResolved E R Λ) :
    ∃ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      RcOk rc' Γ ∧ XSatBy E R true rc' lv' Γ := by
  have hd : XTransStar R Γ Λ := hder.toTransStar
  have hwfΛ : XSysWF Λ := xSysWF_of_derivation' hwfs hnps hd
  have hσΛ : XSigmaOk Λ := xSigmaOk_of_derivation' hwfs hnps hvals hd
  obtain ⟨rc', lv', hrcΛ, hsatΛ⟩ := (xSatisfiable_iff E R ∅ Λ).mp
    (xSatisfiable_of_resolved' hinf hRfree hwfΛ hσΛ hres (xKindsOk_of_transStar hd hkinds))
  exact ⟨rc', lv', RcOk.mono (xPars_of_derivation' hd) hrcΛ,
    (xReach_of_derivation' hRE hbase hd).sound rc' lv' hrcΛ hsatΛ.weaken⟩

/-- **§4.6's criterion at an intruder constraint system.** A standard derivation from the encoding
of `Σ₀` — the one the completeness construction runs on, with a fresh second-order name at each
constraint (`ofCSystemW`) — that reaches a **resolved** system says `Σ₀` has a solution, in chapter
3's sense. With `exists_resolved_of_initial` the other way round, this is the criterion §4.6 opens
with, read at the systems Theorem 4.1 is about.

The solution is read back at the constraints' own names: what answers `W x ▷? x` in the encoding
answers `x ▷? x` in `Σ₀`, so the recipes are `rc' ∘ W` where the constraints are and the identity at
the parameters, which is what `xSatBy_ofCSystem_of_W` asks and `SysWF.csPars_disjoint` makes
consistent. -/
theorem sol_of_resolved_stdStarW [Nonempty S.Srt] {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hwf : SysWF Γ₀) (hW : WFresh W Γ₀)
    {Λ : XSystem S α ι} (hder : XStdStar R (ofCSystemW W Γ₀) Λ) (hres : XResolved E R Λ) :
    ∃ θ, Sol E Γ₀ θ := by
  classical
  obtain ⟨rc', lv', hrc', hsat'⟩ := xSatBy_of_resolved_stdStar hinf hRfree hRE
    (xReach_ofCSystemW hwf) (xSysWF_ofCSystemW hW hwf) (xNpsOk_ofCSystemW Γ₀)
    (xValsOk_ofCSystemW Γ₀) (xKindsOk_of_sep (sep_ofCSystemW hW hwf)) hder hres
  have hpar' : ∀ p ∈ csPars Γ₀, rc' p.1 p.2 = Term.var p.2 := by
    intro p hp
    exact hrc' p (by rw [xPars_ofCSystemW]; exact hp)
  set rc : Subst S α α :=
    fun τ y => if (⟨τ, y⟩ : Sigma α) ∈ csPars Γ₀ then Term.var y else rc' τ (W τ y) with hrcdef
  have hpar : ∀ p ∈ csPars Γ₀, rc p.1 p.2 = Term.var p.2 := by
    intro p hp
    rw [hrcdef]
    simp only [hp, ite_true]
  refine ⟨rc, sol_of_xSatBy hwf (fun p hp => hpar p (by rwa [xPars_ofCSystem] at hp))
    (xSatBy_ofCSystem_of_W (W := W) (fun τ x hx => ?_) hpar hpar' hsat')⟩
  rw [hrcdef]
  simp only [ite_eq_right (fun hc => absurd hx (hwf.csPars_disjoint _ hc))]

/-- **The criterion, both ways** (§4.6's first paragraph): an initial system has a solution exactly
when a standard derivation from its encoding reaches a **resolved** system. The forward half is
Proposition 4.30 (`exists_resolved_of_initial_renClosure`), the backward one Propositions 4.5(1) and
4.12 (`sol_of_resolved_stdStarW`), and both are read over `renClosure ℛ`, the rules the procedure
actually fires at: §4.1's rules each ask for a *fresh instance* of a rule of `ℛ`, so a derivation
over the closure is the thesis' derivation over `ℛ` (finding 101).

This is the decision procedure of §4.6's first paragraph, in the only form this development states:
the search space is the systems a standard derivation reaches, which `exists_finite_cover_stdStar`
says are finitely many up to renaming, and the test is resolvedness. -/
theorem sol_iff_exists_resolved [Subsingleton ι] [Nonempty S.Srt] (i₀ : ι)
    {W : ∀ τ : S.Srt, α τ → α τ}
    {Γ₀ : CSystem S α ι} (hinf : FreeConstsInfinite E) (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ)) (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) :
    (∃ θ, Sol E Γ₀ θ) ↔
      ∃ Λ : XSystem S α ι, XStdStar (renClosure R) (ofCSystemW W Γ₀) Λ ∧
        XResolved E (renClosure R) Λ := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨θ, hsol⟩
    obtain ⟨Λ, rc', lv', hrun, hres, -, -⟩ :=
      exists_resolved_of_initial_renClosure i₀ hsub hRE hER hconf hterm hRvar hcst hW hwf hsol
    exact ⟨Λ, hrun, hres⟩
  · rintro ⟨Λ, hrun, hres⟩
    exact sol_of_resolved_stdStarW hinf
      (fun p hp f hf => by
        obtain ⟨q, hq, hfq⟩ := occurs_of_mem_renClosure hp hf
        exact hRfree q hq f hfq)
      (conv_of_mem_renClosure hRE) hwf hW hrun hres

end Criterion

end Procedure
