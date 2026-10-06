import Procedure.Progress
import Procedure.KindsInv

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

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] [Nonempty ι]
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
of variable disjoint — are not assumed of it but travel along the derivation. -/
theorem xSatBy_of_resolved_stdStar [Nonempty S.Srt] (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hbase : XReach E R Γ Γ) (hinv : XPhaseOk Γ rc)
    (hkinds : XKindsOk Γ) {Λ : XSystem S α ι} (hder : XStdStar R Γ Λ)
    (hres : XResolved E R Λ) :
    ∃ (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R true rc' lv' Γ := by
  have hd : XTransStar R Γ Λ := hder.toTransStar
  have hwfΛ : XSysWF Λ := xSysWF_of_derivation' hinv.wf hinv.nps hd
  have hσΛ : XSigmaOk Λ := xSigmaOk_of_derivation' hinv.wf hinv.nps hinv.vals hd
  obtain ⟨rc', lv', hrcΛ, hsatΛ⟩ := (xSatisfiable_iff E R ∅ Λ).mp
    (xSatisfiable_of_resolved' hinf hRfree hwfΛ hσΛ hres (xKindsOk_of_transStar hd hkinds))
  exact ⟨rc', lv', (xReach_of_derivation' hRE hbase hd).sound rc' lv' hrcΛ hsatΛ.weaken⟩

end Criterion

end Procedure
