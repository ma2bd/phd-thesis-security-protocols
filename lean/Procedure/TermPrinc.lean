import Procedure.NoUnif

/-!
# `lem:term_princ`, assembled

`lem:term_princ` (procedure.tex:6889–6910) reads the measure across **one phase** of a standard
derivation: a main rule on a priority-saturated system, then the priority rules until the system is
saturated for them again. Its five cases are proved, each at the interface its own argument needs —
`measT_lt_narrowing` and `measT_lt_constrain` drop the measure outright, and
`measT_lt_or_subsumes_relate`, `_context₂` and `_context₁` drop it or else hand back a system the
derivation passes through that the one it started from **subsumes**, which the stopping condition
of a standard derivation forbids.

What is left is the assembly, and this file carries the part of it that is not about one rule: the
bundle of invariants §4.5 reads the measure under (`XSysOk`), which — unlike `XPhaseOkBut` —
mentions no assignment of recipes and so travels along a whole phase with nothing to choose.
-/

open Preliminaires Specification

namespace Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The invariants §4.5 reads the measure under

`XPhaseOkBut` has six fields, four about the system alone and two about the pair of the system and
an assignment of recipes. §4.5 never reads an assignment, and the two it does not read are exactly
the ones that stop the bundle from travelling: `XPhaseOkBut.step` asks for the *new* assignment's
arity bound and avoidance at every step, which only the phase's own construction knows. Dropping
them leaves a bundle that a step carries with no hypothesis at all. -/

section SysOk

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Δ Θ : XSystem S α ι}

/-- **What §4.5 reads the measure under**: the four conditions of `XPhaseOkBut` that are about the
system alone. -/
structure XSysOk (Γ : XSystem S α ι) : Prop where
  /-- The system is well formed, which is §4.3's stratification invariant. -/
  wf : XSysWF Γ
  /-- And stratified in the sense of Proposition 4.19. -/
  strat : XStrat Γ
  /-- §4.1's kinds of variable are separated (finding 53). -/
  sep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ
  /-- And what the system leaves not pre-resolved sits inside what it normalises (Lemma 4.15). -/
  nps : XNpsOk Γ

/-- **The phase's invariant gives it**, which is how a system a standard derivation reaches comes
by it. -/
theorem XPhaseOkBut.toSysOk {rc : Subst S α α} (h : XPhaseOkBut Γ rc) : XSysOk Γ :=
  ⟨h.wf, h.strat, h.sep, h.nps⟩

theorem XPhaseOk.toSysOk {rc : Subst S α α} (h : XPhaseOk Γ rc) : XSysOk Γ :=
  h.toXPhaseOkBut.toSysOk

/-- **A pre-resolution step keeps all four**, by the lemmas `XPhaseOkBut.step` reads them off —
and, no assignment being mentioned, with nothing left to discharge. -/
theorem XSysOk.step (h : XSysOk Γ) (hstep : XStep Γ (some Δ)) : XSysOk Δ :=
  ⟨xSysWF_of_step h.wf hstep, xStrat_of_step h.wf h.strat hstep, sep_of_step hstep h.sep,
    xNpsOk_of_step hstep h.nps⟩

/-- **And so does a `Discard` step**: the value that disappears is the one its rule carried, and the
equation it records introduces nothing. -/
theorem XSysOk.discardStep (h : XSysOk Γ) (hstep : XDiscardStep Γ Δ) : XSysOk Δ := by
  cases hstep with
  | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
    refine ⟨h.wf.discard hN, h.strat.discard, ?_, xNpsOk_discard h.nps⟩
    refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h.sep
    · rcases List.mem_append.mp hjt with hj | hj
      · exact valVars_subset_xValVars (List.mem_append_left _ hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · simp [XItem.valVars]
        · exact valVars_subset_xValVars (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · rcases List.mem_append.mp hjt with hj | hj
      · exact mem_xIntro_of_mem (List.mem_append_left _ hj) hp
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [XItem.intro_eqn] at hp
          exact absurd hp (by simp)
        · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) hp

/-- **So a step of the priority phase keeps it**, whichever of the four rules it is. -/
theorem XSysOk.prioStep (h : XSysOk Γ) (hstep : XPrioStep Γ Δ) : XSysOk Δ := by
  cases hstep with
  | pre hstep => exact h.step hstep
  | discard hded hN hprec => exact h.discardStep (.mk hded hN hprec)

/-- And a run of the pre-resolution rules. -/
theorem XSysOk.preStar (h : XSysOk Γ) (hrun : XPreStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.step hstep

/-- And a `Discard` phase. -/
theorem XSysOk.discardStar (h : XSysOk Γ) (hrun : XDiscardStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.discardStep hstep

/-- And the whole priority phase. -/
theorem XSysOk.prioStar (h : XSysOk Γ) (hrun : XPrioStar Γ Δ) : XSysOk Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih => exact ih.prioStep hstep

end SysOk

end Procedure
