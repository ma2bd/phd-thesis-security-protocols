import Procedure.Progress
import Procedure.Initial

/-!
# Proposition 4.30, from an initial system

`Procedure/Progress.lean` proves `lem:comp_prio` and the induction above it
(`exists_resolved_of_cases`): from a system saturated for the four priority rules, a standard
derivation to a *resolved* one that the same solution satisfies. This file is the entry point the
thesis' Proposition 4.30 opens with — an **initial** system, that is one of chapter 3's intruder
constraint systems read as an extended one (`ofCSystem`) — and the statement that follows.

The thesis gets there by running `Discard` first: "étant donné un système initial (et donc
pré-résolu) `Σ₀`, la seule règle prioritaire pouvant s'appliquer est `Discard`"
(`procedure.tex:5913`). Here there is nothing to run: `XPrioResolved` reads property (a) at the
rules the *procedure* has derived (`know` items), and an initial system has none
(`xNoKnow_ofCSystem`), so it is saturated for the four priority rules as it stands. That is the one
place the conflation finding 72 describes pays off rather than costing.

What the statement carries beside the solution are the three conventions of §4.1 that this encoding
has to state because it has one kind of variable where the thesis has three. Two are conditions on
every system the derivation reaches, and one is a condition on the initial system alone:

* **property (a) at every rule of the frame** (`XRulesNv`, finding 72) — the thesis has it from
  `Discard`'s saturation over the whole of `Φ`, which this encoding cannot run on a `pub` item
  because that item both publishes a value and declares a parameter;
* **the renaming convention** (`XRulesFresh`) — a rewrite rule may be taken with its variables
  fresh for the system;
* **the separation of the kinds of variable** (finding 53) — no value mentions a variable the
  system introduces. This one is *false* of `ofCSystem Γ₀` as it stands, and for a reason the
  encoding is explicit about (`Procedure/Marking.lean`'s `VKind.both`): chapter 3's constraint
  `X ⊩ x` is written with one name, `XItem.ded x (fun _ => .var x)`, so `x` is both a variable of
  its own constraint's value and the variable that constraint introduces. The thesis' two names
  would give it; recovering it here is the renaming the plan's parameters-and-kinds experiment
  calls for, and it is the one thing between this statement and Proposition 4.30 as the thesis
  states it.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Initial

variable [DecidableEq (Sigma α)]

/-- **An initial system resolves nothing**, so no value can mention a resolved variable. -/
theorem xValsOk_ofCSystem (Γ : CSystem S α ι) : XValsOk (ofCSystem Γ) := by
  intro it hit p hp hc
  obtain ⟨jt, hjt, hs⟩ := List.mem_map.mp hc
  obtain ⟨kt, -, rfl⟩ := List.mem_map.mp hjt
  cases kt <;> exact absurd hs (by simp [ofItem, XItem.solvedFo])

variable [Kinds S]

/-- **A system whose constraints cover exactly what they introduce is pre-resolved**, given that
each asks for a variable: the `covered` sets are then inside the `intro` sets, which a well-formed
system keeps disjoint. -/
theorem xPreResolved_of_covered_subset_intro {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hvar : ∀ it ∈ Γ, XItem.VarRhs it)
    (hcov : ∀ it ∈ Γ, XItem.covered it ⊆ XItem.intro it) : XPreResolved Γ := by
  refine ⟨hvar, fun Γ₁ Γ₂ Γ₃ it it' hdec => Set.disjoint_left.mpr fun p hp hp' => ?_⟩
  have hit : it ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  have hit' : it' ∈ Γ := by
    rw [hdec]
    exact List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
  have hdec' : Γ = (Γ₁ ++ it :: Γ₂) ++ it' :: Γ₃ := by rw [hdec]; simp
  obtain ⟨hb, -, -⟩ := hwf.at_pos hdec'
  exact hb p (hcov it' hit' hp') (mem_xIntro_of_mem
    (List.mem_append_right _ (List.mem_cons_self ..)) (hcov it hit hp))

variable [Nonempty ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **An initial system is pre-resolved**: each of its constraints asks for the variable it
introduces, and nothing else is a constraint. -/
theorem xPreResolved_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    XPreResolved (ofCSystem Γ) := by
  refine xPreResolved_of_covered_subset_intro (xSysWF_ofCSystem hwf) (fun it hit => ?_)
    (fun it hit => ?_)
  · obtain ⟨jt, -, rfl⟩ := List.mem_map.mp hit
    cases jt with
    | ded x => exact ⟨x, rfl⟩
    | pub w t => trivial
    | eq u v => trivial
    | neq u v => trivial
  · obtain ⟨jt, -, rfl⟩ := List.mem_map.mp hit
    cases jt with
    | ded x =>
      intro p hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hi
      rw [hi]
      simp [ofItem, XItem.intro, XItem.bound]
    | pub w t => exact fun p hp => absurd hp (by simp [ofItem, XItem.covered])
    | eq u v => exact fun p hp => absurd hp (by simp [ofItem, XItem.covered])
    | neq u v => exact fun p hp => absurd hp (by simp [ofItem, XItem.covered])

/-- **And saturated for the four priority rules**, property (a) having nothing to say of a system
with no derived rule. -/
theorem xPrioResolved_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    XPrioResolved (ofCSystem Γ) :=
  ⟨xPreResolved_ofCSystem hwf, fun τ M t hit _ =>
    absurd hit (xNoKnow_ofCSystem Γ τ M t)⟩

/-- **The whole of the invariant `lem:comp_prio` reads, at an initial system** — bar the separation
of the kinds, which is finding 53 and is taken as a hypothesis. Everything else is a theorem: the
system is well formed and stratified (§4.3), it resolves nothing, it carries no equation, and the
recipes of a solution are legal where they stand, which is the arity bound. -/
theorem xPhaseOk_ofCSystem {Γ : CSystem S α ι} (hwf : SysWF Γ)
    (hsat : XSatBy E R false rc lv (ofCSystem Γ))
    (hsep : ∀ p ∈ xValVars (ofCSystem Γ), p ∉ xIntro (ofCSystem Γ)) :
    XPhaseOk (ofCSystem Γ) rc :=
  ⟨⟨xSysWF_ofCSystem hwf, xStrat_ofCSystem hwf, hsep, xNpsOk_ofCSystem Γ,
      xValsOk_ofCSystem Γ,
      fun _ hp => maxpar_le_dedLevel_of_xSatBy (xSysWF_ofCSystem hwf) hsat hp,
      fun Zs υ A B hmem => absurd hmem (noEqn_ofCSystem Γ Zs υ A B)⟩,
    xTotStratSys_ofCSystem (xSysWF_ofCSystem hwf), xTotStratEqns_ofCSystem⟩

end Initial

/-! ## Proposition 4.30 -/

section Completeness

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {θ : Subst S α α}

set_option linter.unusedFintypeInType false in

/-- **Proposition 4.30 (completeness of standard derivations)**: let `R` be subterm-convergent,
`Σ₀` an initial system and `θ` a solution of it; then there is a **resolved** system `Σ` with
`θ ⊨ Σ` and `Σ₀ ⟹* Σ` by a standard derivation.

Standard is read as §4.3.5 and §4.4 need it — a main rule on a pre-resolved system, then the
priority rules to the end (`XStdStar`). The thesis' `lem:comp_std`, which adds the *stopping
condition* on top of that, belongs with §4.5's termination, the only place that needs it.

The three hypotheses beside the solution are the conventions of §4.1 this encoding has to state;
the file's header says what each is and why. -/
theorem exists_resolved_of_initial (i₀ : ι) {Γ₀ : CSystem S α ι} (hsub : SubtermProperty R)
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hER : ∀ p ∈ E, Conv R p.lhs p.rhs)
    (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hconst : ∀ υ : S.Srt, ∃ c : Term S α υ, PubTerm c ∧ c.varFinset = ∅)
    (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ)
    (hsep : ∀ p ∈ xValVars (ofCSystem Γ₀), p ∉ xIntro (ofCSystem Γ₀))
    (hfresh : ∀ Θ : XSystem S α ι, XStdStar R (ofCSystem Γ₀) Θ → XRulesFresh R Θ)
    (hrules : ∀ Θ : XSystem S α ι, XStdStar R (ofCSystem Γ₀) Θ → XRulesNv Θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R (ofCSystem Γ₀) Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv' Λ := by
  -- the solution's recipes, with the parameters keeping themselves (`rcOfSol`)
  have hagree : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ₀ →
      θ τ x = rcOfSol Γ₀ θ τ x := fun τ x hx => (rcOfSol_of_mem_csDed hwf hx).symm
  have hsat : XSatBy E R false (rcOfSol Γ₀ θ) (fo (rcOfSol Γ₀ θ) Γ₀) (ofCSystem Γ₀) :=
    xSatBy_ofCSystem hwf ((Sol_congr hagree).mp hsol)
  exact exists_resolved_of_cases i₀ hsub hRE hER hconf hterm hRvar hfresh hrules hconst
    (xPhaseOk_ofCSystem hwf hsat hsep) (xPrioResolved_ofCSystem hwf) rcOk_rcOfSol hsat

end Completeness

end Procedure
