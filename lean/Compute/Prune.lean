import Compute.Decide
import Compute.Enum
import Procedure.Replay

/-!
# Completeness survives the pruning

The decision (`Compute/Decide.lean`) explores every standard derivation the enumerators make, except
that it **prunes** a phase whose pre-resolved system the phase's source subsumes — the stopping
condition §4.5's measure spends — and stops at a `Context-1` phase whose cut the source subsumes.
`unsat` therefore says that every unpruned derivation was followed to its end and none reaches a
resolved system, and what the verdict owes is that the pruned ones could not have either: that is
`lem:comp_std` (procedure.tex, `prop:syst_equiv_sub` (6)), at the level of the enumerators
(`PLAN-TOOL.md`, layer 6b).

**Literal chains.** A derivation the enumerators make up to a renaming (`XStdEnum`) is carried along
the renamings its coverings allow into a *literal* one (`Lit`): each main step is a member of
`mainSteps₄` or a `Context-1` step listed with its data (`stepContext₁Data`), each pre-resolution
run's end a member of `preSat`, each `Discard` run's end a member of `discardAll` — or, after a
`Context-1` step, of `policyAll` at the step's cut, the runs respecting clause (3) there — the lists
the search folds over. The chain is read front to back, as the search recurses, and the enumerators
not depending on the fuel (the unifier always answers), it is read at the search's fuel whatever
fuel the derivation was found at.

**Replay.** A literal step from `Δ` replays from any `Γ` that subsumes `Δ`, as a literal step from
`Γ` whose target subsumes the original's (`mainSteps₄_subsumes`, `stepContext₁Data_subsumes`,
`preSteps_subsumes`, `stepDiscard_subsumes`, `policyAll_subsumes`): the enumerators read the
non-slack items, their guards are monotone in the slack ones, and the data a step was made at — the
unifier's answer, the rules a `Context` step chooses, the cut — is the same at both systems, so the
coverings the completeness proof already has give the replayed step at the replayed source. A whole
chain replays the same way (`Lit.subsumes`), and a resolved end stays resolved
(`XSubsumes.resolved`).

**The induction.** The search from a pre-resolved `Δ` folds `decideFrom` over `discardAll Δ` — or
over `policyAll k Δ` after a `Context-1` step. If some `Γ` in that list starts a literal chain to a
resolved system, the fold is not `unsat`: by induction on the chain's length, the first phase is
either taken — and the chain's remainder is a chain from a system the recursion visits — or pruned,
and then the source subsumes the pre-resolved system, or the system the clause's first `Discard`
leaves (`policyPrune`, `xSubsumes_cons_slack_mid`); the remainder replays from the source, its
opening `Discard` run ends in the list again — both lists being closed under further `Discard`
steps — and the induction hypothesis closes the case at the same `Δ` with a shorter chain.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The verdicts, read back -/

section Verdicts

theorem Verdict.join_eq_unsat {a b : Verdict S α ι} (h : a.join b = .unsat) :
    a = .unsat ∧ b = .unsat := by
  cases a <;> cases b <;> simp_all [Verdict.join]

end Verdicts

/-! ## The enumerators do not depend on the fuel

The unifier always answers (`unifyT`), so the fuel the enumerators are given changes nothing in
what they list; only the resolvedness test reads it. -/

section Fuel

theorem unifyT_fuel [DecidableEq S.Op] [DecidableEq (Sigma α)] (n m : Nat) (eqs : Eqns S α)
    (acc : Assoc S α) : unifyT n eqs acc = unifyT m eqs acc :=
  unifyT_eq_of_ne_outOfFuel (unifyT_ne_outOfFuel m eqs acc) n

section FuelConstrain

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] [Inhabited ι]

theorem constrainAt_fuel (n m : Nat) (Γ₁ : XSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ)
    (Γ₂ : XSystem S α ι) : constrainAt n Γ₁ u v Γ₂ = constrainAt m Γ₁ u v Γ₂ := by
  unfold constrainAt
  rw [unifyT_fuel n m]

theorem stepConstrain_fuel (n m : Nat) (Γ : XSystem S α ι) :
    stepConstrain n Γ = stepConstrain m Γ := by
  simp only [stepConstrain_eq, constrainAt_fuel n m]

end FuelConstrain

section FuelNarrow

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι]

theorem narrowOne_fuel (n m : Nat) (Γ : XSystem S α ι) (ρ : ElemRepl S α)
    (l : Term S α (S.resSort ρ.head)) : narrowOne n Γ ρ l = narrowOne m Γ ρ l := by
  unfold narrowOne
  rw [unifyT_fuel n m]

theorem narrowAt_fuel [Fresh S α] (n m : Nat) (Γ : XSystem S α ι) (p : Rule S α) {υ : S.Srt}
    (t : Term S α υ) : narrowAt n Γ p t = narrowAt m Γ p t := by
  cases t with
  | var x => rfl
  | app f hf args =>
    obtain ⟨υ', l₀, r₀⟩ := p
    by_cases hs : υ' = S.resSort f
    · subst hs
      rw [narrowAt_app, narrowAt_app, narrowOne_fuel n m]
    · rw [narrowAt_of_ne n Γ hf args hs, narrowAt_of_ne m Γ hf args hs]

theorem stepNarrow_fuel [Fresh S α] (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    stepNarrow n R₀ Γ = stepNarrow m R₀ Γ := by
  simp only [stepNarrow, narrowAt_fuel n m]

end FuelNarrow

section FuelProject

variable [DecidableEq (Sigma α)] [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op]
  [Inhabited ι] [Fintype ι]

theorem projectOne_fuel (n m : Nat) (Γ Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ)
    (tX : Val S α ι τ) (M : Term S α τ) (t : Val S α ι τ) (Γ₂ : XSystem S α ι) :
    projectOne n Γ Γ₁ X tX M t Γ₂ = projectOne m Γ Γ₁ X tX M t Γ₂ := by
  unfold projectOne
  rw [unifyT_fuel n m]

theorem projectAt_fuel [DecidableEq S.Srt] (n m : Nat) (Γ Γ₁ : XSystem S α ι)
    (itX itR : XItem S α ι) (Γ₂ : XSystem S α ι) :
    projectAt n Γ Γ₁ itX itR Γ₂ = projectAt m Γ Γ₁ itX itR Γ₂ := by
  cases itX <;> cases itR <;> simp only [projectAt, projectOne_fuel n m]

theorem stepProject_fuel [DecidableEq S.Srt] (n m : Nat) (Γ : XSystem S α ι) :
    stepProject n Γ = stepProject m Γ := by
  simp only [stepProject, projectAt_fuel n m]

end FuelProject

section FuelAll

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

theorem preSteps_fuel (n m : Nat) (Γ : XSystem S α ι) : preSteps n Γ = preSteps m Γ := by
  rw [preSteps, preSteps, stepProject_fuel n m]

theorem context₂At_fuel (n m : Nat) (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) (ctx' : Term S (Hole S α) τ₀) (cs : List (HoleRule S α ι)) :
    context₂At n Γ₁ Γ₂ d ctx' cs = context₂At m Γ₁ Γ₂ d ctx' cs := by
  unfold context₂At
  rw [unifyT_fuel n m]

theorem stepContext₂_fuel (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    stepContext₂ n R₀ Γ = stepContext₂ m R₀ Γ := by
  simp only [stepContext₂, context₂At_fuel n m]

theorem context₁At_fuel (n m : Nat) (R₀ : RuleList S α) (Γ₁ Γ₂ : XSystem S α ι) {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) (r : Term S α τ₀) (cs : List (HoleRule S α ι)) :
    context₁At n R₀ Γ₁ Γ₂ d r cs = context₁At m R₀ Γ₁ Γ₂ d r cs := by
  unfold context₁At
  rw [unifyT_fuel n m]

theorem stepContext₁_fuel (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    stepContext₁ n R₀ Γ = stepContext₁ m R₀ Γ := by
  simp only [stepContext₁, context₁At_fuel n m]

theorem context₁AtData_fuel (n m : Nat) (R₀ : RuleList S α) (Γ₁ Γ₂ : XSystem S α ι)
    {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) (r : Term S α τ₀)
    (cs : List (HoleRule S α ι)) :
    context₁AtData n R₀ Γ₁ Γ₂ d r cs = context₁AtData m R₀ Γ₁ Γ₂ d r cs := by
  unfold context₁AtData
  rw [unifyT_fuel n m]

theorem stepContext₁Data_fuel (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    stepContext₁Data n R₀ Γ = stepContext₁Data m R₀ Γ := by
  simp only [stepContext₁Data, context₁AtData_fuel n m]

theorem mainSteps_fuel (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    mainSteps n R₀ Γ = mainSteps m R₀ Γ := by
  rw [mainSteps, mainSteps, stepConstrain_fuel n m, stepNarrow_fuel n m, stepContext₁_fuel n m,
    stepContext₂_fuel n m]

theorem mainSteps₄_fuel (n m : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) :
    mainSteps₄ n R₀ Γ = mainSteps₄ m R₀ Γ := by
  rw [mainSteps₄, mainSteps₄, stepConstrain_fuel n m, stepNarrow_fuel n m, stepContext₂_fuel n m]

/-- **A covered step is covered at every fuel**, in both forms. -/
theorem mainCovered₄_fuel {n m : Nat} {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : MainCovered₄ n R₀ Γ Θ) : MainCovered₄ m R₀ Γ Θ := by
  intro V hV Γ' hren
  obtain ⟨Θ', hΘ', hΘ⟩ := h V hV Γ' hren
  exact ⟨Θ', by rw [← mainSteps₄_fuel n m]; exact hΘ', hΘ⟩

theorem mainCovered₁_fuel {n m : Nat} {R₀ : RuleList S α} {k : ℕ} {Γ Θ : XSystem S α ι}
    (h : MainCovered₁ n R₀ k Γ Θ) : MainCovered₁ m R₀ k Γ Θ := by
  intro V hV Γ' hren
  obtain ⟨c₁, it, Θ', hΘ', hk, hΘ⟩ := h V hV Γ' hren
  exact ⟨c₁, it, Θ', by rw [← stepContext₁Data_fuel n m]; exact hΘ', hk, hΘ⟩

theorem preCovered_fuel {n m : Nat} {Γ Δ : XSystem S α ι} (h : PreCovered n Γ Δ) :
    PreCovered m Γ Δ := by
  intro V hV Γ' hren
  obtain ⟨Δ', hΔ', hΔ⟩ := h V hV Γ' hren
  exact ⟨Δ', by rw [← preSteps_fuel n m]; exact hΔ', hΔ⟩

theorem xPreEnum_fuel {n m : Nat} {Γ Λ : XSystem S α ι} (h : XPreEnum n Γ Λ) :
    XPreEnum m Γ Λ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep hcov ih => exact ih.tail hstep (preCovered_fuel hcov)

/-- **And so is a derivation the enumerators make**: found at one fuel, it is one at every fuel. -/
theorem xStdEnum_fuel {E : Rules S α} {n m : Nat} {R₀ : RuleList S α} {Γ Λ : XSystem S α ι}
    (h : XStdEnum E n R₀ Γ Λ) : XStdEnum E m R₀ Γ Λ := by
  induction h with
  | start hdisc => exact .start hdisc
  | phase _ hopen hstep hcov hrun hres hdisc ih =>
    exact .phase ih hopen hstep (mainCovered₄_fuel hcov) (xPreEnum_fuel hrun) hres hdisc
  | phaseCtx₁ _ hopen hstep hcov hrun hres hdisc ih =>
    exact .phaseCtx₁ ih hopen hstep (mainCovered₁_fuel hcov) (xPreEnum_fuel hrun) hres hdisc

end FuelAll

end Fuel

/-! ## The variables a derivation keeps -/

section SoDomStd

/-- **The variables every rule keeps**: the parameters and the second-order domain. A set of them
fixed by a renaming at a derivation's start is fixed by the renamings its coverings compose, which
is what lets equations of an earlier system be read at a later one. -/
def _root_.Procedure.xKeep (Γ : XSystem S α ι) : Set (Sigma α) := xPars Γ ∪ xSoDom Γ

theorem _root_.Procedure.xSoDom_subset_xKeep (Γ : XSystem S α ι) : xSoDom Γ ⊆ xKeep Γ :=
  Set.subset_union_right

variable [DecidableEq (Sigma α)]

theorem _root_.Procedure.xKeep_subset_xVars (Γ : XSystem S α ι) : xKeep Γ ⊆ xVars Γ := by
  rintro p (hp | hp)
  · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hp))
  · exact xSoDom_subset_xVars Γ hp

variable [Kinds S]

/-- **The domain grows along a standard derivation** (`xSoDom_mono_of_xMainStep` and the two
runs'). -/
theorem _root_.Procedure.xSoDom_mono_of_xStdStar {R : Rules S α} {Γ Λ : XSystem S α ι}
    (h : XStdStar R Γ Λ) : xSoDom Γ ⊆ xSoDom Λ := by
  induction h with
  | start hdisc => exact xSoDom_mono_of_xDiscardStar hdisc
  | phase _ _ hstep hrun _ hdisc ih =>
    exact ih.trans ((xSoDom_mono_of_xMainStep hstep).trans
      ((xSoDom_mono_of_xPreStar hrun).trans (xSoDom_mono_of_xDiscardStar hdisc)))

/-- **A parameter is never lost**: no rule removes a `pub` item, and the substitutions leave it
alone. -/
theorem _root_.Procedure.xPars_mono_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) :
    xPars Γ ⊆ xPars Δ := by
  rintro ⟨τ, w⟩ hp
  rw [mem_xPars_iff] at hp ⊢
  cases h with
  | coalesce =>
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp
    exact List.mem_map.mpr ⟨XItem.pub w, by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or]; tauto, rfl⟩
  | imitate =>
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp
    exact List.mem_map.mpr ⟨XItem.pub w, by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or]; tauto, rfl⟩
  | project =>
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨XItem.pub w, by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or]; tauto, rfl⟩, rfl⟩)

theorem _root_.Procedure.xPars_mono_of_xPreStar {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    xPars Γ ⊆ xPars Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact ih.trans (xPars_mono_of_xStep hstep)

theorem _root_.Procedure.xPars_mono_of_xDiscardStep {Γ Δ : XSystem S α ι}
    (h : XDiscardStep Γ Δ) : xPars Γ ⊆ xPars Δ := by
  rintro ⟨τ, w⟩ hp
  rw [mem_xPars_iff] at hp ⊢
  cases h with
  | mk =>
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp ⊢
    exact hp

theorem _root_.Procedure.xPars_mono_of_xDiscardStar {Γ Δ : XSystem S α ι}
    (h : XDiscardStar Γ Δ) : xPars Γ ⊆ xPars Δ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact ih.trans (xPars_mono_of_xDiscardStep hstep)

theorem _root_.Procedure.xPars_mono_of_xMainStep {R : Rules S α} {Γ Δ : XSystem S α ι}
    (h : XMainStep R Γ Δ) : xPars Γ ⊆ xPars Δ := by
  rintro ⟨τ, w⟩ hp
  cases h with
  | narrowing _ _ _ _ hnar =>
    simp only [xPars_append, xPars_substFo, xPars_forall₂ hnar]
    exact Or.inl (Or.inl hp)
  | constrain =>
    rw [mem_xPars_iff] at hp ⊢
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp
    exact List.mem_append_left _ (List.mem_map.mpr ⟨XItem.pub w, by
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or]; tauto, rfl⟩)
  | context₁ =>
    simp only [xPars_append, xPars_substFo, Set.mem_union] at hp ⊢
    tauto
  | context₂ =>
    simp only [xPars_append, xPars_substFo, Set.mem_union] at hp ⊢
    tauto
  | relate =>
    rw [xPars_append]
    exact Or.inl hp
  | discard =>
    rw [mem_xPars_iff] at hp ⊢
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp ⊢
    exact hp

theorem _root_.Procedure.xPars_mono_of_xStdStar {R : Rules S α} {Γ Λ : XSystem S α ι}
    (h : XStdStar R Γ Λ) : xPars Γ ⊆ xPars Λ := by
  induction h with
  | start hdisc => exact xPars_mono_of_xDiscardStar hdisc
  | phase _ _ hstep hrun _ hdisc ih =>
    exact ih.trans ((xPars_mono_of_xMainStep hstep).trans
      ((xPars_mono_of_xPreStar hrun).trans (xPars_mono_of_xDiscardStar hdisc)))

theorem _root_.Procedure.xKeep_mono_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) :
    xKeep Γ ⊆ xKeep Δ :=
  Set.union_subset_union (xPars_mono_of_xStep h) (xSoDom_mono_of_xStep h)

theorem _root_.Procedure.xKeep_mono_of_xPreStar {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    xKeep Γ ⊆ xKeep Δ :=
  Set.union_subset_union (xPars_mono_of_xPreStar h) (xSoDom_mono_of_xPreStar h)

theorem _root_.Procedure.xKeep_mono_of_xDiscardStar {Γ Δ : XSystem S α ι}
    (h : XDiscardStar Γ Δ) : xKeep Γ ⊆ xKeep Δ :=
  Set.union_subset_union (xPars_mono_of_xDiscardStar h) (xSoDom_mono_of_xDiscardStar h)

theorem _root_.Procedure.xKeep_mono_of_xMainStep {R : Rules S α} {Γ Δ : XSystem S α ι}
    (h : XMainStep R Γ Δ) : xKeep Γ ⊆ xKeep Δ :=
  Set.union_subset_union (xPars_mono_of_xMainStep h) (xSoDom_mono_of_xMainStep h)

theorem _root_.Procedure.xKeep_mono_of_xStdStar {R : Rules S α} {Γ Λ : XSystem S α ι}
    (h : XStdStar R Γ Λ) : xKeep Γ ⊆ xKeep Λ :=
  Set.union_subset_union (xPars_mono_of_xStdStar h) (xSoDom_mono_of_xStdStar h)

end SoDomStd

/-! ## The pre-resolution run to saturation, reached -/

section PreSatMem

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **A pre-resolution run the enumerators make reaches, at any renaming of its start, a renaming of
its end** — the run step by step (`preReach_complete`'s argument). The renaming fixes any set of
second-order variables the start has introduced, which every step keeps (`xSoDom_mono_of_xStep`). -/
theorem exists_preReach_of_xPreEnum {fuel : Nat} {Θ Λ : XSystem S α ι}
    (h : XPreEnum fuel Θ Λ) {V : Set (Sigma α)} (hV : V ⊆ xKeep Θ) :
    ∀ {Θ' : XSystem S α ι}, XRenEq V Θ Θ' →
      ∃ Λ' : XSystem S α ι, Relation.ReflTransGen (fun a b => b ∈ preSteps fuel a) Θ' Λ' ∧
        XRenEq V Λ Λ' := by
  induction h with
  | refl => exact fun hren => ⟨_, Relation.ReflTransGen.refl, hren⟩
  | tail hrun _ hcov ih =>
    intro Θ' hren
    obtain ⟨Δ', hreach, hΔ⟩ := ih hren
    obtain ⟨Λ', hΛ', hΛ⟩ := hcov V
      (hV.trans ((xKeep_mono_of_xPreStar hrun.toPreStar).trans (xKeep_subset_xVars _))) Δ' hΔ
    exact ⟨Λ', hreach.tail hΛ', hΛ⟩

variable [Nonempty ι] [Subsingleton ι]

theorem self_mem_preSat {fuel : Nat} {Θ : XSystem S α ι} (h : preResolvedTest Θ = true) :
    Θ ∈ preSat fuel Θ := by
  rw [preSat]
  refine List.mem_append_left _ ?_
  split
  case isTrue => exact List.mem_singleton_self Θ
  case isFalse hn => exact absurd h hn

theorem mem_preSat_of_step {fuel : Nat} {Θ Δ Λ : XSystem S α ι} (hΔ : Δ ∈ preSteps fuel Θ)
    (h : Λ ∈ preSat fuel Δ) : Λ ∈ preSat fuel Θ := by
  rw [preSat]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨Δ, hΔ⟩, List.mem_attach _ _, h⟩)

theorem mem_preSat_of_reach {fuel : Nat} {Θ Λ : XSystem S α ι}
    (h : Relation.ReflTransGen (fun a b => b ∈ preSteps fuel a) Θ Λ)
    (hres : preResolvedTest Λ = true) : Λ ∈ preSat fuel Θ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact self_mem_preSat hres
  | head hstep _ ih => exact mem_preSat_of_step hstep ih

/-- **The pre-resolved end of an enumerated pre-run is reached by `preSat`**, at any renaming of
the run's start, up to a renaming. -/
theorem preSat_complete {fuel : Nat} {Θ Λ : XSystem S α ι} (h : XPreEnum fuel Θ Λ)
    (hres : XPreResolved Λ) {V : Set (Sigma α)} (hV : V ⊆ xKeep Θ) {Θ' : XSystem S α ι}
    (hren : XRenEq V Θ Θ') : ∃ Λ' ∈ preSat fuel Θ', XRenEq V Λ Λ' := by
  obtain ⟨Λ', hreach, hΛ⟩ := exists_preReach_of_xPreEnum h hV hren
  refine ⟨Λ', mem_preSat_of_reach hreach ?_, hΛ⟩
  obtain ⟨ρ, σ, hinv, -, rfl⟩ := hΛ
  exact test_of_preResolved (xPreResolved_ren hinv.injective hres)

end PreSatMem

section RenSub

/-- **Subsumption, from a renaming of a system with fewer normality conditions**: the renaming is
undone and what is left is `XSubN`. -/
theorem xSubsumes_of_renEq_subN {A B C : XSystem S α ι} (hren : XRenEq ∅ A B)
    (hsub : XSubN A C) : XSubsumes B C := by
  obtain ⟨ρ, σ, hinv, -, rfl⟩ := hren
  exact xSubsumes_iff_subN.mpr ⟨σ, ρ, hinv.symm, by rw [xRen_xRen hinv.left]; exact hsub⟩

end RenSub

/-! ## Literal chains -/

section Lit

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]

/-- **A derivation of `n` phases the enumerators make**, read front to back from a system a phase
starts at: the main step is a member of `mainSteps₄`, or a `Context-1` step listed with its data,
the pre-run's end a member of `preSat`, the `Discard` run's end a member of `discardAll` — of
`policyAll` at the step's cut after a `Context-1` step — and the rest a chain from there. -/
inductive Lit (E : RuleList S α) (fuel : Nat) (R₀ : RuleList S α) :
    Nat → XSystem S α ι → XSystem S α ι → Prop
  | /-- No phase. -/
    zero (Γ : XSystem S α ι) : Lit E fuel R₀ 0 Γ Γ
  | /-- One phase of one of the four rules that add no environment rule, at a system a phase is due
    at, then the rest. -/
    phase {n : Nat} {Γ Θ Δ Δ' Λ : XSystem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ) (hΘ : Θ ∈ mainSteps₄ fuel R₀ Γ)
      (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ discardAll Δ) (hrest : Lit E fuel R₀ n Δ' Λ) :
      Lit E fuel R₀ (n + 1) Γ Λ
  | /-- One `Context-1` phase, its `Discard` run respecting clause (3) at the step's cut, then
    the rest. -/
    phase₁ {n : Nat} {Γ c₁ Θ Δ Δ' Λ : XSystem S α ι} {it : XItem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ)
      (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Γ) (hΔ : Δ ∈ preSat fuel Θ)
      (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ) (hrest : Lit E fuel R₀ n Δ' Λ) :
      Lit E fuel R₀ (n + 1) Γ Λ

/-- One more phase at the end, of one of the four rules. -/
theorem Lit.snoc {E : RuleList S α} {fuel : Nat} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ Θ Δ Δ' : XSystem S α ι}, Lit E fuel R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → Θ ∈ mainSteps₄ fuel R₀ Δ₀ →
      Δ ∈ preSat fuel Θ → Δ' ∈ discardAll Δ → Lit E fuel R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')

/-- And of `Context-1`. -/
theorem Lit.snoc₁ {E : RuleList S α} {fuel : Nat} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ c₁ Θ Δ Δ' : XSystem S α ι} {it : XItem S α ι}, Lit E fuel R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Δ₀ →
      Δ ∈ preSat fuel Θ → Δ' ∈ policyAll (xFrameList c₁).length Δ → Lit E fuel R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase₁ ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')

/-- **An enumerated derivation is a literal chain from an end of the opening `Discard` run**, at
any renaming of its start, up to a renaming of its end: each covering supplies the enumerator's own
step at the renamed system — for `Context-1`, with its cut — and the runs follow (`preSat_complete`,
`discardAll_complete`, `policyAll_complete` with the run renamed by `xPolicyRun_ren`). The renaming
of the end fixes any set of second-order variables the start has introduced (`xSoDom`), which no
rule loses — so the input's own variables, and a solution read at them, travel to the literal
chain's end unchanged. -/
theorem exists_lit_of_xStdEnum {E : RuleList S α} {fuel : Nat} {R₀ : RuleList S α}
    {Γ₀ Λ : XSystem S α ι} (h : XStdEnum E.toRules fuel R₀ Γ₀ Λ) {V : Set (Sigma α)}
    (hV : V ⊆ xKeep Γ₀) :
    ∀ {Γ₀' : XSystem S α ι}, XRenEq V Γ₀ Γ₀' →
      ∃ Γ₁ ∈ discardAll Γ₀', ∃ (n : Nat) (Λ' : XSystem S α ι),
        Lit E fuel R₀ n Γ₁ Λ' ∧ XRenEq V Λ Λ' := by
  induction h with
  | start hdisc =>
    intro Γ₀' hren
    obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
    exact ⟨_, discardAll_complete (xDiscardStar_ren hinv hdisc), 0, _, .zero _,
      xRenEq_xRen_of_fix hinv hfix _⟩
  | phase hstd hopen _ hcov hrun hres hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨Θ', hΘ', hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := preSat_complete hrun hres
      (hVΔ.trans (xKeep_mono_of_xMainStep (by assumption))) hΘ
    have hopen' := hopen.of_subsumes
      (xSubsumes_of_renEq_subN (hΔ.mono (Set.empty_subset _)) (XSubN.refl _))
    obtain ⟨ρ₁, σ₁, hinv₁, hfix₁, rfl⟩ := hΛ₁
    exact ⟨Γ₁, hΓ₁, n + 1, _,
      hlit.snoc hopen' hΘ' hΛ₁' (discardAll_complete (xDiscardStar_ren hinv₁ hdisc)),
      xRenEq_xRen_of_fix hinv₁ hfix₁ _⟩
  | phaseCtx₁ hstd hopen _ hcov hrun hres hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨c₁, it, Θ', hΘ', hk, hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := preSat_complete hrun hres
      (hVΔ.trans (xKeep_mono_of_xMainStep (by assumption))) hΘ
    have hopen' := hopen.of_subsumes
      (xSubsumes_of_renEq_subN (hΔ.mono (Set.empty_subset _)) (XSubN.refl _))
    obtain ⟨ρ₁, σ₁, hinv₁, hfix₁, rfl⟩ := hΛ₁
    refine ⟨Γ₁, hΓ₁, n + 1, _, hlit.snoc₁ hopen' hΘ' hΛ₁' ?_, xRenEq_xRen_of_fix hinv₁ hfix₁ _⟩
    rw [hk]
    exact policyAll_complete (xPolicyRun_ren hinv₁ hdisc)

end Lit

/-! ## The equations a replay tracks

A replay drops items: the poorer twin of a step's target has the poorer source's items where the
richer had the richer source's. The equations it drops are not lost to the account the inclusion
verdict keeps (`PLAN-TOOL.md`, layer 7, fact 3): every equation of the richer target is either an
equation of the poorer twin or the image, under the records the step added, of an equation the
richer *source* had and the poorer had not — and under an assignment that absorbs those records
(`XAbsorbs`), the image and the original substitute to the same item. Composed along a chain
(`XEqnTrack.trans`, with `xAbsorbs_of_xMainStep` and the runs' to carry the absorption back), that
reads every equation of the richer chain's end as one of the poorer end's or as one of the richer
start's extras — the **pending equations** the search carries from a pruned phase. -/

section EqnTrack

/-- **Every equation of `Θ` is one of `Θ'`, or reads — under an assignment absorbing `Θ`'s
records — as an equation of `Δ` that `Γ` has not.** `Θ'` and `Θ` are the poorer and richer
targets, `Γ` and `Δ` the poorer and richer sources. -/
def XEqnTrack (Γ Δ Θ' Θ : XSystem S α ι) : Prop :=
  ∀ rc : Subst S α α, XAbsorbs rc Θ → ∀ e ∈ Θ, XItem.IsEqn e →
    e ∈ Θ' ∨ ∃ e₀ ∈ Δ, XItem.IsEqn e₀ ∧ e₀ ∉ Γ ∧ XItem.substSo rc e = XItem.substSo rc e₀

theorem XEqnTrack.refl (Γ Δ : XSystem S α ι) : XEqnTrack Γ Δ Γ Δ := fun _ _ e he heqn => by
  by_cases h : e ∈ Γ
  · exact Or.inl h
  · exact Or.inr ⟨e, he, heqn, h, rfl⟩

/-- **Composition**, the absorption carried back across the middle pair. -/
theorem XEqnTrack.trans {G D T' T U' U : XSystem S α ι} (h₁ : XEqnTrack G D T' T)
    (h₂ : XEqnTrack T' T U' U) (habs : ∀ rc : Subst S α α, XAbsorbs rc U → XAbsorbs rc T) :
    XEqnTrack G D U' U := by
  intro rc hrc e he heqn
  rcases h₂ rc hrc e he heqn with h | ⟨e₁, he₁, heqn₁, hne₁, heq₁⟩
  · exact Or.inl h
  · rcases h₁ rc (habs rc hrc) e₁ he₁ heqn₁ with h | ⟨e₀, he₀, heqn₀, hne₀, heq₀⟩
    · exact absurd h hne₁
    · exact Or.inr ⟨e₀, he₀, heqn₀, hne₀, heq₁.trans heq₀⟩

theorem XItem.IsEqn.of_substFo {μ : Subst S α α} {e : XItem S α ι}
    (h : XItem.IsEqn (XItem.substFo μ e)) : XItem.IsEqn e := by
  cases e <;> simp_all [XItem.substFo, XItem.IsEqn]

theorem XItem.IsEqn.of_substSo {ρ : Subst S α α} {e : XItem S α ι}
    (h : XItem.IsEqn (XItem.substSo ρ e)) : XItem.IsEqn e := by
  cases e <;> simp_all [XItem.substSo, XItem.IsEqn]

theorem XItem.IsEqn.substSo {ρ : Subst S α α} {e : XItem S α ι} (h : XItem.IsEqn e) :
    XItem.IsEqn (XItem.substSo ρ e) := by
  obtain ⟨Zs, υ, A, B, rfl⟩ := h.exists
  trivial

/-- A first-order substitution leaves an equation alone. -/
theorem XItem.substFo_of_isEqn {μ : Subst S α α} {e : XItem S α ι} (h : XItem.IsEqn e) :
    XItem.substFo μ e = e := by
  obtain ⟨Zs, υ, A, B, rfl⟩ := h.exists
  rfl

section NarrowItem

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

theorem XItem.IsEqn.of_narrowItem {ρ : ElemRepl S α} {e : XItem S α ι}
    (h : XItem.IsEqn (narrowItem ρ e)) : XItem.IsEqn e := by
  cases e <;> simp_all [narrowItem, XItem.IsEqn]

/-- And so does the replacement. -/
theorem narrowItem_of_isEqn {ρ : ElemRepl S α} {e : XItem S α ι} (h : XItem.IsEqn e) :
    narrowItem ρ e = e := by
  obtain ⟨Zs, υ, A, B, rfl⟩ := h.exists
  rfl

end NarrowItem

/-- **The tracking at a pair of mapped systems**: the two targets are the two sources' lists under
one map `f`, with the same tail `E`; an equation of the richer list is either one of the poorer
list or one of the richer source, `f` acts on equations as a substitution the assignment
absorbs, and the poorer source's equations are in its list. -/
theorem xEqnTrack_of_map_append {f : XItem S α ι → XItem S α ι} {L L' E Γ Δ : XSystem S α ι}
    (hLΔ : ∀ e ∈ L', XItem.IsEqn e → e ∈ L ∨ e ∈ Δ)
    (hΓL : ∀ e ∈ Γ, XItem.IsEqn e → e ∈ L)
    (hfeqn : ∀ e : XItem S α ι, XItem.IsEqn (f e) → XItem.IsEqn e)
    (hfe : ∀ rc : Subst S α α, XAbsorbs rc (L'.map f ++ E) → ∀ e ∈ L', XItem.IsEqn e →
      XItem.substSo rc (f e) = XItem.substSo rc e) :
    XEqnTrack Γ Δ (L.map f ++ E) (L'.map f ++ E) := by
  intro rc hrc e he heqn
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
    have heqn₁ := hfeqn e₁ heqn
    by_cases hL : e₁ ∈ L
    · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨e₁, hL, rfl⟩))
    · rcases hLΔ e₁ he₁ heqn₁ with h | h
      · exact absurd h hL
      · exact Or.inr ⟨e₁, h, heqn₁, fun hc => hL (hΓL e₁ hc heqn₁), hfe rc hrc e₁ he₁ heqn₁⟩
  · exact Or.inl (List.mem_append_right _ he)

/-- The same with no tail. -/
theorem xEqnTrack_of_map {f : XItem S α ι → XItem S α ι} {L L' Γ Δ : XSystem S α ι}
    (hLΔ : ∀ e ∈ L', XItem.IsEqn e → e ∈ L ∨ e ∈ Δ)
    (hΓL : ∀ e ∈ Γ, XItem.IsEqn e → e ∈ L)
    (hfeqn : ∀ e : XItem S α ι, XItem.IsEqn (f e) → XItem.IsEqn e)
    (hfe : ∀ rc : Subst S α α, XAbsorbs rc (L'.map f) → ∀ e ∈ L', XItem.IsEqn e →
      XItem.substSo rc (f e) = XItem.substSo rc e) :
    XEqnTrack Γ Δ (L.map f) (L'.map f) := by
  have h := xEqnTrack_of_map_append (E := []) hLΔ hΓL hfeqn
    (fun rc hrc => hfe rc (by rwa [List.append_nil] at hrc))
  rwa [List.append_nil, List.append_nil] at h

/-- **`Γ'` replays `Γ` through `ρ`**: an invertible renaming fixing `V`, under which `Γ'` is `Γ`
with slack dropped — `XSubsumesV` with its witness exposed, so that the equations tracked can be
read at it. -/
structure XRepl (V : Set (Sigma α)) (ρ σ : Ren S α) (Γ' Γ : XSystem S α ι) : Prop where
  inv : RenInv ρ σ
  fix : ∀ p ∈ V, ρ p.1 p.2 = p.2
  sub : XSubN (xRen ρ Γ') Γ

theorem XRepl.toSubsumesV {V : Set (Sigma α)} {ρ σ : Ren S α} {Γ' Γ : XSystem S α ι}
    (h : XRepl V ρ σ Γ' Γ) : XSubsumesV V Γ' Γ := ⟨ρ, σ, h.inv, h.fix, h.sub⟩

theorem exists_xRepl_of_subsumesV {V : Set (Sigma α)} {Γ' Γ : XSystem S α ι}
    (h : XSubsumesV V Γ' Γ) : ∃ ρ σ : Ren S α, XRepl V ρ σ Γ' Γ :=
  let ⟨ρ, σ, hinv, hfix, hsub⟩ := h
  ⟨ρ, σ, hinv, hfix, hsub⟩

theorem xRepl_of_subN {V : Set (Sigma α)} {Γ' Γ : XSystem S α ι} (h : XSubN Γ' Γ) :
    XRepl V (fun _ x => x) (fun _ x => x) Γ' Γ :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl, by rw [xRen_id]; exact h⟩

end EqnTrack

/-! ## Replaying a literal step at a system with fewer normality conditions

The stopping condition prunes a pre-resolved system the phase's source subsumes. What makes the
pruning complete is that whatever the enumerators list from the pruned system they list from the
source as well, up to a renaming and up to subsumption: each rule's step at the richer system is a
step at the poorer one (`Procedure/Replay.lean` proves it of the relations), and the poorer step is
one the enumerator *covers* — the covering theorems of `Compute/Complete.lean`, read at the
enumerator's own data transported along the subsumption. The renaming is then taken out by the
covering's quantifier.
-/

section Transport

/-- **A cons-split of the richer system transported to the poorer one**: the two halves agree with
the richer halves away from the slack, and together they sit inside them. -/
theorem _root_.Procedure.XSubN.split_cons {Γ Δ Δ₁ Δ₂ : XSystem S α ι} {it : XItem S α ι}
    (h : XSubN Γ Δ) (heq : Δ = Δ₁ ++ it :: Δ₂) (hit : XItem.isSlack it = false) :
    ∃ A B : XSystem S α ι, Γ = A ++ it :: B ∧ xDropSlack A = xDropSlack Δ₁ ∧
      xDropSlack B = xDropSlack Δ₂ ∧ XSubN (A ++ B) (Δ₁ ++ Δ₂) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Δ₁) (B' := Δ₂) (it := it) (by rw [h.1, heq]) hit
  refine ⟨A, B, hdec, hA, hB, ⟨by rw [xDropSlack_append, xDropSlack_append, hA, hB],
    fun jt hjt hnjt => ?_⟩⟩
  have hΓ : jt ∈ Γ := by
    rw [hdec]
    simp only [List.mem_append, List.mem_cons] at hjt ⊢
    tauto
  have hΔ := h.2 jt hΓ hnjt
  rw [heq] at hΔ
  simp only [List.mem_append, List.mem_cons] at hΔ ⊢
  rcases hΔ with hc | rfl | hc
  · exact Or.inl hc
  · simp [hit] at hnjt
  · exact Or.inr hc

/-- **An append-split transported**, the same without an item in the middle. -/
theorem _root_.Procedure.XSubN.split_append {Γ Δ Δ₁ Δ₂ : XSystem S α ι} (h : XSubN Γ Δ)
    (heq : Δ = Δ₁ ++ Δ₂) :
    ∃ A B : XSystem S α ι, Γ = A ++ B ∧ xDropSlack A = xDropSlack Δ₁ ∧
      xDropSlack B = xDropSlack Δ₂ ∧ (∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ Δ₁ ++ Δ₂) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_append_of_dropSlack (A' := Δ₁) (B' := Δ₂) (by rw [h.1, heq])
  exact ⟨A, B, hdec, hA, hB, fun jt hjt hnjt => heq ▸ h.2 jt (hdec ▸ hjt) hnjt⟩

/-- The same list appended on both sides. -/
theorem _root_.Procedure.XSubN.append_right {A B : XSystem S α ι} (h : XSubN A B)
    (L : XSystem S α ι) : XSubN (A ++ L) (B ++ L) :=
  ⟨by rw [xDropSlack_append, xDropSlack_append, h.1], fun jt hjt hnjt => by
    rcases List.mem_append.mp hjt with hc | hc
    · exact List.mem_append_left _ (h.2 jt hc hnjt)
    · exact List.mem_append_right _ hc⟩

/-- **A block inserted at a transported split** keeps the relation. -/
theorem _root_.Procedure.XSubN.append_mid {A B C D : XSystem S α ι}
    (hA : xDropSlack A = xDropSlack C) (hB : xDropSlack B = xDropSlack D)
    (hs : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ C ++ D) (M : XSystem S α ι) :
    XSubN (A ++ M ++ B) (C ++ M ++ D) := by
  refine ⟨by simp only [xDropSlack_append, hA, hB], fun jt hjt hnjt => ?_⟩
  simp only [List.mem_append] at hjt ⊢
  rcases hjt with (hc | hc) | hc
  · rcases List.mem_append.mp (hs jt (List.mem_append_left _ hc) hnjt) with hd | hd
    · exact Or.inl (Or.inl hd)
    · exact Or.inr hd
  · exact Or.inl (Or.inr hc)
  · rcases List.mem_append.mp (hs jt (List.mem_append_right _ hc) hnjt) with hd | hd
    · exact Or.inl (Or.inl hd)
    · exact Or.inr hd

/-- And an item inserted there. -/
theorem _root_.Procedure.XSubN.cons_mid {A B C D : XSystem S α ι}
    (hA : xDropSlack A = xDropSlack C) (hB : xDropSlack B = xDropSlack D)
    (hs : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ C ++ D) (it : XItem S α ι) :
    XSubN (A ++ it :: B) (C ++ it :: D) := by
  have h := XSubN.append_mid hA hB hs [it]
  simpa only [List.append_assoc, List.singleton_append] using h

/-- And a block followed by an item. -/
theorem _root_.Procedure.XSubN.block_mid {A B C D : XSystem S α ι}
    (hA : xDropSlack A = xDropSlack C) (hB : xDropSlack B = xDropSlack D)
    (hs : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ C ++ D) (M : XSystem S α ι)
    (it : XItem S α ι) : XSubN (A ++ M ++ it :: B) (C ++ M ++ it :: D) := by
  have h := XSubN.append_mid hA hB hs (M ++ [it])
  simpa only [List.append_assoc, List.singleton_append] using h

/-- **A non-slack item of the richer system is in the poorer one.** -/
theorem _root_.Procedure.XSubN.mem_of_not_slack {Γ Δ : XSystem S α ι} (h : XSubN Γ Δ)
    {it : XItem S α ι} (hit : it ∈ Δ) (hn : XItem.isSlack it = false) : it ∈ Γ := by
  have hmem : it ∈ xDropSlack Δ := mem_xDropSlack_iff.mpr ⟨hit, hn⟩
  rw [← h.1] at hmem
  exact (mem_xDropSlack_iff.mp hmem).1

/-- **Subsumption survives a renaming of the subsuming side.** -/
theorem xSubsumes_of_renEq {A B C : XSystem S α ι} (hren : XRenEq ∅ A B) (h : XSubsumes A C) :
    XSubsumes B C := by
  obtain ⟨ρ, σ, hinv, -, rfl⟩ := hren
  obtain ⟨ρ', σ', hinv', hsub⟩ := xSubsumes_iff_subN.mp h
  refine xSubsumes_iff_subN.mpr ⟨fun τ x => ρ' τ (σ τ x), fun τ x => ρ τ (σ' τ x),
    ⟨fun τ x => ?_, fun τ x => ?_⟩, ?_⟩
  · simp only [hinv'.left, hinv.right]
  · simp only [hinv.left, hinv'.right]
  · have hcomp := xRen_comp σ ρ' (xRen ρ A)
    rw [← hcomp, xRen_xRen hinv.left]
    exact hsub

end Transport

/-! ### `Discard`

The one rule enumerated on the nose, so its replay needs no covering: the relation's own replay
(`xMainStep_discard_subN`'s construction) read as a `Discard` step, and the renaming carried by
`xDiscardStep_ren`. -/

section DiscardReplay

/-- **The tracking at a `Discard` step and its twin**: the rule removed is no equation, and the
equation recorded is the same on both sides. -/
theorem xEqnTrack_discard {A B Δ₁ Δ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} :
    XEqnTrack (A ++ XItem.know M t :: B) (Δ₁ ++ XItem.know M t :: Δ₂)
      (A ++ XItem.eqn [] N M :: B) (Δ₁ ++ XItem.eqn [] N M :: Δ₂) := by
  intro rc _ e he heqn
  simp only [List.mem_append, List.mem_cons] at he
  have hcase : e ∈ Δ₁ ∨ e ∈ Δ₂ → e ∈ A ++ XItem.eqn [] N M :: B ∨
      ∃ e₀ ∈ Δ₁ ++ XItem.know M t :: Δ₂, XItem.IsEqn e₀ ∧ e₀ ∉ A ++ XItem.know M t :: B ∧
        XItem.substSo rc e = XItem.substSo rc e₀ := by
    intro he
    by_cases hΓ : e ∈ A ++ XItem.know M t :: B
    · simp only [List.mem_append, List.mem_cons] at hΓ
      rcases hΓ with hΓ | rfl | hΓ
      · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
      · exact (heqn : False).elim
      · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr ⟨e, by simp only [List.mem_append, List.mem_cons]; tauto, heqn, hΓ, rfl⟩
  rcases he with he | rfl | he
  · exact hcase (Or.inl he)
  · exact Or.inl (by simp only [List.mem_append, List.mem_cons]; tauto)
  · exact hcase (Or.inr he)

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **`Discard` replays as a `Discard` step.** -/
theorem xDiscardStep_subN {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ) (hstep : XDiscardStep Δ Θ) :
    ∃ Θ' : XSystem S α ι, XDiscardStep Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  cases hstep with
  | @mk Δ₁ Δ₂ τ M N t hded hN hprec =>
    obtain ⟨A, B, hdec, hA, hB, hsub⟩ := h.split_cons rfl rfl
    subst hdec
    have hdΓ : xDropSlack (A ++ XItem.know M t :: B)
        = xDropSlack (Δ₁ ++ XItem.know M t :: Δ₂) := h.1
    have hfacts : xFactsSyn (A ++ B) = xFactsSyn (Δ₁ ++ Δ₂) :=
      xFactsC_congr hsub.1 Term.idSubst (dsubstVars S α ι)
    exact ⟨A ++ XItem.eqn [] N M :: B, XDiscardStep.mk (by rw [hfacts]; exact hded)
      (xRecipeOpen_congr hA.symm hN) (xPrec_congr hdΓ.symm hprec),
      XSubN.cons_mid hA hB hsub.2 _, xEqnTrack_discard⟩

variable [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op] [DecidableEq S.Srt] [Inhabited ι]
  [Fintype ι] [Subsingleton ι]

/-- **And the enumerator's `Discard` steps replay under subsumption**, the renaming's fixed set
kept. -/
theorem stepDiscard_repl {V : Set (Sigma α)} {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι}
    (h : XRepl V ρ σ Γ Δ) (hΘ : Θ ∈ stepDiscard Δ) :
    ∃ Θ' ∈ stepDiscard Γ, XRepl V ρ σ Θ' Θ ∧ XEqnTrack (xRen ρ Γ) Δ (xRen ρ Θ') Θ := by
  obtain ⟨Θ'', hstep, hsub', htrack⟩ := xDiscardStep_subN h.sub (stepDiscard_discardStep hΘ)
  have hstep' := xDiscardStep_ren h.inv.symm hstep
  rw [xRen_xRen h.inv.left] at hstep'
  refine ⟨xRen σ Θ'', stepDiscard_of_discardStep hstep', ⟨h.inv, h.fix, ?_⟩, ?_⟩
  · rw [xRen_xRen h.inv.right]; exact hsub'
  · rw [xRen_xRen h.inv.right]; exact htrack

theorem stepDiscard_subsumesV {V : Set (Sigma α)} {Γ Δ Θ : XSystem S α ι}
    (h : XSubsumesV V Γ Δ) (hΘ : Θ ∈ stepDiscard Δ) :
    ∃ Θ' ∈ stepDiscard Γ, XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨Θ', hmem, hrep, _⟩ := stepDiscard_repl h' hΘ
  ⟨Θ', hmem, hrep.toSubsumesV⟩

theorem stepDiscard_subsumes {Γ Δ Θ : XSystem S α ι} (h : XSubsumes Γ Δ)
    (hΘ : Θ ∈ stepDiscard Δ) : ∃ Θ' ∈ stepDiscard Γ, XSubsumes Θ' Θ :=
  let ⟨Θ', hmem, h'⟩ := stepDiscard_subsumesV (xSubsumesV_empty_of_subsumes h) hΘ
  ⟨Θ', hmem, h'.toSubsumes⟩

end DiscardReplay

/-! ### What the enumerators list, as data

Each `*_sound` proof reads the enumerator's guard inside its own case analysis; the replays need
the same reading as a statement, so it is made once per rule here. -/

section StepData

/-- **A `Relate` step the enumerator lists**: an environment rule of the system and the name the
supply mints for it. -/
theorem exists_of_mem_stepRelate [Fresh S α] [DecidableEq (Sigma α)] [Fintype ι]
    {Δ Θ : XSystem S α ι} (h : Θ ∈ stepRelate Δ) :
    ∃ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Δ ∧
      Θ = Δ ++ [XItem.ded (Fresh.fresh (xVarsFinset Δ) τ) t,
        XItem.eqn [] (Term.var (Fresh.fresh (xVarsFinset Δ) τ)) M, XItem.norm t] := by
  rw [stepRelate, List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  cases itR with
  | know M t =>
    rw [relateAt_know, List.mem_singleton] at h
    exact ⟨_, M, t, hitR, h⟩
  | _ => exact absurd h (by simp [relateAt])

/-- **A `Constrain` step the enumerator lists**: the equation's position, the unifier's answer and
the three tests. -/
theorem exists_of_mem_stepConstrain [DecidableEq (Sigma α)] [DecidableEq S.Op] [Inhabited ι]
    {fuel : Nat} {Δ Θ : XSystem S α ι} (h : Θ ∈ stepConstrain fuel Δ) :
    ∃ (Δ₁ Δ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ) (σ : Assoc S α),
      Δ = Δ₁ ++ XItem.eq u v :: Δ₂ ∧ unifyT fuel (eqnOf u v) [] = .success σ ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Δ₁ ++ XItem.eq u v :: Δ₂)) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        q ∉ xSolvedFinset (Δ₁ ++ XItem.eq u v :: Δ₂)) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Δ₁ ++ Δ₂ ++ [XItem.norm u])) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (Δ₁ ++ Δ₂ ++ [XItem.norm u]) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  rw [stepConstrain_eq, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΔ : Δ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  obtain ⟨Δ₁, it, Δ₂⟩ := s
  cases it with
  | eq u v =>
    change Θ ∈ constrainAt fuel Δ₁ u v Δ₂ at h
    cases hu : unifyT fuel (eqnOf u v) [] with
    | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
    | outOfFuel => rw [constrainAt_outOfFuel hu] at h; exact absurd h (by simp)
    | success σ =>
      rw [constrainAt_success hu] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue htest =>
        rw [List.mem_singleton] at h
        exact ⟨Δ₁, Δ₂, _, u, v, σ, hΔ, hu, htest.1, htest.2.1, htest.2.2, h⟩
  | _ => exact absurd h (by simp)

/-- **A `Coalesce` step the enumerator lists**: two constraints on the same value, at distinct
names. -/
theorem exists_of_mem_stepCoalesce [DecidableEq (Sigma α)] [DecidableEq S.Srt] [DecidableEq S.Op]
    [Fintype ι] {Δ Θ : XSystem S α ι} (h : Θ ∈ stepCoalesce Δ) :
    ∃ (Δ₁ Δ₂ Δ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ) (t : Val S α ι τ),
      Δ = Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.ded X₂ t :: Δ₃) ∧
      (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ ∧
      Θ = xSubstSo (oneSubst X₂ (Term.var X₁))
        (Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)) := by
  rw [stepCoalesce, List.mem_flatMap] at h
  obtain ⟨s₁, hs₁, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨s₂, hs₂, h⟩ := h
  rw [Option.mem_toList] at h
  have hΔ : Δ = s₁.1 ++ s₁.2.1 :: s₁.2.2 := eq_of_mem_splits hs₁
  have hrest : s₁.2.2 = s₂.1 ++ s₂.2.1 :: s₂.2.2 := eq_of_mem_splits hs₂
  rw [hrest] at hΔ
  obtain ⟨Δ₁, it₁, rest⟩ := s₁
  obtain ⟨Δ₂, it₂, Δ₃⟩ := s₂
  clear hrest hs₁ hs₂
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      by_cases hv : (⟨_, t₂⟩ : (τ : S.Srt) × Val S α ι τ) = ⟨_, t₁⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hv
        cases eq_of_heq hz
        rw [coalesceAt?_ded, coalesceOne?] at h
        split at h
        · exact absurd h (by simp)
        · next hne =>
          rw [Option.some.injEq] at h
          exact ⟨Δ₁, Δ₂, Δ₃, _, X₁, X₂, t₂, hΔ, hne, h.symm⟩
      · rw [coalesceAt?_ded_of_ne _ _ _ _ hv] at h
        exact absurd h (by simp)
    | _ => exact absurd h (by simp [coalesceAt?])
  | _ => exact absurd h (by simp [coalesceAt?])

/-- **An `Imitate` step the enumerator lists**: a constraint on a public application and the family
of names the supply mints for its arguments. -/
theorem exists_of_mem_stepImitate [DecidableEq (Sigma α)] [Kinds S]
    [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]
    {Δ Θ : XSystem S α ι} (h : Θ ∈ stepImitate Δ) :
    ∃ (Δ₁ Δ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (f : S.Op) (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      Kinds.Pub f ∧ Δ = Δ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Δ₂ ∧
      Θ = xSubstSo (oneSubst X (Term.app f hf fun i =>
            Term.var (freshFam (xVarsFinset Δ) (fun i => S.argSort f i) i)))
        (Δ₁ ++ (List.ofFn fun i =>
            XItem.ded (freshFam (xVarsFinset Δ) (fun i => S.argSort f i) i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i =>
            Term.var (freshFam (xVarsFinset Δ) (fun i => S.argSort f i) i)) :: Δ₂) := by
  rw [stepImitate, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΔ : Δ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  obtain ⟨Δ₁, it, Δ₂⟩ := s
  dsimp only at h hΔ
  cases it with
  | ded X t =>
    have ht : t = fun _ => t default := val_eq_diag t default
    cases hd : t default with
    | var y =>
      rw [show imitateAt (xVarsFinset Δ) Δ₁ (XItem.ded X t) Δ₂ = [] by
        simp only [imitateAt, hd]] at h
      exact absurd h (by simp)
    | app f hf args =>
      have hts : t = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
        rw [ht, hd]
      rw [show imitateAt (xVarsFinset Δ) Δ₁ (XItem.ded X t) Δ₂
          = imitateOne (xVarsFinset Δ) Δ₁ X hf (fun i (_ : ι) => args i) Δ₂ by
        simp only [imitateAt, hd]] at h
      rw [imitateOne] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        rw [List.mem_singleton] at h
        subst h
        subst hts
        exact ⟨Δ₁, Δ₂, _, X, f, hf, fun i (_ : ι) => args i, hpub, hΔ, rfl⟩
  | _ => exact absurd h (by simp [imitateAt])

/-- **A `Project` step the enumerator lists**: the constraint, the environment rule, the unifier's
answer and the six tests. -/
theorem exists_of_mem_stepProject [DecidableEq (Sigma α)] [Kinds S]
    [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op] [Inhabited ι] [Fintype ι]
    [DecidableEq S.Srt] {fuel : Nat} {Δ Θ : XSystem S α ι} (h : Θ ∈ stepProject fuel Δ) :
    ∃ (Δ₁ Δ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (tX : Val S α ι τ) (M : Term S α τ)
      (t : Val S α ι τ) (σ : Assoc S α),
      Δ = Δ₁ ++ XItem.ded X tX :: Δ₂ ∧ XItem.know M t ∈ Δ ∧ isApp (tX default) = true ∧
      unifyT fuel [(⟨τ, t default, tX default⟩ : Rule S α)] [] = .success σ ∧
      XRecipeOpen Δ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧
      (∀ p ∈ Val.varsFinset t, p ∈ xCoveredFinset Δ₁) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset Δ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolvedFinset Δ) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset
        (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂))) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  rw [stepProject, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  have hΔ : Δ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  obtain ⟨Δ₁, itX, Δ₂⟩ := s
  dsimp only at h hΔ
  cases itX with
  | @ded τX X tX =>
    cases itR with
    | @know τR M t =>
      by_cases hτ : τR = τX
      case neg =>
        rw [projectAt_ded_know_of_ne _ _ _ _ _ _ _ _ hτ] at h
        exact absurd h (by simp)
      case pos =>
        subst hτ
        rw [projectAt_ded_know] at h
        split at h
        case isFalse => exact absurd h (by simp)
        case isTrue happ =>
          cases hu : unifyT fuel [(⟨_, t default, tX default⟩ : Rule S α)] [] with
          | fail => rw [projectOne_fail hu] at h; exact absurd h (by simp)
          | outOfFuel => rw [projectOne_outOfFuel hu] at h; exact absurd h (by simp)
          | success σ =>
            rw [projectOne_success hu] at h
            split at h
            case isFalse => exact absurd h (by simp)
            case isTrue htests =>
              obtain ⟨hleg, hX, hcov, hintro, himgsol, hfosol⟩ := htests
              rw [List.mem_singleton] at h
              exact ⟨Δ₁, Δ₂, _, X, tX, M, t, σ, hΔ, hitR, happ, hu, hleg, hX, hcov, hintro,
                himgsol, hfosol, h⟩
    | _ => exact absurd h (by simp [projectAt])
  | _ => exact absurd h (by simp [projectAt])

/-- **What `narrowOne` lists**, read as the premises `mainCovered_narrow` asks: the unifier's
answer and the six tests through layer 0's twins. -/
theorem narrowOne_data [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Fintype ι] [Subsingleton ι] {fuel : Nat} {Δ : XSystem S α ι}
    {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} {Θ : XSystem S α ι}
    (h : Θ ∈ narrowOne fuel Δ ρ l) :
    ∃ σ : Assoc S α,
      unifyT fuel [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] = .success σ ∧
      (∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Δ → ∀ i : ι,
        (⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) ∉ (t i).subterms) ∧
      (∀ p ∈ (redex ρ).varFinset ∪ l.varFinset, p ∉ xSolved Δ) ∧
      (∀ p ∈ (redex ρ).varFinset, p ∈ xPhiVars Δ) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntro Δ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolved Δ) ∧
      FoOk (Assoc.toSubst σ) (narrowSys ρ Δ ++ xNorms ρ) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (narrowSys ρ Δ ++ xNorms ρ) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  cases hu : unifyT fuel [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [narrowOne_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [narrowOne_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      obtain ⟨hnorm, hvfo, hphi, hintro, himgsol, hfosol⟩ := htests
      rw [List.mem_singleton] at h
      refine ⟨σ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h⟩
      · intro υ t ht i hc
        have hfalse := hnorm (XItem.norm t) ht
        rw [normHits, decide_eq_false_iff_not] at hfalse
        refine hfalse ?_
        rw [Term.mem_subtermsFinset, val_apply_eq t default i]
        exact hc
      · exact fun p hp hc => hvfo p hp (mem_xSolvedFinset.mpr hc)
      · exact fun p hp => mem_xPhiVarsFinset.mp (hphi p hp)
      · exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr hc)
      · exact fun p hp q hq hc => himgsol p hp q hq (mem_xSolvedFinset.mpr hc)
      · intro p hp
        refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
        exact hfosol p hc (mem_xSolvedFinset.mpr hp)

/-- **A `Narrowing` step the enumerator lists**: a renamed copy of a rule, a node of the system
the redex is, and `narrowOne`'s data. -/
theorem exists_of_mem_stepNarrow [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Fintype ι] [Fresh S α] [Subsingleton ι] {fuel : Nat} {R₀ : RuleList S α}
    {Δ Θ : XSystem S α ι} (h : Θ ∈ stepNarrow fuel R₀ Δ) :
    ∃ (e : ElemRepl S α) (l : Term S α (S.resSort e.head)) (σ : Assoc S α),
      (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ renClosureInj R₀.toRules ∧
      (∀ y : α (S.resSort e.head), l ≠ Term.var y) ∧
      unifyT fuel [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)] [] = .success σ ∧
      (∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Δ → ∀ i : ι,
        (⟨S.resSort e.head, redex e⟩ : STerm S α) ∉ (t i).subterms) ∧
      (∀ p ∈ (redex e).varFinset ∪ l.varFinset, p ∉ xSolved Δ) ∧
      (∀ p ∈ (redex e).varFinset, p ∈ xPhiVars Δ) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntro Δ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolved Δ) ∧
      (∀ p ∈ l.varFinset, p ∉ xVars Δ) ∧
      FoOk (Assoc.toSubst σ) (narrowSys e Δ ++ xNorms e) ∧
      (⟨S.resSort e.head, redex e⟩ : STerm S α) ∈ xSt Δ (default : ι) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (narrowSys e Δ ++ xNorms e) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  rw [stepNarrow, List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  have hst := mem_xStList hq
  obtain ⟨υ₀, l₀, r₀⟩ := p
  obtain ⟨υ, t⟩ := q
  cases t with
  | var x => exact absurd h (by simp [narrowAt])
  | app f hf args =>
    subst hf
    by_cases hsort : υ₀ = S.resSort f
    · subst hsort
      rw [narrowAt_app] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue htests =>
        obtain ⟨happ, hrv⟩ := htests
        obtain ⟨σ, hu, hnorm, hvfo, hphi, hintro, himgsol, hμ, hΘ⟩ := narrowOne_data h
        refine ⟨⟨f, args, r₀.subst (ruleRen Δ l₀)⟩, l₀.subst (ruleRen Δ l₀), σ, ?_, ?_, hu,
          hnorm, hvfo, hphi, hintro, himgsol, fun _ hq => ruleRen_fresh Δ l₀ hq, hμ, hst, hΘ⟩
        · exact mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
            (isRen_ruleRen Δ l₀) (injOnVars_ruleRen Δ l₀)
        · exact fun y => ne_var_of_isApp happ _ y
    · rw [narrowAt_of_ne fuel Δ rfl args hsort] at h
      exact absurd h (by simp)

end StepData

/-! ### The replays, one per rule -/

section Replays

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **`Relate` replays**: the rule it reads is not slack, so the poorer system has it, and the name
minted is fresh there as it was at the richer one. -/
theorem stepRelate_subN {fuel : Nat} {R₀ : RuleList S α} {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepRelate Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ fuel R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨τ, M, t, hit, rfl⟩ := exists_of_mem_stepRelate hΘ
  refine ⟨_, mainCovered_relate (h.mem_of_not_slack hit rfl) fun hc => ?_, h.append_right _, ?_⟩
  · exact Fresh.fresh_notMem _ _ (mem_xVarsFinset.mpr (xVars_mono_of_subset h.subset hc))
  · intro rc _ e he heqn
    rcases List.mem_append.mp he with he | he
    · by_cases hΓ : e ∈ Γ
      · exact Or.inl (List.mem_append_left _ hΓ)
      · exact Or.inr ⟨e, he, heqn, hΓ, rfl⟩
    · exact Or.inl (List.mem_append_right _ he)

/-- **`Constrain` replays**: the same unifier at the transported position; the three tests are
freshness conditions, read at the poorer system through the finite twins. -/
theorem stepConstrain_subN [Subsingleton ι] {fuel : Nat} {R₀ : RuleList S α}
    {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ) (hΘ : Θ ∈ stepConstrain fuel Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ fuel R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ, u, v, σ, rfl, hu, hintro, himgsol, hfosol, rfl⟩ :=
    exists_of_mem_stepConstrain hΘ
  obtain ⟨A, B, rfl, hA, hB, hsub⟩ := h.split_cons rfl rfl
  have hsub' : XSubN (A ++ B ++ [XItem.norm u]) (Δ₁ ++ Δ₂ ++ [XItem.norm u]) :=
    hsub.append_right _
  refine ⟨_, mainCovered_constrain hu (unify_spec hu).1
    (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp)
    (fun p hp q hq => unify_img_not_mem_dom hu hp hq) ?_ ?_ ?_,
    XSubN.of_map_append (XItem.isSlack_substFo _) hsub'.1 hsub'.2,
    xEqnTrack_of_map_append (f := XItem.substFo (Assoc.toSubst σ))
      (L := A ++ B ++ [XItem.norm u]) (L' := Δ₁ ++ Δ₂ ++ [XItem.norm u]) ?_ ?_
      (fun _ he => XItem.IsEqn.of_substFo he)
      (fun _ _ _ _ heqn => by rw [XItem.substFo_of_isEqn heqn])⟩
  rotate_left 3
  · intro e he heqn
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | he) | rfl
    · exact Or.inr (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact Or.inr (by simp only [List.mem_append, List.mem_cons]; tauto)
    · exact (heqn : False).elim
  · intro e he heqn
    simp only [List.mem_append, List.mem_cons] at he
    rcases he with he | rfl | he
    · simp only [List.mem_append, List.mem_cons]; tauto
    · exact (heqn : False).elim
    · simp only [List.mem_append, List.mem_cons]; tauto
  · exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr (xIntro_mono h.subset hc))
  · exact fun p hp q hq hc =>
      himgsol p hp q hq (mem_xSolvedFinset.mpr (xSolved_mono h.subset hc))
  · intro p hp
    refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
    exact hfosol p hc (mem_xSolvedFinset.mpr (xSolved_mono hsub'.subset hp))

/-- **`Coalesce` replays**: two positions to transport and nothing to test. -/
theorem stepCoalesce_subN {fuel : Nat} {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepCoalesce Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered fuel Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, Δ₃, τ, X₁, X₂, t, rfl, hne, rfl⟩ := exists_of_mem_stepCoalesce hΘ
  obtain ⟨A, B', rfl, hA, hB', -⟩ := h.split_cons rfl rfl
  obtain ⟨B, C, rfl, hB, hC⟩ :=
    exists_split_cons_of_dropSlack (A' := Δ₂) (B' := Δ₃) (it := XItem.ded X₂ t) hB' rfl
  refine ⟨_, preCovered_coalesce hne, XSubN.of_map (XItem.isSlack_substSo _) ?_ ?_,
    xEqnTrack_of_map (f := XItem.substSo (oneSubst X₂ (Term.var X₁)))
      (L := A ++ XItem.ded X₁ t :: (B ++ XItem.solSo X₂ (Term.var X₁) :: C))
      (L' := Δ₁ ++ XItem.ded X₁ t :: (Δ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Δ₃)) ?_ ?_
      (fun _ he => XItem.IsEqn.of_substSo he) ?_⟩
  rotate_left 2
  · intro e he heqn
    refine Or.inr ?_
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with he | rfl | he | rfl | he
    · tauto
    · exact (heqn : False).elim
    · tauto
    · exact (heqn : False).elim
    · tauto
  · intro e he heqn
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with he | rfl | he | rfl | he
    · tauto
    · exact (heqn : False).elim
    · tauto
    · exact (heqn : False).elim
    · tauto
  · intro rc hrc e _ _
    have hX : rc τ X₂ = (Term.var X₁).subst rc := by
      have h' := hrc τ X₂ ((Term.var X₁).subst (oneSubst X₂ (Term.var X₁)))
        (List.mem_map.mpr ⟨XItem.solSo X₂ (Term.var X₁),
          by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
      rwa [Term.subst_var, oneSubst_of_ne _ _ _ hne] at h'
    rw [XItem.substSo_substSo, compSo_oneSubst_eq hX]
  · simp only [xDropSlack_append,
      xDropSlack_cons_not_slack (rfl : XItem.isSlack (XItem.ded X₁ t) = false),
      xDropSlack_cons_slack (rfl : XItem.isSlack (XItem.solSo X₂ (Term.var X₁)) = true),
      hA, hB, hC]
  · intro jt hjt hnjt
    by_cases hrec : jt = XItem.solSo X₂ (Term.var X₁)
    · subst hrec
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hΓ : jt ∈ A ++ XItem.ded X₁ t :: (B ++ XItem.ded X₂ t :: C) := by
      simp only [List.mem_append, List.mem_cons] at hjt ⊢
      rcases hjt with hc | rfl | hc | rfl | hc
      · tauto
      · simp [XItem.isSlack] at hnjt
      · tauto
      · exact absurd rfl hrec
      · tauto
    have hΔ := h.2 jt hΓ hnjt
    simp only [List.mem_append, List.mem_cons] at hΔ ⊢
    rcases hΔ with hc | rfl | hc | rfl | hc
    · tauto
    · simp [XItem.isSlack] at hnjt
    · tauto
    · simp [XItem.isSlack] at hnjt
    · tauto

/-- **`Imitate` replays**: the family it mints is fresh for the poorer system, whose variables are
among the richer one's. -/
theorem stepImitate_subN [Subsingleton ι] {fuel : Nat} {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepImitate Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered fuel Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ, X, f, hf, ts, hpub, hΔ, rfl⟩ := exists_of_mem_stepImitate hΘ
  obtain ⟨A, B, rfl, hA, hB, hsub⟩ := h.split_cons hΔ rfl
  set Xs := freshFam (xVarsFinset Δ) fun i => S.argSort f i with hXs
  have hXnot : (⟨τ, X⟩ : Sigma α) ∉ (Term.app f hf fun i => Term.var (Xs i)).varFinset := by
    intro hc
    rw [Term.varFinset_app, Finset.mem_biUnion] at hc
    obtain ⟨i, -, hi⟩ := hc
    rw [Term.varFinset_var, Finset.mem_singleton] at hi
    refine freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Δ) i (mem_xVarsFinset.mpr ?_)
    rw [← hi, hΔ]
    exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
      (by simp only [xDed_append, mem_xDed_cons, Set.mem_union, XItem.dedVar]; tauto)))
  refine ⟨_, preCovered_imitate (Xs := Xs) hpub
    (fun i hc => freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Δ) i
      (mem_xVarsFinset.mpr (xVars_mono_of_subset h.subset hc)))
    (freshFam_inj (fun i => S.argSort f i) (xVarsFinset Δ)),
    XSubN.of_map (XItem.isSlack_substSo _)
      (XSubN.block_mid hA hB hsub.2 _ _).1 (XSubN.block_mid hA hB hsub.2 _ _).2,
    xEqnTrack_of_map (f := XItem.substSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))))
      (L := A ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: B)
      (L' := Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂) ?_ ?_
      (fun _ he => XItem.IsEqn.of_substSo he) ?_⟩
  · intro e he heqn
    refine Or.inr ?_
    rw [hΔ]
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with (he | he) | rfl | he
    · tauto
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact (heqn : False).elim
    · exact (heqn : False).elim
    · tauto
  · intro e he heqn
    simp only [List.mem_append, List.mem_cons] at he ⊢
    rcases he with he | rfl | he
    · tauto
    · exact (heqn : False).elim
    · tauto
  · intro rc hrc e _ _
    have hX : rc τ X = (Term.app f hf fun i => Term.var (Xs i)).subst rc := by
      have h' := hrc τ X _ (List.mem_map.mpr
        ⟨XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)),
          by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
      rwa [subst_oneSubst_self hXnot] at h'
    rw [XItem.substSo_substSo, compSo_oneSubst_eq hX]

/-- **`Project` replays**: the same unifier, the rule it reads being in the poorer system, and the
tests read there — legality and coverage through the agreement away from the slack, freshness
through the inclusion. -/
theorem stepProject_subN [Subsingleton ι] {fuel : Nat} {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepProject fuel Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered fuel Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ, X, tX, M, t, σ, hΔ, hitR, happ, hu, hleg, hX, hcov, hintro, himgsol, hfosol,
    rfl⟩ := exists_of_mem_stepProject hΘ
  obtain ⟨A, B, rfl, hA, hB, hsub⟩ := h.split_cons hΔ rfl
  have hsub' : XSubN (A ++ XItem.solSo X M :: B) (Δ₁ ++ XItem.solSo X M :: Δ₂) :=
    XSubN.cons_mid hA hB hsub.2 _
  have hsub'' : XSubN (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: B))
      (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) :=
    XSubN.of_map (XItem.isSlack_substSo _) hsub'.1 hsub'.2
  refine ⟨_, preCovered_project hu (unify_spec hu).1
    (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp)
    (fun p hp q hq => unify_img_not_mem_dom hu hp hq) (h.mem_of_not_slack hitR rfl) happ
    (xRecipeOpen_congr hA.symm hleg) hX ?_ ?_ ?_ ?_,
    XSubN.of_map_append (XItem.isSlack_substFo _) hsub''.1 hsub''.2, ?_⟩
  rotate_left 4
  · unfold xSubstFo xSubstSo
    rw [List.map_map, List.map_map]
    refine xEqnTrack_of_map_append ?_ ?_
      (fun _ he => XItem.IsEqn.of_substSo (XItem.IsEqn.of_substFo he)) ?_
    · intro e he heqn
      refine Or.inr ?_
      rw [hΔ]
      simp only [List.mem_append, List.mem_cons] at he ⊢
      rcases he with he | rfl | he
      · tauto
      · exact (heqn : False).elim
      · tauto
    · intro e he heqn
      simp only [List.mem_append, List.mem_cons] at he ⊢
      rcases he with he | rfl | he
      · tauto
      · exact (heqn : False).elim
      · tauto
    · intro rc hrc e _ heqn
      have hXM : rc τ X = M.subst rc := by
        have h' := hrc τ X (M.subst (oneSubst X M)) (List.mem_append_left _
          (List.mem_map.mpr ⟨XItem.solSo X M,
            by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩))
        rwa [subst_oneSubst_self hX] at h'
      change XItem.substSo rc (XItem.substFo _ (XItem.substSo _ e)) = _
      rw [XItem.substFo_of_isEqn (XItem.IsEqn.substSo heqn), XItem.substSo_substSo,
        compSo_oneSubst_eq hXM]
  · intro p hp
    rw [xCovered_congr hA]
    exact mem_xCoveredFinset.mp (hcov p (Val.mem_varsFinset hp))
  · exact fun p hp hc => hintro p hp (mem_xIntroFinset.mpr (xIntro_mono h.subset hc))
  · exact fun p hp q hq hc =>
      himgsol p hp q hq (mem_xSolvedFinset.mpr (xSolved_mono h.subset hc))
  · intro p hp
    refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
    exact hfosol p hc (mem_xSolvedFinset.mpr (xSolved_mono hsub''.subset hp))

/-- **`Narrowing` replays**: the renamed rule and the redex are the richer system's, which the
covering theorem allows — it asks the copy to be fresh and the redex to be a node, and both are
read off the system without its normality conditions. The side condition on `𝒩` reads them
negatively: fewer conditions, fewer subterms to avoid. -/
theorem stepNarrow_subN [Subsingleton ι] {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepNarrow fuel R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ fuel R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨e, l, σ, hR, hl, hu, hnorm, hvfo, hphi, hintro, himgsol, hlfresh, hμ, hst, rfl⟩ :=
    exists_of_mem_stepNarrow hΘ
  have hsub : XSubN (narrowSys e Γ ++ xNorms e) (narrowSys e Δ ++ xNorms e) :=
    XSubN.of_map_append (fun it => by cases it <;> rfl) h.1 h.2
  refine ⟨_, mainCovered_narrow hvarsR hR hl hu (unify_spec hu).1
    (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp)
    (fun p hp q hq => unify_img_not_mem_dom hu hp hq) ?_ ?_ ?_ ?_ ?_ ?_
    (foOk_mono hsub.subset hμ) ?_,
    XSubN.of_map_append (XItem.isSlack_substFo _) hsub.1 hsub.2,
    xEqnTrack_of_map_append (f := XItem.substFo (Assoc.toSubst σ))
      (L := narrowSys e Γ ++ xNorms e) (L' := narrowSys e Δ ++ xNorms e) ?_ ?_
      (fun _ he => XItem.IsEqn.of_substFo he)
      (fun _ _ _ _ heqn => by rw [XItem.substFo_of_isEqn heqn])⟩
  rotate_left 7
  · intro e' he heqn
    rcases List.mem_append.mp he with he | he
    · rw [narrowSys] at he
      obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
      have heqn₁ := XItem.IsEqn.of_narrowItem heqn
      rw [narrowItem_of_isEqn heqn₁]
      exact Or.inr he₁
    · exact Or.inl (List.mem_append_right _ he)
  · intro e' he heqn
    refine List.mem_append_left _ ?_
    rw [narrowSys]
    exact List.mem_map.mpr ⟨e', he, narrowItem_of_isEqn heqn⟩
  · exact fun υ t ht i => hnorm υ t (h.2 _ ht rfl) i
  · exact fun p hp hc => hvfo p hp (xSolved_mono h.subset hc)
  · intro p hp
    rw [xPhiVars_congr h.1]
    exact hphi p hp
  · exact fun p hp hc => hintro p hp (xIntro_mono h.subset hc)
  · exact fun p hp q hq hc => himgsol p hp q hq (xSolved_mono h.subset hc)
  · exact fun p hp hc => hlfresh p hp (xVars_mono_of_subset h.subset hc)
  · rw [← xSt_xDropSlack Γ, h.1, xSt_xDropSlack]
    exact hst

end Replays

/-! ### The two `Context` rules

Both insert their block at a zone end of their own choosing, so the split transported is an append.
The premise bundle travels field by field as `xMainStep_context₁_subN` moves it, the decomposition
is one `decompList` lists, the unifier is §2.2's answer from the fuel `unifyT` spent on, and the
zone condition reads the levels, which the slack does not change. -/

section ContextReplays

/-- **The parameter count ignores the slack**, no slack item being a parameter. -/
theorem nPars_xDropSlack : ∀ Γ : XSystem S α ι, nPars (xDropSlack Γ) = nPars Γ
  | [] => rfl
  | it :: Γ => by
    have ih := nPars_xDropSlack Γ
    by_cases hs : XItem.isSlack it = true
    · have hpar : XItem.par it = none := by cases it <;> simp_all [XItem.isSlack, XItem.par]
      rw [xDropSlack_cons_slack hs, ih, nPars_cons_of_par_none hpar]
    · rw [xDropSlack_cons_not_slack (Bool.eq_false_iff.mpr hs)]
      change (List.filter _ (it :: xDropSlack Γ)).length = (List.filter _ (it :: Γ)).length
      rw [List.filter_cons, List.filter_cons]
      split
      · rw [List.length_cons, List.length_cons]
        exact congrArg (· + 1) ih
      · exact ih

/-- **A zone end transported**: the levels agree away from the slack. -/
theorem zone_of_dropSlack [DecidableEq (Sigma α)] {A B Δ₁ Δ₂ : XSystem S α ι}
    (hA : xDropSlack A = xDropSlack Δ₁) (hB : xDropSlack B = xDropSlack Δ₂)
    (hzone : ∀ p ∈ xDed Δ₂, nPars Δ₁ < dedLevel (Δ₁ ++ Δ₂) p) :
    ∀ p ∈ xDed B, nPars A < dedLevel (A ++ B) p := by
  intro p hp
  rw [xDed_congr hB] at hp
  rw [← nPars_xDropSlack A, hA, nPars_xDropSlack,
    dedLevel_congr (by simp only [xDropSlack_append, hA, hB] :
      xDropSlack (A ++ B) = xDropSlack (Δ₁ ++ Δ₂))]
  exact hzone p hp

/-- **A decomposition the enumeration lists reads its holes as the enumeration does.** -/
theorem decomp_eqs_of_mem_decompList [DecidableEq (Sigma α)] [DecidableEq S.Op]
    [DecidableEq S.Srt] [Kinds S] [DecidablePred (Kinds.Pub (S := S))] {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} (hd : d ∈ decompList l) :
    d.ls = lsOf d.ctx ∧ d.ys = ysOf d.ctx ∧ d.zs = zsOf d.ctx := by
  obtain ⟨D, -, rfl⟩ := List.mem_map.mp hd
  exact ⟨rfl, rfl, rfl⟩

/-- **The unifier `unifyT` answers is §2.2's answer from the fuel it spent on**, which is what the
`Context` coverings ask of it. -/
theorem contextQ_of_unifyT [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] {fuel : Nat} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {cs : List (HoleRule S α ι)} {σ : Assoc S α}
    (hu : unifyT fuel (ctxMatch cs d.ls) [] = .success σ) :
    ContextQ d (tvOf cs) (Assoc.toSubst σ) (Assoc.dom σ) :=
  ⟨fuelOf fuel (ctxMatch cs d.ls) [], σ, fun n hn => by
    change unify n (ctxMatch cs d.ls) [] = .success σ
    rw [unify_mono _ n hn _ _ (unifyT_ne_outOfFuel fuel _ _)]
    exact hu, rfl, rfl⟩

section Bundles

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **`Context-2`'s bundle at a transported split.** -/
theorem _root_.Procedure.XContext₂Prem.subN {R : Rules S α} {Δ₁ Δ₂ A B : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hprem : XContext₂Prem R Δ₁ Δ₂ (r := r) d ctx' rcp tv Ys μ xs)
    (hA : xDropSlack A = xDropSlack Δ₁) (hB : xDropSlack B = xDropSlack Δ₂)
    (hs : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ Δ₁ ++ Δ₂) :
    XContext₂Prem R A B (r := r) d ctx' rcp tv Ys μ xs := by
  have hdAB : xDropSlack (A ++ B) = xDropSlack (Δ₁ ++ Δ₂) := by
    simp only [xDropSlack_append, hA, hB]
  have hsub : ∀ it ∈ A ++ B, it ∈ Δ₁ ++ Δ₂ := XSubN.subset ⟨hdAB, hs⟩
  have hblk := XSubN.append_mid hA hB hs (d.block₂ Ys rcp ctx')
  exact
    { hR := hprem.hR, hproper := hprem.hproper, hpub' := hprem.hpub', hinst' := hprem.hinst'
      hvars' := hprem.hvars'
      hrules := fun q hq => (xRule_congr hdAB).mpr (hprem.hrules q hq)
      hfresh := hprem.hfresh, hunif := hprem.hunif
      hμ := foOk_mono hblk.subset hprem.hμ
      hsupp := hprem.hsupp, hxs := hprem.hxs
      hleg := fun q hq => xRecipeOpen_congr hA.symm (hprem.hleg q hq)
      hcovls := fun q hq => by rw [xCovered_congr hA]; exact hprem.hcovls q hq
      hYnew := fun q hq hc => hprem.hYnew q hq (by
        rcases hc with (hc | hc) | hc
        · exact Or.inl (Or.inl (xVars_mono_of_subset hsub hc))
        · exact Or.inl (Or.inr hc)
        · exact Or.inr hc)
      hYinj := hprem.hYinj, hxsnd := hprem.hxsnd
      hxsfresh := fun p hp hc => hprem.hxsfresh p hp (xIntro_mono hsub hc)
      hμimg := fun p hp q hq => ⟨(hprem.hμimg p hp q hq).1,
        fun hc => (hprem.hμimg p hp q hq).2 (xSolved_mono hsub hc)⟩
      hqfo := fun q hq p hp hc => hprem.hqfo q hq p hp (xSolved_mono hsub hc)
      hqfresh := fun q hq p hp hc => hprem.hqfresh q hq p hp (xVars_mono_of_subset hsub hc)
      hμvars := hprem.hμvars, hmgu := hprem.hmgu
      hμfix := fun i hcm p hp => hprem.hμfix i hcm p (xVars_mono_of_subset hsub hp) }

/-- **`Context-1`'s bundle at a transported split.** -/
theorem _root_.Procedure.XContext₁Prem.subN {R : Rules S α} {Δ₁ Δ₂ A B : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α}
    {zc : Subst S α α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hprem : XContext₁Prem R Δ₁ Δ₂ (r := r) d rcp rcp' zc tv Ys μ xs)
    (hA : xDropSlack A = xDropSlack Δ₁) (hB : xDropSlack B = xDropSlack Δ₂)
    (hs : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ Δ₁ ++ Δ₂) :
    XContext₁Prem R A B (r := r) d rcp rcp' zc tv Ys μ xs := by
  have hdAB : xDropSlack (A ++ B) = xDropSlack (Δ₁ ++ Δ₂) := by
    simp only [xDropSlack_append, hA, hB]
  have hsub : ∀ it ∈ A ++ B, it ∈ Δ₁ ++ Δ₂ := XSubN.subset ⟨hdAB, hs⟩
  have hblk := XSubN.append_mid hA hB hs (d.block₁ Ys rcp rcp' r)
  exact
    { hR := hprem.hR, hproper := hprem.hproper, hr := hprem.hr
      hrules := fun q hq => (xRule_congr hdAB).mpr (hprem.hrules q hq)
      hfresh := hprem.hfresh, hsame := hprem.hsame, hzpub := hprem.hzpub, hzc := hprem.hzc
      hzfix := hprem.hzfix, hunif := hprem.hunif
      hμ := foOk_mono hblk.subset hprem.hμ
      hsupp := hprem.hsupp, hxs := hprem.hxs
      hleg := fun q hq => xRecipeOpen_congr hA.symm (hprem.hleg q hq)
      hcovls := fun q hq => by rw [xCovered_congr hA]; exact hprem.hcovls q hq
      hYnew := fun q hq hc => hprem.hYnew q hq (by
        rcases hc with (hc | hc) | hc
        · exact Or.inl (Or.inl (xVars_mono_of_subset hsub hc))
        · exact Or.inl (Or.inr hc)
        · exact Or.inr hc)
      hYinj := hprem.hYinj, hxsnd := hprem.hxsnd
      hxsfresh := fun p hp hc => hprem.hxsfresh p hp (xIntro_mono hsub hc)
      hμimg := fun p hp q hq => ⟨(hprem.hμimg p hp q hq).1,
        fun hc => (hprem.hμimg p hp q hq).2 (xSolved_mono hsub hc)⟩
      hqfo := fun q hq p hp hc => hprem.hqfo q hq p hp (xSolved_mono hsub hc)
      hqfresh := fun q hq p hp hc => hprem.hqfresh q hq p hp (xVars_mono_of_subset hsub hc)
      hμvars := hprem.hμvars, hmgu := hprem.hmgu
      hμfix := fun i hcm p hp => hprem.hμfix i hcm p (xVars_mono_of_subset hsub hp) }

end Bundles

section ContextData

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]

/-- **A `Context-2` step the enumerator lists, as its data**: `stepContext₂_prem` with the
decomposition's provenance and the unifier's answer kept. -/
theorem stepContext₂_data {R₀ : RuleList S α} {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (ctx' : Term S (Hole S α) τ₀) (cs : List (HoleRule S α ι)) (σ : Assoc S α),
      Γ = Γ₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) ∧ d ∈ decompList l ∧
      unifyT fuel (ctxMatch cs d.ls) [] = .success σ ∧
      Δ = xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₂Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d ctx'
        (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (tvOf cs) (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ)
        (Assoc.dom σ) := by
  rw [stepContext₂, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, hd, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨ctx', hctx, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  cases hu : unifyT fuel (ctxMatch cs d.ls) [] with
  | fail => rw [context₂At_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [context₂At_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₂At_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton] at h
      exact ⟨c.1, c.2, p.1, _, _, d, ctx', cs, σ, hΓ, hzone, hd, hu, h,
        context₂Prem_of_ok
          (mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
            (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1))
          (pubTerm_of_mem_ctxList hctx) (inst_of_mem_ctxList hctx) (by rw [← hΓ]; exact hcs) hu
          htests⟩

/-- **A `Context-1` step the enumerator lists with its data, as that data**: the cut is the first
component, and the rule, the decomposition, the choice and the unifier are read off the
enumerator. -/
theorem stepContext₁Data_data {R₀ : RuleList S α} {fuel : Nat} {Γ c₁ Δ : XSystem S α ι}
    {it : XItem S α ι} (h : (c₁, it, Δ) ∈ stepContext₁Data fuel R₀ Γ) :
    ∃ (Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (cs : List (HoleRule S α ι)) (σ : Assoc S α),
      Γ = c₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars c₁ < dedLevel (c₁ ++ Γ₂) p) ∧ d ∈ decompList l ∧
      unifyT fuel (ctxMatch cs d.ls) [] = .success σ ∧
      Δ = xSubstFo (Assoc.toSubst σ)
          (c₁ ++ d.block₁ (ctxYs (c₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (c₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (c₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₁Prem (renClosureInj R₀.toRules) c₁ Γ₂ (r := r) d
        (rcpOf cs (ctxYs (c₁ ++ Γ₂) σ d)) (rcpOf' cs (ctxYs (c₁ ++ Γ₂) σ d) d.zs) (zcOf d.zs)
        (tvOf cs) (ctxYs (c₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  rw [stepContext₁Data, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, hd, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  cases hu : unifyT fuel (ctxMatch cs d.ls) [] with
  | fail => rw [context₁AtData_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [context₁AtData_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁AtData_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [List.mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨c.2, p.1, _, _, d, cs, σ, hΓ, hzone, hd, hu, rfl,
        context₁Prem_of_ok
          (mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
            (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1)) (by rw [← hΓ]; exact hcs) hu
          htests⟩

/-- **`Context-2` replays.** -/
theorem stepContext₂_subN {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepContext₂ fuel R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ fuel R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ₀, l, r, d, ctx', cs, σ, rfl, hzone, hd, hu, rfl, hprem⟩ :=
    stepContext₂_data hΘ
  obtain ⟨A, B, rfl, hA, hB, hs⟩ := h.split_append rfl
  obtain ⟨hdls, hdys, hdzs⟩ := decomp_eqs_of_mem_decompList hd
  obtain ⟨N, hN⟩ := contextCov₂_of_prem hvarsR hdls hdys hdzs (contextQ_of_unifyT hu)
    (hprem.subN hA hB hs) (zone_of_dropSlack hA hB hzone)
  refine ⟨_, mainCovered₄_fuel (hN N le_rfl),
    XSubN.of_map_append (XItem.isSlack_substFo _) (XSubN.append_mid hA hB hs _).1
      (XSubN.append_mid hA hB hs _).2, ?_⟩
  refine xEqnTrack_of_map_append (f := XItem.substFo _) ?_ ?_
    (fun _ he => XItem.IsEqn.of_substFo he)
    (fun _ _ _ _ heqn => by rw [XItem.substFo_of_isEqn heqn])
  · intro e he _
    simp only [List.mem_append] at he ⊢
    tauto
  · intro e he _
    simp only [List.mem_append] at he ⊢
    tauto

/-- **`Context-1` replays, at the same cut**: the step listed with its data at the richer system is
covered at the poorer one at a cut with as many frame items before it. -/
theorem stepContext₁Data_subN {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat}
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubN Γ Δ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₁ fuel R₀ (xFrameList c₁).length Γ Θ' ∧ XSubN Θ' Θ ∧
      XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₂, τ₀, l, r, d, cs, σ, rfl, hzone, hd, hu, rfl, hprem⟩ := stepContext₁Data_data hΘ
  obtain ⟨A, B, rfl, hA, hB, hs⟩ := h.split_append rfl
  obtain ⟨hdls, hdys, hdzs⟩ := decomp_eqs_of_mem_decompList hd
  obtain ⟨N, hN⟩ := contextCov₁_of_prem hvarsR hdls hdys hdzs (contextQ_of_unifyT hu)
    (hprem.subN hA hB hs) (zone_of_dropSlack hA hB hzone)
  refine ⟨_, ?_, XSubN.of_map_append (XItem.isSlack_substFo _) (XSubN.append_mid hA hB hs _).1
    (XSubN.append_mid hA hB hs _).2, ?_⟩
  · rw [← xFrameList_eq_of_dropSlack_eq hA]
    exact mainCovered₁_fuel (hN N le_rfl)
  · refine xEqnTrack_of_map_append (f := XItem.substFo _) ?_ ?_
      (fun _ he => XItem.IsEqn.of_substFo he)
      (fun _ _ _ _ heqn => by rw [XItem.substFo_of_isEqn heqn])
    · intro e he _
      simp only [List.mem_append] at he ⊢
      tauto
    · intro e he _
      simp only [List.mem_append] at he ⊢
      tauto

end ContextData

end ContextReplays

/-! ## The runs replay, under subsumption

The renaming is taken out through the coverings: a step covered at `ρΓ` is enumerated at `Γ` up to
a renaming, and a renaming composed with `XSubN` is subsumption. The three runs follow — the main
steps, the pre-resolution run to saturation and the `Discard` run — and with them a whole literal
chain. -/

/-- **Reaching composes**: a `Discard` run from the end of a `Discard` run. -/
theorem discardAll_trans [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] : ∀ {Δ Δ' Δ'' : XSystem S α ι}, Δ' ∈ discardAll Δ →
      Δ'' ∈ discardAll Δ' → Δ'' ∈ discardAll Δ := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' Δ'' : XSystem S α ι}, Δ' ∈ discardAll Δ →
    Δ'' ∈ discardAll Δ' → Δ'' ∈ discardAll Δ) ?_ Δ
  intro Δ ih Δ' Δ'' h h'
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, hx, h⟩
  · exact h'
  · rw [discardAll, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨x, hx, ih x h h'⟩

/-- **The `Discard` run replays**, the renaming's fixed set kept. -/
theorem discardAll_repl [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {V : Set (Sigma α)} : ∀ {Δ Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ →
      ∀ {ρ σ : Ren S α} {Γ : XSystem S α ι}, XRepl V ρ σ Γ Δ →
        ∃ Γ' ∈ discardAll Γ, XRepl V ρ σ Γ' Δ' ∧ XEqnTrack (xRen ρ Γ) Δ (xRen ρ Γ') Δ' := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ →
    ∀ {ρ σ : Ren S α} {Γ : XSystem S α ι}, XRepl V ρ σ Γ Δ →
      ∃ Γ' ∈ discardAll Γ, XRepl V ρ σ Γ' Δ' ∧ XEqnTrack (xRen ρ Γ) Δ (xRen ρ Γ') Δ') ?_ Δ
  intro Δ ih Δ' h ρ σ Γ hrep
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, -, h⟩
  · exact ⟨Γ, self_mem_discardAll Γ, hrep, XEqnTrack.refl _ _⟩
  · obtain ⟨Θ', hmem, hrepΘ, htrackΘ⟩ := stepDiscard_repl hrep x.2
    obtain ⟨Γ', hΓ', hrepΓ, htrackΓ⟩ := ih x h hrepΘ
    exact ⟨Γ', discardAll_trans (mem_discardAll_of_step (self_mem_discardAll Γ) hmem) hΓ',
      hrepΓ, htrackΘ.trans htrackΓ fun _ hrc => xAbsorbs_of_xDiscardStar (discardAll_sound h) hrc⟩

theorem discardAll_subsumesV [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {V : Set (Sigma α)} {Δ Δ' : XSystem S α ι} (h : Δ' ∈ discardAll Δ)
    {Γ : XSystem S α ι} (hsub : XSubsumesV V Γ Δ) : ∃ Γ' ∈ discardAll Γ, XSubsumesV V Γ' Δ' :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Γ', hmem, hrep, _⟩ := discardAll_repl h h'
  ⟨Γ', hmem, hrep.toSubsumesV⟩

theorem discardAll_subsumes [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {Δ Δ' : XSystem S α ι} (h : Δ' ∈ discardAll Δ)
    {Γ : XSystem S α ι} (hsub : XSubsumes Γ Δ) : ∃ Γ' ∈ discardAll Γ, XSubsumes Γ' Δ' :=
  let ⟨Γ', hmem, h'⟩ := discardAll_subsumesV h (xSubsumesV_empty_of_subsumes hsub)
  ⟨Γ', hmem, h'.toSubsumes⟩

/-- **And the `Discard` run respecting clause (3) replays**: the cut is the same position in the
poorer system (`XSubN.split_cons`), the rule standing there is discardable at one exactly when at
the other (`xDiscardable_congr`), and the run from the first step replays as any `Discard` run
does. -/
theorem policyAll_repl [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {V : Set (Sigma α)} {k : Nat} {Δ Δ' : XSystem S α ι}
    (h : Δ' ∈ policyAll k Δ) {ρ σ : Ren S α} {Γ : XSystem S α ι} (hrep : XRepl V ρ σ Γ Δ) :
    ∃ Γ' ∈ policyAll k Γ, XRepl V ρ σ Γ' Δ' ∧ XEqnTrack (xRen ρ Γ) Δ (xRen ρ Γ') Δ' := by
  obtain ⟨hinv, hfix, hsubN⟩ := hrep
  -- at the renamed source the comparison has no renaming left
  suffices hsuff : ∃ Γ'' ∈ policyAll k (xRen ρ Γ), XSubN Γ'' Δ' ∧ XEqnTrack (xRen ρ Γ) Δ Γ'' Δ' by
    obtain ⟨Γ'', hΓ'', hsub'', htrack''⟩ := hsuff
    refine ⟨xRen σ Γ'', ?_, ⟨hinv, hfix, ?_⟩, ?_⟩
    · have hpol := xPolicyRun_ren hinv.symm (policyAll_sound hΓ'')
      rw [xRen_xRen hinv.left] at hpol
      exact policyAll_complete hpol
    · rw [xRen_xRen hinv.right]; exact hsub''
    · rw [xRen_xRen hinv.right]; exact htrack''
  unfold policyAll at h
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    obtain ⟨τ, M, t, rfl, hΔ, hlen, -, -⟩ := policyCut_eq_some hpc
    subst hΔ
    rw [List.mem_flatMap] at h
    obtain ⟨Δ₁, hΔ₁, h⟩ := h
    obtain ⟨N, hN, rfl⟩ := mem_discardAt_know_iff.mp hΔ₁
    obtain ⟨A, B, hdec, hA, hB, hsubAB⟩ := hsubN.split_cons rfl rfl
    have hsub₁ : XSubN (A ++ XItem.eqn [] N M :: B) (Λ₁ ++ XItem.eqn [] N M :: Λ₂) :=
      XSubN.cons_mid hA hB hsubAB.2 _
    obtain ⟨Γ'', hΓ'', hrep'', htrack''⟩ := discardAll_repl h (xRepl_of_subN (V := V) hsub₁)
    simp only [xRen_id] at htrack''
    have hsub'' := hrep''.sub
    rw [xRen_id] at hsub''
    refine ⟨Γ'', policyAll_complete ?_, hsub'', ?_⟩
    · exact xPolicyRun_of_step hdec (xFrameList_eq_of_dropSlack_eq hA ▸ hlen)
        (xDiscardable_congr hA hB hN) (discardAll_sound hΓ'')
    · rw [hdec]
      exact xEqnTrack_discard.trans htrack'' fun _ hrc =>
        xAbsorbs_of_xDiscardStar (discardAll_sound h) hrc
  case h_2 hpc =>
    obtain ⟨Γ'', hΓ'', hrep'', htrack''⟩ := discardAll_repl h (xRepl_of_subN (V := V) hsubN)
    simp only [xRen_id] at htrack''
    have hsub'' := hrep''.sub
    rw [xRen_id] at hsub''
    refine ⟨Γ'', policyAll_complete (xPolicyRun_of_not ?_ (discardAll_sound hΓ'')), hsub'',
      htrack''⟩
    rintro ⟨Λ₁, Λ₂, τ, M, t, N, hdec, hlen, hnv, hN⟩
    obtain ⟨A, B, hΔ, hA, hB⟩ :=
      exists_split_cons_of_dropSlack (Γ := Δ) (by rw [← hsubN.1, hdec]) (it := XItem.know M t) rfl
    exact policyCut_eq_none hpc hΔ (xFrameList_eq_of_dropSlack_eq hA ▸ hlen) hnv
      (xDiscardable_congr hA hB hN)

theorem policyAll_subsumesV [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {V : Set (Sigma α)} {k : Nat} {Δ Δ' : XSystem S α ι}
    (h : Δ' ∈ policyAll k Δ) {Γ : XSystem S α ι} (hsub : XSubsumesV V Γ Δ) :
    ∃ Γ' ∈ policyAll k Γ, XSubsumesV V Γ' Δ' :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Γ', hmem, hrep, _⟩ := policyAll_repl h h'
  ⟨Γ', hmem, hrep.toSubsumesV⟩

theorem policyAll_subsumes [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {k : Nat} {Δ Δ' : XSystem S α ι}
    (h : Δ' ∈ policyAll k Δ) {Γ : XSystem S α ι} (hsub : XSubsumes Γ Δ) :
    ∃ Γ' ∈ policyAll k Γ, XSubsumes Γ' Δ' :=
  let ⟨Γ', hmem, h'⟩ := policyAll_subsumesV h (xSubsumesV_empty_of_subsumes hsub)
  ⟨Γ', hmem, h'.toSubsumes⟩

section RunReplays

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]

/-- **Every main step of the four replays**, at a system with fewer normality conditions. -/
theorem mainSteps₄_subN {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ mainSteps₄ fuel R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ fuel R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at hΘ
  rcases hΘ with ((hΘ | hΘ) | hΘ) | hΘ
  · exact stepConstrain_subN h hΘ
  · exact stepNarrow_subN hvarsR h hΘ
  · exact stepRelate_subN h hΘ
  · exact stepContext₂_subN hvarsR h hΘ

/-- **And under subsumption**, the renaming taken out by the covering — which keeps the fixed set,
a set of variables the poorer system has introduced. -/
theorem mainSteps₄_repl {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {V : Set (Sigma α)}
    {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι} (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : Θ ∈ mainSteps₄ fuel R₀ Δ) :
    ∃ Θ' ∈ mainSteps₄ fuel R₀ Γ, ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
      XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := mainSteps₄_subN hvarsR h.sub hΘ
  obtain ⟨Θ', hmem, hren⟩ := hcov V
    (subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix) Γ
    (xRenEq_xRen_of_fix h.inv h.fix Γ).symm
  obtain ⟨ρ₂, σ₂, hinv₂, hfix₂, rfl⟩ := hren
  refine ⟨xRen ρ₂ Θ'', hmem, σ₂, ρ₂, ⟨hinv₂.symm, hinv₂.fix_symm hfix₂, ?_⟩, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack

theorem mainSteps₄_subsumesV {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {V : Set (Sigma α)}
    {Γ Δ Θ : XSystem S α ι} (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : Θ ∈ mainSteps₄ fuel R₀ Δ) : ∃ Θ' ∈ mainSteps₄ fuel R₀ Γ, XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨Θ', hmem, _, _, hrep, _⟩ := mainSteps₄_repl hvarsR h' hV hΘ
  ⟨Θ', hmem, hrep.toSubsumesV⟩

theorem mainSteps₄_subsumes {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {Γ Δ Θ : XSystem S α ι}
    (h : XSubsumes Γ Δ) (hΘ : Θ ∈ mainSteps₄ fuel R₀ Δ) :
    ∃ Θ' ∈ mainSteps₄ fuel R₀ Γ, XSubsumes Θ' Θ :=
  let ⟨Θ', hmem, h'⟩ :=
    mainSteps₄_subsumesV hvarsR (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨Θ', hmem, h'.toSubsumes⟩

/-- **So does a `Context-1` step with its data**, the cut kept. -/
theorem stepContext₁Data_repl {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {V : Set (Sigma α)}
    {ρ σ : Ren S α} {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XRepl V ρ σ Γ Δ)
    (hV : V ⊆ xKeep Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data fuel R₀ Γ ∧
      (xFrameList c₁').length = (xFrameList c₁).length ∧
      ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧ XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := stepContext₁Data_subN hvarsR h.sub hΘ
  obtain ⟨c₁', it', Θ', hmem, hk, hren⟩ := hcov V
    (subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix) Γ
    (xRenEq_xRen_of_fix h.inv h.fix Γ).symm
  obtain ⟨ρ₂, σ₂, hinv₂, hfix₂, rfl⟩ := hren
  refine ⟨c₁', it', xRen ρ₂ Θ'', hmem, hk, σ₂, ρ₂, ⟨hinv₂.symm, hinv₂.fix_symm hfix₂, ?_⟩, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack

theorem stepContext₁Data_subsumesV {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat} {V : Set (Sigma α)}
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data fuel R₀ Γ ∧
      (xFrameList c₁').length = (xFrameList c₁).length ∧ XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨c₁', it', Θ', hmem, hk, _, _, hrep, _⟩ := stepContext₁Data_repl hvarsR h' hV hΘ
  ⟨c₁', it', Θ', hmem, hk, hrep.toSubsumesV⟩

theorem stepContext₁Data_subsumes {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {fuel : Nat}
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubsumes Γ Δ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data fuel R₀ Γ ∧
      (xFrameList c₁').length = (xFrameList c₁).length ∧ XSubsumes Θ' Θ :=
  let ⟨c₁', it', Θ', hmem, hk, h'⟩ := stepContext₁Data_subsumesV hvarsR
    (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨c₁', it', Θ', hmem, hk, h'.toSubsumes⟩

/-- **Every pre-resolution step replays.** -/
theorem preSteps_subN {fuel : Nat} {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ preSteps fuel Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered fuel Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  rw [preSteps, List.mem_append, List.mem_append] at hΘ
  rcases hΘ with (hΘ | hΘ) | hΘ
  · exact stepCoalesce_subN h hΘ
  · exact stepImitate_subN h hΘ
  · exact stepProject_subN h hΘ

theorem preSteps_repl {fuel : Nat} {V : Set (Sigma α)} {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι}
    (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ) (hΘ : Θ ∈ preSteps fuel Δ) :
    ∃ Θ' ∈ preSteps fuel Γ, ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
      XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := preSteps_subN h.sub hΘ
  obtain ⟨Θ', hmem, hren⟩ := hcov V
    (subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix) Γ
    (xRenEq_xRen_of_fix h.inv h.fix Γ).symm
  obtain ⟨ρ₂, σ₂, hinv₂, hfix₂, rfl⟩ := hren
  refine ⟨xRen ρ₂ Θ'', hmem, σ₂, ρ₂, ⟨hinv₂.symm, hinv₂.fix_symm hfix₂, ?_⟩, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack

theorem preSteps_subsumesV {fuel : Nat} {V : Set (Sigma α)} {Γ Δ Θ : XSystem S α ι}
    (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ) (hΘ : Θ ∈ preSteps fuel Δ) :
    ∃ Θ' ∈ preSteps fuel Γ, XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨Θ', hmem, _, _, hrep, _⟩ := preSteps_repl h' hV hΘ
  ⟨Θ', hmem, hrep.toSubsumesV⟩

theorem preSteps_subsumes {fuel : Nat} {Γ Δ Θ : XSystem S α ι} (h : XSubsumes Γ Δ)
    (hΘ : Θ ∈ preSteps fuel Δ) : ∃ Θ' ∈ preSteps fuel Γ, XSubsumes Θ' Θ :=
  let ⟨Θ', hmem, h'⟩ :=
    preSteps_subsumesV (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨Θ', hmem, h'.toSubsumes⟩

variable [Nonempty ι]

/-- **The run to saturation replays**: step by step, the pre-resolved end being pre-resolved at
the poorer side too (`XSubsumes.preResolved`), and the fixed set staying inside the domain
(`xSoDom_mono_of_xStep`). -/
theorem preSat_repl {fuel : Nat} {V : Set (Sigma α)} : ∀ {Θ Δ : XSystem S α ι},
    Δ ∈ preSat fuel Θ → ∀ {ρ σ : Ren S α} {Θ' : XSystem S α ι}, XRepl V ρ σ Θ' Θ →
      V ⊆ xKeep Θ' → ∃ Δ' ∈ preSat fuel Θ', ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Δ' Δ ∧
        XEqnTrack (xRen ρ Θ') Θ (xRen ρ' Δ') Δ := by
  intro Θ
  refine preSat.induct fuel (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
    ∀ {ρ σ : Ren S α} {Θ' : XSystem S α ι}, XRepl V ρ σ Θ' Θ → V ⊆ xKeep Θ' →
      ∃ Δ' ∈ preSat fuel Θ', ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Δ' Δ ∧
        XEqnTrack (xRen ρ Θ') Θ (xRen ρ' Δ') Δ) ?_ Θ
  intro Θ ih Δ h ρ σ Θ' hrep hV
  rw [preSat, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨x, -, h⟩
  · split at h
    case isTrue hres =>
      rw [List.mem_singleton] at h
      subst h
      exact ⟨Θ', self_mem_preSat (test_of_preResolved
        (hrep.toSubsumesV.toSubsumes.preResolved (preResolved_of_test hres))), ρ, σ, hrep,
        XEqnTrack.refl _ _⟩
    case isFalse => exact absurd h (by simp)
  · obtain ⟨Θ₁', hmem, ρ₁, σ₁, hrep₁, htrack₁⟩ := preSteps_repl hrep hV x.2
    obtain ⟨Δ', hΔ', ρ', σ', hrep', htrack'⟩ :=
      ih x h hrep₁ (hV.trans (xKeep_mono_of_xStep (preSteps_sound hmem)))
    exact ⟨Δ', mem_preSat_of_step hmem hΔ', ρ', σ', hrep',
      htrack₁.trans htrack' fun _ hrc => xAbsorbs_of_xPreStar (preSat_sound h).1 hrc⟩

theorem preSat_subsumesV {fuel : Nat} {V : Set (Sigma α)} {Θ Δ : XSystem S α ι}
    (h : Δ ∈ preSat fuel Θ) {Θ' : XSystem S α ι} (hsub : XSubsumesV V Θ' Θ) (hV : V ⊆ xKeep Θ') :
    ∃ Δ' ∈ preSat fuel Θ', XSubsumesV V Δ' Δ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Δ', hmem, _, _, hrep, _⟩ := preSat_repl h h' hV
  ⟨Δ', hmem, hrep.toSubsumesV⟩

theorem preSat_subsumes {fuel : Nat} {Θ Δ : XSystem S α ι} (h : Δ ∈ preSat fuel Θ)
    {Θ' : XSystem S α ι} (hsub : XSubsumes Θ' Θ) : ∃ Δ' ∈ preSat fuel Θ', XSubsumes Δ' Δ :=
  let ⟨Δ', hmem, h'⟩ := preSat_subsumesV h (xSubsumesV_empty_of_subsumes hsub) (Set.empty_subset _)
  ⟨Δ', hmem, h'.toSubsumes⟩

/-- **An assignment absorbing a chain's end absorbs its start**, each phase being sound. -/
theorem Lit.absorbs {E R₀ : RuleList S α} {fuel : Nat} {rc : Subst S α α} :
    ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E fuel R₀ n Γ Λ → XAbsorbs rc Λ → XAbsorbs rc Γ
  | _, _, _, .zero _, h => h
  | _, _, _, .phase _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ))
      (xAbsorbs_of_xPreStar (preSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') (Lit.absorbs hrest h)))
  | _, _, _, .phase₁ _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)))
      (xAbsorbs_of_xPreStar (preSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar (Lit.absorbs hrest h)))

/-- **A literal chain replays**, phase by phase, with the same number of phases: the renaming at
the end fixes any set of variables the poorer start keeps, and every equation of the richer end is
one of the poorer end's or reads, under an assignment absorbing the richer end's records, as one
the richer start had and the poorer had not. -/
theorem Lit.repl {E R₀ : RuleList S α} (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {fuel : Nat} {V : Set (Sigma α)} : ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E fuel R₀ n Γ Λ →
      ∀ {ρ σ : Ren S α} {Γ' : XSystem S α ι}, XRepl V ρ σ Γ' Γ → V ⊆ xKeep Γ' →
        ∃ (Λ' : XSystem S α ι) (ρ' σ' : Ren S α), Lit E fuel R₀ n Γ' Λ' ∧ XRepl V ρ' σ' Λ' Λ ∧
          XEqnTrack (xRen ρ Γ') Γ (xRen ρ' Λ') Λ
  | _, _, _, .zero _, ρ, σ, Γ', h, _ => ⟨Γ', ρ, σ, .zero Γ', h, XEqnTrack.refl _ _⟩
  | _, _, _, .phase hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨Θ', hΘ', ρ₁, σ₁, hrepΘ, htrackΘ⟩ := mainSteps₄_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' :=
      hV.trans (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ')))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := preSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (preSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := discardAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := Lit.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (discardAll_sound hΔ₂')))
    refine ⟨Λ', ρ', σ', .phase (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂' hrest',
      hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (preSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') hrc).trans htrackΛ
      fun _ hrc => hrest.absorbs hrc
  | _, _, _, .phase₁ hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨c₁', it', Θ', hΘ', hk, ρ₁, σ₁, hrepΘ, htrackΘ⟩ :=
      stepContext₁Data_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' := hV.trans (xKeep_mono_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ'))))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := preSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (preSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := policyAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := Lit.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (policyAll_sound hΔ₂').toStar))
    rw [← hk] at hΔ₂'
    refine ⟨Λ', ρ', σ', .phase₁ (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂'
      hrest', hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (preSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar hrc).trans
      htrackΛ fun _ hrc => hrest.absorbs hrc

theorem Lit.subsumesV {E R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {fuel : Nat} {V : Set (Sigma α)} {n : Nat} {Γ Λ : XSystem S α ι} (h : Lit E fuel R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumesV V Γ' Γ) (hV : V ⊆ xKeep Γ') :
    ∃ Λ' : XSystem S α ι, Lit E fuel R₀ n Γ' Λ' ∧ XSubsumesV V Λ' Λ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Λ', _, _, hlit, hrep, _⟩ := Lit.repl hvarsR h h' hV
  ⟨Λ', hlit, hrep.toSubsumesV⟩

theorem Lit.subsumes {E R₀ : RuleList S α} (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {fuel : Nat} {n : Nat} {Γ Λ : XSystem S α ι} (h : Lit E fuel R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumes Γ' Γ) :
    ∃ Λ' : XSystem S α ι, Lit E fuel R₀ n Γ' Λ' ∧ XSubsumes Λ' Λ :=
  let ⟨Λ', hlit, h'⟩ :=
    Lit.subsumesV hvarsR h (xSubsumesV_empty_of_subsumes hsub) (Set.empty_subset _)
  ⟨Λ', hlit, h'.toSubsumes⟩

end RunReplays

/-! ## Completeness of the pruning

The induction is on the number of phases of a literal chain to a resolved system, at a fixed
`Discard`-run start: if the chain's first phase is pruned, the source subsumes the pre-resolved
system, the rest of the chain replays from the source with one phase fewer, and the induction
hypothesis applies at the same start; if it is not pruned, the search descends into it and the
hypothesis applies at the phase's end. At a resolved system the test cannot answer `false`. -/

section Complete

/-- **A resolved system does not fail the resolvedness test.** Its three finite clauses hold of a
resolved system, and a disequality the oracle settles negatively would be a convertible pair. -/
theorem neqTest?_eq_some_false [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] {fuel : Nat} {E : RuleList S α} :
    ∀ {Γ : XSystem S α ι}, neqTest? fuel E Γ = some false →
      ∃ (τ : S.Srt) (u v : Val S α ι τ), XItem.neq u v ∈ Γ ∧
        convDec? E fuel (u default) (v default) = some true
  | [], h => by simp [neqTest?] at h
  | it :: rest, h => by
    cases it with
    | neq u v =>
      have h' : (match convDec? E fuel (u default) (v default) with
          | some true => some false
          | some false => neqTest? fuel E rest
          | none => none) = some false := h
      cases hc : convDec? E fuel (u default) (v default) with
      | none => rw [hc] at h'; exact absurd h' (by simp)
      | some b =>
        cases b with
        | true => exact ⟨_, u, v, List.mem_cons_self .., hc⟩
        | false =>
          rw [hc] at h'
          obtain ⟨τ, u', v', hit, hc'⟩ := neqTest?_eq_some_false h'
          exact ⟨τ, u', v', List.mem_cons_of_mem _ hit, hc'⟩
    | _ =>
      obtain ⟨τ, u', v', hit, hc'⟩ := neqTest?_eq_some_false (Γ := rest) h
      exact ⟨τ, u', v', List.mem_cons_of_mem _ hit, hc'⟩

theorem isEq_of_isEqTest {it : XItem S α ι} (h : isEqTest it = true) : XItem.IsEq it := by
  cases it <;> simp [isEqTest, XItem.IsEq] at h ⊢

theorem resolvedTest?_ne_some_false [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Fintype ι] [Subsingleton ι] {E R₀ : RuleList S α} {fuel : Nat}
    (hconf : Confluent E.toRules) {Λ : XSystem S α ι}
    (hres : XResolved E.toRules (renClosureInj R₀.toRules) Λ) :
    resolvedTest? fuel E R₀ Λ ≠ some false := by
  intro h
  rw [resolvedTest?] at h
  split at h
  case isTrue =>
    obtain ⟨τ, u, v, hit, hconv⟩ := neqTest?_eq_some_false h
    exact hres.neq hit default ((convDec?_sound hconf hconv).mp rfl)
  case isFalse hc =>
    refine hc ?_
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨test_of_preResolved hres.pre, ?_⟩,
      normTest_of_norm fun τ t ht i => hres.of_renClosureInj.norm ht i⟩
    refine List.all_eq_true.mpr fun it hit => ?_
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun hc' => hres.noEq it hit (isEq_of_isEqTest hc')

section VerJoin

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Fintype ι] {E R₀ : RuleList S α} {fuel : Nat}

/-- **A lazy join is `unsat` only when both sides are**: a first side exhibiting a system is kept
as it stands, and is not `unsat`. -/
theorem Ver.joinThen_eq_unsat {Γ : XSystem S α ι} {a : Ver E R₀ fuel Γ}
    {b : Unit → Ver E R₀ fuel Γ} (h : (Ver.joinThen a b).1 = .unsat) :
    a.1 = .unsat ∧ (b ()).1 = .unsat := by
  unfold Ver.joinThen at h
  split at h
  case isTrue hf =>
    rw [h] at hf
    exact absurd hf (by simp [Verdict.isFound])
  case isFalse => exact Verdict.join_eq_unsat h

/-- **A join over a list is not `unsat` once one of its members is not**, wherever the fold
stopped: before the member, at a system exhibited; or at the end, with the member's verdict
joined in. -/
theorem Ver.joinOver_ne_unsat_of_mem {Γ : XSystem S α ι} {β : Type} :
    ∀ {L : List β} {f : {x // x ∈ L} → Ver E R₀ fuel Γ} {x : β} (hx : x ∈ L),
      (f ⟨x, hx⟩).1 ≠ .unsat → (Ver.joinOver L f).1 ≠ .unsat
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, f, x, hx, hne => by
    intro h
    obtain ⟨h₁, h₂⟩ := Ver.joinThen_eq_unsat h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hne h₁
    · exact Ver.joinOver_ne_unsat_of_mem (f := fun y' => f ⟨y'.1, List.mem_cons_of_mem y y'.2⟩)
        hx' hne h₂

end VerJoin

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **A phase of the four rules the search does not prune is not `unsat`** once its recursion at
some `Discard`-run end is not. -/
theorem phaseFour_ne_unsat (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    (rec : Rec D E fuel Γ) {Θ Δ₁ Γ₂ : XSystem S α ι} (hΘ : Θ ∈ mainSteps₄ fuel R₀ Γ)
    (hΔ₁ : Δ₁ ∈ preSat fuel Θ) (hsub : subsumesTest Γ Δ₁ = false) (hΓ₂ : Γ₂ ∈ discardAll Δ₁)
    (hrec : ∀ (hinv : SearchInv R₀ F Γ₂)
      (hlt : measT D.R D.Z D.Cst Γ₂ default < measT D.R D.Z D.Cst Γ default),
      (rec Γ₂ hinv hlt).1 ≠ .unsat) :
    (phaseFour D Γ hΓ rec).1 ≠ .unsat := by
  unfold phaseFour
  refine Ver.joinOver_ne_unsat_of_mem hΘ ?_
  dsimp only
  refine Ver.joinOver_ne_unsat_of_mem hΔ₁ ?_
  dsimp only
  split
  case isTrue hsub' => rw [hsub] at hsub'; exact absurd hsub' (by simp)
  case isFalse =>
    refine Ver.joinOver_ne_unsat_of_mem hΓ₂ ?_
    exact hrec _ _

/-- **And a `Context-1` phase the search does not prune is not `unsat`** either — neither at the
pre-resolved system nor at the cut — once its recursion at some end of a run respecting clause (3)
is not. -/
theorem phaseCtx₁_ne_unsat (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    (rec : Rec D E fuel Γ) {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ Δ₁ Γ₂ : XSystem S α ι}
    (hx : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Γ) (hΔ₁ : Δ₁ ∈ preSat fuel Θ)
    (hsub : subsumesTest Γ Δ₁ = false) (hpol : policyPrune Γ (xFrameList c₁).length Δ₁ = false)
    (hΓ₂ : Γ₂ ∈ policyAll (xFrameList c₁).length Δ₁)
    (hrec : ∀ (hinv : SearchInv R₀ F Γ₂)
      (hlt : measT D.R D.Z D.Cst Γ₂ default < measT D.R D.Z D.Cst Γ default),
      (rec Γ₂ hinv hlt).1 ≠ .unsat) :
    (phaseCtx₁ D Γ hΓ rec).1 ≠ .unsat := by
  unfold phaseCtx₁
  refine Ver.joinOver_ne_unsat_of_mem hx ?_
  dsimp only
  refine Ver.joinOver_ne_unsat_of_mem hΔ₁ ?_
  dsimp only
  split
  case isTrue hsub' => rw [hsub] at hsub'; exact absurd hsub' (by simp)
  case isFalse =>
    split
    case isTrue hpol' => rw [hpol] at hpol'; exact absurd hpol' (by simp)
    case isFalse =>
      refine Ver.joinOver_ne_unsat_of_mem hΓ₂ ?_
      unfold ctx₁End
      exact hrec _ _

/-- **The induction**: a literal chain of `n` phases to a resolved system, from a system of a list
closed under `Discard` steps — `discardAll Δ`, or `policyAll k Δ` after a `Context-1` step — puts a
system of the same list that the search does not answer `unsat` at. A phase is pruned at the
pre-resolved system, or — for `Context-1` — at the cut, where every run the clause allows passes
through a system the source subsumes (`xSubsumes_cons_slack_mid`); either way the rest of the chain
replays from the source, and its first `Discard` run ends in the list again. -/
theorem exists_ne_unsat_of_lit (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules) :
    ∀ (n : Nat) {P : XSystem S α ι → Prop},
      (∀ {Γ' Γ'' : XSystem S α ι}, P Γ' → Γ'' ∈ discardAll Γ' → P Γ'') →
      ∀ {Γ' Λ : XSystem S α ι}, P Γ' → Lit E fuel R₀ n Γ' Λ →
        XResolved E.toRules (renClosureInj R₀.toRules) Λ →
        ∃ Γ'' : XSystem S α ι, P Γ'' ∧ ∀ hinv : SearchInv R₀ F Γ'',
          (decideFrom D E fuel Γ'' hinv).1 ≠ .unsat := by
  intro n
  induction n with
  | zero =>
    intro P _ Γ' Λ hΓ' hlit hres
    cases hlit
    refine ⟨Γ', hΓ', fun hinv => ?_⟩
    rw [decideFrom]
    split
    case h_1 => simp
    case h_2 => simp [Ver.silent]
    case h_3 hres' => exact absurd hres' (resolvedTest?_ne_some_false hconf hres)
  | succ n ih =>
    intro P hP Γ' Λ hΓ' hlit hres
    cases hlit with
    | @phase _ _ Θ Δ₁ Δ₁' _ _ hΘ hΔ₁ hΔ₁' hrest =>
      by_cases hsub : subsumesTest Γ' Δ₁ = true
      · obtain ⟨Γ'', hΓ'', hsub''⟩ := discardAll_subsumes hΔ₁' (xSubsumes_of_subsumesTest hsub)
        obtain ⟨Λ', hlit', hsubΛ⟩ := Lit.subsumes hvarsR hrest hsub''
        exact ih hP (hP hΓ' hΓ'') hlit' (hsubΛ.resolved hres)
      · refine ⟨Γ', hΓ', fun hinv => ?_⟩
        obtain ⟨Γ₂, hΓ₂, hne⟩ := ih (P := (· ∈ discardAll Δ₁))
          (fun h h' => discardAll_trans h h') hΔ₁' hrest hres
        rw [decideFrom]
        split
        case h_1 => simp
        case h_2 => simp [Ver.silent]
        case h_3 =>
          intro hu
          obtain ⟨h4, -⟩ := Ver.joinThen_eq_unsat hu
          exact phaseFour_ne_unsat D hinv _ hΘ hΔ₁ (Bool.eq_false_iff.mpr hsub) hΓ₂
            (fun hinv' _ => hne hinv') h4
    | @phase₁ _ _ c₁ Θ Δ₁ Δ₁' _ it _ hΘ hΔ₁ hΔ₁' hrest =>
      by_cases hsub : subsumesTest Γ' Δ₁ = true
      · obtain ⟨Γ'', hΓ'', hsub''⟩ := discardAll_subsumes (mem_discardAll_of_policyAll hΔ₁')
          (xSubsumes_of_subsumesTest hsub)
        obtain ⟨Λ', hlit', hsubΛ⟩ := Lit.subsumes hvarsR hrest hsub''
        exact ih hP (hP hΓ' hΓ'') hlit' (hsubΛ.resolved hres)
      · by_cases hpol : policyPrune Γ' (xFrameList c₁).length Δ₁ = true
        · -- pruned at the cut: the run's first step leaves a system the source subsumes
          obtain ⟨Λ₁, Λ₂, jt, hpc, hcut⟩ := policyPrune_eq_true hpol
          obtain ⟨τ, M, t, rfl, -, -, -, -⟩ := policyCut_eq_some hpc
          have hmem := hΔ₁'
          unfold policyAll at hmem
          rw [hpc, List.mem_flatMap] at hmem
          obtain ⟨Δ₂, hΔ₂, hmem⟩ := hmem
          obtain ⟨N, -, rfl⟩ := mem_discardAt_know_iff.mp hΔ₂
          obtain ⟨Γ'', hΓ'', hsub''⟩ := discardAll_subsumes hmem
            (xSubsumes_cons_slack_mid (xSubsumes_of_subsumesTest hcut) rfl)
          obtain ⟨Λ', hlit', hsubΛ⟩ := Lit.subsumes hvarsR hrest hsub''
          exact ih hP (hP hΓ' hΓ'') hlit' (hsubΛ.resolved hres)
        · refine ⟨Γ', hΓ', fun hinv => ?_⟩
          obtain ⟨Γ₂, hΓ₂, hne⟩ := ih (P := (· ∈ policyAll (xFrameList c₁).length Δ₁))
            (fun h h' => mem_policyAll_trans h h') hΔ₁' hrest hres
          rw [decideFrom]
          split
          case h_1 => simp
          case h_2 => simp [Ver.silent]
          case h_3 =>
            intro hu
            obtain ⟨-, h1⟩ := Ver.joinThen_eq_unsat hu
            exact phaseCtx₁_ne_unsat D hinv _ hΘ hΔ₁ (Bool.eq_false_iff.mpr hsub)
              (Bool.eq_false_iff.mpr hpol) hΓ₂ (fun hinv' _ => hne hinv') h1

/-- **Completeness of the pruning**: the decision does not answer `unsat` when the enumerators
derive a resolved system from the start. -/
theorem decideSys_unsat (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules)
    {Γ₀ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (h : decideSys D E fuel Γ₀ hok hav hpre htot hpf = .unsat) {Λ : XSystem S α ι}
    (hstd : XStdEnum E.toRules fuel R₀ Γ₀ Λ)
    (hres : XResolved E.toRules (renClosureInj R₀.toRules) Λ) : False := by
  rw [decideSys] at h
  obtain ⟨Γ₁, hΓ₁, n, Λ', hlit, hren⟩ :=
    exists_lit_of_xStdEnum hstd (Set.empty_subset _) (XRenEq.refl ∅ Γ₀)
  have hres' : XResolved E.toRules (renClosureInj R₀.toRules) Λ' :=
    (xSubsumes_of_renEq_subN hren (XSubN.refl Λ)).resolved hres
  obtain ⟨Γ'', hΓ'', hne⟩ := exists_ne_unsat_of_lit D hvarsR hconf n
    (P := (· ∈ discardAll Γ₀)) (fun h h' => discardAll_trans h h') hΓ₁ hlit hres'
  exact Ver.joinOver_ne_unsat_of_mem hΓ'' (hne _) h

end Search

end Complete

end Compute
