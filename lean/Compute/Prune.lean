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
the search folds over. The chain is read front to back, as the search recurses.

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
theorem exists_preReach_of_xPreEnum {Θ Λ : XSystem S α ι}
    (h : XPreEnum Θ Λ) {V : Set (Sigma α)} (hV : V ⊆ xKeep Θ) :
    ∀ {Θ' : XSystem S α ι}, XRenEq V Θ Θ' →
      ∃ Λ' : XSystem S α ι, Relation.ReflTransGen (fun a b => b ∈ preSteps a) Θ' Λ' ∧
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

theorem self_mem_preSat {Θ : XSystem S α ι} (h : preResolvedTest Θ = true) :
    Θ ∈ preSat Θ := by
  rw [preSat]
  refine List.mem_append_left _ ?_
  split
  case isTrue => exact List.mem_singleton_self Θ
  case isFalse hn => exact absurd h hn

theorem mem_preSat_of_step {Θ Δ Λ : XSystem S α ι} (hΔ : Δ ∈ preSteps Θ)
    (h : Λ ∈ preSat Δ) : Λ ∈ preSat Θ := by
  rw [preSat]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨Δ, hΔ⟩, List.mem_attach _ _, h⟩)

theorem mem_preSat_of_reach {Θ Λ : XSystem S α ι}
    (h : Relation.ReflTransGen (fun a b => b ∈ preSteps a) Θ Λ)
    (hres : preResolvedTest Λ = true) : Λ ∈ preSat Θ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact self_mem_preSat hres
  | head hstep _ ih => exact mem_preSat_of_step hstep ih

/-- **The pre-resolved end of an enumerated pre-run is reached by `preSat`**, at any renaming of
the run's start, up to a renaming. -/
theorem preSat_complete {Θ Λ : XSystem S α ι} (h : XPreEnum Θ Λ)
    (hres : XPreResolved Λ) {V : Set (Sigma α)} (hV : V ⊆ xKeep Θ) {Θ' : XSystem S α ι}
    (hren : XRenEq V Θ Θ') : ∃ Λ' ∈ preSat Θ', XRenEq V Λ Λ' := by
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
the pre-run's end a member of `pendSat`, the `Discard` run's end a member of `discardAll` — of
`policyAll` at the step's cut after a `Context-1` step — and the rest a chain from there. -/
inductive Lit (E : RuleList S α) (R₀ : RuleList S α) :
    Nat → XSystem S α ι → XSystem S α ι → Prop
  | /-- No phase. -/
    zero (Γ : XSystem S α ι) : Lit E R₀ 0 Γ Γ
  | /-- One phase of one of the four rules that add no environment rule, at a system a phase is due
    at, then the rest. -/
    phase {n : Nat} {Γ Θ Δ Δ' Λ : XSystem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ) (hΘ : Θ ∈ mainSteps₄ R₀ Γ)
      (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ discardAll Δ) (hrest : Lit E R₀ n Δ' Λ) :
      Lit E R₀ (n + 1) Γ Λ
  | /-- One `Context-1` phase, its `Discard` run respecting clause (3) at the step's cut, then
    the rest. -/
    phase₁ {n : Nat} {Γ c₁ Θ Δ Δ' Λ : XSystem S α ι} {it : XItem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ)
      (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
      (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ) (hrest : Lit E R₀ n Δ' Λ) :
      Lit E R₀ (n + 1) Γ Λ

/-- One more phase at the end, of one of the four rules. -/
theorem Lit.snoc {E : RuleList S α} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ Θ Δ Δ' : XSystem S α ι}, Lit E R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → Θ ∈ mainSteps₄ R₀ Δ₀ →
      Δ ∈ pendSat Θ → Δ' ∈ discardAll Δ → Lit E R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')

/-- And of `Context-1`. -/
theorem Lit.snoc₁ {E : RuleList S α} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ c₁ Θ Δ Δ' : XSystem S α ι} {it : XItem S α ι}, Lit E R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ₀ →
      Δ ∈ pendSat Θ → Δ' ∈ policyAll (xFrameList c₁).length Δ → Lit E R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase₁ ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')

/-- **An enumerated derivation is a literal chain from an end of the opening `Discard` run**, at
any renaming of its start, up to a renaming of its end: each covering supplies the enumerator's own
step at the renamed system — for `Context-1`, with its cut — and the runs follow
(`pendSat_complete`, `discardAll_complete`, `policyAll_complete` with the run renamed by
`xPolicyRun_ren`). The renaming of the end fixes any set of second-order variables the start has
introduced (`xSoDom`), which no rule loses — so the input's own variables, and a solution read at
them, travel to the literal chain's end unchanged. -/
theorem exists_lit_of_xStdEnum {E : RuleList S α} {R₀ : RuleList S α}
    {Γ₀ Λ : XSystem S α ι} (h : XStdEnum E.toRules R₀ Γ₀ Λ) {V : Set (Sigma α)}
    (hV : V ⊆ xKeep Γ₀) :
    ∀ {Γ₀' : XSystem S α ι}, XRenEq V Γ₀ Γ₀' →
      ∃ Γ₁ ∈ discardAll Γ₀', ∃ (n : Nat) (Λ' : XSystem S α ι),
        Lit E R₀ n Γ₁ Λ' ∧ XRenEq V Λ Λ' := by
  induction h with
  | start hdisc =>
    intro Γ₀' hren
    obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
    exact ⟨_, discardAll_complete (xDiscardStar_ren hinv hdisc), 0, _, .zero _,
      xRenEq_xRen_of_fix hinv hfix _⟩
  | phase hstd hopen _ hcov hrun _ hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨Θ', hΘ', hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := pendSat_complete hrun
      (hVΔ.trans (xKeep_mono_of_xMainStep (by assumption))) hΘ
    have hopen' := hopen.of_subsumes
      (xSubsumes_of_renEq_subN (hΔ.mono (Set.empty_subset _)) (XSubN.refl _))
    obtain ⟨ρ₁, σ₁, hinv₁, hfix₁, rfl⟩ := hΛ₁
    exact ⟨Γ₁, hΓ₁, n + 1, _,
      hlit.snoc hopen' hΘ' hΛ₁' (discardAll_complete (xDiscardStar_ren hinv₁ hdisc)),
      xRenEq_xRen_of_fix hinv₁ hfix₁ _⟩
  | phaseCtx₁ hstd hopen _ hcov _ hrun _ hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨c₁, it, Θ', hΘ', hk, hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := pendSat_complete hrun
      (hVΔ.trans (xKeep_mono_of_xMainStep (by assumption))) hΘ
    have hopen' := hopen.of_subsumes
      (xSubsumes_of_renEq_subN (hΔ.mono (Set.empty_subset _)) (XSubN.refl _))
    obtain ⟨ρ₁, σ₁, hinv₁, hfix₁, rfl⟩ := hΛ₁
    refine ⟨Γ₁, hΓ₁, n + 1, _, hlit.snoc₁ hopen' hΘ' hΛ₁' ?_, xRenEq_xRen_of_fix hinv₁ hfix₁ _⟩
    rw [hk]
    exact policyAll_complete (xPolicyRun_ren hinv₁ hdisc)

/-- **A 3-rule literal chain for satisfiability**: phases use `mainStepsSat` (`Constrain` and
`Narrowing`) and `stepContext₁Data` (`Context-1`), omitting `Relate` and `Context-2`. -/
inductive LitSat (E : RuleList S α) (R₀ : RuleList S α) :
    Nat → XSystem S α ι → XSystem S α ι → Prop
  | zero (Γ : XSystem S α ι) : LitSat E R₀ 0 Γ Γ
  | phase {n : Nat} {Γ Θ Δ Δ' Λ : XSystem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ) (hΘ : Θ ∈ mainStepsSat R₀ Γ)
      (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ discardAll Δ) (hrest : LitSat E R₀ n Δ' Λ) :
      LitSat E R₀ (n + 1) Γ Λ
  | phase₁ {n : Nat} {Γ c₁ Θ Δ Δ' Λ : XSystem S α ι} {it : XItem S α ι}
      (hopen : XOpen E.toRules (renClosureInj R₀.toRules) Γ)
      (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
      (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ) (hrest : LitSat E R₀ n Δ' Λ) :
      LitSat E R₀ (n + 1) Γ Λ

theorem LitSat.snoc {E : RuleList S α} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ Θ Δ Δ' : XSystem S α ι}, LitSat E R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → Θ ∈ mainStepsSat R₀ Δ₀ →
      Δ ∈ pendSat Θ → Δ' ∈ discardAll Δ → LitSat E R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc ho hΘ hΔ hΔ')

theorem LitSat.snoc₁ {E : RuleList S α} {R₀ : RuleList S α} :
    ∀ {n : Nat} {Γ Δ₀ c₁ Θ Δ Δ' : XSystem S α ι} {it : XItem S α ι}, LitSat E R₀ n Γ Δ₀ →
      XOpen E.toRules (renClosureInj R₀.toRules) Δ₀ → (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ₀ →
      Δ ∈ pendSat Θ → Δ' ∈ policyAll (xFrameList c₁).length Δ → LitSat E R₀ (n + 1) Γ Δ'
  | _, _, _, _, _, _, _, _, .zero _, ho, hΘ, hΔ, hΔ' => .phase₁ ho hΘ hΔ hΔ' (.zero _)
  | _, _, _, _, _, _, _, _, .phase ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')
  | _, _, _, _, _, _, _, _, .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' hrest, ho, hΘ, hΔ, hΔ' =>
    .phase₁ ho₀ hΘ₀ hΔ₀ hΔ₀' (hrest.snoc₁ ho hΘ hΔ hΔ')

/-- **Every 3-rule enumerated derivation yields a 3-rule literal chain** from an end of the opening
`Discard` run. -/
theorem exists_litSat_of_xStdSatEnum {E : RuleList S α} {R₀ : RuleList S α}
    {Γ₀ Λ : XSystem S α ι} (h : XStdSatEnum E.toRules R₀ Γ₀ Λ) {V : Set (Sigma α)}
    (hV : V ⊆ xKeep Γ₀) :
    ∀ {Γ₀' : XSystem S α ι}, XRenEq V Γ₀ Γ₀' →
      ∃ Γ₁ ∈ discardAll Γ₀', ∃ (n : Nat) (Λ' : XSystem S α ι),
        LitSat E R₀ n Γ₁ Λ' ∧ XRenEq V Λ Λ' := by
  induction h with
  | start hdisc =>
    intro Γ₀' hren
    obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
    exact ⟨_, discardAll_complete (xDiscardStar_ren hinv hdisc), 0, _, .zero _,
      xRenEq_xRen_of_fix hinv hfix _⟩
  | phase hstd hopen _ hcov hrun _ hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨Θ', hΘ', hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := pendSat_complete hrun
      (hVΔ.trans (xKeep_mono_of_xMainStep (by assumption))) hΘ
    have hopen' := hopen.of_subsumes
      (xSubsumes_of_renEq_subN (hΔ.mono (Set.empty_subset _)) (XSubN.refl _))
    obtain ⟨ρ₁, σ₁, hinv₁, hfix₁, rfl⟩ := hΛ₁
    exact ⟨Γ₁, hΓ₁, n + 1, _,
      hlit.snoc hopen' hΘ' hΛ₁' (discardAll_complete (xDiscardStar_ren hinv₁ hdisc)),
      xRenEq_xRen_of_fix hinv₁ hfix₁ _⟩
  | phaseCtx₁ hstd hopen _ hcov _ hrun _ hdisc ih =>
    intro Γ₀' hren
    obtain ⟨Γ₁, hΓ₁, n, Δ', hlit, hΔ⟩ := ih hren
    have hVΔ : V ⊆ xKeep _ := hV.trans (xKeep_mono_of_xStdStar hstd.toStdStar)
    obtain ⟨c₁, it, Θ', hΘ', hk, hΘ⟩ := hcov V (hVΔ.trans (xKeep_subset_xVars _)) Δ' hΔ
    obtain ⟨Λ₁', hΛ₁', hΛ₁⟩ := pendSat_complete hrun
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
    [Subsingleton ι] {Δ Θ : XSystem S α ι} (h : Θ ∈ stepConstrain Δ) :
    ∃ (Δ₁ Δ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ) (σ : Assoc S α),
      Δ = Δ₁ ++ XItem.eq u v :: Δ₂ ∧ (∀ jt ∈ Δ₁, ¬ XItem.IsEq jt) ∧
      unify (eqnOf u v) [] = .success σ ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntroFinset (Δ₁ ++ XItem.eq u v :: Δ₂)) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        q ∉ xSolvedFinset (Δ₁ ++ XItem.eq u v :: Δ₂)) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xSolvedFinset (Δ₁ ++ Δ₂ ++ [XItem.norm u])) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (Δ₁ ++ Δ₂ ++ [XItem.norm u]) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  obtain ⟨Δ₁, Δ₂, _, u, v, hΔ, hno, h⟩ := exists_firstEq_of_mem_stepConstrain h
  cases hu : unify (eqnOf u v) [] with
  | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [constrainAt_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htest =>
      rw [List.mem_singleton] at h
      exact ⟨Δ₁, Δ₂, _, u, v, σ, hΔ, hno, hu, htest.1, htest.2.1, htest.2.2, h⟩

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
    [DecidableEq S.Srt] [Subsingleton ι] {Δ Θ : XSystem S α ι} (h : Θ ∈ stepProject Δ) :
    ∃ (Δ₁ Δ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (tX : Val S α ι τ) (M : Term S α τ)
      (t : Val S α ι τ) (σ : Assoc S α),
      Δ = Δ₁ ++ XItem.ded X tX :: Δ₂ ∧ XItem.know M t ∈ Δ ∧ isApp (tX default) = true ∧
      unify [(⟨τ, t default, tX default⟩ : Rule S α)] [] = .success σ ∧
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
        rw [projectAt_ded_know_of_ne _ _ _ _ _ _ _ hτ] at h
        exact absurd h (by simp)
      case pos =>
        subst hτ
        rw [projectAt_ded_know] at h
        split at h
        case isFalse => exact absurd h (by simp)
        case isTrue happ =>
          cases hu : unify [(⟨_, t default, tX default⟩ : Rule S α)] [] with
          | fail => rw [projectOne_fail hu] at h; exact absurd h (by simp)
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
    [Inhabited ι] [Fintype ι] [Subsingleton ι] {Δ : XSystem S α ι}
    {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} {Θ : XSystem S α ι}
    (h : Θ ∈ narrowOne Δ ρ l) :
    ∃ σ : Assoc S α,
      unify [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] = .success σ ∧
      (∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Δ → ∀ i : ι,
        (⟨S.resSort ρ.head, redex ρ⟩ : STerm S α) ∉ (t i).subterms) ∧
      (∀ p ∈ (redex ρ).varFinset ∪ l.varFinset, p ∉ xSolved Δ) ∧
      (∀ p ∈ (redex ρ).varFinset, p ∈ xPhiVars Δ) ∧
      (∀ p ∈ Assoc.dom σ, p ∉ xIntro Δ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ xSolved Δ) ∧
      FoOk (Assoc.toSubst σ) (narrowSys ρ Δ ++ xNorms ρ) ∧
      Θ = xSubstFo (Assoc.toSubst σ) (narrowSys ρ Δ ++ xNorms ρ) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) := by
  cases hu : unify [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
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
    [Inhabited ι] [Fintype ι] [Fresh S α] [Subsingleton ι] {R₀ : RuleList S α}
    {Δ Θ : XSystem S α ι} (h : Θ ∈ stepNarrow R₀ Δ) :
    ∃ (e : ElemRepl S α) (l : Term S α (S.resSort e.head)) (σ : Assoc S α),
      (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ renClosureInj R₀.toRules ∧
      (∀ y : α (S.resSort e.head), l ≠ Term.var y) ∧
      unify [(⟨S.resSort e.head, redex e, l⟩ : Rule S α)] [] = .success σ ∧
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
  rw [stepNarrow_eq, List.mem_flatMap] at h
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
    · rw [narrowAt_of_ne Δ rfl args hsort] at h
      exact absurd h (by simp)

end StepData

/-! ### The replays, one per rule -/

section Replays

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **`Relate` replays**: the rule it reads is not slack, so the poorer system has it, and the name
minted is fresh there as it was at the richer one. -/
theorem stepRelate_subN {R₀ : RuleList S α} {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepRelate Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨τ, M, t, hit, rfl⟩ := exists_of_mem_stepRelate hΘ
  refine ⟨_, mainCovered_relate (h.mem_of_not_slack hit rfl) fun hc => ?_, h.append_right _, ?_⟩
  · exact Fresh.fresh_notMem _ _ (mem_xVarsFinset.mpr (xVars_mono_of_subset h.subset hc))
  · intro rc _ e he heqn
    rcases List.mem_append.mp he with he | he
    · by_cases hΓ : e ∈ Γ
      · exact Or.inl (List.mem_append_left _ hΓ)
      · exact Or.inr ⟨e, he, heqn, hΓ, rfl⟩
    · exact Or.inl (List.mem_append_right _ he)

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
/-- **`Constrain` replays**: the same unifier at the transported position; the three tests are
freshness conditions, read at the poorer system through the finite twins. -/
theorem stepConstrain_subN_sat [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ) (hΘ : Θ ∈ stepConstrain Δ) :
    ∃ Θ' : XSystem S α ι, MainCoveredSat R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ, u, v, σ, rfl, hno, hu, hintro, himgsol, hfosol, rfl⟩ :=
    exists_of_mem_stepConstrain hΘ
  obtain ⟨A, B, rfl, hA, hB, hsub⟩ := h.split_cons rfl rfl
  have hnoA : ∀ jt ∈ A, ¬ XItem.IsEq jt := fun jt hjt hiseq => by
    have hns : jt.isSlack = false := by cases jt <;> simp_all [XItem.isSlack, XItem.IsEq]
    have hmem : jt ∈ xDropSlack Δ₁ := by
      rw [← hA, xDropSlack, List.mem_filter]
      exact ⟨hjt, by simp [hns]⟩
    rw [xDropSlack, List.mem_filter] at hmem
    exact hno jt hmem.1 hiseq
  have hsub' : XSubN (A ++ B ++ [XItem.norm u]) (Δ₁ ++ Δ₂ ++ [XItem.norm u]) :=
    hsub.append_right _
  refine ⟨_, mainCoveredSat_constrain hnoA hu (unify_spec hu).1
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

theorem stepConstrain_subN [Subsingleton ι] {R₀ : RuleList S α}
    {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ) (hΘ : Θ ∈ stepConstrain Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ :=
  let ⟨Θ', hcov, hsub', htr⟩ := stepConstrain_subN_sat h hΘ
  ⟨Θ', hcov.toMainCovered₄, hsub', htr⟩

/-- **`Coalesce` replays**: two positions to transport and nothing to test. -/
theorem stepCoalesce_subN {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepCoalesce Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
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
theorem stepImitate_subN [Subsingleton ι] {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepImitate Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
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
theorem stepProject_subN [Subsingleton ι] {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ stepProject Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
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

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
/-- **`Narrowing` replays**: the renamed rule and the redex are the richer system's, which the
covering theorem allows — it asks the copy to be fresh and the redex to be a node, and both are
read off the system without its normality conditions. The side condition on `𝒩` reads them
negatively: fewer conditions, fewer subterms to avoid. -/
theorem stepNarrow_subN_sat [Subsingleton ι] {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepNarrow R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCoveredSat R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨e, l, σ, hR, hl, hu, hnorm, hvfo, hphi, hintro, himgsol, hlfresh, hμ, hst, rfl⟩ :=
    exists_of_mem_stepNarrow hΘ
  have hsub : XSubN (narrowSys e Γ ++ xNorms e) (narrowSys e Δ ++ xNorms e) :=
    XSubN.of_map_append (fun it => by cases it <;> rfl) h.1 h.2
  refine ⟨_, mainCoveredSat_narrow hvarsR hR hl hu (unify_spec hu).1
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

theorem stepNarrow_subN [Subsingleton ι] {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepNarrow R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ :=
  let ⟨Θ', hcov, hsub', htr⟩ := stepNarrow_subN_sat hvarsR h hΘ
  ⟨Θ', hcov.toMainCovered₄, hsub', htr⟩

end Replays

/-! ### The two `Context` rules

Both insert their block at a zone end of their own choosing, so the split transported is an append.
The premise bundle travels field by field as `xMainStep_context₁_subN` moves it, the decomposition
is one `decompList` lists, the unifier is §2.2's answer, and the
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

/-- **The unifier the step records is §2.2's answer**, which is what the `Context` coverings ask of
it. -/
theorem contextQ_of_unify [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {cs : List (HoleRule S α ι)} {σ : Assoc S α}
    (hu : unify (ctxMatch cs d.ls) [] = .success σ) :
    ContextQ d (tvOf cs) (Assoc.toSubst σ) (Assoc.dom σ) :=
  ⟨σ, hu, rfl, rfl⟩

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
theorem stepContext₂_data {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ R₀ Γ) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (ctx' : Term S (Hole S α) τ₀) (cs : List (HoleRule S α ι)) (σ : Assoc S α),
      Γ = Γ₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) ∧ d ∈ decompList l ∧
      unify (ctxMatch cs d.ls) [] = .success σ ∧
      Δ = xSubstFo (Assoc.toSubst σ)
          (Γ₁ ++ d.block₂ (ctxYs (Γ₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) ctx' ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₂Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d ctx'
        (rcpOf cs (ctxYs (Γ₁ ++ Γ₂) σ d)) (tvOf cs) (ctxYs (Γ₁ ++ Γ₂) σ d) (Assoc.toSubst σ)
        (Assoc.dom σ) := by
  obtain ⟨c, hc, p, hp, d, hd, ctx', hctx, cs, hcs, h⟩ := mem_stepContext₂_iff.mp h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₂At_fail hu] at h; exact absurd h (by simp)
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
          (pubTerm_of_mem_ctxList hctx) (inst_of_mem_ctxList hctx)
            (by rw [← hΓ]; exact mem_choiceList_of_mem_choiceListU hcs) hu
          htests⟩

/-- **A `Context-1` step the enumerator lists with its data, as that data**: the cut is the first
component, and the rule, the decomposition, the choice and the unifier are read off the
enumerator. -/
theorem stepContext₁Data_data {R₀ : RuleList S α} {Γ c₁ Δ : XSystem S α ι}
    {it : XItem S α ι} (h : (c₁, it, Δ) ∈ stepContext₁Data R₀ Γ) :
    ∃ (Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (cs : List (HoleRule S α ι)) (σ : Assoc S α),
      Γ = c₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars c₁ < dedLevel (c₁ ++ Γ₂) p) ∧ d ∈ decompList l ∧
      unify (ctxMatch cs d.ls) [] = .success σ ∧
      Δ = xSubstFo (Assoc.toSubst σ)
          (c₁ ++ d.block₁ (ctxYs (c₁ ++ Γ₂) σ d) (rcpOf cs (ctxYs (c₁ ++ Γ₂) σ d))
            (rcpOf' cs (ctxYs (c₁ ++ Γ₂) σ d) d.zs) r ++ Γ₂) ++
        xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ) ∧
      XContext₁Prem (renClosureInj R₀.toRules) c₁ Γ₂ (r := r) d
        (rcpOf cs (ctxYs (c₁ ++ Γ₂) σ d)) (rcpOf' cs (ctxYs (c₁ ++ Γ₂) σ d) d.zs) (zcOf d.zs)
        (tvOf cs) (ctxYs (c₁ ++ Γ₂) σ d) (Assoc.toSubst σ) (Assoc.dom σ) := by
  obtain ⟨c, hc, p, hp, d, hd, cs, hcs, h⟩ := mem_stepContext₁Data_iff.mp h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁AtData_fail hu] at h; exact absurd h (by simp)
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
            (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1))
              (by rw [← hΓ]; exact mem_choiceList_of_mem_choiceListU hcs) hu
          htests⟩

/-- **`Context-2` replays.** -/
theorem stepContext₂_subN {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ stepContext₂ R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₁, Δ₂, τ₀, l, r, d, ctx', cs, σ, rfl, hzone, hd, hu, rfl, hprem⟩ :=
    stepContext₂_data hΘ
  obtain ⟨A, B, rfl, hA, hB, hs⟩ := h.split_append rfl
  obtain ⟨hdls, hdys, hdzs⟩ := decomp_eqs_of_mem_decompList hd
  have hN := contextCov₂_of_prem hvarsR hdls hdys hdzs (contextQ_of_unify hu)
    (hprem.subN hA hB hs) (zone_of_dropSlack hA hB hzone)
  refine ⟨_, hN,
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
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubN Γ Δ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₁ R₀ (xFrameList c₁).length Γ Θ' ∧ XSubN Θ' Θ ∧
      XEqnTrack Γ Δ Θ' Θ := by
  obtain ⟨Δ₂, τ₀, l, r, d, cs, σ, rfl, hzone, hd, hu, rfl, hprem⟩ := stepContext₁Data_data hΘ
  obtain ⟨A, B, rfl, hA, hB, hs⟩ := h.split_append rfl
  obtain ⟨hdls, hdys, hdzs⟩ := decomp_eqs_of_mem_decompList hd
  have hN := contextCov₁_of_prem hvarsR hdls hdys hdzs (contextQ_of_unify hu)
    (hprem.subN hA hB hs) (zone_of_dropSlack hA hB hzone)
  refine ⟨_, ?_, XSubN.of_map_append (XItem.isSlack_substFo _) (XSubN.append_mid hA hB hs _).1
    (XSubN.append_mid hA hB hs _).2, ?_⟩
  · rw [← xFrameList_eq_of_dropSlack_eq hA]
    exact hN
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
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ mainSteps₄ R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCovered₄ R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at hΘ
  rcases hΘ with ((hΘ | hΘ) | hΘ) | hΘ
  · exact stepConstrain_subN h hΘ
  · exact stepNarrow_subN hvarsR h hΘ
  · exact stepRelate_subN h hΘ
  · exact stepContext₂_subN hvarsR h hΘ

/-- **And under subsumption**, the renaming taken out by the covering — which keeps the fixed set,
a set of variables the poorer system has introduced. -/
theorem mainSteps₄_repl {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {V : Set (Sigma α)}
    {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι} (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : Θ ∈ mainSteps₄ R₀ Δ) :
    ∃ Θ' ∈ mainSteps₄ R₀ Γ, ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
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
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {V : Set (Sigma α)}
    {Γ Δ Θ : XSystem S α ι} (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : Θ ∈ mainSteps₄ R₀ Δ) : ∃ Θ' ∈ mainSteps₄ R₀ Γ, XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨Θ', hmem, _, _, hrep, _⟩ := mainSteps₄_repl hvarsR h' hV hΘ
  ⟨Θ', hmem, hrep.toSubsumesV⟩

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
/-- **Every satisfiability main step (`Constrain` or `Narrowing`) replays.** -/
theorem mainStepsSat_subN {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ mainStepsSat R₀ Δ) :
    ∃ Θ' : XSystem S α ι, MainCoveredSat R₀ Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  rw [mainStepsSat, List.mem_append] at hΘ
  rcases hΘ with hΘ | hΘ
  · exact stepConstrain_subN_sat h hΘ
  · exact stepNarrow_subN_sat hvarsR h hΘ

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
theorem mainStepsSat_repl {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {V : Set (Sigma α)}
    {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι} (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : Θ ∈ mainStepsSat R₀ Δ) :
    ∃ Θ' ∈ mainStepsSat R₀ Γ, ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
      XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := mainStepsSat_subN hvarsR h.sub hΘ
  obtain ⟨Θ', hmem, hren⟩ := hcov V
    (subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix) Γ
    (xRenEq_xRen_of_fix h.inv h.fix Γ).symm
  obtain ⟨ρ₂, σ₂, hinv₂, hfix₂, rfl⟩ := hren
  refine ⟨xRen ρ₂ Θ'', hmem, σ₂, ρ₂, ⟨hinv₂.symm, hinv₂.fix_symm hfix₂, ?_⟩, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack

theorem mainSteps₄_subsumes {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {Γ Δ Θ : XSystem S α ι}
    (h : XSubsumes Γ Δ) (hΘ : Θ ∈ mainSteps₄ R₀ Δ) :
    ∃ Θ' ∈ mainSteps₄ R₀ Γ, XSubsumes Θ' Θ :=
  let ⟨Θ', hmem, h'⟩ :=
    mainSteps₄_subsumesV hvarsR (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨Θ', hmem, h'.toSubsumes⟩

/-- **So does a `Context-1` step with its data**, the cut kept. -/
theorem stepContext₁Data_repl {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {V : Set (Sigma α)}
    {ρ σ : Ren S α} {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XRepl V ρ σ Γ Δ)
    (hV : V ⊆ xKeep Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data R₀ Γ ∧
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
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) {V : Set (Sigma α)}
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data R₀ Γ ∧
      (xFrameList c₁').length = (xFrameList c₁).length ∧ XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨c₁', it', Θ', hmem, hk, _, _, hrep, _⟩ := stepContext₁Data_repl hvarsR h' hV hΘ
  ⟨c₁', it', Θ', hmem, hk, hrep.toSubsumesV⟩

theorem stepContext₁Data_subsumes {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {Γ Δ c₁ Θ : XSystem S α ι} {it : XItem S α ι} (h : XSubsumes Γ Δ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Δ) :
    ∃ (c₁' : XSystem S α ι) (it' : XItem S α ι) (Θ' : XSystem S α ι),
      (c₁', it', Θ') ∈ stepContext₁Data R₀ Γ ∧
      (xFrameList c₁').length = (xFrameList c₁).length ∧ XSubsumes Θ' Θ :=
  let ⟨c₁', it', Θ', hmem, hk, h'⟩ := stepContext₁Data_subsumesV hvarsR
    (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨c₁', it', Θ', hmem, hk, h'.toSubsumes⟩

/-- **Every pre-resolution step replays.** -/
theorem preSteps_subN {Γ Δ Θ : XSystem S α ι} (h : XSubN Γ Δ)
    (hΘ : Θ ∈ preSteps Δ) :
    ∃ Θ' : XSystem S α ι, PreCovered Γ Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  rw [preSteps, List.mem_append, List.mem_append] at hΘ
  rcases hΘ with (hΘ | hΘ) | hΘ
  · exact stepCoalesce_subN h hΘ
  · exact stepImitate_subN h hΘ
  · exact stepProject_subN h hΘ

theorem preSteps_repl {V : Set (Sigma α)} {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι}
    (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ) (hΘ : Θ ∈ preSteps Δ) :
    ∃ Θ' ∈ preSteps Γ, ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
      XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := preSteps_subN h.sub hΘ
  obtain ⟨Θ', hmem, hren⟩ := hcov V
    (subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix) Γ
    (xRenEq_xRen_of_fix h.inv h.fix Γ).symm
  obtain ⟨ρ₂, σ₂, hinv₂, hfix₂, rfl⟩ := hren
  refine ⟨xRen ρ₂ Θ'', hmem, σ₂, ρ₂, ⟨hinv₂.symm, hinv₂.fix_symm hfix₂, ?_⟩, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack

theorem preSteps_subsumesV {V : Set (Sigma α)} {Γ Δ Θ : XSystem S α ι}
    (h : XSubsumesV V Γ Δ) (hV : V ⊆ xKeep Γ) (hΘ : Θ ∈ preSteps Δ) :
    ∃ Θ' ∈ preSteps Γ, XSubsumesV V Θ' Θ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV h
  let ⟨Θ', hmem, _, _, hrep, _⟩ := preSteps_repl h' hV hΘ
  ⟨Θ', hmem, hrep.toSubsumesV⟩

theorem preSteps_subsumes {Γ Δ Θ : XSystem S α ι} (h : XSubsumes Γ Δ)
    (hΘ : Θ ∈ preSteps Δ) : ∃ Θ' ∈ preSteps Γ, XSubsumes Θ' Θ :=
  let ⟨Θ', hmem, h'⟩ :=
    preSteps_subsumesV (xSubsumesV_empty_of_subsumes h) (Set.empty_subset _) hΘ
  ⟨Θ', hmem, h'.toSubsumes⟩

/-- **Every pending-set pre-resolution step replays**, at a system with fewer slack items:
`ded` items are non-slack, so `findPending` and `findPartnerIn` agree on both systems. -/
theorem pendStepsAt_subN {Γ Δ Θ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : XSubN Γ Δ) (hΘ : Θ ∈ pendStepsAt Δ P) :
    ∃ Θ' : XSystem S α ι, PendCovered Γ P Θ' ∧ XSubN Θ' Θ ∧ XEqnTrack Γ Δ Θ' Θ := by
  unfold pendStepsAt at hΘ
  cases hfp : findPending Δ P with
  | none => rw [hfp] at hΘ; simp at hΘ
  | some s =>
    obtain ⟨Δ₁, it, Δ₂⟩ := s
    rw [hfp] at hΘ
    obtain ⟨hdec, ⟨τ, X, t, rfl, hXP⟩, -⟩ := findPending_eq_some hfp
    dsimp only at hΘ
    obtain ⟨A, B, hfpΓ, hΓdec, hA, hB⟩ := findPending_subN_some h.1 hfp
    have hsAB : ∀ jt ∈ A ++ B, XItem.isSlack jt = true → jt ∈ Δ₁ ++ Δ₂ := by
      intro jt hjt hnjt
      have hΓjt : jt ∈ Γ := by
        rw [hΓdec]; simp only [List.mem_append, List.mem_cons] at hjt ⊢; tauto
      have hΔjt := h.2 jt hΓjt hnjt
      rw [hdec] at hΔjt; simp only [List.mem_append, List.mem_cons] at hΔjt ⊢
      rcases hΔjt with hc | rfl | hc
      · exact Or.inl hc
      · simp [XItem.isSlack] at hnjt
      · exact Or.inr hc
    cases hL : findPartnerIn X t Δ₁ with
    | some sL =>
      obtain ⟨Δ₁a, X', Δ₁b⟩ := sL
      rw [hL, List.mem_singleton] at hΘ; subst hΘ
      obtain ⟨hΔ₁, hne, -⟩ := findPartnerIn_eq_some.mp hL
      obtain ⟨Aa, Ab, hLΓ, hAdec, hAa, hAb⟩ := findPartnerIn_subN_some hA hL
      refine ⟨_, pendCovered_coalLeft hfpΓ (isLeftPartner_iff_findPartnerIn.mpr hLΓ),
        XSubN.of_map (XItem.isSlack_substSo _) ?_ ?_, ?_⟩
      · simp only [xDropSlack_append,
          xDropSlack_cons_not_slack (rfl : XItem.isSlack (XItem.ded X' t) = false),
          xDropSlack_cons_slack (rfl : XItem.isSlack (XItem.solSo X (Term.var X')) = true),
          hAa, hAb, hB]
      · intro jt hjt hnjt
        by_cases hrec : jt = XItem.solSo X (Term.var X')
        · subst hrec; simp only [List.mem_append, List.mem_cons]; tauto
        have hΓjt : jt ∈ Γ := by
          rw [hΓdec, hAdec]; simp only [List.mem_append, List.mem_cons] at hjt ⊢
          rcases hjt with hc | rfl | hc | rfl | hc
          · tauto
          · simp [XItem.isSlack] at hnjt
          · tauto
          · exact absurd rfl hrec
          · tauto
        have hΔjt := h.2 jt hΓjt hnjt
        rw [hdec, hΔ₁] at hΔjt; simp only [List.mem_append, List.mem_cons] at hΔjt ⊢
        rcases hΔjt with (hc | rfl | hc) | rfl | hc
        · tauto
        · simp [XItem.isSlack] at hnjt
        · tauto
        · simp [XItem.isSlack] at hnjt
        · tauto
      · refine xEqnTrack_of_map (f := XItem.substSo (oneSubst X (Term.var X')))
          (L := Aa ++ XItem.ded X' t :: (Ab ++ XItem.solSo X (Term.var X') :: B))
          (L' := Δ₁a ++ XItem.ded X' t :: (Δ₁b ++ XItem.solSo X (Term.var X') :: Δ₂)) ?_ ?_
          (fun _ he => XItem.IsEqn.of_substSo he) ?_
        · intro e he heqn
          refine Or.inr ?_
          rw [hdec, hΔ₁]; simp only [List.mem_append, List.mem_cons] at he ⊢
          rcases he with he | rfl | he | rfl | he
          · tauto
          · exact (heqn : False).elim
          · tauto
          · exact (heqn : False).elim
          · tauto
        · intro e he heqn
          rw [hΓdec, hAdec] at he; simp only [List.mem_append, List.mem_cons] at he ⊢
          rcases he with (he | rfl | he) | rfl | he
          · tauto
          · exact (heqn : False).elim
          · tauto
          · exact (heqn : False).elim
          · tauto
        · intro rc hrc e _ _
          have hX : rc τ X = (Term.var X').subst rc := by
            have h' := hrc τ X ((Term.var X').subst (oneSubst X (Term.var X')))
              (List.mem_map.mpr ⟨XItem.solSo X (Term.var X'),
                by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
            rwa [Term.subst_var, oneSubst_of_ne _ _ _ hne] at h'
          rw [XItem.substSo_substSo, compSo_oneSubst_eq hX]
    | none =>
      rw [hL] at hΘ
      have hLΓ : findPartnerIn X t A = none := (findPartnerIn_subN_none hA).mpr hL
      cases hR : findPartnerIn X t Δ₂ with
      | some sR =>
        obtain ⟨Δ₂a, X', Δ₂b⟩ := sR
        rw [hR, List.mem_singleton] at hΘ; subst hΘ
        obtain ⟨hΔ₂, hne, -⟩ := findPartnerIn_eq_some.mp hR
        obtain ⟨Ba, Bb, hRΓ, hBdec, hBa, hBb⟩ := findPartnerIn_subN_some hB hR
        refine ⟨_, pendCovered_coalRight hfpΓ (isRightPartner_iff_findPartnerIn.mpr ⟨hLΓ, hRΓ⟩),
          XSubN.of_map (XItem.isSlack_substSo _) ?_ ?_, ?_⟩
        · simp only [xDropSlack_append,
            xDropSlack_cons_not_slack (rfl : XItem.isSlack (XItem.ded X t) = false),
            xDropSlack_cons_slack (rfl : XItem.isSlack (XItem.solSo X' (Term.var X)) = true),
            hA, hBa, hBb]
        · intro jt hjt hnjt
          by_cases hrec : jt = XItem.solSo X' (Term.var X)
          · subst hrec; simp only [List.mem_append, List.mem_cons]; tauto
          have hΓjt : jt ∈ Γ := by
            rw [hΓdec, hBdec]; simp only [List.mem_append, List.mem_cons] at hjt ⊢
            rcases hjt with hc | rfl | hc | rfl | hc
            · tauto
            · simp [XItem.isSlack] at hnjt
            · tauto
            · exact absurd rfl hrec
            · tauto
          have hΔjt := h.2 jt hΓjt hnjt
          rw [hdec, hΔ₂] at hΔjt; simp only [List.mem_append, List.mem_cons] at hΔjt ⊢
          rcases hΔjt with hc | rfl | hc | rfl | hc
          · tauto
          · simp [XItem.isSlack] at hnjt
          · tauto
          · simp [XItem.isSlack] at hnjt
          · tauto
        · refine xEqnTrack_of_map (f := XItem.substSo (oneSubst X' (Term.var X)))
            (L := A ++ XItem.ded X t :: (Ba ++ XItem.solSo X' (Term.var X) :: Bb))
            (L' := Δ₁ ++ XItem.ded X t :: (Δ₂a ++ XItem.solSo X' (Term.var X) :: Δ₂b)) ?_ ?_
            (fun _ he => XItem.IsEqn.of_substSo he) ?_
          · intro e he heqn
            refine Or.inr ?_
            rw [hdec, hΔ₂]; simp only [List.mem_append, List.mem_cons] at he ⊢
            rcases he with he | rfl | he | rfl | he
            · tauto
            · exact (heqn : False).elim
            · tauto
            · exact (heqn : False).elim
            · tauto
          · intro e he heqn
            rw [hΓdec, hBdec] at he; simp only [List.mem_append, List.mem_cons] at he ⊢
            rcases he with he | rfl | he | rfl | he
            · tauto
            · exact (heqn : False).elim
            · tauto
            · exact (heqn : False).elim
            · tauto
          · intro rc hrc e _ _
            have hX : rc τ X' = (Term.var X).subst rc := by
              have h' := hrc τ X' ((Term.var X).subst (oneSubst X' (Term.var X)))
                (List.mem_map.mpr ⟨XItem.solSo X' (Term.var X),
                  by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩)
              rwa [Term.subst_var, oneSubst_of_ne _ _ _ hne.symm] at h'
            rw [XItem.substSo_substSo, compSo_oneSubst_eq hX]
      | none =>
        rw [hR] at hΘ
        have hnoΓ : NoPartner A B X t :=
          noPartner_iff_findPartnerIn.mpr ⟨hLΓ, (findPartnerIn_subN_none hB).mpr hR⟩
        cases ht : t default with
        | var x => rw [ht] at hΘ; simp at hΘ
        | app f hf args =>
          rw [ht, List.mem_append] at hΘ
          have hts : t = fun j => Term.app f hf fun i => (fun i (_ : ι) => args i) i j := by
            rw [val_eq_diag t default, ht]
          rcases hΘ with hIm | hPr
          · rw [show imitateAt (xVarsFinset Δ) Δ₁ (XItem.ded X t) Δ₂ =
                imitateOne (xVarsFinset Δ) Δ₁ X hf (fun i (_ : ι) => args i) Δ₂ by
              simp only [imitateAt, ht]] at hIm
            rw [imitateOne] at hIm
            split at hIm
            case isFalse => exact absurd hIm (by simp)
            case isTrue hpub =>
              rw [List.mem_singleton] at hIm; subst hIm
              set Xs := freshFam (xVarsFinset Δ) fun i => S.argSort f i
              have hXnot : (⟨τ, X⟩ : Sigma α) ∉
                  (Term.app f hf fun i => Term.var (Xs i)).varFinset := by
                intro hc
                rw [Term.varFinset_app, Finset.mem_biUnion] at hc
                obtain ⟨i, -, hi⟩ := hc
                rw [Term.varFinset_var, Finset.mem_singleton] at hi
                refine freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Δ) i
                  (mem_xVarsFinset.mpr ?_)
                rw [← hi, hdec]
                exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _
                  (by simp only [xDed_append, mem_xDed_cons, Set.mem_union, XItem.dedVar]; tauto)))
              refine ⟨_, pendCovered_imitate (hts ▸ hfpΓ) (hts ▸ hnoΓ) hpub
                (fun i hc => freshFam_notMem (fun i => S.argSort f i) (xVarsFinset Δ) i
                  (mem_xVarsFinset.mpr (xVars_mono_of_subset h.subset hc)))
                (freshFam_inj (fun i => S.argSort f i) (xVarsFinset Δ)),
                XSubN.of_map (XItem.isSlack_substSo _)
                  (XSubN.block_mid hA hB hsAB _ _).1 (XSubN.block_mid hA hB hsAB _ _).2,
                xEqnTrack_of_map
                  (f := XItem.substSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))))
                  (L := A ++ (List.ofFn fun i => XItem.ded (Xs i) (fun _ => args i)) ++
                    XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: B)
                  (L' := Δ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (fun _ => args i)) ++
                    XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Δ₂) ?_ ?_
                  (fun _ he => XItem.IsEqn.of_substSo he) ?_⟩
              · intro e he heqn
                refine Or.inr ?_
                rw [hdec]; simp only [List.mem_append, List.mem_cons] at he ⊢
                rcases he with (he | he) | rfl | he
                · tauto
                · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he; exact (heqn : False).elim
                · exact (heqn : False).elim
                · tauto
              · intro e he heqn
                rw [hΓdec] at he; simp only [List.mem_append, List.mem_cons] at he ⊢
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
          · obtain ⟨itR, hitR, hPr⟩ := List.mem_flatMap.mp hPr
            cases itR with
            | @know τR M u =>
              by_cases hτ : τR = τ
              case neg =>
                rw [projectAt_ded_know_of_ne _ _ _ _ _ _ _ hτ] at hPr
                exact absurd hPr (by simp)
              case pos =>
                subst hτ
                rw [projectAt_ded_know] at hPr
                simp only [ht, isApp, ↓reduceIte] at hPr
                cases hu : unify [(⟨_, u default, t default⟩ : Rule S α)] [] with
                | fail => rw [projectOne_fail hu] at hPr; exact absurd hPr (by simp)
                | success σ =>
                  rw [projectOne_success hu] at hPr
                  split at hPr
                  case isFalse => exact absurd hPr (by simp)
                  case isTrue htests =>
                    obtain ⟨hleg, hX, hcov, hintro, himgsol, hfosol⟩ := htests
                    rw [List.mem_singleton] at hPr; subst hPr
                    have hsub' : XSubN (A ++ XItem.solSo X M :: B)
                        (Δ₁ ++ XItem.solSo X M :: Δ₂) := XSubN.cons_mid hA hB hsAB _
                    have hsub'' : XSubN (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: B))
                        (xSubstSo (oneSubst X M) (Δ₁ ++ XItem.solSo X M :: Δ₂)) :=
                      XSubN.of_map (XItem.isSlack_substSo _) hsub'.1 hsub'.2
                    have hu' : unify [(⟨_, u default,
                        Term.app f hf fun i => args i⟩ : Rule S α)] [] = .success σ := by
                      rwa [ht] at hu
                    refine ⟨_, pendCovered_project (hts ▸ hfpΓ) (hts ▸ hnoΓ) hu'
                      (unify_spec hu').1 (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp)
                      (fun p hp q hq => unify_img_not_mem_dom hu' hp hq)
                      (h.mem_of_not_slack hitR rfl) (xRecipeOpen_congr hA.symm hleg) hX ?_ ?_ ?_ ?_,
                      XSubN.of_map_append (XItem.isSlack_substFo _) hsub''.1 hsub''.2, ?_⟩
                    rotate_left 4
                    · unfold xSubstFo xSubstSo
                      rw [List.map_map, List.map_map]
                      refine xEqnTrack_of_map_append ?_ ?_
                        (fun _ he => XItem.IsEqn.of_substSo (XItem.IsEqn.of_substFo he)) ?_
                      · intro e he heqn
                        refine Or.inr ?_
                        rw [hdec]; simp only [List.mem_append, List.mem_cons] at he ⊢
                        rcases he with he | rfl | he
                        · tauto
                        · exact (heqn : False).elim
                        · tauto
                      · intro e he heqn
                        rw [hΓdec] at he; simp only [List.mem_append, List.mem_cons] at he ⊢
                        rcases he with he | rfl | he
                        · tauto
                        · exact (heqn : False).elim
                        · tauto
                      · intro rc hrc e _ heqn
                        have hXM : rc τR X = M.subst rc := by
                          have h' := hrc τR X (M.subst (oneSubst X M)) (List.mem_append_left _
                            (List.mem_map.mpr ⟨XItem.solSo X M,
                              by simp only [List.mem_append, List.mem_cons]; tauto, rfl⟩))
                          rwa [subst_oneSubst_self hX] at h'
                        change XItem.substSo rc (XItem.substFo _ (XItem.substSo _ e)) = _
                        rw [XItem.substFo_of_isEqn (XItem.IsEqn.substSo heqn),
                          XItem.substSo_substSo, compSo_oneSubst_eq hXM]
                    · intro p hp
                      rw [xCovered_congr hA]
                      exact mem_xCoveredFinset.mp (hcov p (Val.mem_varsFinset hp))
                    · exact fun p hp hc =>
                        hintro p hp (mem_xIntroFinset.mpr (xIntro_mono h.subset hc))
                    · exact fun p hp q hq hc =>
                        himgsol p hp q hq (mem_xSolvedFinset.mpr (xSolved_mono h.subset hc))
                    · intro p hp
                      refine Assoc.toSubst_eq_var_of_not_mem_dom fun hc => ?_
                      exact hfosol p hc (mem_xSolvedFinset.mpr (xSolved_mono hsub''.subset hp))
            | _ => exact absurd hPr (by simp [projectAt])

theorem pendStepsAt_repl {V : Set (Sigma α)} {ρ σ : Ren S α} {Γ Δ Θ : XSystem S α ι}
    {P : Finset (Sigma α)} (h : XRepl V ρ σ Γ Δ) (hV : V ⊆ xKeep Γ) (hP : P ⊆ xDedVars Δ)
    (hΘ : Θ ∈ pendStepsAt Δ P) :
    ∃ Θ' ∈ pendStepsAt Γ (renFinset σ P), ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Θ' Θ ∧
      XEqnTrack (xRen ρ Γ) Δ (xRen ρ' Θ') Θ ∧
      pendNext Δ Θ P = renFinset ρ' (pendNext Γ Θ' (renFinset σ P)) := by
  obtain ⟨Θ'', hcov, hsub', htrack⟩ := pendStepsAt_subN h.sub hΘ
  obtain ⟨Θ', ρ₂, σ₂, hmem, hinv₂, hagree₂, rfl⟩ := hcov σ ρ h.inv.symm
  rw [xRen_xRen h.inv.left] at hmem
  have hfix' : ∀ p ∈ V, σ₂ p.1 p.2 = p.2 := by
    intro p hp
    have hp' : p ∈ xVars (xRen ρ Γ) :=
      subset_xVars_xRen_of_fix (hV.trans (xKeep_subset_xVars _)) h.fix hp
    have h1 : ρ₂ p.1 p.2 = p.2 := (hagree₂ p hp').trans (h.inv.fix_symm h.fix p hp)
    exact (congrArg (σ₂ p.1) h1.symm).trans (hinv₂.left p.1 p.2)
  have hσ₂Γ : xRen σ₂ Γ = xRen ρ Γ := by
    refine xRen_congr_vars fun p hp => ?_
    have hq : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∈ xVars (xRen ρ Γ) := by
      rw [xVars_xRen]; exact ⟨p, hp, rfl⟩
    have h1 : ρ₂ p.1 (ρ p.1 p.2) = p.2 := by
      rw [hagree₂ ⟨p.1, ρ p.1 p.2⟩ hq, h.inv.left]
    exact (congrArg (σ₂ p.1) h1.symm).trans (hinv₂.left p.1 (ρ p.1 p.2))
  have hσ₂P : renFinset σ₂ (renFinset σ P) = P := by
    ext q
    rw [mem_renFinset_iff hinv₂.symm, mem_renFinset_iff h.inv.symm]
    constructor
    · intro hq
      have hq' : (⟨q.1, ρ q.1 (ρ₂ q.1 q.2)⟩ : Sigma α) ∈ xVars (xRen ρ Γ) := by
        rw [← xDedVars_congr h.sub.1] at hP
        exact xDedVars_subset_xVars (hP hq)
      have h1 : ρ₂ q.1 (ρ q.1 (ρ₂ q.1 q.2)) = ρ₂ q.1 q.2 := by
        rw [hagree₂ _ hq', h.inv.left]
      have h2 : ρ q.1 (ρ₂ q.1 q.2) = q.2 := by
        rw [← hinv₂.left q.1 (ρ q.1 (ρ₂ q.1 q.2)), h1, hinv₂.left]
      rwa [h2] at hq
    · intro hq
      have hq' : q ∈ xVars (xRen ρ Γ) := by
        rw [← xDedVars_congr h.sub.1] at hP
        exact xDedVars_subset_xVars (hP hq)
      have h1 : ρ₂ q.1 q.2 = σ q.1 q.2 := hagree₂ q hq'
      rw [h1, h.inv.right]
      exact hq
  refine ⟨xRen ρ₂ Θ'', hmem, σ₂, ρ₂, ⟨hinv₂.symm, hfix', ?_⟩, ?_, ?_⟩
  · rw [xRen_xRen hinv₂.left]; exact hsub'
  · rw [xRen_xRen hinv₂.left]; exact htrack
  · rw [← pendNext_ren hinv₂.symm, hσ₂Γ, xRen_xRen hinv₂.left, hσ₂P]
    exact pendNext_congr h.sub.1.symm hsub'.1.symm P

variable [Nonempty ι]

/-- **The pending-set pre-resolution sweep replays**, step by step and drop by drop, keeping the
fixed set and the equation tracking. -/
theorem pendSatGo_repl {V : Set (Sigma α)} :
    ∀ {Θ Δ : XSystem S α ι} {P : Finset (Sigma α)},
      Δ ∈ pendSatGo Θ P → P ⊆ xDedVars Θ →
      ∀ {ρ σ : Ren S α} {Θ' : XSystem S α ι}, XRepl V ρ σ Θ' Θ → V ⊆ xKeep Θ' →
        ∃ Δ' ∈ pendSatGo Θ' (renFinset σ P), ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Δ' Δ ∧
          XEqnTrack (xRen ρ Θ') Θ (xRen ρ' Δ') Δ := by
  intro Θ Δ P h hP ρ σ Θ' hrep hV
  induction Θ, P using pendSatGo.induct generalizing Δ ρ σ Θ' with
  | case1 Θ P hfp hpre =>
    rw [pendSatGo] at h
    simp only [hfp, hpre, ↓reduceIte, List.mem_singleton] at h; subst h
    have hfp' : findPending Θ' (renFinset σ P) = none := by
      rw [← xRen_xRen hrep.inv.left Θ', findPending_ren hrep.inv.symm,
        (findPending_subN_none hrep.sub.1 P).mpr hfp]; rfl
    exact ⟨Θ', self_mem_pendSatGo hfp' (test_of_preResolved
      (hrep.toSubsumesV.toSubsumes.preResolved (preResolved_of_test hpre))),
      ρ, σ, hrep, XEqnTrack.refl _ _⟩
  | case2 Θ P hfp hpre =>
    rw [pendSatGo] at h; simp [hfp, hpre] at h
  | case3 Θ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte, ↓reduceDIte] at h
    set p := (pendDropVar Θ P).get hdrop
    have hdv : pendDropVar Θ P = some p := (Option.some_get hdrop).symm
    obtain ⟨Δ', hΔ', ρ', σ', hrep', htrack'⟩ :=
      ih h ((Finset.erase_subset ..).trans hP) hrep hV
    have hfp' : findPending Θ' (renFinset σ P) ≠ none := by
      rw [← xRen_xRen hrep.inv.left Θ', findPending_ren hrep.inv.symm]
      intro hc
      rw [Option.map_eq_none_iff, findPending_subN_none hrep.sub.1 P] at hc
      exact hfp hc
    have hdv' : pendDropVar Θ' (renFinset σ P) = some ⟨p.1, σ p.1 p.2⟩ := by
      rw [← xRen_xRen hrep.inv.left Θ', pendDropVar_ren hrep.inv.symm,
        pendDropVar_subN hrep.sub.1 P, hdv]; rfl
    rw [renFinset_erase hrep.inv.symm] at hΔ'
    refine ⟨Δ', ?_, ρ', σ', hrep', htrack'⟩
    rw [pendSatGo]
    simp only [hfp', hdv', Option.isSome_some, Option.get_some, ↓reduceIte, ↓reduceDIte]
    exact hΔ'
  | case4 Θ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte] at h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨Θ₁', hmem, ρ₁, σ₁, hrep₁, htrack₁, hnext⟩ := pendStepsAt_repl hrep hV hP x.2
    obtain ⟨Δ', hΔ', ρ', σ', hrep', htrack'⟩ :=
      ih x hx (pendNext_subset_xDedVars Θ x.1 P) hrep₁
        (hV.trans (xKeep_mono_of_xStep (pendStepsAt_sound hmem)))
    have hnext' : renFinset σ₁ (pendNext Θ x.1 P) = pendNext Θ' Θ₁' (renFinset σ P) := by
      rw [hnext]
      ext q
      rw [mem_renFinset_iff hrep₁.inv.symm, mem_renFinset_iff hrep₁.inv]
      simp [hrep₁.inv.left]
    rw [hnext'] at hΔ'
    exact ⟨Δ', mem_pendSatGo_of_step hmem hΔ', ρ', σ', hrep',
      htrack₁.trans htrack' fun _ hrc => xAbsorbs_of_xPreStar (pendSatGo_sound hx).1 hrc⟩

theorem pendSat_repl {V : Set (Sigma α)} {Θ Δ : XSystem S α ι} (h : Δ ∈ pendSat Θ)
    {ρ σ : Ren S α} {Θ' : XSystem S α ι} (hrep : XRepl V ρ σ Θ' Θ) (hV : V ⊆ xKeep Θ') :
    ∃ Δ' ∈ pendSat Θ', ∃ ρ' σ' : Ren S α, XRepl V ρ' σ' Δ' Δ ∧
      XEqnTrack (xRen ρ Θ') Θ (xRen ρ' Δ') Δ := by
  obtain ⟨Δ', hΔ', ρ', σ', hrep', htrack⟩ := pendSatGo_repl h Finset.Subset.rfl hrep hV
  have hded : renFinset σ (xDedVars Θ) = xDedVars Θ' := by
    rw [← xDedVars_congr hrep.sub.1, ← xDedVars_xRen hrep.inv.symm, xRen_xRen hrep.inv.left]
  rw [hded] at hΔ'
  exact ⟨Δ', hΔ', ρ', σ', hrep', htrack⟩

/-- **An assignment absorbing a chain's end absorbs its start**, each phase being sound. -/
theorem Lit.absorbs {E R₀ : RuleList S α} {rc : Subst S α α} :
    ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E R₀ n Γ Λ → XAbsorbs rc Λ → XAbsorbs rc Γ
  | _, _, _, .zero _, h => h
  | _, _, _, .phase _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ))
      (xAbsorbs_of_xPreStar (pendSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') (Lit.absorbs hrest h)))
  | _, _, _, .phase₁ _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)))
      (xAbsorbs_of_xPreStar (pendSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar (Lit.absorbs hrest h)))

/-- **A literal chain replays**, phase by phase, with the same number of phases: the renaming at
the end fixes any set of variables the poorer start keeps, and every equation of the richer end is
one of the poorer end's or reads, under an assignment absorbing the richer end's records, as one
the richer start had and the poorer had not. -/
theorem Lit.repl {E R₀ : RuleList S α} (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {V : Set (Sigma α)} : ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E R₀ n Γ Λ →
      ∀ {ρ σ : Ren S α} {Γ' : XSystem S α ι}, XRepl V ρ σ Γ' Γ → V ⊆ xKeep Γ' →
        ∃ (Λ' : XSystem S α ι) (ρ' σ' : Ren S α), Lit E R₀ n Γ' Λ' ∧ XRepl V ρ' σ' Λ' Λ ∧
          XEqnTrack (xRen ρ Γ') Γ (xRen ρ' Λ') Λ
  | _, _, _, .zero _, ρ, σ, Γ', h, _ => ⟨Γ', ρ, σ, .zero Γ', h, XEqnTrack.refl _ _⟩
  | _, _, _, .phase hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨Θ', hΘ', ρ₁, σ₁, hrepΘ, htrackΘ⟩ := mainSteps₄_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' :=
      hV.trans (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ')))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := pendSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (pendSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := discardAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := Lit.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (discardAll_sound hΔ₂')))
    refine ⟨Λ', ρ', σ', .phase (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂' hrest',
      hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (pendSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') hrc).trans htrackΛ
      fun _ hrc => hrest.absorbs hrc
  | _, _, _, .phase₁ hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨c₁', it', Θ', hΘ', hk, ρ₁, σ₁, hrepΘ, htrackΘ⟩ :=
      stepContext₁Data_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' := hV.trans (xKeep_mono_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ'))))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := pendSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (pendSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := policyAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := Lit.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (policyAll_sound hΔ₂').toStar))
    rw [← hk] at hΔ₂'
    refine ⟨Λ', ρ', σ', .phase₁ (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂'
      hrest', hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (pendSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar hrc).trans
      htrackΛ fun _ hrc => hrest.absorbs hrc

theorem Lit.subsumesV {E R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {V : Set (Sigma α)} {n : Nat} {Γ Λ : XSystem S α ι} (h : Lit E R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumesV V Γ' Γ) (hV : V ⊆ xKeep Γ') :
    ∃ Λ' : XSystem S α ι, Lit E R₀ n Γ' Λ' ∧ XSubsumesV V Λ' Λ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Λ', _, _, hlit, hrep, _⟩ := Lit.repl hvarsR h h' hV
  ⟨Λ', hlit, hrep.toSubsumesV⟩

theorem Lit.subsumes {E R₀ : RuleList S α} (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {n : Nat} {Γ Λ : XSystem S α ι} (h : Lit E R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumes Γ' Γ) :
    ∃ Λ' : XSystem S α ι, Lit E R₀ n Γ' Λ' ∧ XSubsumes Λ' Λ :=
  let ⟨Λ', hlit, h'⟩ :=
    Lit.subsumesV hvarsR h (xSubsumesV_empty_of_subsumes hsub) (Set.empty_subset _)
  ⟨Λ', hlit, h'.toSubsumes⟩

theorem LitSat.absorbs {E R₀ : RuleList S α} {rc : Subst S α α} :
    ∀ {n : Nat} {Γ Λ : XSystem S α ι}, LitSat E R₀ n Γ Λ → XAbsorbs rc Λ → XAbsorbs rc Γ
  | _, _, _, .zero _, h => h
  | _, _, _, .phase _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainStepsSat hΘ))
      (xAbsorbs_of_xPreStar (pendSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') (LitSat.absorbs hrest h)))
  | _, _, _, .phase₁ _ hΘ hΔ hΔ' hrest, h =>
    xAbsorbs_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)))
      (xAbsorbs_of_xPreStar (pendSat_sound hΔ).1
        (xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar (LitSat.absorbs hrest h)))

theorem LitSat.repl {E R₀ : RuleList S α} (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {V : Set (Sigma α)} : ∀ {n : Nat} {Γ Λ : XSystem S α ι}, LitSat E R₀ n Γ Λ →
      ∀ {ρ σ : Ren S α} {Γ' : XSystem S α ι}, XRepl V ρ σ Γ' Γ → V ⊆ xKeep Γ' →
        ∃ (Λ' : XSystem S α ι) (ρ' σ' : Ren S α), LitSat E R₀ n Γ' Λ' ∧ XRepl V ρ' σ' Λ' Λ ∧
          XEqnTrack (xRen ρ Γ') Γ (xRen ρ' Λ') Λ
  | _, _, _, .zero _, ρ, σ, Γ', h, _ => ⟨Γ', ρ, σ, .zero Γ', h, XEqnTrack.refl _ _⟩
  | _, _, _, .phase hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨Θ', hΘ', ρ₁, σ₁, hrepΘ, htrackΘ⟩ := mainStepsSat_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' :=
      hV.trans (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainStepsSat hΘ')))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := pendSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (pendSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := discardAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := LitSat.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (discardAll_sound hΔ₂')))
    refine ⟨Λ', ρ', σ', .phase (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂' hrest',
      hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (pendSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (discardAll_sound hΔ') hrc).trans htrackΛ
      fun _ hrc => hrest.absorbs hrc
  | _, _, _, .phase₁ hopen hΘ hΔ hΔ' hrest, ρ, σ, Γ', h, hV => by
    obtain ⟨c₁', it', Θ', hΘ', hk, ρ₁, σ₁, hrepΘ, htrackΘ⟩ :=
      stepContext₁Data_repl hvarsR h hV hΘ
    have hVΘ : V ⊆ xKeep Θ' := hV.trans (xKeep_mono_of_xMainStep
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ'))))
    obtain ⟨Δ₁', hΔ₁', ρ₂, σ₂, hrepΔ, htrackΔ⟩ := pendSat_repl hΔ hrepΘ hVΘ
    have hVΔ : V ⊆ xKeep Δ₁' := hVΘ.trans (xKeep_mono_of_xPreStar (pendSat_sound hΔ₁').1)
    obtain ⟨Δ₂', hΔ₂', hrepΔ', htrackΔ'⟩ := policyAll_repl hΔ' hrepΔ
    obtain ⟨Λ', ρ', σ', hrest', hrepΛ, htrackΛ⟩ := LitSat.repl hvarsR hrest hrepΔ'
      (hVΔ.trans (xKeep_mono_of_xDiscardStar (policyAll_sound hΔ₂').toStar))
    rw [← hk] at hΔ₂'
    refine ⟨Λ', ρ', σ', .phase₁ (hopen.of_subsumes h.toSubsumesV.toSubsumes) hΘ' hΔ₁' hΔ₂'
      hrest', hrepΛ, ?_⟩
    refine ((htrackΘ.trans htrackΔ fun _ hrc => xAbsorbs_of_xPreStar (pendSat_sound hΔ).1 hrc).trans
      htrackΔ' fun _ hrc => xAbsorbs_of_xDiscardStar (policyAll_sound hΔ').toStar hrc).trans
      htrackΛ fun _ hrc => hrest.absorbs hrc

theorem LitSat.subsumesV {E R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {V : Set (Sigma α)} {n : Nat} {Γ Λ : XSystem S α ι} (h : LitSat E R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumesV V Γ' Γ) (hV : V ⊆ xKeep Γ') :
    ∃ Λ' : XSystem S α ι, LitSat E R₀ n Γ' Λ' ∧ XSubsumesV V Λ' Λ :=
  let ⟨_, _, h'⟩ := exists_xRepl_of_subsumesV hsub
  let ⟨Λ', _, _, hlit, hrep, _⟩ := LitSat.repl hvarsR h h' hV
  ⟨Λ', hlit, hrep.toSubsumesV⟩

theorem LitSat.subsumes {E R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {n : Nat} {Γ Λ : XSystem S α ι} (h : LitSat E R₀ n Γ Λ)
    {Γ' : XSystem S α ι} (hsub : XSubsumes Γ' Γ) :
    ∃ Λ' : XSystem S α ι, LitSat E R₀ n Γ' Λ' ∧ XSubsumes Λ' Λ :=
  let ⟨Λ', hlit, h'⟩ :=
    LitSat.subsumesV hvarsR h (xSubsumesV_empty_of_subsumes hsub) (Set.empty_subset _)
  ⟨Λ', hlit, h'.toSubsumes⟩

end RunReplays

/-! ## Completeness of the pruning

The induction is on the number of phases of a literal chain to a resolved system, at a fixed
`Discard`-run start: if the chain's first phase is pruned, the source subsumes the pre-resolved
system, the rest of the chain replays from the source with one phase fewer, and the induction
hypothesis applies at the same start; if it is not pruned, the search descends into it and the
hypothesis applies at the phase's end. At a resolved system the test answers `true`
(`test_of_resolved`). -/

section Complete

section VerJoin

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Fintype ι] {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules}

/-- **A lazy join is `unsat` only when both sides are**: a first side exhibiting a system is kept
as it stands, and is not `unsat`. -/
theorem Ver.joinThen_eq_unsat {Γ : XSystem S α ι} {a : Ver E R₀ hsubE Γ}
    {b : Unit → Ver E R₀ hsubE Γ} (h : (Ver.joinThen a b).1 = .unsat) :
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
    ∀ {L : List β} {f : {x // x ∈ L} → Ver E R₀ hsubE Γ} {x : β} (hx : x ∈ L),
      (f ⟨x, hx⟩).1 ≠ .unsat → (Ver.joinOver L f).1 ≠ .unsat
  | [], _, _, hx, _ => absurd hx List.not_mem_nil
  | y :: ys, f, x, hx, hne => by
    intro h
    obtain ⟨h₁, h₂⟩ := Ver.joinThen_eq_unsat h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hne h₁
    · exact Ver.joinOver_ne_unsat_of_mem (f := fun y' => f ⟨y'.1, List.mem_cons_of_mem y y'.2⟩)
        hx' hne h₂

/-- **State-threading lazy join**: preserves any cache invariant, and returns `unsat` only when
both sides do. -/
theorem Ver.joinThenS_inv {Γ : XSystem S α ι} {P : UnsatCache S α ι → Prop}
    {a : Ver E R₀ hsubE Γ × UnsatCache S α ι}
    {b : UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι}
    (ha : P a.2) (hb : ∀ s, P s → P (b s).2) : P (Ver.joinThenS a b).2 := by
  unfold Ver.joinThenS
  split
  · exact ha
  · exact hb a.2 ha

theorem Ver.joinThenS_eq_unsat {Γ : XSystem S α ι} {a : Ver E R₀ hsubE Γ × UnsatCache S α ι}
    {b : UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι}
    (h : (Ver.joinThenS a b).1.1 = .unsat) :
    a.1.1 = .unsat ∧ (b a.2).1.1 = .unsat := by
  unfold Ver.joinThenS at h
  split at h
  case isTrue hf =>
    rw [h] at hf
    exact absurd hf (by simp [Verdict.isFound])
  case isFalse => exact Verdict.join_eq_unsat h

/-- **State-threading list join**: preserves any cache invariant across all siblings, and if it
returns `unsat` then every member returned `unsat` under a valid cache. -/
theorem Ver.joinOverS_inv {Γ : XSystem S α ι} {β : Type} {P : UnsatCache S α ι → Prop} :
    ∀ {L : List β} {seen : UnsatCache S α ι}
      {f : {x // x ∈ L} → UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι},
      P seen → (∀ x s, P s → P (f x s).2) → P (Ver.joinOverS L seen f).2
  | [], _, _, hseen, _ => hseen
  | y :: _, seen, _, hseen, hf =>
    Ver.joinThenS_inv (hf ⟨y, List.mem_cons_self ..⟩ seen hseen) fun _ hs =>
      Ver.joinOverS_inv hs fun z s' hs' => hf ⟨z.1, List.mem_cons_of_mem y z.2⟩ s' hs'

theorem Ver.joinOverS_eq_unsat {Γ : XSystem S α ι} {β : Type} {P : UnsatCache S α ι → Prop} :
    ∀ {L : List β} {seen : UnsatCache S α ι}
      {f : {x // x ∈ L} → UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι},
      P seen → (∀ x s, P s → P (f x s).2) → (Ver.joinOverS L seen f).1.1 = .unsat →
        ∀ (x : β) (hx : x ∈ L), ∃ s : UnsatCache S α ι, P s ∧ (f ⟨x, hx⟩ s).1.1 = .unsat
  | [], _, _, _, _, _, _, hx => absurd hx List.not_mem_nil
  | y :: _, seen, _, hseen, hf, hu, x, hx => by
    obtain ⟨h₁, h₂⟩ := Ver.joinThenS_eq_unsat hu
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨seen, hseen, h₁⟩
    · exact Ver.joinOverS_eq_unsat (hf ⟨y, List.mem_cons_self ..⟩ seen hseen)
        (fun z _ hs => hf ⟨z.1, List.mem_cons_of_mem y z.2⟩ _ hs) h₂ x hx'

end VerJoin

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules}
  {F : Set (Sigma α)}

/-- **No literal 3-rule satisfiability derivation from `Γ` reaches a resolved system.** -/
def NoLitSat (E R₀ : RuleList S α) (Γ : XSystem S α ι) : Prop :=
  ∀ (n : Nat) (Λ : XSystem S α ι), LitSat E R₀ n Γ Λ →
    ¬ XResolved E.toRules (renClosureInj R₀.toRules) Λ

/-- **A cache invariant**: every cached system satisfies `NoLitSat`. -/
def CacheOk (E R₀ : RuleList S α) (c : UnsatCache S α ι) : Prop :=
  ∀ Δ : XSystem S α ι, c.Mem Δ → NoLitSat E R₀ Δ

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem cacheOk_empty : CacheOk E R₀ (UnsatCache.empty : UnsatCache S α ι) :=
  fun Δ h => absurd h (UnsatCache.not_mem_empty Δ)

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem noLitSat_of_contains (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    {c : UnsatCache S α ι} (hc : CacheOk E R₀ c) {Γ : XSystem S α ι}
    (h : c.contains Γ = true) : NoLitSat E R₀ Γ := by
  obtain ⟨Δ, hΔ, hsub⟩ := UnsatCache.exists_subsumes_of_contains h
  intro n Λ hlit hres
  obtain ⟨Λ', hlit', hsubΛ⟩ := LitSat.subsumes hvarsR hlit hsub
  exact hc Δ hΔ n Λ' hlit' (hsubΛ.resolved hres)

omit [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] in
private theorem joinOverS_insert_inv {Γ : XSystem S α ι} {P : UnsatCache S α ι → Prop}
    {L : List (XSystem S α ι)} {seen : UnsatCache S α ι}
    {f : {z // z ∈ L} → UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι}
    (hseen : P seen) (hf : ∀ z s, P s → P (f z s).2)
    (hins : (∀ z (hz : z ∈ L), ∃ s, P s ∧ (f ⟨z, hz⟩ s).1.1 = .unsat) →
      ∀ s, P s → P (UnsatCache.insertAll L s)) :
    P (let r := Ver.joinOverS L seen f
       if r.1.1.isFound then r else (r.1, UnsatCache.insertAll L r.2)).2 := by
  dsimp only
  have hrP : P (Ver.joinOverS L seen f).2 := Ver.joinOverS_inv hseen hf
  split
  · exact hrP
  · rename_i hnf
    refine hins (fun z hz => Ver.joinOverS_eq_unsat hseen hf ?_ z hz) _ hrP
    cases hv : (Ver.joinOverS L seen f).1.1 with
    | unsat => rfl
    | found Λ => rw [hv] at hnf; exact absurd rfl hnf

theorem phaseFour_eq_unsat_mem (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    {P : UnsatCache S α ι → Prop} (rec : Rec D E hsubE Γ)
    (hrec : ∀ Δ' hΔ' hlt s, P s → P (rec Δ' hΔ' hlt s).2)
    (hins : ∀ {Θ y : XSystem S α ι}, Θ ∈ mainStepsSat R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false →
      (∀ z ∈ discardAll y, ∃ s, P s ∧
        ∀ hinv hlt, (rec z hinv hlt s).1.1 = .unsat) →
      ∀ s, P s → P (UnsatCache.insertAll (discardAll y) s))
    {seen : UnsatCache S α ι} (hseen : P seen)
    (hu : (phaseFour D Γ hΓ rec seen).1.1 = .unsat)
    {Θ Δ₁ : XSystem S α ι} (hΘ : Θ ∈ mainStepsSat R₀ Γ) (hΔ₁ : Δ₁ ∈ pendSat Θ)
    (hsub : subsumesTest Γ Δ₁ = false) :
    ∀ Γ₂ ∈ discardAll Δ₁, ∃ s, P s ∧
      ∀ hinv hlt, (rec Γ₂ hinv hlt s).1.1 = .unsat := by
  have hinner : ∀ (x : {x // x ∈ mainStepsSat R₀ Γ}) (y : {y // y ∈ pendSat x.1}) s, P s →
      P (if hsub : subsumesTest Γ y.1 = true then
          (Ver.silent (E := E) (R₀ := R₀) (hsubE := hsubE) (Γ := Γ) .unsat
            (fun _ h => nomatch h), s)
        else
          let r := Ver.joinOverS (discardAll y.1) s fun z seen₃ =>
            have h₄ : x.1 ∈ mainSteps₄ R₀ Γ := mem_mainSteps₄_of_mainStepsSat x.2
            have hΘ' : x.1 ∈ mainSteps R₀ Γ := mem_mainSteps_of_mainSteps₄ h₄
            have hinv : SearchInv R₀ F z.1 := hΓ.phase D hΘ' y.2 z.2
            have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
              measT_lt_of_mainSteps₄ D hΓ h₄ (xKnowSize_le_of_mem_mainSteps₄ h₄) y.2 z.2
                (Bool.eq_false_iff.mpr hsub)
            let r' := rec z.1 hinv hlt seen₃
            (Ver.ofPhase hΓ.ok (D.clos ▸ xSizePhase_of_mainSteps₄ D hΓ h₄ y.2 z.2) r'.1, r'.2)
          if r.1.1.isFound then r
          else (r.1, UnsatCache.insertAll (discardAll y.1) r.2)).2 := by
    intro x y s hs
    split
    · exact hs
    · rename_i hsub'
      exact joinOverS_insert_inv hs (fun z s' hs' => hrec _ _ _ s' hs') fun hall =>
        hins x.2 y.2 (Bool.eq_false_iff.mpr hsub') fun z hz =>
          let ⟨sz, hsz, hzu⟩ := hall z hz
          ⟨sz, hsz, fun _ _ => hzu⟩
  unfold phaseFour at hu
  obtain ⟨s₁, hs₁, hu₁⟩ := Ver.joinOverS_eq_unsat hseen
    (fun x s hs => Ver.joinOverS_inv hs fun y s' hs' => hinner x y s' hs') hu Θ hΘ
  obtain ⟨s₂, hs₂, hu₂⟩ := Ver.joinOverS_eq_unsat hs₁
    (fun y s hs => hinner ⟨Θ, hΘ⟩ y s hs) hu₁ Δ₁ hΔ₁
  simp only [hsub, Bool.false_eq_true, ↓reduceDIte] at hu₂
  split at hu₂
  · rename_i hf; rw [hu₂] at hf; exact absurd hf (by simp [Verdict.isFound])
  · intro Γ₂ hΓ₂
    dsimp only at hu₂
    obtain ⟨s₃, hs₃, hu₃⟩ :=
      Ver.joinOverS_eq_unsat hs₂ (fun z s' hs' => by dsimp only; exact hrec _ _ _ s' hs')
        hu₂ Γ₂ hΓ₂
    exact ⟨s₃, hs₃, fun _ _ => hu₃⟩

theorem phaseFour_inv (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    {P : UnsatCache S α ι → Prop} (rec : Rec D E hsubE Γ)
    (hrec : ∀ Δ' hΔ' hlt s, P s → P (rec Δ' hΔ' hlt s).2)
    (hins : ∀ {Θ y : XSystem S α ι}, Θ ∈ mainStepsSat R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false →
      (∀ z ∈ discardAll y, ∃ s, P s ∧
        ∀ hinv hlt, (rec z hinv hlt s).1.1 = .unsat) →
      ∀ s, P s → P (UnsatCache.insertAll (discardAll y) s))
    {seen : UnsatCache S α ι} (hseen : P seen) :
    P (phaseFour D Γ hΓ rec seen).2 := by
  unfold phaseFour
  refine Ver.joinOverS_inv hseen fun x s₁ hs₁ => Ver.joinOverS_inv hs₁ fun y s₂ hs₂ => ?_
  split
  · exact hs₂
  · rename_i hsub'
    exact joinOverS_insert_inv hs₂ (fun z s' hs' => hrec _ _ _ s' hs') fun hall =>
      hins x.2 y.2 (Bool.eq_false_iff.mpr hsub') fun z hz =>
        let ⟨sz, hsz, hzu⟩ := hall z hz
        ⟨sz, hsz, fun _ _ => hzu⟩

theorem phaseCtx₁_eq_unsat_mem (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    {P : UnsatCache S α ι → Prop} (rec : Rec D E hsubE Γ)
    (hrec : ∀ Δ' hΔ' hlt s, P s → P (rec Δ' hΔ' hlt s).2)
    (hins : ∀ {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ y : XSystem S α ι},
      (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false → policyPrune Γ (xFrameList c₁).length y = false →
      (∀ z ∈ policyAll (xFrameList c₁).length y, ∃ s, P s ∧
        ∀ hinv hlt, (rec z hinv hlt s).1.1 = .unsat) →
      ∀ s, P s → P (UnsatCache.insertAll (policyAll (xFrameList c₁).length y) s))
    {seen : UnsatCache S α ι} (hseen : P seen)
    (hu : (phaseCtx₁ D Γ hΓ rec seen).1.1 = .unsat)
    {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ Δ₁ : XSystem S α ι}
    (hx : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ) (hΔ₁ : Δ₁ ∈ pendSat Θ)
    (hsub : subsumesTest Γ Δ₁ = false) (hpol : policyPrune Γ (xFrameList c₁).length Δ₁ = false) :
    ∀ Γ₂ ∈ policyAll (xFrameList c₁).length Δ₁, ∃ s, P s ∧
      ∀ hinv hlt, (rec Γ₂ hinv hlt s).1.1 = .unsat := by
  have hinner : ∀ (x : {x // x ∈ stepContext₁Data R₀ Γ}) (y : {y // y ∈ pendSat x.1.2.2}) s, P s →
      P (if hsub : subsumesTest Γ y.1 = true then
          (Ver.silent (E := E) (R₀ := R₀) (hsubE := hsubE) (Γ := Γ) .unsat
            (fun _ h => nomatch h), s)
        else if hpol : policyPrune Γ (xFrameList x.1.1).length y.1 = true then
          (Ver.silent (E := E) (R₀ := R₀) (hsubE := hsubE) (Γ := Γ) .unsat
            (fun _ h => nomatch h), s)
        else
          let r := Ver.joinOverS (policyAll (xFrameList x.1.1).length y.1) s
            (ctx₁End D Γ hΓ rec x y (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol))
          if r.1.1.isFound then r
          else (r.1, UnsatCache.insertAll (policyAll (xFrameList x.1.1).length y.1) r.2)).2 := by
    intro x y s hs
    split
    · exact hs
    · rename_i hsub'
      split
      · exact hs
      · rename_i hpol'
        exact joinOverS_insert_inv hs
          (fun z s' hs' => by unfold ctx₁End; exact hrec _ _ _ s' hs') fun hall =>
          hins x.2 y.2 (Bool.eq_false_iff.mpr hsub') (Bool.eq_false_iff.mpr hpol') fun z hz =>
            let ⟨sz, hsz, hzu⟩ := hall z hz
            ⟨sz, hsz, fun _ _ => hzu⟩
  unfold phaseCtx₁ at hu
  obtain ⟨s₁, hs₁, hu₁⟩ := Ver.joinOverS_eq_unsat hseen
    (fun x s hs => Ver.joinOverS_inv hs fun y s' hs' => hinner x y s' hs') hu (c₁, it, Θ) hx
  obtain ⟨s₂, hs₂, hu₂⟩ := Ver.joinOverS_eq_unsat hs₁
    (fun y s hs => hinner ⟨(c₁, it, Θ), hx⟩ y s hs) hu₁ Δ₁ hΔ₁
  simp only [hsub, hpol, Bool.false_eq_true, ↓reduceDIte] at hu₂
  split at hu₂
  · rename_i hf; rw [hu₂] at hf; exact absurd hf (by simp [Verdict.isFound])
  · intro Γ₂ hΓ₂
    obtain ⟨s₃, hs₃, hu₃⟩ :=
      Ver.joinOverS_eq_unsat hs₂ (fun z s' hs' => by unfold ctx₁End; exact hrec _ _ _ s' hs')
        hu₂ Γ₂ hΓ₂
    exact ⟨s₃, hs₃, fun _ _ => hu₃⟩

theorem phaseCtx₁_inv (D : TermData R₀ F) {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    {P : UnsatCache S α ι → Prop} (rec : Rec D E hsubE Γ)
    (hrec : ∀ Δ' hΔ' hlt s, P s → P (rec Δ' hΔ' hlt s).2)
    (hins : ∀ {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ y : XSystem S α ι},
      (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false → policyPrune Γ (xFrameList c₁).length y = false →
      (∀ z ∈ policyAll (xFrameList c₁).length y, ∃ s, P s ∧
        ∀ hinv hlt, (rec z hinv hlt s).1.1 = .unsat) →
      ∀ s, P s → P (UnsatCache.insertAll (policyAll (xFrameList c₁).length y) s))
    {seen : UnsatCache S α ι} (hseen : P seen) :
    P (phaseCtx₁ D Γ hΓ rec seen).2 := by
  unfold phaseCtx₁
  refine Ver.joinOverS_inv hseen fun x s₁ hs₁ => Ver.joinOverS_inv hs₁ fun y s₂ hs₂ => ?_
  split
  · exact hs₂
  · rename_i hsub'
    split
    · exact hs₂
    · rename_i hpol'
      exact joinOverS_insert_inv hs₂
        (fun z s' hs' => by unfold ctx₁End; exact hrec _ _ _ s' hs') fun hall =>
        hins x.2 y.2 (Bool.eq_false_iff.mpr hsub') (Bool.eq_false_iff.mpr hpol') fun z hz =>
          let ⟨sz, hsz, hzu⟩ := hall z hz
          ⟨sz, hsz, fun _ _ => hzu⟩

/-- **Joint well-founded induction invariant at measure `M`**:
1. Every `Discard`-closed predicate of systems strictly below `M` at which `decideFrom` answers
   `unsat` under a valid cache satisfies `NoLitSat`.
2. `decideFrom` preserves `CacheOk` at every system of measure `M`. -/
def CacheStrong (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (M : MeasT) : Prop :=
  (∀ (P : XSystem S α ι → Prop),
    (∀ {Γ' Γ'' : XSystem S α ι}, P Γ' → Γ'' ∈ discardAll Γ' → P Γ'') →
    (∀ {Γ' : XSystem S α ι}, P Γ' → SearchInv R₀ F Γ' ∧
      measT D.R D.Z D.Cst Γ' default < M ∧
      ∀ hinv : SearchInv R₀ F Γ', ∃ s, CacheOk E R₀ s ∧
        (decideFrom D E hsubE Γ' hinv s).1.1 = .unsat) →
    ∀ {Γ' : XSystem S α ι}, P Γ' → NoLitSat E R₀ Γ') ∧
  (∀ (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ),
    measT D.R D.Z D.Cst Γ default = M →
    ∀ s, CacheOk E R₀ s → CacheOk E R₀ (decideFrom D E hsubE Γ hΓ s).2)

theorem cacheStrong_all (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules) :
    ∀ M : MeasT, CacheStrong (ι := ι) D E hsubE M := by
  intro M
  refine wellFounded_measT.induction (C := fun m => CacheStrong (ι := ι) D E hsubE m) M
    fun M ih => ?_
  have hpart1 : ∀ (P : XSystem S α ι → Prop),
      (∀ {Γ' Γ'' : XSystem S α ι}, P Γ' → Γ'' ∈ discardAll Γ' → P Γ'') →
      (∀ {Γ' : XSystem S α ι}, P Γ' → SearchInv R₀ F Γ' ∧
        measT D.R D.Z D.Cst Γ' default < M ∧
        ∀ hinv : SearchInv R₀ F Γ', ∃ s, CacheOk E R₀ s ∧
          (decideFrom D E hsubE Γ' hinv s).1.1 = .unsat) →
      ∀ {Γ' : XSystem S α ι}, P Γ' → NoLitSat E R₀ Γ' := by
    intro P hP hPinfo Γ' hΓ' n Λ hlit hres
    revert Γ' hΓ' Λ hlit hres
    induction n with
    | zero =>
      intro Γ' hΓ' Λ hlit hres
      cases hlit
      obtain ⟨hinv, -, huns⟩ := hPinfo hΓ'
      obtain ⟨s, -, hu⟩ := huns hinv
      rw [decideFrom] at hu
      split at hu
      case isTrue => exact nomatch hu
      case isFalse hres' => exact hres' (test_of_resolved hconf hres.of_renClosureInj)
    | succ n ihN =>
      intro Γ' hΓ' Λ hlit hres
      obtain ⟨hinvΓ', hltΓ', hunsΓ'⟩ := hPinfo hΓ'
      have hihΓ' := ih (measT D.R D.Z D.Cst Γ' default) hltΓ'
      have hrecPres : ∀ Δ' hΔ'
          (hlt' : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ' default) s,
          CacheOk E R₀ s → CacheOk E R₀ (decideFrom D E hsubE Δ' hΔ' s).2 :=
        fun Δ' hΔ' hlt' s hs => (ih _ (hlt'.trans hltΓ')).2 Δ' hΔ' rfl s hs
      have hins4 : ∀ {Θ y : XSystem S α ι}, Θ ∈ mainStepsSat R₀ Γ' → y ∈ pendSat Θ →
          subsumesTest Γ' y = false →
          (∀ z ∈ discardAll y, ∃ s, CacheOk E R₀ s ∧
            ∀ (hinv : SearchInv R₀ F z)
              (_ : measT D.R D.Z D.Cst z default < measT D.R D.Z D.Cst Γ' default),
              (decideFrom D E hsubE z hinv s).1.1 = .unsat) →
          ∀ s, CacheOk E R₀ s → CacheOk E R₀ (UnsatCache.insertAll (discardAll y) s) := by
        intro Θ y hΘ hy hsub hyu s hs Δ hΔ
        rcases UnsatCache.mem_insertAll (discardAll y) hΔ with hsΔ | hzΔ
        · exact hs Δ hsΔ
        · have h₄ := mem_mainSteps₄_of_mainStepsSat hΘ
          refine hihΓ'.1 (· ∈ discardAll y) (fun h1 h2 => discardAll_trans h1 h2)
            (fun {z} hz => ⟨hinvΓ'.phase D (mem_mainSteps_of_mainSteps₄ h₄) hy hz,
              measT_lt_of_mainSteps₄ D hinvΓ' h₄ (xKnowSize_le_of_mem_mainSteps₄ h₄) hy hz hsub,
              fun hinv =>
                let ⟨sz, hsz, hzu⟩ := hyu z hz
                ⟨sz, hsz, hzu hinv (measT_lt_of_mainSteps₄ D hinvΓ' h₄
                  (xKnowSize_le_of_mem_mainSteps₄ h₄) hy hz hsub)⟩⟩) hzΔ
      have hins1 : ∀ {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ y : XSystem S α ι},
          (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ' → y ∈ pendSat Θ →
          subsumesTest Γ' y = false → policyPrune Γ' (xFrameList c₁).length y = false →
          (∀ z ∈ policyAll (xFrameList c₁).length y, ∃ s, CacheOk E R₀ s ∧
            ∀ (hinv : SearchInv R₀ F z)
              (_ : measT D.R D.Z D.Cst z default < measT D.R D.Z D.Cst Γ' default),
              (decideFrom D E hsubE z hinv s).1.1 = .unsat) →
          ∀ s, CacheOk E R₀ s →
            CacheOk E R₀ (UnsatCache.insertAll (policyAll (xFrameList c₁).length y) s) := by
        intro c₁ it Θ y hx hy hsub hpol hyu s hs Δ hΔ
        rcases UnsatCache.mem_insertAll (policyAll (xFrameList c₁).length y) hΔ with hsΔ | hzΔ
        · exact hs Δ hsΔ
        · refine hihΓ'.1 (· ∈ policyAll (xFrameList c₁).length y)
            (fun h1 h2 => mem_policyAll_trans h1 h2)
            (fun {z} hz => ⟨hinvΓ'.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hx))
                hy (mem_discardAll_of_policyAll hz),
              measT_lt_of_context₁Data D hinvΓ' hx hy hz hsub hpol,
              fun hinv =>
                let ⟨sz, hsz, hzu⟩ := hyu z hz
                ⟨sz, hsz, hzu hinv (measT_lt_of_context₁Data D hinvΓ' hx hy hz hsub hpol)⟩⟩) hzΔ
      cases hlit with
      | @phase _ _ Θ Δ₁ Δ₁' _ hopen hΘ hΔ₁ hΔ₁' hrest =>
        by_cases hsub : subsumesTest Γ' Δ₁ = true
        · obtain ⟨Γ'', hΓ'', hsub''⟩ :=
            discardAll_subsumes hΔ₁' (xSubsumes_of_subsumesTest hsub)
          obtain ⟨Λ', hlit', hsubΛ⟩ := LitSat.subsumes hvarsR hrest hsub''
          exact ihN (hP hΓ' hΓ'') Λ' hlit' (hsubΛ.resolved hres)
        · obtain ⟨s, hs, hu⟩ := hunsΓ' hinvΓ'
          have hnorm : normTest R₀ Γ' = true :=
            normTest_of_norm fun _ _ hit i u hu =>
              hopen.norm hit i u (step_renClosureInj_iff.mpr hu)
          have hneq : neqTest E hsubE Γ' = true :=
            neqTest_of_neqv hconf fun _ _ _ hit => hopen.neq hit
          have heqt : eqTest E hsubE Γ' = true := by
            obtain ⟨lv, hlveq, hlvneq⟩ := hopen.eqSat
            exact eqTest_of_eqSat hconf hlveq hlvneq
          rw [decideFrom] at hu
          split at hu
          case isTrue => exact nomatch hu
          case isFalse =>
            simp only [hnorm, hneq, heqt, Bool.and_self, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte] at hu
            split at hu
            · rename_i hcont
              exact noLitSat_of_contains hvarsR hs hcont (n + 1) Λ
                (.phase hopen hΘ hΔ₁ hΔ₁' hrest) hres
            · obtain ⟨h4, -⟩ := Ver.joinThenS_eq_unsat hu
              have hall := phaseFour_eq_unsat_mem D hinvΓ'
                (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) hrecPres hins4 hs h4 hΘ hΔ₁
                (Bool.eq_false_iff.mpr hsub)
              have h₄ := mem_mainSteps₄_of_mainStepsSat hΘ
              exact hihΓ'.1 (· ∈ discardAll Δ₁) (fun h1 h2 => discardAll_trans h1 h2)
                (fun {z} hz => ⟨hinvΓ'.phase D (mem_mainSteps_of_mainSteps₄ h₄) hΔ₁ hz,
                  measT_lt_of_mainSteps₄ D hinvΓ' h₄ (xKnowSize_le_of_mem_mainSteps₄ h₄) hΔ₁ hz
                    (Bool.eq_false_iff.mpr hsub),
                  fun hinv =>
                    let ⟨sz, hsz, hzu⟩ := hall z hz
                    ⟨sz, hsz, hzu hinv (measT_lt_of_mainSteps₄ D hinvΓ' h₄
                      (xKnowSize_le_of_mem_mainSteps₄ h₄) hΔ₁ hz
                      (Bool.eq_false_iff.mpr hsub))⟩⟩) hΔ₁' n Λ hrest hres
      | @phase₁ _ _ c₁ Θ Δ₁ Δ₁' _ it hopen hΘ hΔ₁ hΔ₁' hrest =>
        by_cases hsub : subsumesTest Γ' Δ₁ = true
        · obtain ⟨Γ'', hΓ'', hsub''⟩ :=
            discardAll_subsumes (mem_discardAll_of_policyAll hΔ₁') (xSubsumes_of_subsumesTest hsub)
          obtain ⟨Λ', hlit', hsubΛ⟩ := LitSat.subsumes hvarsR hrest hsub''
          exact ihN (hP hΓ' hΓ'') Λ' hlit' (hsubΛ.resolved hres)
        · by_cases hpol : policyPrune Γ' (xFrameList c₁).length Δ₁ = true
          · obtain ⟨Λ₁, Λ₂, jt, hpc, hcut⟩ := policyPrune_eq_true hpol
            obtain ⟨τ, M, t, rfl, -, -, -, -⟩ := policyCut_eq_some hpc
            have hmem := hΔ₁'
            unfold policyAll at hmem
            rw [hpc, List.mem_flatMap] at hmem
            obtain ⟨Δ₂, hΔ₂, hmem⟩ := hmem
            obtain ⟨N, -, rfl⟩ := mem_discardAt_know_iff.mp hΔ₂
            obtain ⟨Γ'', hΓ'', hsub''⟩ := discardAll_subsumes hmem
              (xSubsumes_cons_slack_mid (xSubsumes_of_subsumesTest hcut) rfl)
            obtain ⟨Λ', hlit', hsubΛ⟩ := LitSat.subsumes hvarsR hrest hsub''
            exact ihN (hP hΓ' hΓ'') Λ' hlit' (hsubΛ.resolved hres)
          · obtain ⟨s, hs, hu⟩ := hunsΓ' hinvΓ'
            have hnorm : normTest R₀ Γ' = true :=
              normTest_of_norm fun _ _ hit i u hu =>
                hopen.norm hit i u (step_renClosureInj_iff.mpr hu)
            have hneq : neqTest E hsubE Γ' = true :=
              neqTest_of_neqv hconf fun _ _ _ hit => hopen.neq hit
            have heqt : eqTest E hsubE Γ' = true := by
              obtain ⟨lv, hlveq, hlvneq⟩ := hopen.eqSat
              exact eqTest_of_eqSat hconf hlveq hlvneq
            rw [decideFrom] at hu
            split at hu
            case isTrue => exact nomatch hu
            case isFalse =>
              simp only [hnorm, hneq, heqt, Bool.and_self, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte] at hu
              split at hu
              · rename_i hcont
                exact noLitSat_of_contains hvarsR hs hcont (n + 1) Λ
                  (.phase₁ hopen hΘ hΔ₁ hΔ₁' hrest) hres
              · obtain ⟨-, h1⟩ := Ver.joinThenS_eq_unsat hu
                have hs4 : CacheOk E R₀
                    (phaseFour D Γ' hinvΓ'
                      (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) s).2 :=
                  phaseFour_inv D hinvΓ' (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s)
                    hrecPres hins4 hs
                have hall := phaseCtx₁_eq_unsat_mem D hinvΓ'
                  (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) hrecPres hins1 hs4 h1 hΘ hΔ₁
                  (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol)
                exact hihΓ'.1 (· ∈ policyAll (xFrameList c₁).length Δ₁)
                  (fun h1 h2 => mem_policyAll_trans h1 h2)
                  (fun {z} hz => ⟨hinvΓ'.phase D
                      (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)) hΔ₁
                      (mem_discardAll_of_policyAll hz),
                    measT_lt_of_context₁Data D hinvΓ' hΘ hΔ₁ hz
                      (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol),
                    fun hinv =>
                      let ⟨sz, hsz, hzu⟩ := hall z hz
                      ⟨sz, hsz, hzu hinv (measT_lt_of_context₁Data D hinvΓ' hΘ hΔ₁ hz
                        (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol))⟩⟩)
                  hΔ₁' n Λ hrest hres
  refine ⟨hpart1, fun Γ hΓ hM s hs => ?_⟩
  subst hM
  have hrecPres : ∀ Δ' hΔ'
      (hlt' : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default) s,
      CacheOk E R₀ s → CacheOk E R₀ (decideFrom D E hsubE Δ' hΔ' s).2 :=
    fun Δ' hΔ' hlt' s hs => (ih _ hlt').2 Δ' hΔ' rfl s hs
  have hins4 : ∀ {Θ y : XSystem S α ι}, Θ ∈ mainStepsSat R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false →
      (∀ z ∈ discardAll y, ∃ s, CacheOk E R₀ s ∧
        ∀ (hinv : SearchInv R₀ F z)
          (_ : measT D.R D.Z D.Cst z default < measT D.R D.Z D.Cst Γ default),
          (decideFrom D E hsubE z hinv s).1.1 = .unsat) →
      ∀ s, CacheOk E R₀ s → CacheOk E R₀ (UnsatCache.insertAll (discardAll y) s) := by
    intro Θ y hΘ hy hsub hyu s hs Δ hΔ
    rcases UnsatCache.mem_insertAll (discardAll y) hΔ with hsΔ | hzΔ
    · exact hs Δ hsΔ
    · have h₄ := mem_mainSteps₄_of_mainStepsSat hΘ
      refine hpart1 (· ∈ discardAll y) (fun h1 h2 => discardAll_trans h1 h2)
        (fun {z} hz => ⟨hΓ.phase D (mem_mainSteps_of_mainSteps₄ h₄) hy hz,
          measT_lt_of_mainSteps₄ D hΓ h₄ (xKnowSize_le_of_mem_mainSteps₄ h₄) hy hz hsub,
          fun hinv =>
            let ⟨sz, hsz, hzu⟩ := hyu z hz
            ⟨sz, hsz, hzu hinv (measT_lt_of_mainSteps₄ D hΓ h₄
              (xKnowSize_le_of_mem_mainSteps₄ h₄) hy hz hsub)⟩⟩) hzΔ
  have hins1 : ∀ {c₁ : XSystem S α ι} {it : XItem S α ι} {Θ y : XSystem S α ι},
      (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ → y ∈ pendSat Θ →
      subsumesTest Γ y = false → policyPrune Γ (xFrameList c₁).length y = false →
      (∀ z ∈ policyAll (xFrameList c₁).length y, ∃ s, CacheOk E R₀ s ∧
        ∀ (hinv : SearchInv R₀ F z)
          (_ : measT D.R D.Z D.Cst z default < measT D.R D.Z D.Cst Γ default),
          (decideFrom D E hsubE z hinv s).1.1 = .unsat) →
      ∀ s, CacheOk E R₀ s →
        CacheOk E R₀ (UnsatCache.insertAll (policyAll (xFrameList c₁).length y) s) := by
    intro c₁ it Θ y hx hy hsub hpol hyu s hs Δ hΔ
    rcases UnsatCache.mem_insertAll (policyAll (xFrameList c₁).length y) hΔ with hsΔ | hzΔ
    · exact hs Δ hsΔ
    · refine hpart1 (· ∈ policyAll (xFrameList c₁).length y)
        (fun h1 h2 => mem_policyAll_trans h1 h2)
        (fun {z} hz => ⟨hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hx))
            hy (mem_discardAll_of_policyAll hz),
          measT_lt_of_context₁Data D hΓ hx hy hz hsub hpol,
          fun hinv =>
            let ⟨sz, hsz, hzu⟩ := hyu z hz
            ⟨sz, hsz, hzu hinv (measT_lt_of_context₁Data D hΓ hx hy hz hsub hpol)⟩⟩) hzΔ
  rw [decideFrom]
  split
  · exact hs
  · split
    · exact hs
    · split
      · exact hs
      · exact Ver.joinThenS_inv
          (phaseFour_inv D hΓ (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) hrecPres hins4 hs)
          fun s' hs' =>
            phaseCtx₁_inv D hΓ (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s)
              hrecPres hins1 hs'

/-- **Completeness of the pruning**: the decision does not answer `unsat` when the 3-rule
satisfiability enumerators derive a resolved system from the start. -/
theorem decideSys_unsat (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules)
    {Γ₀ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (h : decideSys D E hsubE Γ₀ hok hav hpre htot hpf = .unsat) {Λ : XSystem S α ι}
    (hstd : XStdSatEnum E.toRules R₀ Γ₀ Λ)
    (hres : XResolved E.toRules (renClosureInj R₀.toRules) Λ) : False := by
  rw [decideSys] at h
  obtain ⟨Γ₁, hΓ₁, n, Λ', hlit, hren⟩ :=
    exists_litSat_of_xStdSatEnum hstd (Set.empty_subset _) (XRenEq.refl ∅ Γ₀)
  have hres' : XResolved E.toRules (renClosureInj R₀.toRules) Λ' :=
    (xSubsumes_of_renEq_subN hren (XSubN.refl Λ)).resolved hres
  have hinvAll : ∀ z ∈ discardAll Γ₀, SearchInv R₀ F z := fun _ hz =>
    ⟨hok.discardStar (discardAll_sound hz),
      xPreResolved_of_discardStar (discardAll_sound hz) hpre, discardAll_avoids hz hav,
      xTotStratSys_of_discardStar hok.wf (discardAll_sound hz) htot,
      hpf.discardStar (discardAll_sound hz)⟩
  have hpresAll : ∀ Δ (hΔ : SearchInv R₀ F Δ) s, CacheOk E R₀ s →
      CacheOk E R₀ (decideFrom D E hsubE Δ hΔ s).2 :=
    fun Δ hΔ s hs =>
      (cacheStrong_all (ι := ι) D hvarsR hconf (measT D.R D.Z D.Cst Δ default)).2 Δ hΔ rfl s hs
  have hall := Ver.joinOverS_eq_unsat (P := CacheOk E R₀) cacheOk_empty
    (fun x s hs => hpresAll x.1 (hinvAll x.1 x.2) s hs) h
  let maxN : ℕ := (discardAll Γ₀).foldr (fun z acc => max (measT D.R D.Z D.Cst z default).1 acc) 0
  have hleMax : ∀ (L : List (XSystem S α ι)) z, z ∈ L →
      (measT D.R D.Z D.Cst z default).1 ≤
        L.foldr (fun w acc => max (measT D.R D.Z D.Cst w default).1 acc) 0 := by
    intro L
    induction L with
    | nil => intro _ hz; exact absurd hz List.not_mem_nil
    | cons w ws ih =>
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_max_left ..
      · exact le_trans (ih z hz) (le_max_right ..)
  let M : MeasT := (maxN + 1, 0, 0, 0, 0, 0, 0)
  have hltM : ∀ z ∈ discardAll Γ₀, measT D.R D.Z D.Cst z default < M := fun z hz =>
    Prod.Lex.left _ _ (Nat.lt_succ_of_le (hleMax (discardAll Γ₀) z hz))
  exact (cacheStrong_all (ι := ι) D hvarsR hconf M).1 (· ∈ discardAll Γ₀)
    (fun h1 h2 => discardAll_trans h1 h2)
    (fun {z} hz => ⟨hinvAll z hz, hltM z hz, fun _ => hall z hz⟩)
    hΓ₁ n Λ' hlit hres'

/-- **A strongly satisfied `SearchInv` system never gets `unsat` from the 3-rule `decideSys`.**
This justifies pruning any node in the 5-rule equivalence search where `decideSys` answers
`unsat`. -/
theorem decideSys_ne_unsat_of_satBy (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsubR : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E.toRules p.lhs p.rhs)
    (hER : ∀ p ∈ E.toRules, Conv R₀.toRules p.lhs p.rhs)
    (hconfE : Confluent E.toRules) (hconfR : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    {Γ : XSystem S α ι} (hinv : SearchInv R₀ F Γ) (hvals : XValsOk Γ)
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hrc : RcOk rc Γ) (hsat : XSatBy E.toRules (renClosureInj R₀.toRules) false rc lv Γ) :
    (decideSys D E hsubE Γ hinv.ok hinv.avoid hinv.pre hinv.tot hinv.pf).isFound = true := by
  cases hv : decideSys D E hsubE Γ hinv.ok hinv.avoid hinv.pre hinv.tot hinv.pf with
  | found _ => rfl
  | unsat =>
    obtain ⟨Λ, hstd, hres⟩ :=
      exists_resolved_sat_enum_of_satBy (E := E.toRules) (default : ι) hvarsR hsubR hRE hER
        hconfR hRvar hcst hinv.ok hvals hinv.tot hinv.pre hrc hsat
    exact absurd (decideSys_unsat D hvarsR hconfE hinv.ok hinv.avoid hinv.pre hinv.tot hinv.pf hv
      hstd hres) False.elim

end Search

end Complete

end Compute
