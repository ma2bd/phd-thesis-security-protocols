import Compute.Prune
import Procedure.Pending

/-!
# The leaves of the pruned search, with their pending equations

The inclusion verdict of §4.4's equivalence criterion (`PLAN-TOOL.md`, layer 7) tests every
resolved leaf a standard derivation can reach. The decision (`Compute/Decide.lean`) explores the
same tree but **prunes** a phase whose pre-resolved end the source subsumes with the renaming taken
out (`XSubN`), and a pruned end may carry equations the source has not. Those are **pending
equations**: collected at the pruning (`prunedExtras`), carried down every `Discard` run below the
pruning node (`discardTree`, `policyTree`: the ends of the run with the equations accumulated along
the path to each) and every branch below, and handed over with the leaf (`leavesFrom`). Nothing
else changes in the search's shape: the recursion is §4.5's measure, dropping along every phase that
is not pruned (`measT_lt_of_mainSteps₄N`, `measT_lt_of_context₁DataN`), and every leaf comes with
its claim (`LeafGood`): a standard derivation to it (`Good`) and, for each pending equation, that it
is an equation whose recipes are legal over the variables the leaf keeps (`PendOk`) — which is what
reading it at the leaf needs — and, unless it was inherited from above the subtree, where it came
from (`PendTwin`): a node `z` of the subtree, below which the leaf lies, and the pruned twin `Δ₁`
of a phase from `z`, which the equation is an equation of, with the names the phase minted. That
is what refuting the inclusion at a failing pending equation reads (`Tool/Refute.lean`): the leaf's
solution is a solution of `z`, hence of `Δ₁` (`Procedure/Twin.lean`), where Proposition 4.12 makes
the equation `Φ₀`-correct.

A pending equation is carried only *below* the node it was pruned at, not to that node's siblings
in the `Discard` run: the walk of completeness through this search (`Compute/Carry.lean`) replays a
pruned phase from an end of the pruning node's own `Discard` run, so that is all it needs, and it is
what keeps the pruned twin above the leaf.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Joining the optional lists a fold produces -/

section OptFlatMap

variable {β γ : Type}

/-- **The lists a function gives on the members of a list, concatenated — or nothing if it gives
nothing somewhere.** The members come with their membership, as `Ver.joinOver`'s do. -/
def optFlatMap : (L : List β) → ({x // x ∈ L} → Option (List γ)) → Option (List γ)
  | [], _ => some []
  | x :: xs, f =>
    match f ⟨x, List.mem_cons_self ..⟩,
        optFlatMap xs fun y => f ⟨y.1, List.mem_cons_of_mem x y.2⟩ with
    | some l, some l' => some (l ++ l')
    | _, _ => none

/-- **A join that answers is an answer at every member**, each answer inside the join. -/
theorem optFlatMap_eq_some : ∀ {L : List β} {f : {x // x ∈ L} → Option (List γ)} {ls : List γ},
    optFlatMap L f = some ls → ∀ {x : β} (hx : x ∈ L),
      ∃ lx : List γ, f ⟨x, hx⟩ = some lx ∧ ∀ z ∈ lx, z ∈ ls
  | [], _, _, _, _, hx => absurd hx List.not_mem_nil
  | y :: ys, f, ls, h, x, hx => by
    rw [optFlatMap] at h
    split at h
    case h_1 l l' hl hl' =>
      rw [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨l, hl, fun z hz => List.mem_append_left _ hz⟩
      · obtain ⟨lx, hlx, hsub⟩ := optFlatMap_eq_some hl' hx'
        exact ⟨lx, hlx, fun z hz => List.mem_append_right _ (hsub z hz)⟩
    case h_2 => exact absurd h (by simp)

/-- **And everything in the join comes from some member's answer.** -/
theorem mem_of_optFlatMap : ∀ {L : List β} {f : {x // x ∈ L} → Option (List γ)} {ls : List γ},
    optFlatMap L f = some ls → ∀ z ∈ ls,
      ∃ (x : β) (hx : x ∈ L) (lx : List γ), f ⟨x, hx⟩ = some lx ∧ z ∈ lx
  | [], _, _, h, z, hz => by
    rw [optFlatMap, Option.some.injEq] at h
    subst h
    exact absurd hz List.not_mem_nil
  | y :: ys, f, ls, h, z, hz => by
    rw [optFlatMap] at h
    split at h
    case h_1 l l' hl hl' =>
      rw [Option.some.injEq] at h
      subst h
      rcases List.mem_append.mp hz with hz | hz
      · exact ⟨y, List.mem_cons_self .., l, hl, hz⟩
      · obtain ⟨x, hx, lx, hlx, hzx⟩ := mem_of_optFlatMap hl' z hz
        exact ⟨x, List.mem_cons_of_mem y hx, lx, hlx, hzx⟩
    case h_2 => exact absurd h (by simp)

end OptFlatMap

/-! ## What a pending equation is -/

section PendOk

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A pending equation at a system**: an equation whose two recipes are public terms over the
variables the system keeps — its parameters, its constrained and its resolved variables — and the
equation's own binders. It is what an equation of a well-formed system is at its own position,
read with the resolved variables kept (`pendOk_of_mem_wf`), and it travels down a derivation
(`PendOk.mono`, the kept variables being monotone). -/
def PendOk (Γ : XSystem S α ι) (e : XItem S α ι) : Prop :=
  ∃ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ), e = XItem.eqn Zs M N ∧
    RecipeIn (xKeep Γ ∪ {p | p ∈ Zs}) M ∧ RecipeIn (xKeep Γ ∪ {p | p ∈ Zs}) N

theorem PendOk.isEqn {Γ : XSystem S α ι} {e : XItem S α ι} (h : PendOk Γ e) : XItem.IsEqn e := by
  obtain ⟨Zs, τ, M, N, rfl, -, -⟩ := h
  trivial

theorem PendOk.mono {Γ Δ : XSystem S α ι} (h : xKeep Γ ⊆ xKeep Δ) {e : XItem S α ι}
    (he : PendOk Γ e) : PendOk Δ e := by
  obtain ⟨Zs, τ, M, N, rfl, hM, hN⟩ := he
  exact ⟨Zs, τ, M, N, rfl, hM.mono (Set.union_subset_union_left _ h),
    hN.mono (Set.union_subset_union_left _ h)⟩

/-- **An equation of a well-formed system is pending-legal at any system with the same parameters
and constraints**, its recipes being legal at its own position. -/
theorem pendOk_of_mem_wf {Δ Γ : XSystem S α ι} (hwf : XSysWF Δ)
    (hpars : xPars Δ ⊆ xKeep Γ) (hded : xDed Δ ⊆ xKeep Γ) {e : XItem S α ι} (he : e ∈ Δ)
    (heqn : XItem.IsEqn e) : PendOk Γ e := by
  obtain ⟨Zs, τ, M, N, rfl⟩ := heqn.exists
  obtain ⟨Δ₁, Δ₂, rfl⟩ := List.append_of_mem he
  have hok := hwf.recipesOk_of_eq rfl
  have hsub : xPars Δ₁ ∪ xDed Δ₁ ∪ {p | p ∈ Zs} ⊆ xKeep Γ ∪ {p | p ∈ Zs} := by
    rintro p ((hp | hp) | hp)
    · exact Or.inl (hpars (by rw [xPars_append]; exact Or.inl hp))
    · exact Or.inl (hded (by rw [xDed_append]; exact Or.inl hp))
    · exact Or.inr hp
  exact ⟨Zs, τ, M, N, rfl, hok.1.mono hsub, hok.2.mono hsub⟩

/-- **The equation a `Discard` step records is pending-legal**: the derivation is a recipe legal at
the cut, the rule's recipe legal at its own position. -/
theorem pendOk_discard {Λ₁ Λ₂ Γ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    (hwf : XSysWF (Λ₁ ++ XItem.know M t :: Λ₂)) (hN : XRecipeOpen Λ₁ N)
    (hpars : xPars Λ₁ ⊆ xKeep Γ) (hded : xDed Λ₁ ⊆ xKeep Γ) :
    PendOk Γ (XItem.eqn [] N M) := by
  have hok : XRecipeOpen Λ₁ M := hwf.recipesOk_of_eq rfl
  have hsub : xPars Λ₁ ∪ xDed Λ₁ ⊆ xKeep Γ ∪ {p | p ∈ ([] : List (Sigma α))} := by
    rintro p (hp | hp)
    · exact Or.inl (hpars hp)
    · exact Or.inl (hded hp)
  exact ⟨[], τ, N, M, rfl, hN.mono hsub, hok.mono hsub⟩

end PendOk

/-! ## The kept variables along a `Discard` run -/

section KeepDiscard

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Discard` step keeps exactly the kept variables**: the rule it removes binds nothing. -/
theorem xKeep_of_xDiscardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    xKeep Δ ⊆ xKeep Γ := by
  cases h with
  | @mk Γ₁ Γ₂ τ M N t =>
    rintro p (hp | hp | hp)
    · left
      obtain ⟨τ', w⟩ := p
      rw [mem_xPars_iff] at hp ⊢
      simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp ⊢
      exact hp
    · right; left
      simp only [xDed_append, mem_xDed_cons, Set.mem_union, XItem.dedVar] at hp ⊢
      tauto
    · right; right
      simp only [mem_xSolvedSo_append, mem_xSolvedSo_cons, XItem.solvedSo] at hp ⊢
      tauto

theorem xKeep_of_xDiscardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    xKeep Δ ⊆ xKeep Γ := by
  induction h with
  | refl => exact fun _ hp => hp
  | tail _ hstep ih => exact (xKeep_of_xDiscardStep hstep).trans ih

end KeepDiscard

/-! ## The pending equations a pruning contributes -/

section EqnsNotIn

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]

/-- **The equations of `Δ` that are not items of `Γ`.** -/
def eqnsNotIn (Δ Γ : XSystem S α ι) : XSystem S α ι :=
  Δ.filter fun e => e.isEqn && !(Γ.any (itemEqTest e))

variable [Subsingleton ι]

theorem mem_eqnsNotIn_iff {Δ Γ : XSystem S α ι} {e : XItem S α ι} :
    e ∈ eqnsNotIn Δ Γ ↔ e ∈ Δ ∧ XItem.IsEqn e ∧ e ∉ Γ := by
  rw [eqnsNotIn, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false]
  constructor
  · rintro ⟨hΔ, hb, hany⟩
    refine ⟨hΔ, ?_, fun hc => ?_⟩
    · cases e <;> simp_all [XItem.isEqn, XItem.IsEqn]
    · exact hany e hc (itemEqTest_iff.mpr rfl)
  · rintro ⟨hΔ, heqn, hnot⟩
    refine ⟨hΔ, ?_, fun x hx => ?_⟩
    · obtain ⟨Zs, τ, A, B, rfl⟩ := heqn.exists
      rfl
    · intro hc
      rw [itemEqTest_iff] at hc
      subst hc
      exact hnot hx

end EqnsNotIn

section PolicyN

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι]

/-- **The pruning at a cut, decided by item equality**: the clause names a rule at the cut and the
source is the system around it with slack dropped. -/
def policyPruneN (Γ : XSystem S α ι) (k : Nat) (Δ : XSystem S α ι) : Bool :=
  match policyCut k Δ with
  | some (Λ₁, _, Λ₂) => subNTest Γ (Λ₁ ++ Λ₂)
  | none => false

theorem policyPruneN_eq_true {Γ : XSystem S α ι} {k : Nat} {Δ : XSystem S α ι}
    (h : policyPruneN Γ k Δ = true) :
    ∃ (Λ₁ Λ₂ : XSystem S α ι) (jt : XItem S α ι), policyCut k Δ = some (Λ₁, jt, Λ₂) ∧
      subNTest Γ (Λ₁ ++ Λ₂) = true := by
  unfold policyPruneN at h
  split at h
  case h_1 Λ₁ jt Λ₂ hpc => exact ⟨Λ₁, Λ₂, jt, hpc, h⟩
  case h_2 => exact absurd h (by simp)

theorem policyPruneN_eq_false_of {Γ : XSystem S α ι} {k : Nat} {Δ Λ₁ Λ₂ : XSystem S α ι}
    {jt : XItem S α ι} (h : policyPruneN Γ k Δ = false)
    (hpc : policyCut k Δ = some (Λ₁, jt, Λ₂)) : subNTest Γ (Λ₁ ++ Λ₂) = false := by
  unfold policyPruneN at h
  rw [hpc] at h
  exact h

end PolicyN

section Pending

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]

/-- **What the phases pruned at `z` would have added**: for a phase of the four rules or a
`Context-1` phase pruned at its pre-resolved end, that end's equations `z` has not; for a
`Context-1` phase pruned at the cut, the equations of every system the clause's first `Discard` can
leave that `z` has not — the recorded equation among them. -/
def prunedExtras (fuel : Nat) (R₀ : RuleList S α) (z : XSystem S α ι) : XSystem S α ι :=
  ((mainSteps₄ fuel R₀ z).flatMap fun Θ =>
    (preSat fuel Θ).flatMap fun Δ₁ => if subNTest z Δ₁ then eqnsNotIn Δ₁ z else []) ++
  (stepContext₁Data fuel R₀ z).flatMap fun x =>
    (preSat fuel x.2.2).flatMap fun Δ₁ =>
      (if subNTest z Δ₁ then eqnsNotIn Δ₁ z else []) ++
      match policyCut (xFrameList x.1).length Δ₁ with
      | some (Λ₁, jt, Λ₂) =>
        if subNTest z (Λ₁ ++ Λ₂) then (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z
        else []
      | none => []

theorem mem_prunedExtras_of_pruned₄ {fuel : Nat} {R₀ : RuleList S α} {z Θ Δ₁ : XSystem S α ι}
    (hΘ : Θ ∈ mainSteps₄ fuel R₀ z) (hΔ : Δ₁ ∈ preSat fuel Θ) (hsub : subNTest z Δ₁ = true)
    {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) : e ∈ prunedExtras fuel R₀ z := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨Θ, hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, ?_⟩⟩)
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_prunedExtras_of_pruned₁ {fuel : Nat} {R₀ : RuleList S α} {z c₁ Θ Δ₁ : XSystem S α ι}
    {it : XItem S α ι} (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ z) (hΔ : Δ₁ ∈ preSat fuel Θ)
    (hsub : subNTest z Δ₁ = true) {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) :
    e ∈ prunedExtras fuel R₀ z := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(c₁, it, Θ), hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, List.mem_append_left _ ?_⟩⟩)
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_prunedExtras_of_cut {fuel : Nat} {R₀ : RuleList S α}
    {z c₁ Θ Δ₁ Λ₁ Λ₂ Δ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ z) (hΔ : Δ₁ ∈ preSat fuel Θ)
    (hpc : policyCut (xFrameList c₁).length Δ₁ = some (Λ₁, jt, Λ₂))
    (hsub : subNTest z (Λ₁ ++ Λ₂) = true) (hΔ₂ : Δ₂ ∈ discardAt Λ₁ jt Λ₂) {e : XItem S α ι}
    (he : e ∈ eqnsNotIn Δ₂ z) : e ∈ prunedExtras fuel R₀ z := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(c₁, it, Θ), hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, List.mem_append_right _ ?_⟩⟩)
  simp only
  rw [hpc]
  change e ∈ (if subNTest z (Λ₁ ++ Λ₂) = true then
    (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z else [])
  simp only [hsub, ↓reduceIte]
  exact List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, he⟩

end Pending

/-! ## The pending equations are legal where they are read -/

section PendingOk

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Subsingleton ι]

/-- **An equation of a pruned pre-resolved end is pending-legal at the source**: the end is well
formed, and the two share parameters and constraints. -/
theorem pendOk_of_pruned {z Δ₁ : XSystem S α ι} (hwf : XSysWF Δ₁) (hsub : XSubN z Δ₁)
    {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) : PendOk z e := by
  obtain ⟨heΔ, heqn, -⟩ := mem_eqnsNotIn_iff.mp he
  refine pendOk_of_mem_wf hwf ?_ ?_ heΔ heqn
  · rw [← xPars_congr hsub.1]
    exact Set.subset_union_left
  · rw [← xDed_congr hsub.1]
    exact fun p hp => Or.inr (Or.inl hp)

variable [DecidablePred (Kinds.Pub (S := S))] [Fintype ι]

/-- **And so is an equation of the system the clause's first `Discard` leaves.** -/
theorem pendOk_of_cut {z Λ₁ Λ₂ Δ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hwf : XSysWF (Λ₁ ++ XItem.know M t :: Λ₂)) (hsub : XSubN z (Λ₁ ++ Λ₂))
    (hΔ₂ : Δ₂ ∈ discardAt Λ₁ (XItem.know M t) Λ₂) {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₂ z) :
    PendOk z e := by
  obtain ⟨N, ⟨-, hN, -⟩, rfl⟩ := mem_discardAt_know_iff.mp hΔ₂
  obtain ⟨heΔ, heqn, -⟩ := mem_eqnsNotIn_iff.mp he
  have hpars : xPars (Λ₁ ++ XItem.know M t :: Λ₂) ⊆ xKeep z := by
    rintro ⟨τ', w⟩ hp
    rw [mem_xPars_iff] at hp
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at hp
    refine Or.inl ?_
    rw [xPars_congr hsub.1, mem_xPars_iff]
    simpa only [List.mem_append] using hp
  have hded : xDed (Λ₁ ++ XItem.know M t :: Λ₂) ⊆ xKeep z := by
    intro p hp
    refine Or.inr (Or.inl ?_)
    rw [xDed_congr hsub.1]
    simp only [xDed_append, mem_xDed_cons, Set.mem_union, XItem.dedVar] at hp ⊢
    tauto
  simp only [List.mem_append, List.mem_cons] at heΔ
  rcases heΔ with he₁ | rfl | he₂
  · exact pendOk_of_mem_wf hwf hpars hded (List.mem_append_left _ he₁) heqn
  · exact pendOk_discard hwf hN (fun p hp => hpars (by rw [xPars_append]; exact Or.inl hp))
      (fun p hp => hded (by rw [xDed_append]; exact Or.inl hp))
  · exact pendOk_of_mem_wf hwf hpars hded (List.mem_append_right _ (List.mem_cons_of_mem _ he₂))
      heqn

end PendingOk

/-! ## The measure drops along a phase pruned on `subNTest`

`Compute/Decide.lean`'s two lemmas read the stopping condition as `subsumesTest`; the equivalence
search prunes on `subNTest`, which is what the planks prove, so the two are restated at it. -/

section PhaseDropN

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

theorem measT_lt_of_mainSteps₄N (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps₄ fuel R₀ Γ) (hknow : xKnowSize Θ ≤ xKnowSize Γ)
    (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subNTest Γ Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  have hside := mainSteps₄_termSide default D.subt₀ hΘ Δ Δ'
  rw [← D.clos] at hside
  obtain ⟨hphase, hresΔ⟩ := preSat_sound hΔ
  refine measT_lt_of_phase_testedΔ default D.fin D.subt D.cst hside hknow hΓ.ok hΓ.pre
    (hΓ.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ)))
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_mainSteps₄ hΘ) hΔ hΔ') hphase hresΔ
    (discardAll_sound hΔ') fun hsub => ?_
  rw [← subNTest_iff, hstop] at hsub
  exact Bool.false_ne_true hsub

theorem measT_lt_of_context₁DataN (D : TermData R₀ F) {fuel : Nat} {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv R₀ F Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Γ)
    (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ)
    (hstop : subNTest Γ Δ = false)
    (hpol : policyPruneN Γ (xFrameList c₁).length Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := preSat_sound hΔ
  have hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hprem.hr
  have hdisc := fun (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
      (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂)) =>
    context₁Data_disc D hΓ hprem rfl hmain hphase hresΔ (policyAll_sound hΔ').1 hn hl
  have hcut : ∀ (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
      (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂))
      (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList c₁).length →
      subNTest (c₁ ++ Γ₂) (Λ₁ ++ Λ₂) = false := by
    intro hn hl Λ₁ Λ₂ τ M t hΔeq hlen
    obtain ⟨⟨Λ₁₀, Λ₂₀, ρ, ν, hΔeq₀, hlen₀⟩, hdisc'⟩ := hdisc hn hl
    obtain ⟨N₀, hN₀⟩ := hdisc' Λ₁₀ Λ₂₀ τ₀ _ _ hΔeq₀ hlen₀
    rcases hpc : policyCut (xFrameList c₁).length Δ with _ | ⟨Λ₁', jt, Λ₂'⟩
    · exact (policyCut_eq_none hpc hΔeq₀ hlen₀
        (fun y => Term.subst_ne_var_of_ne_var (ctx_subst_ne_var d hprem.hproper) y) hN₀).elim
    · have hfalse := policyPruneN_eq_false_of hpol hpc
      obtain ⟨τ', M', t', rfl, hΔeq', hlen', -, -⟩ := policyCut_eq_some hpc
      obtain ⟨rfl, -, rfl⟩ :=
        cut_unique_frame rfl rfl (hΔeq.symm.trans hΔeq') (hlen.trans hlen'.symm)
      exact hfalse
  refine measT_lt_context₁_cut_renClosureInj default D.fin D.subt D.cst d hprem.hproper
    (by rw [D.clos]; exact hprem.hR) hr hprem.hrules hprem.hsame hprem.hunif hprem.hsupp hprem.hxs
    hprem.hqfresh (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc)))
    (fun hinst => suppl_or_xNres_lt_context₁ default d (hprem.hmgu default) hprem.hunif
      hprem.hsupp hprem.hxs hprem.hrules hprem.hqfresh hprem.hr (hprem.hμfix default) hinst)
    (policyAll_sound hΔ')
    (fun hn _ hl Λ₁ Λ₂ τ M t hΔeq hlen => (hdisc hn hl).2 Λ₁ Λ₂ τ M t hΔeq hlen)
    hΓ.ok hΓ.pre (hΓ.ok.mainStep hmain)
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)) hΔ
      (mem_discardAll_of_policyAll hΔ'))
    hphase hresΔ (policyAll_sound hΔ').1 hzone fun hn _ hl Λ₁ Λ₂ υ₀ M t hΔeq hlen hsub => ?_
  have hfalse := hcut hn hl Λ₁ Λ₂ υ₀ M t hΔeq hlen
  rw [← subNTest_iff, hfalse] at hsub
  exact Bool.false_ne_true hsub

end PhaseDropN

/-! ## The names a pruned phase mints

A pruned twin's variables are the source's or minted by the supply (`OldOrMinted`): the main step's
(`mainSteps_names`), the pre-resolution run's (`preSat_names`), and — for a phase pruned at the cut
— `Discard` mints nothing. The refutation reads this at the tool's supply, whose minted names lie
above every variable of the input. -/

section Names

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι] in
theorem oldOrMinted_trans {Γ Θ Δ : XSystem S α ι} (h₁ : ∀ p ∈ xVars Θ, OldOrMinted Γ p)
    (h₂ : ∀ p ∈ xVars Δ, OldOrMinted Θ p) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := fun p hp =>
  (h₂ p hp).elim (fun h => h₁ p h) fun h => Or.inr h

theorem preSat_names {fuel : Nat} : ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
    ∀ p ∈ xVars Δ, OldOrMinted Θ p := by
  intro Θ
  refine preSat.induct fuel (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
    ∀ p ∈ xVars Δ, OldOrMinted Θ p) ?_ Θ
  intro Θ ih Δ h
  rw [preSat, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨x, -, h⟩
  · split at h
    case isTrue =>
      rw [List.mem_singleton] at h
      subst h
      exact fun p hp => Or.inl hp
    case isFalse => exact absurd h (by simp)
  · exact oldOrMinted_trans (preSteps_names x.2) (ih x h)

omit [Fresh S α] [Nonempty ι] in
theorem discardAt_names {Λ₁ Λ₂ Δ : XSystem S α ι} {jt : XItem S α ι}
    (h : Δ ∈ discardAt Λ₁ jt Λ₂) : ∀ p ∈ xVars Δ, p ∈ xVars (Λ₁ ++ jt :: Λ₂) :=
  stepDiscard_names (List.mem_flatMap.mpr ⟨(Λ₁, jt, Λ₂), mem_splits_of_eq _ _ _, h⟩)

end Names

/-! ## Where a pending equation comes from -/

section Twin

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {R₀ : RuleList S α} {F : Set (Sigma α)}

/-- **What a pending equation at a leaf comes with**, read from the subtree's root `Γ`: a node `z`
below `Γ` and above the leaf `Λ`, both by standard derivations, and the pruned twin `Δ₁` of a phase
from `z` — a system a standard derivation from `z` reaches, which `z` subsumes with the renaming
taken out and which the equation is an equation of — whose variables are `z`'s or minted. The
refutation at a failing pending equation (`Tool/Refute.lean`) reads the leaf's solution as a
solution of `z` (`xStdStar_sound`), then of `Δ₁` (`exists_weak_of_subN`), where Proposition 4.12
makes the equation `Φ₀`-correct. -/
def PendTwin (R₀ : RuleList S α) (Γ Λ : XSystem S α ι) (e : XItem S α ι) : Prop :=
  ∃ z Δ₁ : XSystem S α ι, XStdStar (renClosureInj R₀.toRules) Γ z ∧
    XStdStar (renClosureInj R₀.toRules) z Λ ∧ XStdStar (renClosureInj R₀.toRules) z Δ₁ ∧
    XSubN z Δ₁ ∧ e ∈ Δ₁ ∧ ∀ p ∈ xVars Δ₁, OldOrMinted z p

omit [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op] [Inhabited ι]
  [Fintype ι] [Nonempty ι] [Subsingleton ι] in
/-- Read from higher up. -/
theorem PendTwin.prefix {Γ₀ Γ Λ : XSystem S α ι} (h : XStdStar (renClosureInj R₀.toRules) Γ₀ Γ)
    {e : XItem S α ι} (ht : PendTwin R₀ Γ Λ e) : PendTwin R₀ Γ₀ Λ e := by
  obtain ⟨z, Δ₁, hΓz, hzΛ, hzΔ, hsub, he, hnames⟩ := ht
  exact ⟨z, Δ₁, h.trans hΓz, hzΛ, hzΔ, hsub, he, hnames⟩

/-- **The twin of an equation a pruning at `z` contributed**: the pre-resolved end of the pruned
phase, or — for a `Context-1` phase pruned at the cut — the system the clause's first `Discard`
leaves, which `z` subsumes too, the rule it removes being replaced by an equation. -/
theorem exists_twin_of_mem_prunedExtras {fuel : Nat} {z : XSystem S α ι} (hinv : SearchInv R₀ F z)
    {e : XItem S α ι} (he : e ∈ prunedExtras fuel R₀ z) :
    ∃ Δ₁ : XSystem S α ι, XStdStar (renClosureInj R₀.toRules) z Δ₁ ∧ XSubN z Δ₁ ∧ e ∈ Δ₁ ∧
      ∀ p ∈ xVars Δ₁, OldOrMinted z p := by
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ, hΘ, he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z Δ₁ = true
    · simp only [hsub, ↓reduceIte] at he
      have hΘm := mem_mainSteps_of_mainSteps₄ hΘ
      obtain ⟨hrun, hres⟩ := preSat_sound hΔ₁
      exact ⟨Δ₁, .phase (.refl z) hinv.pre (mainSteps_sound hΘm) hrun hres (.refl Δ₁),
        subNTest_iff.mp hsub, (mem_eqnsNotIn_iff.mp he).1,
        oldOrMinted_trans (mainSteps_names hΘm) (preSat_names hΔ₁)⟩
    · simp only [hsub] at he
      exact absurd he List.not_mem_nil
  · obtain ⟨⟨c₁, it, Θ⟩, hΘ, he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    have hΘm := mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)
    obtain ⟨hrun, hres⟩ := preSat_sound hΔ₁
    have hnames := oldOrMinted_trans (mainSteps_names hΘm) (preSat_names hΔ₁)
    simp only at he
    rcases List.mem_append.mp he with he | he
    · by_cases hsub : subNTest z Δ₁ = true
      · simp only [hsub, ↓reduceIte] at he
        exact ⟨Δ₁, .phase (.refl z) hinv.pre (mainSteps_sound hΘm) hrun hres (.refl Δ₁),
          subNTest_iff.mp hsub, (mem_eqnsNotIn_iff.mp he).1, hnames⟩
      · simp only [hsub] at he
        exact absurd he List.not_mem_nil
    · rcases hpc : policyCut (xFrameList c₁).length Δ₁ with _ | ⟨Λ₁, jt, Λ₂⟩
      · rw [hpc] at he
        exact absurd he List.not_mem_nil
      · rw [hpc] at he
        change e ∈ (if subNTest z (Λ₁ ++ Λ₂) = true then
          (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z else []) at he
        by_cases hsub : subNTest z (Λ₁ ++ Λ₂) = true
        · simp only [hsub, ↓reduceIte] at he
          obtain ⟨Δ₂, hΔ₂, he₂⟩ := List.mem_flatMap.mp he
          obtain ⟨τ, M, t, rfl, hΔeq, -, -, -⟩ := policyCut_eq_some hpc
          subst hΔeq
          have hΔ₂' := hΔ₂
          obtain ⟨N, -, rfl⟩ := mem_discardAt_know_iff.mp hΔ₂'
          exact ⟨_, .phase (.refl z) hinv.pre (mainSteps_sound hΘm) hrun hres
              ((XDiscardStar.refl _).tail (discardAt_discardStep hΔ₂)),
            XSubN.cons_slack_mid (subNTest_iff.mp hsub) rfl, (mem_eqnsNotIn_iff.mp he₂).1,
            fun p hp => hnames p (discardAt_names hΔ₂ p hp)⟩
        · simp only [hsub] at he
          exact absurd he List.not_mem_nil

/-- **The equations a pruning at a node contributes are legal there**, each pruned system being
well formed. -/
theorem pendOk_prunedExtras_of_inv {fuel : Nat} {z : XSystem S α ι} (hinv : SearchInv R₀ F z) :
    ∀ e ∈ prunedExtras fuel R₀ z, PendOk z e := by
  intro e he
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ', hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z Δ₁ = true
    · simp only [hsub, ↓reduceIte] at he
      have hwf : XSysWF Δ₁ :=
        ((hinv.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ'))).preStar
          (preSat_sound hΔ₁).1).wf
      exact pendOk_of_pruned hwf (subNTest_iff.mp hsub) he
    · simp only [hsub] at he
      exact absurd he List.not_mem_nil
  · obtain ⟨⟨c₁, it, Θ'⟩, hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    have hwf : XSysWF Δ₁ :=
      ((hinv.ok.mainStep (mainSteps_sound (mem_mainSteps_of_context₁
        (mem_stepContext₁_of_data hΘ')))).preStar (preSat_sound hΔ₁).1).wf
    simp only at he
    rcases List.mem_append.mp he with he | he
    · by_cases hsub : subNTest z Δ₁ = true
      · simp only [hsub, ↓reduceIte] at he
        exact pendOk_of_pruned hwf (subNTest_iff.mp hsub) he
      · simp only [hsub] at he
        exact absurd he List.not_mem_nil
    · rcases hpc : policyCut (xFrameList c₁).length Δ₁ with _ | ⟨Λ₁, jt, Λ₂⟩
      · rw [hpc] at he
        exact absurd he List.not_mem_nil
      · rw [hpc] at he
        change e ∈ (if subNTest z (Λ₁ ++ Λ₂) = true then
          (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z else []) at he
        by_cases hsub : subNTest z (Λ₁ ++ Λ₂) = true
        · simp only [hsub, ↓reduceIte] at he
          obtain ⟨Δ₂, hΔ₂, he₂⟩ := List.mem_flatMap.mp he
          obtain ⟨τ, M, t, rfl, hΔeq, -, -, -⟩ := policyCut_eq_some hpc
          subst hΔeq
          exact pendOk_of_cut hwf (subNTest_iff.mp hsub) hΔ₂ he₂
        · simp only [hsub] at he
          exact absurd he List.not_mem_nil

end Twin

/-! ## The `Discard` runs with their pending equations -/

section Tree

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]

/-- **The systems `Discard` runs reach, each with the pending equations accumulated along the way**:
the inherited ones, then what the phases pruned at every system on the path to it would have
added, the system itself included. The systems are `discardAll`'s; a system reached by two paths
is listed twice, with two lists. -/
def discardTree (fuel : Nat) (R₀ : RuleList S α) (P : XSystem S α ι) (Δ : XSystem S α ι) :
    List (XSystem S α ι × XSystem S α ι) :=
  (Δ, P ++ prunedExtras fuel R₀ Δ) ::
    (stepDiscard Δ).attach.flatMap fun x => discardTree fuel R₀ (P ++ prunedExtras fuel R₀ Δ) x.1
termination_by prioMeas Δ
decreasing_by exact prioMeas_lt_of_xPrioStep (stepDiscard_sound x.2)

variable {fuel : Nat} {R₀ : RuleList S α}

theorem mem_discardAll_of_mem_discardTree :
    ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
      x ∈ discardTree fuel R₀ P Δ → x.1 ∈ discardAll Δ := by
  intro P Δ
  refine discardTree.induct fuel R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree fuel R₀ P Δ → x.1 ∈ discardAll Δ) ?_ P Δ
  intro P Δ ih x h
  rw [discardTree, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨y, -, h⟩
  · exact self_mem_discardAll Δ
  · exact discardAll_trans (mem_discardAll_of_step (self_mem_discardAll Δ) y.2) (ih y h)

/-- **What a node's list holds**: the inherited equations, and what the phases pruned at the node
or at a system above it on its run would have added. -/
theorem mem_of_mem_discardTree : ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree fuel R₀ P Δ → (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras fuel R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras fuel R₀ z' := by
  intro P Δ
  refine discardTree.induct fuel R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree fuel R₀ P Δ → (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras fuel R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras fuel R₀ z') ?_ P Δ
  intro P Δ ih x h
  rw [discardTree, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨y, -, h⟩
  · refine ⟨fun e he => List.mem_append_left _ he, fun e he => List.mem_append_right _ he,
      fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact Or.inl he
    · exact Or.inr ⟨Δ, self_mem_discardAll Δ, self_mem_discardAll Δ, he⟩
  · obtain ⟨h₁, h₂, h₃⟩ := ih y h
    have hy : y.1 ∈ discardAll Δ := mem_discardAll_of_step (self_mem_discardAll Δ) y.2
    refine ⟨fun e he => h₁ e (List.mem_append_left _ he), h₂, fun e he => ?_⟩
    rcases h₃ e he with he' | ⟨z', hz', hx, he'⟩
    · rcases List.mem_append.mp he' with he' | he'
      · exact Or.inl he'
      · exact Or.inr ⟨Δ, self_mem_discardAll Δ,
          discardAll_trans hy (mem_discardAll_of_mem_discardTree h), he'⟩
    · exact Or.inr ⟨z', discardAll_trans hy hz', hx, he'⟩

/-- **Every system a `Discard` run reaches is a node**, its list extending the root's by what the
path to it adds. -/
theorem exists_mem_discardTree_of_mem_discardAll : ∀ {Δ z : XSystem S α ι}, z ∈ discardAll Δ →
    ∀ P : XSystem S α ι, ∃ R : XSystem S α ι,
      (z, (P ++ prunedExtras fuel R₀ Δ) ++ R) ∈ discardTree fuel R₀ P Δ := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {z : XSystem S α ι}, z ∈ discardAll Δ →
    ∀ P : XSystem S α ι, ∃ R : XSystem S α ι,
      (z, (P ++ prunedExtras fuel R₀ Δ) ++ R) ∈ discardTree fuel R₀ P Δ) ?_ Δ
  intro Δ ih z h P
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, hx, h⟩
  · refine ⟨[], ?_⟩
    rw [List.append_nil, discardTree]
    exact List.mem_cons_self ..
  · obtain ⟨R', hR'⟩ := ih x h (P ++ prunedExtras fuel R₀ Δ)
    refine ⟨prunedExtras fuel R₀ x.1 ++ R', ?_⟩
    rw [discardTree, List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨x, hx, ?_⟩
    rwa [← List.append_assoc]

/-- **And below a node, every system its `Discard` runs reach is a node**, with a list extending the
node's. -/
theorem exists_mem_discardTree_below : ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree fuel R₀ P Δ → ∀ {z'' : XSystem S α ι}, z'' ∈ discardAll x.1 →
      ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ discardTree fuel R₀ P Δ := by
  intro P Δ
  refine discardTree.induct fuel R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree fuel R₀ P Δ → ∀ {z'' : XSystem S α ι}, z'' ∈ discardAll x.1 →
      ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ discardTree fuel R₀ P Δ) ?_ P Δ
  intro P Δ ih x h z'' hz''
  rw [discardTree, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨y, hy, h⟩
  · exact exists_mem_discardTree_of_mem_discardAll hz'' P
  · obtain ⟨R, hR⟩ := ih y h hz''
    refine ⟨R, ?_⟩
    rw [discardTree, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨y, hy, hR⟩

/-- **The `Discard` runs respecting clause (3) at cut `k`, with their pending equations**: through a
first step at the rule the clause names when there is one, any run otherwise. -/
def policyTree (fuel : Nat) (R₀ : RuleList S α) (k : Nat) (P : XSystem S α ι)
    (Δ : XSystem S α ι) : List (XSystem S α ι × XSystem S α ι) :=
  match policyCut k Δ with
  | some (Λ₁, jt, Λ₂) => (discardAt Λ₁ jt Λ₂).flatMap (discardTree fuel R₀ P)
  | none => discardTree fuel R₀ P Δ

variable {k : Nat}

theorem mem_policyAll_of_mem_policyTree {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι}
    (h : x ∈ policyTree fuel R₀ k P Δ) : x.1 ∈ policyAll k Δ := by
  unfold policyTree at h
  unfold policyAll
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    rw [hpc]
    obtain ⟨Δ₂, hΔ₂, h⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, mem_discardAll_of_mem_discardTree h⟩
  case h_2 hpc =>
    rw [hpc]
    exact mem_discardAll_of_mem_discardTree h

theorem mem_of_mem_policyTree {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι}
    (h : x ∈ policyTree fuel R₀ k P Δ) :
    (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras fuel R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ policyAll k Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras fuel R₀ z' := by
  unfold policyTree at h
  unfold policyAll
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    rw [hpc]
    obtain ⟨Δ₂, hΔ₂, h⟩ := List.mem_flatMap.mp h
    obtain ⟨h₁, h₂, h₃⟩ := mem_of_mem_discardTree h
    refine ⟨h₁, h₂, fun e he => ?_⟩
    rcases h₃ e he with he | ⟨z', hz', hx, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨z', List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, hz'⟩, hx, he⟩
  case h_2 hpc =>
    rw [hpc]
    exact mem_of_mem_discardTree h

theorem exists_mem_policyTree_of_mem_policyAll {Δ z : XSystem S α ι} (hz : z ∈ policyAll k Δ)
    (P : XSystem S α ι) : ∃ R : XSystem S α ι, (z, P ++ R) ∈ policyTree fuel R₀ k P Δ := by
  unfold policyAll at hz
  unfold policyTree
  split at hz
  case h_1 Λ₁ jt Λ₂ hpc =>
    rw [hpc]
    obtain ⟨Δ₂, hΔ₂, hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨R, hR⟩ := exists_mem_discardTree_of_mem_discardAll hz P
    rw [List.append_assoc] at hR
    exact ⟨_, List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, hR⟩⟩
  case h_2 hpc =>
    rw [hpc]
    obtain ⟨R, hR⟩ := exists_mem_discardTree_of_mem_discardAll hz P
    rw [List.append_assoc] at hR
    exact ⟨_, hR⟩

theorem exists_mem_policyTree_below {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι}
    (h : x ∈ policyTree fuel R₀ k P Δ) {z'' : XSystem S α ι} (hz'' : z'' ∈ discardAll x.1) :
    ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ policyTree fuel R₀ k P Δ := by
  unfold policyTree at h ⊢
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    obtain ⟨Δ₂, hΔ₂, h⟩ := List.mem_flatMap.mp h
    obtain ⟨R, hR⟩ := exists_mem_discardTree_below h hz''
    exact ⟨R, List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, hR⟩⟩
  case h_2 hpc => exact exists_mem_discardTree_below h hz''

end Tree

/-! ## The pending equations are legal at the nodes -/

section TreeOk

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {fuel : Nat} {R₀ : RuleList S α} {F : Set (Sigma α)}

omit [Fresh S α] in
/-- **The invariant at each end of a `Discard` run.** -/
theorem SearchInv.discardAll {Γ z : XSystem S α ι} (h : SearchInv R₀ F Γ)
    (hz : z ∈ discardAll Γ) : SearchInv R₀ F z :=
  ⟨h.ok.discardStar (discardAll_sound hz), xPreResolved_of_discardStar (discardAll_sound hz) h.pre,
    discardAll_avoids hz h.avoid, xTotStratSys_of_discardStar h.ok.wf (discardAll_sound hz) h.tot,
    h.pf.discardStar (discardAll_sound hz)⟩

/-- **The pending equations of a node are legal there**: the inherited ones are legal at the run's
start and the run keeps the variables, the others are legal at the node they were pruned at, which
is above. -/
theorem pendOk_of_mem_discardTree {P Δ : XSystem S α ι}
    (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') (hP : ∀ e ∈ P, PendOk Δ e)
    {x : XSystem S α ι × XSystem S α ι} (hx : x ∈ discardTree fuel R₀ P Δ) :
    ∀ e ∈ x.2, PendOk x.1 e := by
  intro e he
  rcases (mem_of_mem_discardTree hx).2.2 e he with he | ⟨z', hz', hxz', he⟩
  · exact (hP e he).mono (xKeep_mono_of_xDiscardStar
      (discardAll_sound (mem_discardAll_of_mem_discardTree hx)))
  · exact (pendOk_prunedExtras_of_inv (hall z' hz') e he).mono
      (xKeep_mono_of_xDiscardStar (discardAll_sound hxz'))

theorem pendOk_of_mem_policyTree {k : Nat} {P Δ : XSystem S α ι}
    (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') (hP : ∀ e ∈ P, PendOk Δ e)
    {x : XSystem S α ι × XSystem S α ι} (hx : x ∈ policyTree fuel R₀ k P Δ) :
    ∀ e ∈ x.2, PendOk x.1 e := by
  intro e he
  rcases (mem_of_mem_policyTree hx).2.2 e he with he | ⟨z', hz', hxz', he⟩
  · exact (hP e he).mono (xKeep_mono_of_xDiscardStar
      (discardAll_sound (mem_discardAll_of_policyAll (mem_policyAll_of_mem_policyTree hx))))
  · exact (pendOk_prunedExtras_of_inv (hall z' (mem_discardAll_of_policyAll hz')) e he).mono
      (xKeep_mono_of_xDiscardStar (discardAll_sound hxz'))

end TreeOk

/-! ## The search -/

section LeafTypes

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]

/-- **What a leaf claims**, below `Γ` searched with the pending equations `P`: a standard derivation
from `Γ` to its system, which passes the resolvedness test, and for each of its pending equations
its legality at the leaf and — unless it is one of `P` — where it comes from. -/
def LeafGood (E R₀ : RuleList S α) (fuel : Nat) (Γ P : XSystem S α ι)
    (x : XSystem S α ι × XSystem S α ι) : Prop :=
  Good E R₀ fuel Γ x.1 ∧ ∀ e ∈ x.2, PendOk x.1 e ∧ (e ∈ P ∨ PendTwin R₀ Γ x.1 e)

/-- **The leaves below `Γ`, each with its claim.** -/
abbrev Leaves (E R₀ : RuleList S α) (fuel : Nat) (Γ P : XSystem S α ι) : Type :=
  List {x : XSystem S α ι × XSystem S α ι // LeafGood E R₀ fuel Γ P x}

variable {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **The leaves below an end of a phase's `Discard` run, read at the phase's start**: the
derivation is prefixed by the phase and the run, and a pending equation the run's path contributed
gets its twin from the node that contributed it. -/
def Leaves.ofPhase {Γ Θ Δ : XSystem S α ι} (hpre : XPreResolved Γ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ) (hrun : XPreStar Θ Δ)
    (hres : XPreResolved Δ) (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') {P : XSystem S α ι}
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Δ)
    (hcases : ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
      e ∈ prunedExtras fuel R₀ z')
    (l : Leaves E R₀ fuel x.1 x.2) : Leaves E R₀ fuel Γ P :=
  l.map fun y => ⟨y.1, ⟨⟨(XStdStar.phase (.refl Γ) hpre hstep hrun hres
      (discardAll_sound hx)).trans y.2.1.1, y.2.1.2⟩, fun e he => ⟨(y.2.2 e he).1, by
    rcases (y.2.2 e he).2 with hmem | htwin
    · rcases hcases e hmem with hP | ⟨z', hz', hxz', he'⟩
      · exact Or.inl hP
      · obtain ⟨Δ₁, hzΔ, hsub, heΔ, hnames⟩ :=
          exists_twin_of_mem_prunedExtras (fuel := fuel) (hall z' hz') he'
        exact Or.inr ⟨z', Δ₁, XStdStar.phase (.refl Γ) hpre hstep hrun hres (discardAll_sound hz'),
          (XStdStar.start (discardAll_sound hxz')).trans y.2.1.1, hzΔ, hsub, heΔ, hnames⟩
    · exact Or.inr (htwin.prefix (XStdStar.phase (.refl Γ) hpre hstep hrun hres
        (discardAll_sound hx)))⟩⟩⟩

theorem Leaves.mem_ofPhase {Γ Θ Δ : XSystem S α ι} {hpre : XPreResolved Γ}
    {hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ} {hrun : XPreStar Θ Δ}
    {hres : XPreResolved Δ} {hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z'} {P : XSystem S α ι}
    {x : XSystem S α ι × XSystem S α ι} {hx : x.1 ∈ discardAll Δ}
    {hcases : ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
      e ∈ prunedExtras fuel R₀ z'}
    {l : Leaves E R₀ fuel x.1 x.2} {y : XSystem S α ι × XSystem S α ι}
    (hy : ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ fuel x.1 x.2 w}) ∈ l) :
    ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ fuel Γ P w}) ∈
      Leaves.ofPhase hpre hstep hrun hres hall hx hcases l := by
  obtain ⟨h, hmem⟩ := hy
  exact ⟨_, List.mem_map.mpr ⟨⟨y, h⟩, hmem, rfl⟩⟩

/-- **The leaves below an end of the opening run, read at the input.** -/
def Leaves.ofRoot {Γ₀ : XSystem S α ι} (hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z')
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Γ₀)
    (hcases : ∀ e ∈ x.2, ∃ z' ∈ discardAll Γ₀, x.1 ∈ discardAll z' ∧ e ∈ prunedExtras fuel R₀ z')
    (l : Leaves E R₀ fuel x.1 x.2) : Leaves E R₀ fuel Γ₀ [] :=
  l.map fun y => ⟨y.1, ⟨⟨(XStdStar.start (discardAll_sound hx)).trans y.2.1.1, y.2.1.2⟩,
    fun e he => ⟨(y.2.2 e he).1, by
      rcases (y.2.2 e he).2 with hmem | htwin
      · obtain ⟨z', hz', hxz', he'⟩ := hcases e hmem
        obtain ⟨Δ₁, hzΔ, hsub, heΔ, hnames⟩ :=
          exists_twin_of_mem_prunedExtras (fuel := fuel) (hall z' hz') he'
        exact Or.inr ⟨z', Δ₁, XStdStar.start (discardAll_sound hz'),
          (XStdStar.start (discardAll_sound hxz')).trans y.2.1.1, hzΔ, hsub, heΔ, hnames⟩
      · exact Or.inr (htwin.prefix (XStdStar.start (discardAll_sound hx)))⟩⟩⟩

theorem Leaves.mem_ofRoot {Γ₀ : XSystem S α ι} {hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z'}
    {x : XSystem S α ι × XSystem S α ι} {hx : x.1 ∈ discardAll Γ₀}
    {hcases : ∀ e ∈ x.2, ∃ z' ∈ discardAll Γ₀, x.1 ∈ discardAll z' ∧ e ∈ prunedExtras fuel R₀ z'}
    {l : Leaves E R₀ fuel x.1 x.2} {y : XSystem S α ι × XSystem S α ι}
    (hy : ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ fuel x.1 x.2 w}) ∈ l) :
    ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ fuel Γ₀ [] w}) ∈ Leaves.ofRoot hall hx hcases l := by
  obtain ⟨h, hmem⟩ := hy
  exact ⟨_, List.mem_map.mpr ⟨⟨y, h⟩, hmem, rfl⟩⟩

end LeafTypes

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **The recursion a phase continues with**: the leaves below a system the measure is smaller at,
with the invariants and the pending equations, legal there. -/
abbrev RecL (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι) : Type :=
  ∀ Δ' : XSystem S α ι, SearchInv R₀ F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default →
    ∀ P : XSystem S α ι, (∀ e ∈ P, PendOk Δ' e) → Option (Leaves E R₀ fuel Δ' P)

/-- **One phase of each of the four main rules that add no environment rule**: the pre-resolution
rules to saturation, the pruning tested at the pre-resolved system, and — unless pruned — the
`Discard` run's ends explored, each with the pending equations its path accumulated. -/
def leavesFour (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E fuel Γ) :
    Option (Leaves E R₀ fuel Γ P) :=
  optFlatMap (mainSteps₄ fuel R₀ Γ) fun x =>
    optFlatMap (preSat fuel x.1) fun y =>
      if hsub : subNTest Γ y.1 = true then some []
      else
        optFlatMap (discardTree fuel R₀ P y.1) fun z =>
          have hΘ : x.1 ∈ mainSteps fuel R₀ Γ := mem_mainSteps_of_mainSteps₄ x.2
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hz : z.1.1 ∈ discardAll y.1 := mem_discardAll_of_mem_discardTree z.2
          have hall : ∀ z' ∈ discardAll y.1, SearchInv R₀ F z' := fun _ hz' =>
            hΓ.phase D hΘ y.2 hz'
          have hinv : SearchInv R₀ F z.1.1 := hall _ hz
          have hlt : measT D.R D.Z D.Cst z.1.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄N D hΓ x.2 (xKnowSize_le_of_mem_mainSteps₄ x.2) y.2 hz
              (Bool.eq_false_iff.mpr hsub)
          have hkeep : xKeep Γ ⊆ xKeep y.1 :=
            (xKeep_mono_of_xMainStep hstep).trans (xKeep_mono_of_xPreStar hrun.1)
          have hQ : ∀ e ∈ z.1.2, PendOk z.1.1 e :=
            pendOk_of_mem_discardTree hall (fun e he => (hP e he).mono hkeep) z.2
          (rec z.1.1 hinv hlt z.1.2 hQ).map
            (Leaves.ofPhase hΓ.pre hstep hrun.1 hrun.2 hall hz (mem_of_mem_discardTree z.2).2.2)

/-- **One `Context-1` phase**: the pruning tested at the pre-resolved system and at the cut, and —
unless pruned — the ends of the `Discard` runs respecting clause (3) explored likewise. -/
def leavesCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E fuel Γ) :
    Option (Leaves E R₀ fuel Γ P) :=
  optFlatMap (stepContext₁Data fuel R₀ Γ) fun x =>
    optFlatMap (preSat fuel x.1.2.2) fun y =>
      if hsub : subNTest Γ y.1 = true then some []
      else if hpol : policyPruneN Γ (xFrameList x.1.1).length y.1 = true then some []
      else
        optFlatMap (policyTree fuel R₀ (xFrameList x.1.1).length P y.1) fun z =>
          have hΘ : x.1.2.2 ∈ mainSteps fuel R₀ Γ :=
            mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1.2.2 := mainSteps_sound hΘ
          have hrun : XPreStar x.1.2.2 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hzp : z.1.1 ∈ policyAll (xFrameList x.1.1).length y.1 :=
            mem_policyAll_of_mem_policyTree z.2
          have hz : z.1.1 ∈ discardAll y.1 := mem_discardAll_of_policyAll hzp
          have hall : ∀ z' ∈ discardAll y.1, SearchInv R₀ F z' := fun _ hz' =>
            hΓ.phase D hΘ y.2 hz'
          have hinv : SearchInv R₀ F z.1.1 := hall _ hz
          have hlt : measT D.R D.Z D.Cst z.1.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_context₁DataN D hΓ x.2 y.2 hzp (Bool.eq_false_iff.mpr hsub)
              (Bool.eq_false_iff.mpr hpol)
          have hkeep : xKeep Γ ⊆ xKeep y.1 :=
            (xKeep_mono_of_xMainStep hstep).trans (xKeep_mono_of_xPreStar hrun.1)
          have hQ : ∀ e ∈ z.1.2, PendOk z.1.1 e :=
            pendOk_of_mem_policyTree hall (fun e he => (hP e he).mono hkeep) z.2
          have hcases : ∀ e ∈ z.1.2, e ∈ P ∨ ∃ z' ∈ discardAll y.1, z.1.1 ∈ discardAll z' ∧
              e ∈ prunedExtras fuel R₀ z' := fun e he =>
            ((mem_of_mem_policyTree z.2).2.2 e he).imp id fun ⟨z', hz', hxz', he'⟩ =>
              ⟨z', mem_discardAll_of_policyAll hz', hxz', he'⟩
          (rec z.1.1 hinv hlt z.1.2 hQ).map
            (Leaves.ofPhase hΓ.pre hstep hrun.1 hrun.2 hall hz hcases)

/-- **The leaves below a pre-resolved system, with their pending equations**, by well-founded
recursion on §4.5's measure: a system passing the resolvedness test is a leaf, carrying the pending
equations it was reached with; otherwise the phases of the five main rules are explored, pruned
where the source subsumes their pre-resolved end, and their leaves joined — nothing if some
oracle ran dry. -/
def leavesFrom (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι)
    (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) :
    Option (Leaves E R₀ fuel Γ P) :=
  match hres : resolvedTest? fuel E R₀ Γ with
  | some true => some [⟨(Γ, P), ⟨⟨.refl Γ, hres⟩, fun e he => ⟨hP e he, Or.inl he⟩⟩⟩]
  | none => none
  | some false =>
    match leavesFour D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E fuel Δ' hΔ' Q hQ),
        leavesCtx₁ D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E fuel Δ' hΔ' Q hQ) with
    | some l₁, some l₂ => some (l₁ ++ l₂)
    | _, _ => none
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The leaves of the whole search**, from a system the opening `Discard` run starts at, every
end of that run being searched from with the pending equations the phases pruned at the systems on
its path would have added. -/
def leavesSys (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ₀ : XSystem S α ι)
    (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀) (htot : XTotStratSys Γ₀)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀) :
    Option (Leaves E R₀ fuel Γ₀ []) :=
  have hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z' := fun _ hz' =>
    ⟨hok.discardStar (discardAll_sound hz'),
      xPreResolved_of_discardStar (discardAll_sound hz') hpre, discardAll_avoids hz' hav,
      xTotStratSys_of_discardStar hok.wf (discardAll_sound hz') htot,
      hpf.discardStar (discardAll_sound hz')⟩
  optFlatMap (discardTree fuel R₀ [] Γ₀) fun x =>
    have hx : x.1.1 ∈ discardAll Γ₀ := mem_discardAll_of_mem_discardTree x.2
    have hQ : ∀ e ∈ x.1.2, PendOk x.1.1 e :=
      pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) x.2
    have hcases : ∀ e ∈ x.1.2, ∃ z' ∈ discardAll Γ₀, x.1.1 ∈ discardAll z' ∧
        e ∈ prunedExtras fuel R₀ z' := fun e he =>
      ((mem_of_mem_discardTree x.2).2.2 e he).resolve_left fun h => absurd h List.not_mem_nil
    (leavesFrom D E fuel x.1.1 (hall _ hx) x.1.2 hQ).map (Leaves.ofRoot hall hx hcases)

end Search

end Compute
