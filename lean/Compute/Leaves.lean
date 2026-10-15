import Compute.Prune
import Procedure.Pending

/-!
# The leaves of the pruned search, with their pending equations

The inclusion verdict of §4.4's equivalence criterion (`PLAN-TOOL.md`, layer 7) tests every
resolved leaf a standard derivation can reach. The decision (`Compute/Decide.lean`) explores the
same tree but **prunes** a phase whose pre-resolved end the source subsumes with the renaming taken
out (`XSubN`), and a pruned end may carry equations the source has not. Those are **pending
equations**: collected at the pruning (`prunedExtras`), shared among the ends of the `Discard` run
the pruning node belongs to (`pendingOf`), carried down every branch below and handed over with the
leaf (`leavesFrom`). Nothing else changes in the search's shape: the recursion is §4.5's measure,
dropping along every phase that is not pruned (`measT_lt_of_mainSteps₄N`,
`measT_lt_of_context₁DataN`), and every leaf comes with its claim — a standard derivation to it
(`Good`) and, for each pending equation, that it is an equation whose recipes are legal over the
variables the leaf keeps (`PendOk`), which is what reading it at the leaf needs.

What the walk of completeness through this search owes is in `Compute/Carry.lean`: for every
solution of the input, some leaf listed here, with its pending equations, is a system that solution
solves in Definition 4.3's sense.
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

/-- **The pending equations of a list of `Discard`-run ends**: what the phases pruned at any of them
would have added. They are shared by the whole list because completeness, pruned at one end,
continues from another (`exists_ne_unsat_of_lit`'s replay). -/
def pendingOf (fuel : Nat) (R₀ : RuleList S α) (L : List (XSystem S α ι)) : XSystem S α ι :=
  L.flatMap (prunedExtras fuel R₀)

theorem mem_pendingOf_of_pruned₄ {fuel : Nat} {R₀ : RuleList S α} {L : List (XSystem S α ι)}
    {z Θ Δ₁ : XSystem S α ι} (hz : z ∈ L) (hΘ : Θ ∈ mainSteps₄ fuel R₀ z)
    (hΔ : Δ₁ ∈ preSat fuel Θ) (hsub : subNTest z Δ₁ = true) {e : XItem S α ι}
    (he : e ∈ eqnsNotIn Δ₁ z) : e ∈ pendingOf fuel R₀ L := by
  refine List.mem_flatMap.mpr ⟨z, hz, List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨Θ, hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, ?_⟩⟩)⟩
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_pendingOf_of_pruned₁ {fuel : Nat} {R₀ : RuleList S α} {L : List (XSystem S α ι)}
    {z c₁ Θ Δ₁ : XSystem S α ι} {it : XItem S α ι} (hz : z ∈ L)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ z) (hΔ : Δ₁ ∈ preSat fuel Θ)
    (hsub : subNTest z Δ₁ = true) {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) :
    e ∈ pendingOf fuel R₀ L := by
  refine List.mem_flatMap.mpr ⟨z, hz, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(c₁, it, Θ), hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, List.mem_append_left _ ?_⟩⟩)⟩
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_pendingOf_of_cut {fuel : Nat} {R₀ : RuleList S α} {L : List (XSystem S α ι)}
    {z c₁ Θ Δ₁ Λ₁ Λ₂ Δ₂ : XSystem S α ι} {it jt : XItem S α ι} (hz : z ∈ L)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ z) (hΔ : Δ₁ ∈ preSat fuel Θ)
    (hpc : policyCut (xFrameList c₁).length Δ₁ = some (Λ₁, jt, Λ₂))
    (hsub : subNTest z (Λ₁ ++ Λ₂) = true) (hΔ₂ : Δ₂ ∈ discardAt Λ₁ jt Λ₂) {e : XItem S α ι}
    (he : e ∈ eqnsNotIn Δ₂ z) : e ∈ pendingOf fuel R₀ L := by
  refine List.mem_flatMap.mpr ⟨z, hz, List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(c₁, it, Θ), hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, List.mem_append_right _ ?_⟩⟩)⟩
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
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal D.R r) := by
    refine hprem.hr.imp id (And.imp id fun hn => normal_renClosureInj_iff.mp ?_)
    rw [D.clos]
    exact hn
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

/-! ## The search -/

section LeafTypes

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Fintype ι]

/-- **What a leaf claims**: a standard derivation from `Γ` to its system, which passes the
resolvedness test, and the legality of each of its pending equations at it. -/
def LeafGood (E R₀ : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι)
    (x : XSystem S α ι × XSystem S α ι) : Prop :=
  Good E R₀ fuel Γ x.1 ∧ ∀ e ∈ x.2, PendOk x.1 e

/-- **The leaves below `Γ`, each with its claim.** -/
abbrev Leaves (E R₀ : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι) : Type :=
  List {x : XSystem S α ι × XSystem S α ι // LeafGood E R₀ fuel Γ x}

variable {E R₀ : RuleList S α} {fuel : Nat}

/-- **The leaves below a phase's end, read at the phase's start.** -/
def Leaves.ofPhase {Γ Θ Δ Δ' : XSystem S α ι} (hpre : XPreResolved Γ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ) (hrun : XPreStar Θ Δ)
    (hres : XPreResolved Δ) (hdis : XDiscardStar Δ Δ') (l : Leaves E R₀ fuel Δ') :
    Leaves E R₀ fuel Γ :=
  l.map fun x => ⟨x.1, ⟨⟨(XStdStar.phase (.refl Γ) hpre hstep hrun hres hdis).trans x.2.1.1,
    x.2.1.2⟩, x.2.2⟩⟩

theorem Leaves.mem_ofPhase {Γ Θ Δ Δ' : XSystem S α ι} {hpre : XPreResolved Γ}
    {hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ} {hrun : XPreStar Θ Δ}
    {hres : XPreResolved Δ} {hdis : XDiscardStar Δ Δ'} {l : Leaves E R₀ fuel Δ'}
    {x : XSystem S α ι × XSystem S α ι} (hx : ∃ h, (⟨x, h⟩ : {x // LeafGood E R₀ fuel Δ' x}) ∈ l) :
    ∃ h, (⟨x, h⟩ : {x // LeafGood E R₀ fuel Γ x}) ∈ Leaves.ofPhase hpre hstep hrun hres hdis l := by
  obtain ⟨h, hmem⟩ := hx
  exact ⟨_, List.mem_map.mpr ⟨⟨x, h⟩, hmem, rfl⟩⟩

end LeafTypes

section RootInv

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {R₀ : RuleList S α} {F : Set (Sigma α)}

/-- **The invariant at each end of the opening `Discard` run.** -/
theorem SearchInv.discardAll {Γ z : XSystem S α ι} (h : SearchInv R₀ F Γ)
    (hz : z ∈ discardAll Γ) : SearchInv R₀ F z :=
  ⟨h.ok.discardStar (discardAll_sound hz), xPreResolved_of_discardStar (discardAll_sound hz) h.pre,
    discardAll_avoids hz h.avoid, xTotStratSys_of_discardStar h.ok.wf (discardAll_sound hz) h.tot,
    h.pf.discardStar (discardAll_sound hz)⟩

end RootInv

section PendingLegal

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **The recursion a phase continues with**: the leaves below a system the measure is smaller at,
with the invariants and the pending equations, legal there. -/
abbrev RecL (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι) : Type :=
  ∀ Δ' : XSystem S α ι, SearchInv R₀ F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default →
    ∀ P : XSystem S α ι, (∀ e ∈ P, PendOk Δ' e) → Option (Leaves E R₀ fuel Δ')

/-- **The pending equations of the ends of a `Discard` run are legal at each of them**, all the
ends keeping the same variables, and each pruned system being well formed. -/
theorem pendOk_pendingOf_of_inv {fuel : Nat} {Δ : XSystem S α ι}
    (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z')
    {z : XSystem S α ι} (hz : z ∈ discardAll Δ) :
    ∀ e ∈ pendingOf fuel R₀ (discardAll Δ), PendOk z e := by
  intro e he
  obtain ⟨z', hz', he⟩ := List.mem_flatMap.mp he
  have hinv : SearchInv R₀ F z' := hall z' hz'
  have hkeep : xKeep z' ⊆ xKeep z :=
    (xKeep_of_xDiscardStar (discardAll_sound hz')).trans
      (xKeep_mono_of_xDiscardStar (discardAll_sound hz))
  refine PendOk.mono hkeep ?_
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ', hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z' Δ₁ = true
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
    · by_cases hsub : subNTest z' Δ₁ = true
      · simp only [hsub, ↓reduceIte] at he
        exact pendOk_of_pruned hwf (subNTest_iff.mp hsub) he
      · simp only [hsub] at he
        exact absurd he List.not_mem_nil
    · rcases hpc : policyCut (xFrameList c₁).length Δ₁ with _ | ⟨Λ₁, jt, Λ₂⟩
      · rw [hpc] at he
        exact absurd he List.not_mem_nil
      · rw [hpc] at he
        change e ∈ (if subNTest z' (Λ₁ ++ Λ₂) = true then
          (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z' else []) at he
        by_cases hsub : subNTest z' (Λ₁ ++ Λ₂) = true
        · simp only [hsub, ↓reduceIte] at he
          obtain ⟨Δ₂, hΔ₂, he₂⟩ := List.mem_flatMap.mp he
          obtain ⟨τ, M, t, rfl, hΔeq, -, -, -⟩ := policyCut_eq_some hpc
          subst hΔeq
          exact pendOk_of_cut hwf (subNTest_iff.mp hsub) hΔ₂ he₂
        · simp only [hsub] at he
          exact absurd he List.not_mem_nil

/-- **At each end of the `Discard` run closing a phase**, the invariant being the phase's. -/
theorem pendOk_pendingOf_discardAll (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps fuel R₀ Γ) (hΔ : Δ ∈ preSat fuel Θ)
    {z : XSystem S α ι} (hz : z ∈ discardAll Δ) :
    ∀ e ∈ pendingOf fuel R₀ (discardAll Δ), PendOk z e :=
  pendOk_pendingOf_of_inv (fun _ hz' => hΓ.phase D hΘ hΔ hz') hz

/-- **And at each end of the opening run**, which is where `leavesSys` reads the root's pending
equations: the invariant is the input's, carried along the run. -/
theorem pendOk_pendingOf_root {fuel : Nat} {Γ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ) :
    ∀ z ∈ discardAll Γ, ∀ e ∈ pendingOf fuel R₀ (discardAll Γ), PendOk z e :=
  fun _ hz => pendOk_pendingOf_of_inv (fun _ hz' => hΓ.discardAll hz') hz

/-- **And at each end of a `Discard` run respecting clause (3)**, those being ends of the run. -/
theorem pendOk_pendingOf_policyAll (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ : XSystem S α ι}
    {k : Nat} (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps fuel R₀ Γ) (hΔ : Δ ∈ preSat fuel Θ)
    {z : XSystem S α ι} (hz : z ∈ policyAll k Δ) :
    ∀ e ∈ pendingOf fuel R₀ (policyAll k Δ), PendOk z e := by
  intro e he
  obtain ⟨z', hz', he⟩ := List.mem_flatMap.mp he
  have hinv : SearchInv R₀ F z' := hΓ.phase D hΘ hΔ (mem_discardAll_of_policyAll hz')
  have hkeep : xKeep z' ⊆ xKeep z :=
    (xKeep_of_xDiscardStar (discardAll_sound (mem_discardAll_of_policyAll hz'))).trans
      (xKeep_mono_of_xDiscardStar (discardAll_sound (mem_discardAll_of_policyAll hz)))
  refine PendOk.mono hkeep ?_
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ', hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z' Δ₁ = true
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
    · by_cases hsub : subNTest z' Δ₁ = true
      · simp only [hsub, ↓reduceIte] at he
        exact pendOk_of_pruned hwf (subNTest_iff.mp hsub) he
      · simp only [hsub] at he
        exact absurd he List.not_mem_nil
    · rcases hpc : policyCut (xFrameList c₁).length Δ₁ with _ | ⟨Λ₁, jt, Λ₂⟩
      · rw [hpc] at he
        exact absurd he List.not_mem_nil
      · rw [hpc] at he
        change e ∈ (if subNTest z' (Λ₁ ++ Λ₂) = true then
          (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z' else []) at he
        by_cases hsub : subNTest z' (Λ₁ ++ Λ₂) = true
        · simp only [hsub, ↓reduceIte] at he
          obtain ⟨Δ₂, hΔ₂, he₂⟩ := List.mem_flatMap.mp he
          obtain ⟨τ, M, t, rfl, hΔeq, -, -, -⟩ := policyCut_eq_some hpc
          subst hΔeq
          exact pendOk_of_cut hwf (subNTest_iff.mp hsub) hΔ₂ he₂
        · simp only [hsub] at he
          exact absurd he List.not_mem_nil

end PendingLegal

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **One phase of each of the four main rules that add no environment rule**: the pre-resolution
rules to saturation, the pruning tested at the pre-resolved system, and — unless pruned — the
`Discard` run's ends explored with the pending equations extended by what the phases pruned at any
of them would have added. -/
def leavesFour (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E fuel Γ) :
    Option (Leaves E R₀ fuel Γ) :=
  optFlatMap (mainSteps₄ fuel R₀ Γ) fun x =>
    optFlatMap (preSat fuel x.1) fun y =>
      if hsub : subNTest Γ y.1 = true then some []
      else
        optFlatMap (discardAll y.1) fun z =>
          have hΘ : x.1 ∈ mainSteps fuel R₀ Γ := mem_mainSteps_of_mainSteps₄ x.2
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hdis : XDiscardStar y.1 z.1 := discardAll_sound z.2
          have hinv : SearchInv R₀ F z.1 := hΓ.phase D hΘ y.2 z.2
          have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄N D hΓ x.2 (xKnowSize_le_of_mem_mainSteps₄ x.2) y.2 z.2
              (Bool.eq_false_iff.mpr hsub)
          have hkeep : xKeep Γ ⊆ xKeep z.1 :=
            (xKeep_mono_of_xMainStep hstep).trans
              ((xKeep_mono_of_xPreStar hrun.1).trans (xKeep_mono_of_xDiscardStar hdis))
          have hQ : ∀ e ∈ P ++ pendingOf fuel R₀ (discardAll y.1), PendOk z.1 e := fun e he =>
            (List.mem_append.mp he).elim (fun he => (hP e he).mono hkeep)
              (fun he => pendOk_pendingOf_discardAll D hΓ hΘ y.2 z.2 e he)
          (rec z.1 hinv hlt (P ++ pendingOf fuel R₀ (discardAll y.1)) hQ).map
            (Leaves.ofPhase hΓ.pre hstep hrun.1 hrun.2 hdis)

/-- **One `Context-1` phase**: the pruning tested at the pre-resolved system and at the cut, and —
unless pruned — the ends of the `Discard` runs respecting clause (3) explored with the pending
equations extended likewise. -/
def leavesCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E fuel Γ) :
    Option (Leaves E R₀ fuel Γ) :=
  optFlatMap (stepContext₁Data fuel R₀ Γ) fun x =>
    optFlatMap (preSat fuel x.1.2.2) fun y =>
      if hsub : subNTest Γ y.1 = true then some []
      else if hpol : policyPruneN Γ (xFrameList x.1.1).length y.1 = true then some []
      else
        optFlatMap (policyAll (xFrameList x.1.1).length y.1) fun z =>
          have hΘ : x.1.2.2 ∈ mainSteps fuel R₀ Γ :=
            mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1.2.2 := mainSteps_sound hΘ
          have hrun : XPreStar x.1.2.2 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hdis : XDiscardStar y.1 z.1 := discardAll_sound (mem_discardAll_of_policyAll z.2)
          have hinv : SearchInv R₀ F z.1 := hΓ.phase D hΘ y.2 (mem_discardAll_of_policyAll z.2)
          have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_context₁DataN D hΓ x.2 y.2 z.2 (Bool.eq_false_iff.mpr hsub)
              (Bool.eq_false_iff.mpr hpol)
          have hkeep : xKeep Γ ⊆ xKeep z.1 :=
            (xKeep_mono_of_xMainStep hstep).trans
              ((xKeep_mono_of_xPreStar hrun.1).trans (xKeep_mono_of_xDiscardStar hdis))
          have hQ : ∀ e ∈ P ++ pendingOf fuel R₀ (policyAll (xFrameList x.1.1).length y.1),
              PendOk z.1 e := fun e he =>
            (List.mem_append.mp he).elim (fun he => (hP e he).mono hkeep)
              (fun he => pendOk_pendingOf_policyAll D hΓ hΘ y.2 z.2 e he)
          (rec z.1 hinv hlt (P ++ pendingOf fuel R₀ (policyAll (xFrameList x.1.1).length y.1))
            hQ).map (Leaves.ofPhase hΓ.pre hstep hrun.1 hrun.2 hdis)

/-- **The leaves below a pre-resolved system, with their pending equations**, by well-founded
recursion on §4.5's measure: a system passing the resolvedness test is a leaf, carrying the pending
equations it was reached with; otherwise the phases of the five main rules are explored, pruned
where the source subsumes their pre-resolved end, and their leaves joined — nothing if some
oracle ran dry. -/
def leavesFrom (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι)
    (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) :
    Option (Leaves E R₀ fuel Γ) :=
  match hres : resolvedTest? fuel E R₀ Γ with
  | some true => some [⟨(Γ, P), ⟨⟨.refl Γ, hres⟩, hP⟩⟩]
  | none => none
  | some false =>
    match leavesFour D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E fuel Δ' hΔ' Q hQ),
        leavesCtx₁ D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E fuel Δ' hΔ' Q hQ) with
    | some l₁, some l₂ => some (l₁ ++ l₂)
    | _, _ => none
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The leaves of the whole search**, from a system the opening `Discard` run starts at, every
end of that run being searched from with the pending equations the phases pruned at any of them
would have added. -/
def leavesSys (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ₀ : XSystem S α ι)
    (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀) (htot : XTotStratSys Γ₀)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (hpend : ∀ z ∈ discardAll Γ₀, ∀ e ∈ pendingOf fuel R₀ (discardAll Γ₀), PendOk z e) :
    Option (Leaves E R₀ fuel Γ₀) :=
  optFlatMap (discardAll Γ₀) fun x =>
    have hinv : SearchInv R₀ F x.1 := ⟨hok.discardStar (discardAll_sound x.2),
      xPreResolved_of_discardStar (discardAll_sound x.2) hpre, discardAll_avoids x.2 hav,
      xTotStratSys_of_discardStar hok.wf (discardAll_sound x.2) htot,
      hpf.discardStar (discardAll_sound x.2)⟩
    (leavesFrom D E fuel x.1 hinv (pendingOf fuel R₀ (discardAll Γ₀)) (hpend x.1 x.2)).map
      fun l => l.map fun y => ⟨y.1, ⟨⟨(XStdStar.start (discardAll_sound x.2)).trans y.2.1.1,
        y.2.1.2⟩, y.2.2⟩⟩

end Search

end Compute
