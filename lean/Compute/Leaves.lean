import Compute.Prune
import Procedure.Pending

/-!
# The leaves of the pruned search, with their pending equations

The inclusion verdict of §4.4's equivalence criterion (`PLAN-TOOL.md`, layer 7) tests every resolved
leaf a standard derivation can reach. The decision (`Compute/Decide.lean`) explores the same tree
but **prunes** a phase whose pre-resolved end the source subsumes with the renaming taken out
(`XSubN`), and a pruned end may carry equations the source has not. Those are **pending equations**:
collected at the pruning (`prunedExtras`), carried down every `Discard` run below the pruning node
(`discardTree`, `policyTree`: the ends of the run with the equations accumulated along the path to
each) and every branch below, and handed over with the leaf (`leavesFrom`). Nothing else changes in
the search's shape: the recursion is §4.5's measure, dropping along every phase that is not pruned
(`measT_lt_of_mainSteps₄N`, `measT_lt_of_context₁DataN`), and every leaf comes with its claim
(`LeafGood`): a standard derivation to it (`Good`) and, for each pending equation, that it is an
equation whose recipes are legal over the variables the leaf keeps (`PendOk`) — which is what
reading it at the leaf needs — and, unless it was inherited from above the subtree, where it came
from (`PendTwin`): a node `z` of the subtree, below which the leaf lies, and the pruned twin `Δ₁` of
a phase from `z`, which the equation is an equation of, with the names the phase minted. That is
what refuting the inclusion at a failing pending equation reads (`Tool/Refute.lean`): the leaf's
solution is a solution of `z`, hence of `Δ₁` (`Procedure/Twin.lean`), where `prop:correction` makes
the equation `Φ₀`-correct.

A pending equation is carried only *below* the node it was pruned at, not to that node's siblings
in the `Discard` run: the walk of completeness through this search (`Compute/Carry.lean`) replays a
pruned phase from an end of the pruning node's own `Discard` run, so that is all it needs, and it is
what keeps the pruned twin above the leaf.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Joining the lists a fold produces -/

section DepFlatMap

variable {β γ : Type}

/-- **The lists a function gives on the members of a list, concatenated.** The members come with
their membership, as `Ver.joinOver`'s do. -/
def depFlatMap (L : List β) (f : {x // x ∈ L} → List γ) : List γ := L.attach.flatMap f

/-- **Every member's answer is inside the join.** -/
theorem mem_depFlatMap_of_mem {L : List β} {f : {x // x ∈ L} → List γ} {x : β} (hx : x ∈ L)
    {z : γ} (hz : z ∈ f ⟨x, hx⟩) : z ∈ depFlatMap L f :=
  List.mem_flatMap.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, hz⟩

/-- **And everything in the join comes from some member's answer.** -/
theorem mem_of_depFlatMap {L : List β} {f : {x // x ∈ L} → List γ} {z : γ}
    (h : z ∈ depFlatMap L f) : ∃ (x : β) (hx : x ∈ L), z ∈ f ⟨x, hx⟩ := by
  obtain ⟨⟨x, hx⟩, -, hz⟩ := List.mem_flatMap.mp h
  exact ⟨x, hx, hz⟩

/-- **And the first member's answer that is `some`**, the rest not computed: the short-circuiting
counterpart of `depFlatMap`, which is what lets a search that is looking for **one** leaf stop at
it instead of building the whole space first. -/
def depFindSome? (L : List β) (f : {x // x ∈ L} → Option γ) : Option γ :=
  L.attach.findSome? f

/-- **A `none` answer means every member answered `none`.** -/
theorem depFindSome?_eq_none {L : List β} {f : {x // x ∈ L} → Option γ}
    (h : depFindSome? L f = none) {x : β} (hx : x ∈ L) : f ⟨x, hx⟩ = none := by
  rw [depFindSome?, List.findSome?_eq_none_iff] at h
  exact h ⟨x, hx⟩ (List.mem_attach _ _)

/-- **And a `some` answer is some member's.** -/
theorem exists_of_depFindSome? {L : List β} {f : {x // x ∈ L} → Option γ} {z : γ}
    (h : depFindSome? L f = some z) : ∃ (x : β) (hx : x ∈ L), f ⟨x, hx⟩ = some z := by
  rw [depFindSome?] at h
  obtain ⟨⟨x, hx⟩, -, hz⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨x, hx, hz⟩

/-- **State-threading `depFindSome?`**: visits each member in turn, propagating state `σ` across
`none` answers and stopping at the first `some`. -/
def depFindSomeS? {σ : Type} :
    (L : List β) → σ → ({x // x ∈ L} → σ → Option γ × σ) → Option γ × σ
  | [], s, _ => (none, s)
  | x :: xs, s, f =>
    match f ⟨x, List.mem_cons_self ..⟩ s with
    | (some r, s') => (some r, s')
    | (none, s') => depFindSomeS? xs s' fun y s'' => f ⟨y.1, List.mem_cons_of_mem x y.2⟩ s''

theorem depFindSomeS?_spec {σ : Type} {P : σ → Prop} {Q : β → Prop} :
    ∀ {L : List β} {s : σ} {f : {x // x ∈ L} → σ → Option γ × σ},
      P s →
      (∀ (x : {x // x ∈ L}) (s : σ), P s → P (f x s).2 ∧ ((f x s).1 = none → Q x.1)) →
      P (depFindSomeS? L s f).2 ∧ ((depFindSomeS? L s f).1 = none → ∀ x ∈ L, Q x)
  | [], s, _, hs, _ => ⟨hs, fun _ _ hx => absurd hx List.not_mem_nil⟩
  | x :: xs, s, f, hs, hf => by
    have ⟨hP1, hQ1⟩ := hf ⟨x, List.mem_cons_self ..⟩ s hs
    rw [depFindSomeS?]
    cases hfx : f ⟨x, List.mem_cons_self ..⟩ s with
    | mk o s' =>
      have hP' : P s' := by rw [hfx] at hP1; exact hP1
      cases o with
      | some r => exact ⟨hP', fun h => nomatch h⟩
      | none =>
        have hQx : Q x := hQ1 (by rw [hfx])
        have ⟨hP2, hQ2⟩ := depFindSomeS?_spec (L := xs) (s := s') hP'
          (fun y s'' hs'' => hf ⟨y.1, List.mem_cons_of_mem x y.2⟩ s'' hs'')
        refine ⟨hP2, fun hn y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hQx
        · exact hQ2 hn y hy

theorem exists_of_depFindSomeS?_eq_some {σ : Type} :
    ∀ {L : List β} {s : σ} {f : {x // x ∈ L} → σ → Option γ × σ} {r : γ},
      (depFindSomeS? L s f).1 = some r →
        ∃ (x : β) (hx : x ∈ L) (s' : σ), (f ⟨x, hx⟩ s').1 = some r
  | [], _, _, _, h => nomatch h
  | x :: xs, s, f, r, h => by
    rw [depFindSomeS?] at h
    cases hfx : f ⟨x, List.mem_cons_self ..⟩ s with
    | mk o s' =>
      rw [hfx] at h
      cases o with
      | some r' =>
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨x, List.mem_cons_self .., s, by rw [hfx]⟩
      | none =>
        obtain ⟨y, hy, s'', hr⟩ := exists_of_depFindSomeS?_eq_some h
        exact ⟨y, List.mem_cons_of_mem x hy, s'', hr⟩

end DepFlatMap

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
def prunedExtras (R₀ : RuleList S α) (z : XSystem S α ι) : XSystem S α ι :=
  ((mainSteps₄ R₀ z).flatMap fun Θ =>
    (pendSat Θ).flatMap fun Δ₁ => if subNTest z Δ₁ then eqnsNotIn Δ₁ z else []) ++
  (stepContext₁Data R₀ z).flatMap fun x =>
    (pendSat x.2.2).flatMap fun Δ₁ =>
      (if subNTest z Δ₁ then eqnsNotIn Δ₁ z else []) ++
      match policyCut (xFrameList x.1).length Δ₁ with
      | some (Λ₁, jt, Λ₂) =>
        if subNTest z (Λ₁ ++ Λ₂) then (discardAt Λ₁ jt Λ₂).flatMap fun Δ₂ => eqnsNotIn Δ₂ z
        else []
      | none => []

theorem mem_prunedExtras_of_pruned₄ {R₀ : RuleList S α} {z Θ Δ₁ : XSystem S α ι}
    (hΘ : Θ ∈ mainSteps₄ R₀ z) (hΔ : Δ₁ ∈ pendSat Θ) (hsub : subNTest z Δ₁ = true)
    {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) : e ∈ prunedExtras R₀ z := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨Θ, hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, ?_⟩⟩)
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_prunedExtras_of_pruned₁ {R₀ : RuleList S α} {z c₁ Θ Δ₁ : XSystem S α ι}
    {it : XItem S α ι} (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ z) (hΔ : Δ₁ ∈ pendSat Θ)
    (hsub : subNTest z Δ₁ = true) {e : XItem S α ι} (he : e ∈ eqnsNotIn Δ₁ z) :
    e ∈ prunedExtras R₀ z := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨(c₁, it, Θ), hΘ, List.mem_flatMap.mpr ⟨Δ₁, hΔ, List.mem_append_left _ ?_⟩⟩)
  simp only [hsub, ↓reduceIte]
  exact he

theorem mem_prunedExtras_of_cut {R₀ : RuleList S α}
    {z c₁ Θ Δ₁ Λ₁ Λ₂ Δ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ z) (hΔ : Δ₁ ∈ pendSat Θ)
    (hpc : policyCut (xFrameList c₁).length Δ₁ = some (Λ₁, jt, Λ₂))
    (hsub : subNTest z (Λ₁ ++ Λ₂) = true) (hΔ₂ : Δ₂ ∈ discardAt Λ₁ jt Λ₂) {e : XItem S α ι}
    (he : e ∈ eqnsNotIn Δ₂ z) : e ∈ prunedExtras R₀ z := by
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

theorem measT_lt_of_mainSteps₄N (D : TermData R₀ F) {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps₄ R₀ Γ) (hknow : xKnowSize Θ ≤ xKnowSize Γ)
    (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subNTest Γ Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  have hside := mainSteps₄_termSide default D.subt₀ hΘ Δ Δ'
  rw [← D.clos] at hside
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  refine measT_lt_of_phase_testedΔ_renClosureInj default D.fin D.subt D.cst hside hknow hΓ.ok hΓ.pre
    (hΓ.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ)))
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_mainSteps₄ hΘ) hΔ hΔ') hphase hresΔ
    (discardAll_sound hΔ') fun hsub => ?_
  rw [← subNTest_iff, hstop] at hsub
  exact Bool.false_ne_true hsub

theorem measT_lt_of_context₁DataN (D : TermData R₀ F) {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv R₀ F Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ)
    (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ)
    (hstop : subNTest Γ Δ = false)
    (hpol : policyPruneN Γ (xFrameList c₁).length Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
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

theorem pendSatGo_names : ∀ {Θ Δ : XSystem S α ι} {P : Finset (Sigma α)},
    Δ ∈ pendSatGo Θ P → ∀ p ∈ xVars Δ, OldOrMinted Θ p := by
  intro Θ Δ P h
  induction Θ, P using pendSatGo.induct with
  | case1 Θ P hfp hpre =>
    rw [pendSatGo] at h
    simp only [hfp, hpre, ↓reduceIte, List.mem_singleton] at h; subst h
    exact fun p hp => Or.inl hp
  | case2 Θ P hfp hpre =>
    rw [pendSatGo] at h; simp [hfp, hpre] at h
  | case3 Θ P hfp hdrop ih =>
    rw [pendSatGo] at h; simp only [hfp, hdrop, ↓reduceIte, ↓reduceDIte] at h
    exact ih h
  | case4 Θ P hfp hdrop ih =>
    rw [pendSatGo] at h; simp only [hfp, hdrop, ↓reduceIte] at h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
    exact oldOrMinted_trans (pendStepsAt_names x.2) (ih x hx)

theorem pendSat_names {Θ Δ : XSystem S α ι} (h : Δ ∈ pendSat Θ) :
    ∀ p ∈ xVars Δ, OldOrMinted Θ p :=
  pendSatGo_names h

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
solution of `z` (`xStdStar_sound`), then of `Δ₁` (`exists_weak_of_subN`), where `prop:correction`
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
theorem exists_twin_of_mem_prunedExtras {z : XSystem S α ι} (hinv : SearchInv R₀ F z)
    {e : XItem S α ι} (he : e ∈ prunedExtras R₀ z) :
    ∃ Δ₁ : XSystem S α ι, XStdStar (renClosureInj R₀.toRules) z Δ₁ ∧ XSubN z Δ₁ ∧ e ∈ Δ₁ ∧
      ∀ p ∈ xVars Δ₁, OldOrMinted z p := by
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ, hΘ, he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z Δ₁ = true
    · simp only [hsub, ↓reduceIte] at he
      have hΘm := mem_mainSteps_of_mainSteps₄ hΘ
      obtain ⟨hrun, hres⟩ := pendSat_sound hΔ₁
      exact ⟨Δ₁, .phase (.refl z) hinv.pre (mainSteps_sound hΘm) hrun hres (.refl Δ₁),
        subNTest_iff.mp hsub, (mem_eqnsNotIn_iff.mp he).1,
        oldOrMinted_trans (mainSteps_names hΘm) (pendSat_names hΔ₁)⟩
    · simp only [hsub] at he
      exact absurd he List.not_mem_nil
  · obtain ⟨⟨c₁, it, Θ⟩, hΘ, he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    have hΘm := mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)
    obtain ⟨hrun, hres⟩ := pendSat_sound hΔ₁
    have hnames := oldOrMinted_trans (mainSteps_names hΘm) (pendSat_names hΔ₁)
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
theorem pendOk_prunedExtras_of_inv {z : XSystem S α ι} (hinv : SearchInv R₀ F z) :
    ∀ e ∈ prunedExtras R₀ z, PendOk z e := by
  intro e he
  rw [prunedExtras, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨Θ', hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    by_cases hsub : subNTest z Δ₁ = true
    · simp only [hsub, ↓reduceIte] at he
      have hwf : XSysWF Δ₁ :=
        ((hinv.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ'))).preStar
          (pendSat_sound hΔ₁).1).wf
      exact pendOk_of_pruned hwf (subNTest_iff.mp hsub) he
    · simp only [hsub] at he
      exact absurd he List.not_mem_nil
  · obtain ⟨⟨c₁, it, Θ'⟩, hΘ', he⟩ := List.mem_flatMap.mp he
    obtain ⟨Δ₁, hΔ₁, he⟩ := List.mem_flatMap.mp he
    have hwf : XSysWF Δ₁ :=
      ((hinv.ok.mainStep (mainSteps_sound (mem_mainSteps_of_context₁
        (mem_stepContext₁_of_data hΘ')))).preStar (pendSat_sound hΔ₁).1).wf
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
def discardTree (R₀ : RuleList S α) (P : XSystem S α ι) (Δ : XSystem S α ι) :
    List (XSystem S α ι × XSystem S α ι) :=
  (Δ, P ++ prunedExtras R₀ Δ) ::
    (stepDiscard Δ).attach.flatMap fun x => discardTree R₀ (P ++ prunedExtras R₀ Δ) x.1
termination_by prioMeas Δ
decreasing_by exact prioMeas_lt_of_xPrioStep (stepDiscard_sound x.2)

variable {R₀ : RuleList S α}

theorem mem_discardAll_of_mem_discardTree :
    ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
      x ∈ discardTree R₀ P Δ → x.1 ∈ discardAll Δ := by
  intro P Δ
  refine discardTree.induct R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree R₀ P Δ → x.1 ∈ discardAll Δ) ?_ P Δ
  intro P Δ ih x h
  rw [discardTree, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨y, -, h⟩
  · exact self_mem_discardAll Δ
  · exact discardAll_trans (mem_discardAll_of_step (self_mem_discardAll Δ) y.2) (ih y h)

/-- **What a node's list holds**: the inherited equations, and what the phases pruned at the node
or at a system above it on its run would have added. -/
theorem mem_of_mem_discardTree : ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree R₀ P Δ → (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras R₀ z' := by
  intro P Δ
  refine discardTree.induct R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree R₀ P Δ → (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras R₀ z') ?_ P Δ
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
      (z, (P ++ prunedExtras R₀ Δ) ++ R) ∈ discardTree R₀ P Δ := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {z : XSystem S α ι}, z ∈ discardAll Δ →
    ∀ P : XSystem S α ι, ∃ R : XSystem S α ι,
      (z, (P ++ prunedExtras R₀ Δ) ++ R) ∈ discardTree R₀ P Δ) ?_ Δ
  intro Δ ih z h P
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, hx, h⟩
  · refine ⟨[], ?_⟩
    rw [List.append_nil, discardTree]
    exact List.mem_cons_self ..
  · obtain ⟨R', hR'⟩ := ih x h (P ++ prunedExtras R₀ Δ)
    refine ⟨prunedExtras R₀ x.1 ++ R', ?_⟩
    rw [discardTree, List.mem_cons, List.mem_flatMap]
    refine Or.inr ⟨x, hx, ?_⟩
    rwa [← List.append_assoc]

/-- **And below a node, every system its `Discard` runs reach is a node**, with a list extending the
node's. -/
theorem exists_mem_discardTree_below : ∀ {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree R₀ P Δ → ∀ {z'' : XSystem S α ι}, z'' ∈ discardAll x.1 →
      ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ discardTree R₀ P Δ := by
  intro P Δ
  refine discardTree.induct R₀ (fun P Δ => ∀ {x : XSystem S α ι × XSystem S α ι},
    x ∈ discardTree R₀ P Δ → ∀ {z'' : XSystem S α ι}, z'' ∈ discardAll x.1 →
      ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ discardTree R₀ P Δ) ?_ P Δ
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
def policyTree (R₀ : RuleList S α) (k : Nat) (P : XSystem S α ι)
    (Δ : XSystem S α ι) : List (XSystem S α ι × XSystem S α ι) :=
  match policyCut k Δ with
  | some (Λ₁, jt, Λ₂) => (discardAt Λ₁ jt Λ₂).flatMap (discardTree R₀ P)
  | none => discardTree R₀ P Δ

variable {k : Nat}

theorem mem_policyAll_of_mem_policyTree {P Δ : XSystem S α ι} {x : XSystem S α ι × XSystem S α ι}
    (h : x ∈ policyTree R₀ k P Δ) : x.1 ∈ policyAll k Δ := by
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
    (h : x ∈ policyTree R₀ k P Δ) :
    (∀ e ∈ P, e ∈ x.2) ∧ (∀ e ∈ prunedExtras R₀ x.1, e ∈ x.2) ∧
      ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ policyAll k Δ, x.1 ∈ discardAll z' ∧
        e ∈ prunedExtras R₀ z' := by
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
    (P : XSystem S α ι) : ∃ R : XSystem S α ι, (z, P ++ R) ∈ policyTree R₀ k P Δ := by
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
    (h : x ∈ policyTree R₀ k P Δ) {z'' : XSystem S α ι} (hz'' : z'' ∈ discardAll x.1) :
    ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ policyTree R₀ k P Δ := by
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
  {R₀ : RuleList S α} {F : Set (Sigma α)}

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
    {x : XSystem S α ι × XSystem S α ι} (hx : x ∈ discardTree R₀ P Δ) :
    ∀ e ∈ x.2, PendOk x.1 e := by
  intro e he
  rcases (mem_of_mem_discardTree hx).2.2 e he with he | ⟨z', hz', hxz', he⟩
  · exact (hP e he).mono (xKeep_mono_of_xDiscardStar
      (discardAll_sound (mem_discardAll_of_mem_discardTree hx)))
  · exact (pendOk_prunedExtras_of_inv (hall z' hz') e he).mono
      (xKeep_mono_of_xDiscardStar (discardAll_sound hxz'))

theorem pendOk_of_mem_policyTree {k : Nat} {P Δ : XSystem S α ι}
    (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') (hP : ∀ e ∈ P, PendOk Δ e)
    {x : XSystem S α ι × XSystem S α ι} (hx : x ∈ policyTree R₀ k P Δ) :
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

/-- **What a leaf claims**, below `Γ` searched with the pending equations `P`: a derivation from `Γ`
to its system **as §4.6's count reads it** — an opening run of `Discard` and then phases of
`XSizePhase` (`GoodT`) — which passes the resolvedness test, and for each of its pending equations
its legality at the leaf and, unless it is one of `P`, where it comes from. The run is what makes
the size bound applies to a leaf, and the search has it for the same reason the satisfiability
decision does (finding 167): every phase it takes is an enumerated one. -/
def LeafGood (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ P : XSystem S α ι)
    (x : XSystem S α ι × XSystem S α ι) : Prop :=
  GoodT E R₀ hsubE Γ x.1 ∧ ∀ e ∈ x.2, PendOk x.1 e ∧ (e ∈ P ∨ PendTwin R₀ Γ x.1 e)

/-- **The leaves below `Γ`, each with its claim.** -/
abbrev Leaves (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ P : XSystem S α ι) :
    Type :=
  List {x : XSystem S α ι × XSystem S α ι // LeafGood E R₀ hsubE Γ P x}

variable {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules} {F : Set (Sigma α)}

/-- **The leaves below an end of a phase's `Discard` run, read at the phase's start**: the
derivation is prefixed by the phase and the run, and a pending equation the run's path contributed
gets its twin from the node that contributed it. -/
def Leaf.ofPhase {Γ Θ Δ : XSystem S α ι} (hok : XSysOk Γ) (hpre : XPreResolved Γ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ) (hrun : XPreStar Θ Δ)
    (hres : XPreResolved Δ) (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') {P : XSystem S α ι}
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Δ)
    (hsize : XSizePhase (renClosureInj R₀.toRules) default Γ x.1)
    (hcases : ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
      e ∈ prunedExtras R₀ z')
    (y : {w : XSystem S α ι × XSystem S α ι // LeafGood E R₀ hsubE x.1 x.2 w}) :
    {w : XSystem S α ι × XSystem S α ι // LeafGood E R₀ hsubE Γ P w} :=
  ⟨y.1, ⟨⟨by
      obtain ⟨Δ₀, hd, hrun⟩ := y.2.1.1
      exact ⟨Γ, .refl Γ, hrun.head (hsize.extend default (List.finite_toSet R₀) hok hd)⟩,
    y.2.1.2⟩, fun e he => ⟨(y.2.2 e he).1, by
    rcases (y.2.2 e he).2 with hmem | htwin
    · rcases hcases e hmem with hP | ⟨z', hz', hxz', he'⟩
      · exact Or.inl hP
      · obtain ⟨Δ₁, hzΔ, hsub, heΔ, hnames⟩ :=
          exists_twin_of_mem_prunedExtras (hall z' hz') he'
        exact Or.inr ⟨z', Δ₁, XStdStar.phase (.refl Γ) hpre hstep hrun hres (discardAll_sound hz'),
          (XStdStar.start (discardAll_sound hxz')).trans y.2.1.toGood.1, hzΔ, hsub, heΔ, hnames⟩
    · exact Or.inr (htwin.prefix (XStdStar.phase (.refl Γ) hpre hstep hrun hres
        (discardAll_sound hx)))⟩⟩⟩

/-- **And the leaves below that end, read at the phase's start**: the element-wise lifting, mapped.
The fused search of `Tool/Include.lean` applies the same lifting to the one leaf it stops at, which
is why the two agree leaf for leaf. -/
def Leaves.ofPhase {Γ Θ Δ : XSystem S α ι} (hok : XSysOk Γ) (hpre : XPreResolved Γ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ) (hrun : XPreStar Θ Δ)
    (hres : XPreResolved Δ) (hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z') {P : XSystem S α ι}
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Δ)
    (hsize : XSizePhase (renClosureInj R₀.toRules) default Γ x.1)
    (hcases : ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
      e ∈ prunedExtras R₀ z')
    (l : Leaves E R₀ hsubE x.1 x.2) : Leaves E R₀ hsubE Γ P :=
  l.map (Leaf.ofPhase hok hpre hstep hrun hres hall hx hsize hcases)

theorem Leaves.mem_ofPhase {Γ Θ Δ : XSystem S α ι} {hok : XSysOk Γ} {hpre : XPreResolved Γ}
    {hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ} {hrun : XPreStar Θ Δ}
    {hres : XPreResolved Δ} {hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z'} {P : XSystem S α ι}
    {x : XSystem S α ι × XSystem S α ι} {hx : x.1 ∈ discardAll Δ}
    {hsize : XSizePhase (renClosureInj R₀.toRules) default Γ x.1}
    {hcases : ∀ e ∈ x.2, e ∈ P ∨ ∃ z' ∈ discardAll Δ, x.1 ∈ discardAll z' ∧
      e ∈ prunedExtras R₀ z'}
    {l : Leaves E R₀ hsubE x.1 x.2} {y : XSystem S α ι × XSystem S α ι}
    (hy : ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ hsubE x.1 x.2 w}) ∈ l) :
    ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ hsubE Γ P w}) ∈
      Leaves.ofPhase hok hpre hstep hrun hres hall hx hsize hcases l := by
  obtain ⟨h, hmem⟩ := hy
  exact ⟨_, List.mem_map.mpr ⟨⟨y, h⟩, hmem, rfl⟩⟩

/-- **The leaves below an end of the opening run, read at the input.** -/
def Leaf.ofRoot {Γ₀ : XSystem S α ι} (hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z')
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Γ₀)
    (hcases : ∀ e ∈ x.2, ∃ z' ∈ discardAll Γ₀, x.1 ∈ discardAll z' ∧ e ∈ prunedExtras R₀ z')
    (y : {w : XSystem S α ι × XSystem S α ι // LeafGood E R₀ hsubE x.1 x.2 w}) :
    {w : XSystem S α ι × XSystem S α ι // LeafGood E R₀ hsubE Γ₀ [] w} :=
  ⟨y.1, ⟨⟨by
      obtain ⟨Δ₀, hd, hrun⟩ := y.2.1.1
      exact ⟨Δ₀, (discardAll_sound hx).trans hd, hrun⟩,
    y.2.1.2⟩,
    fun e he => ⟨(y.2.2 e he).1, by
      rcases (y.2.2 e he).2 with hmem | htwin
      · obtain ⟨z', hz', hxz', he'⟩ := hcases e hmem
        obtain ⟨Δ₁, hzΔ, hsub, heΔ, hnames⟩ :=
          exists_twin_of_mem_prunedExtras (hall z' hz') he'
        exact Or.inr ⟨z', Δ₁, XStdStar.start (discardAll_sound hz'),
          (XStdStar.start (discardAll_sound hxz')).trans y.2.1.toGood.1, hzΔ, hsub, heΔ, hnames⟩
      · exact Or.inr (htwin.prefix (XStdStar.start (discardAll_sound hx)))⟩⟩⟩

/-- **And the leaves below that end, read at the input**, by the same lifting. -/
def Leaves.ofRoot {Γ₀ : XSystem S α ι} (hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z')
    {x : XSystem S α ι × XSystem S α ι} (hx : x.1 ∈ discardAll Γ₀)
    (hcases : ∀ e ∈ x.2, ∃ z' ∈ discardAll Γ₀, x.1 ∈ discardAll z' ∧ e ∈ prunedExtras R₀ z')
    (l : Leaves E R₀ hsubE x.1 x.2) : Leaves E R₀ hsubE Γ₀ [] :=
  l.map (Leaf.ofRoot hall hx hcases)

theorem Leaves.mem_ofRoot {Γ₀ : XSystem S α ι} {hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z'}
    {x : XSystem S α ι × XSystem S α ι} {hx : x.1 ∈ discardAll Γ₀}
    {hcases : ∀ e ∈ x.2, ∃ z' ∈ discardAll Γ₀, x.1 ∈ discardAll z' ∧ e ∈ prunedExtras R₀ z'}
    {l : Leaves E R₀ hsubE x.1 x.2} {y : XSystem S α ι × XSystem S α ι}
    (hy : ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ hsubE x.1 x.2 w}) ∈ l) :
    ∃ h, (⟨y, h⟩ : {w // LeafGood E R₀ hsubE Γ₀ [] w}) ∈ Leaves.ofRoot hall hx hcases l := by
  obtain ⟨h, hmem⟩ := hy
  exact ⟨_, List.mem_map.mpr ⟨⟨y, h⟩, hmem, rfl⟩⟩

end LeafTypes

/-! ## Dead-branch test and seen-state cache for the fused S-equivalence search -/

section FindCache

/-- **Necessary liveness checks** preserved across `Discard` steps. -/
def aliveTest [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ : XSystem S α ι) : Bool :=
  normTest R₀ Γ && neqTest E hsubE Γ && eqTest E hsubE Γ

theorem aliveTest_of_xDiscardStep [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] {E R₀ : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    aliveTest E R₀ hsubE Δ = aliveTest E R₀ hsubE Γ := by
  cases h with
  | @mk Γ₁ Γ₂ τ M N t =>
    have hnorm : normTest R₀ (Γ₁ ++ XItem.eqn [] N M :: Γ₂) =
        normTest R₀ (Γ₁ ++ XItem.know M t :: Γ₂) := by
      simp only [normTest, List.all_append, List.all_cons]
    have hneqAll : ∀ L : XSystem S α ι, neqTest E hsubE (L ++ XItem.eqn [] N M :: Γ₂) =
        neqTest E hsubE (L ++ XItem.know M t :: Γ₂) := fun L => by
      induction L with
      | nil => rfl
      | cons it rest ih => cases it <;> simp only [List.cons_append, neqTest, ih]
    have hneq := hneqAll Γ₁
    have heq : eqTest E hsubE (Γ₁ ++ XItem.eqn [] N M :: Γ₂) =
        eqTest E hsubE (Γ₁ ++ XItem.know M t :: Γ₂) := by
      simp only [eqTest, List.all_append, List.all_cons, isEqTest, eqVarBindings,
        List.flatMap_append, List.flatMap_cons, List.nil_append]
    simp only [aliveTest, hnorm, hneq, heq]

theorem aliveTest_of_xDiscardStar [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] {E R₀ : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    aliveTest E R₀ hsubE Δ = aliveTest E R₀ hsubE Γ := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (aliveTest_of_xDiscardStep hstep).trans ih

theorem resolvedTest_eq_false_of_aliveTest_false [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] {E R₀ : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {Γ : XSystem S α ι}
    (h : aliveTest E R₀ hsubE Γ = false) : resolvedTest E R₀ hsubE Γ = false := by
  cases hres : resolvedTest E R₀ hsubE Γ with
  | false => rfl
  | true =>
    rw [resolvedTest, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hres
    obtain ⟨⟨⟨-, hnoeq⟩, hnorm⟩, hneq⟩ := hres
    have heq : eqTest E hsubE Γ = true := by simp [eqTest, hnoeq]
    rw [aliveTest, hnorm, hneq, heq] at h
    exact Bool.noConfusion h

/-- Fast bounded structural hash of a system (stays within small unboxed `Nat`). -/
def sysSigFast [Inhabited ι] (Γ : XSystem S α ι) : Nat :=
  Γ.foldl (fun h it => (h * 131 + itemSig it) % 65536) 0

/-- Bounded hash of a `(system, pending equations)` pair. -/
def pairSig [Inhabited ι] (Γ P : XSystem S α ι) : Nat :=
  (sysSigFast Γ * 31 + sysSigFast P) % 65536

/-- **Hash-bucketed seen-state cache for `findLeaf?` and `findDiscardTree?`**, storing exact
`(Γ, P)` pairs already verified to pass `test` across their entire subtree. -/
structure FindCache (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- Hash table of `(Γ, P)` states whose `findLeaf?` subtree already passed `test`. -/
  leaves : Array (List (XSystem S α ι × XSystem S α ι)) := Array.replicate 1024 []
  /-- Hash table of `(Δ, P)` states whose `findDiscardTree?` subtree already passed `test`. -/
  discs : Array (List (XSystem S α ι × XSystem S α ι)) := Array.replicate 1024 []

namespace FindCache

def empty : FindCache S α ι := ⟨Array.replicate 1024 [], Array.replicate 1024 []⟩

def MemLeaf (c : FindCache S α ι) (Γ P : XSystem S α ι) : Prop :=
  ∃ (i : Nat) (hi : i < c.leaves.size), (Γ, P) ∈ c.leaves[i]

def MemDisc (c : FindCache S α ι) (Δ P : XSystem S α ι) : Prop :=
  ∃ (i : Nat) (hi : i < c.discs.size), (Δ, P) ∈ c.discs[i]

def bucketOf [Inhabited ι] (arr : Array (List (XSystem S α ι × XSystem S α ι)))
    (Γ P : XSystem S α ι) : List (XSystem S α ι × XSystem S α ι) :=
  let n := arr.size
  if h : 0 < n then arr[pairSig Γ P % n]'(Nat.mod_lt _ h) else []

def containsLeaf [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (c : FindCache S α ι) (Γ P : XSystem S α ι) : Bool :=
  (bucketOf c.leaves Γ P).any fun p => listEqTest p.1 Γ && listEqTest p.2 P

def containsDisc [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (c : FindCache S α ι) (Δ P : XSystem S α ι) : Bool :=
  (bucketOf c.discs Δ P).any fun p => listEqTest p.1 Δ && listEqTest p.2 P

theorem memLeaf_of_containsLeaf [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Subsingleton ι] {c : FindCache S α ι} {Γ P : XSystem S α ι}
    (h : c.containsLeaf Γ P = true) : c.MemLeaf Γ P := by
  obtain ⟨⟨Γ', P'⟩, hmem, heq⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, listEqTest_iff, listEqTest_iff] at heq
  obtain ⟨rfl, rfl⟩ := heq
  unfold bucketOf at hmem
  dsimp only at hmem
  split at hmem
  · rename_i hpos
    exact ⟨pairSig Γ' P' % c.leaves.size, Nat.mod_lt _ hpos, hmem⟩
  · exact absurd hmem List.not_mem_nil

theorem memDisc_of_containsDisc [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Subsingleton ι] {c : FindCache S α ι} {Δ P : XSystem S α ι}
    (h : c.containsDisc Δ P = true) : c.MemDisc Δ P := by
  obtain ⟨⟨Δ', P'⟩, hmem, heq⟩ := List.any_eq_true.mp h
  rw [Bool.and_eq_true, listEqTest_iff, listEqTest_iff] at heq
  obtain ⟨rfl, rfl⟩ := heq
  unfold bucketOf at hmem
  dsimp only at hmem
  split at hmem
  · rename_i hpos
    exact ⟨pairSig Δ' P' % c.discs.size, Nat.mod_lt _ hpos, hmem⟩
  · exact absurd hmem List.not_mem_nil

def insertArr [Inhabited ι] (arr : Array (List (XSystem S α ι × XSystem S α ι)))
    (Γ P : XSystem S α ι) : Array (List (XSystem S α ι × XSystem S α ι)) :=
  let n := arr.size
  if h : 0 < n then
    let idx := pairSig Γ P % n
    let b := arr[idx]'(Nat.mod_lt _ h)
    arr.set idx ((Γ, P) :: b) (Nat.mod_lt _ h)
  else arr

def insertLeaf [Inhabited ι] (c : FindCache S α ι) (Γ P : XSystem S α ι) : FindCache S α ι :=
  { c with leaves := insertArr c.leaves Γ P }

def insertDisc [Inhabited ι] (c : FindCache S α ι) (Δ P : XSystem S α ι) : FindCache S α ι :=
  { c with discs := insertArr c.discs Δ P }

theorem mem_insertArr [Inhabited ι] {arr : Array (List (XSystem S α ι × XSystem S α ι))}
    {Γ P Γ' P' : XSystem S α ι}
    (h : ∃ (i : Nat) (hi : i < (insertArr arr Γ P).size), (Γ', P') ∈ (insertArr arr Γ P)[i]) :
    (∃ (i : Nat) (hi : i < arr.size), (Γ', P') ∈ arr[i]) ∨ (Γ' = Γ ∧ P' = P) := by
  unfold insertArr at h
  dsimp only at h
  split at h
  · rename_i hpos
    obtain ⟨i, hlt, hi⟩ := h
    simp only [Array.getElem_set] at hi
    split at hi
    · rcases List.mem_cons.mp hi with heq | hmem
      · exact Or.inr (Prod.mk.inj heq)
      · exact Or.inl ⟨pairSig Γ P % arr.size, Nat.mod_lt _ hpos, hmem⟩
    · exact Or.inl ⟨i, by simpa using hlt, hi⟩
  · exact Or.inl h

/-- **Soundness invariant of `FindCache`**: every cached leaf pair passes `Pass`, and every cached
discard-tree pair has all its `discardTree` descendants passing `Pass`. -/
def Ok [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
    (Pass : XSystem S α ι × XSystem S α ι → Prop) (R₀ : RuleList S α)
    (c : FindCache S α ι) : Prop :=
  (∀ Γ P, c.MemLeaf Γ P → Pass (Γ, P)) ∧
  (∀ Δ P, c.MemDisc Δ P → ∀ z ∈ discardTree R₀ P Δ, Pass z)

theorem ok_empty [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] (Pass : XSystem S α ι × XSystem S α ι → Prop) (R₀ : RuleList S α) :
    Ok Pass R₀ (empty : FindCache S α ι) := by
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_⟩
  · obtain ⟨i, _, hi⟩ := h
    simp only [empty, Array.getElem_replicate] at hi
    exact absurd hi List.not_mem_nil
  · obtain ⟨i, _, hi⟩ := h
    simp only [empty, Array.getElem_replicate] at hi
    exact absurd hi List.not_mem_nil

theorem ok_insertLeaf [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {Pass : XSystem S α ι × XSystem S α ι → Prop} {R₀ : RuleList S α}
    {c : FindCache S α ι} {Γ P : XSystem S α ι} (hc : Ok Pass R₀ c) (h : Pass (Γ, P)) :
    Ok Pass R₀ (c.insertLeaf Γ P) := by
  refine ⟨fun Γ' P' hmem => ?_, hc.2⟩
  rcases mem_insertArr hmem with hold | ⟨rfl, rfl⟩
  · exact hc.1 Γ' P' hold
  · exact h

theorem ok_insertDisc [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι]
    [Subsingleton ι] {Pass : XSystem S α ι × XSystem S α ι → Prop} {R₀ : RuleList S α}
    {c : FindCache S α ι} {Δ P : XSystem S α ι} (hc : Ok Pass R₀ c)
    (h : ∀ z ∈ discardTree R₀ P Δ, Pass z) :
    Ok Pass R₀ (c.insertDisc Δ P) := by
  refine ⟨hc.1, fun Δ' P' hmem => ?_⟩
  rcases mem_insertArr hmem with hold | ⟨rfl, rfl⟩
  · exact hc.2 Δ' P' hold
  · exact h

end FindCache

end FindCache

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules}
  {F : Set (Sigma α)}

/-- **The recursion a phase continues with**: the leaves below a system the measure is smaller at,
with the invariants and the pending equations, legal there. -/
abbrev RecL (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Type :=
  ∀ Δ' : XSystem S α ι, SearchInv R₀ F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default →
    ∀ P : XSystem S α ι, (∀ e ∈ P, PendOk Δ' e) → Leaves E R₀ hsubE Δ' P

/-- **One phase of each of the four main rules that add no environment rule**: the pre-resolution
rules to saturation, the pruning tested at the pre-resolved system, and — unless pruned — the
`Discard` run's ends explored, each with the pending equations its path accumulated. -/
def leavesFour (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E hsubE Γ) :
    Leaves E R₀ hsubE Γ P :=
  depFlatMap (mainSteps₄ R₀ Γ) fun x =>
    depFlatMap (pendSat x.1) fun y =>
      if hsub : subNTest Γ y.1 = true then []
      else
        depFlatMap (discardTree R₀ P y.1) fun z =>
          have hΘ : x.1 ∈ mainSteps R₀ Γ := mem_mainSteps_of_mainSteps₄ x.2
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := pendSat_sound y.2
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
          Leaves.ofPhase hΓ.ok hΓ.pre hstep hrun.1 hrun.2 hall hz
            (D.clos ▸ xSizePhase_of_mainSteps₄ D hΓ x.2 y.2 hz)
            (mem_of_mem_discardTree z.2).2.2 (rec z.1.1 hinv hlt z.1.2 hQ)

/-- **One `Context-1` phase**: the pruning tested at the pre-resolved system and at the cut, and —
unless pruned — the ends of the `Discard` runs respecting clause (3) explored likewise. -/
def leavesCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (rec : RecL D E hsubE Γ) :
    Leaves E R₀ hsubE Γ P :=
  depFlatMap (stepContext₁Data R₀ Γ) fun x =>
    depFlatMap (pendSat x.1.2.2) fun y =>
      if hsub : subNTest Γ y.1 = true then []
      else if hpol : policyPruneN Γ (xFrameList x.1.1).length y.1 = true then []
      else
        depFlatMap (policyTree R₀ (xFrameList x.1.1).length P y.1) fun z =>
          have hΘ : x.1.2.2 ∈ mainSteps R₀ Γ :=
            mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1.2.2 := mainSteps_sound hΘ
          have hrun : XPreStar x.1.2.2 y.1 ∧ XPreResolved y.1 := pendSat_sound y.2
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
              e ∈ prunedExtras R₀ z' := fun e he =>
            ((mem_of_mem_policyTree z.2).2.2 e he).imp id fun ⟨z', hz', hxz', he'⟩ =>
              ⟨z', mem_discardAll_of_policyAll hz', hxz', he'⟩
          Leaves.ofPhase hΓ.ok hΓ.pre hstep hrun.1 hrun.2 hall hz
            (D.clos ▸ xSizePhase_of_context₁Data D hΓ x.2 y.2 hzp) hcases
            (rec z.1.1 hinv hlt z.1.2 hQ)

/-- **The leaves below a pre-resolved system, with their pending equations**, by well-founded
recursion on §4.5's measure: a system passing the resolvedness test is a leaf, carrying the pending
equations it was reached with; otherwise the phases of the five main rules are explored, pruned
where the source subsumes their pre-resolved end, and their leaves joined. -/
def leavesFrom (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (trigger : XSystem S α ι → XSystem S α ι → Bool)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) :
    Leaves E R₀ hsubE Γ P :=
  if hres : resolvedTest E R₀ hsubE Γ = true then
    [⟨(Γ, P), ⟨⟨⟨Γ, .refl Γ, .refl Γ⟩, hres⟩, fun e he => ⟨hP e he, Or.inl he⟩⟩⟩]
  else if !aliveTest E R₀ hsubE Γ then
    []
  else if trigger Γ P &&
      !(decideSys D E hsubE Γ hΓ.ok hΓ.avoid hΓ.pre hΓ.tot hΓ.pf).isFound then
    []
  else
    leavesFour D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E hsubE trigger Δ' hΔ' Q hQ) ++
      leavesCtx₁ D Γ hΓ P hP (fun Δ' hΔ' _ Q hQ => leavesFrom D E hsubE trigger Δ' hΔ' Q hQ)
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

theorem leavesFrom_eq_nil_of_aliveTest_false {D : TermData R₀ F} {E : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {trigger : XSystem S α ι → XSystem S α ι → Bool}
    {Γ : XSystem S α ι} {hΓ : SearchInv R₀ F Γ}
    {P : XSystem S α ι} {hP : ∀ e ∈ P, PendOk Γ e}
    (hdead : aliveTest E R₀ hsubE Γ = false) :
    leavesFrom D E hsubE trigger Γ hΓ P hP = [] := by
  rw [leavesFrom]
  have hres := resolvedTest_eq_false_of_aliveTest_false hdead
  simp only [hres, Bool.false_eq_true, ↓reduceDIte, hdead, Bool.not_false, ↓reduceIte]

/-- **Every leaf below `(p.1, p.2)` passes `test`**, for any legal invariants there. -/
def AllLeavesPass (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (trigger test : XSystem S α ι → XSystem S α ι → Bool) (p : XSystem S α ι × XSystem S α ι) :
    Prop :=
  ∀ (hΓ : SearchInv R₀ F p.1) (hP : ∀ e ∈ p.2, PendOk p.1 e),
    ∀ y ∈ leavesFrom D E hsubE trigger p.1 hΓ p.2 hP, test y.1.1 y.1.2 = true

theorem allLeavesPass_of_aliveTest_false {D : TermData R₀ F} {E : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {trigger test : XSystem S α ι → XSystem S α ι → Bool}
    {Γ P : XSystem S α ι} (hdead : aliveTest E R₀ hsubE Γ = false) :
    AllLeavesPass D E hsubE trigger test (Γ, P) := by
  intro hΓ hP y hy
  rw [leavesFrom_eq_nil_of_aliveTest_false hdead] at hy
  exact absurd hy List.not_mem_nil

/-- **What the fused search's recursion returns**: the first leaf below a system the measure is
smaller at that fails the test, with its claim and updated `FindCache`. -/
abbrev RecF (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Type :=
  (XSystem S α ι → XSystem S α ι → Bool) → ∀ Δ' : XSystem S α ι, SearchInv R₀ F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default →
    ∀ P : XSystem S α ι, (∀ e ∈ P, PendOk Δ' e) → FindCache S α ι →
    Option {x // LeafGood E R₀ hsubE Δ' P x} × FindCache S α ι

/-! ## The search fused with a test, stopping at the first leaf that fails it

`leavesFrom` builds the whole space before anything looks at a leaf, which is all a *decision* needs
— every leaf has to pass — but not what a **refutation** needs, where one failing leaf ends the
question. The functions below are `leavesFrom` with the test folded in and `Option` in place of the
list, threading `FindCache` to avoid re-exploring `(Γ, P)` subtrees and `(Δ, P)` discard trees that
already passed `test`; `findLeaf?_eq_none` and `findLeaf?_eq_some` say they answer as the list does.
-/

/-- **Lazy, memoized traversal of `discardTree`, visiting `Discard` children before the current
node** (matching `Discard`'s priority so distinguishing equations created by `Discard` are tested
first), skipping `(Δ, P)` subtrees already cached in `FindCache.discs`. -/
def findDiscardTree? (R₀ : RuleList S α) (P : XSystem S α ι) (Δ : XSystem S α ι) {β : Type}
    (c : FindCache S α ι)
    (f : {x // x ∈ discardTree R₀ P Δ} → FindCache S α ι → Option β × FindCache S α ι) :
    Option β × FindCache S α ι :=
  if c.containsDisc Δ P then (none, c)
  else
    let P' := P ++ prunedExtras R₀ Δ
    match depFindSomeS? (stepDiscard Δ) c (fun y c₁ =>
      findDiscardTree? R₀ P' y.1 c₁ fun z c₂ =>
        f ⟨z.1, by
          rw [discardTree, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨⟨y.1, y.2⟩, List.mem_attach _ _, z.2⟩⟩ c₂) with
    | (some r, c₁) => (some r, c₁)
    | (none, c₁) =>
      match f ⟨(Δ, P'), by rw [discardTree]; exact List.mem_cons_self ..⟩ c₁ with
      | (some r, c₂) => (some r, c₂)
      | (none, c₂) => (none, c₂.insertDisc Δ P)
termination_by prioMeas Δ
decreasing_by exact prioMeas_lt_of_xPrioStep (stepDiscard_sound y.2)

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem findDiscardTree?_spec {R₀ : RuleList S α}
    {Pass : XSystem S α ι × XSystem S α ι → Prop} :
    ∀ {P Δ : XSystem S α ι} {β : Type} {c : FindCache S α ι}
      {f : {x // x ∈ discardTree R₀ P Δ} → FindCache S α ι → Option β × FindCache S α ι},
      FindCache.Ok Pass R₀ c →
      (∀ (x : {x // x ∈ discardTree R₀ P Δ}) (c' : FindCache S α ι),
        FindCache.Ok Pass R₀ c' →
          FindCache.Ok Pass R₀ (f x c').2 ∧ ((f x c').1 = none → Pass x.1)) →
      FindCache.Ok Pass R₀ (findDiscardTree? R₀ P Δ c f).2 ∧
      ((findDiscardTree? R₀ P Δ c f).1 = none → ∀ x ∈ discardTree R₀ P Δ, Pass x) := by
  intro P Δ
  refine discardTree.induct R₀ (fun P Δ => ∀ {β : Type} {c : FindCache S α ι}
    {f : {x // x ∈ discardTree R₀ P Δ} → FindCache S α ι → Option β × FindCache S α ι},
    FindCache.Ok Pass R₀ c →
    (∀ (x : {x // x ∈ discardTree R₀ P Δ}) (c' : FindCache S α ι),
      FindCache.Ok Pass R₀ c' →
        FindCache.Ok Pass R₀ (f x c').2 ∧ ((f x c').1 = none → Pass x.1)) →
    FindCache.Ok Pass R₀ (findDiscardTree? R₀ P Δ c f).2 ∧
    ((findDiscardTree? R₀ P Δ c f).1 = none → ∀ x ∈ discardTree R₀ P Δ, Pass x)) ?_ P Δ
  intro P Δ ih β c f hc hf
  rw [findDiscardTree?]
  split
  · rename_i hhit
    exact ⟨hc, fun _ => hc.2 Δ P (FindCache.memDisc_of_containsDisc hhit)⟩
  · dsimp only
    have hch : FindCache.Ok Pass R₀ (depFindSomeS? (stepDiscard Δ) c (fun y c₁ =>
        findDiscardTree? R₀ (P ++ prunedExtras R₀ Δ) y.1 c₁ fun z c₂ =>
          f ⟨z.1, by
            rw [discardTree, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨⟨y.1, y.2⟩, List.mem_attach _ _, z.2⟩⟩ c₂)).2 ∧
      ((depFindSomeS? (stepDiscard Δ) c (fun y c₁ =>
        findDiscardTree? R₀ (P ++ prunedExtras R₀ Δ) y.1 c₁ fun z c₂ =>
          f ⟨z.1, by
            rw [discardTree, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨⟨y.1, y.2⟩, List.mem_attach _ _, z.2⟩⟩ c₂)).1 = none →
        ∀ y ∈ stepDiscard Δ, ∀ x ∈ discardTree R₀ (P ++ prunedExtras R₀ Δ) y, Pass x) :=
      depFindSomeS?_spec hc fun y c₁ hc₁ => ih y hc₁ fun z c₂ hc₂ => hf ⟨z.1, _⟩ c₂ hc₂
    cases hres1 : depFindSomeS? (stepDiscard Δ) c (fun y c₁ =>
      findDiscardTree? R₀ (P ++ prunedExtras R₀ Δ) y.1 c₁ fun z c₂ =>
        f ⟨z.1, by
          rw [discardTree, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨⟨y.1, y.2⟩, List.mem_attach _ _, z.2⟩⟩ c₂) with
    | mk o1 c₁ =>
      rw [hres1] at hch
      cases o1 with
      | some r => exact ⟨hch.1, fun h => nomatch h⟩
      | none =>
        dsimp only
        have hchPass : ∀ y ∈ stepDiscard Δ,
            ∀ x ∈ discardTree R₀ (P ++ prunedExtras R₀ Δ) y, Pass x := hch.2 rfl
        have hself := hf ⟨(Δ, P ++ prunedExtras R₀ Δ),
          by rw [discardTree]; exact List.mem_cons_self ..⟩ c₁ hch.1
        cases hres2 : f ⟨(Δ, P ++ prunedExtras R₀ Δ),
            by rw [discardTree]; exact List.mem_cons_self ..⟩ c₁ with
        | mk o2 c₂ =>
          rw [hres2] at hself
          cases o2 with
          | some r => exact ⟨hself.1, fun h => nomatch h⟩
          | none =>
            dsimp only
            have hAll : ∀ x ∈ discardTree R₀ P Δ, Pass x := by
              intro x hx
              rw [discardTree, List.mem_cons, List.mem_flatMap] at hx
              rcases hx with rfl | ⟨y, _, hzy⟩
              · exact hself.2 rfl
              · exact hchPass y.1 y.2 x hzy
            exact ⟨FindCache.ok_insertDisc hself.1 hAll, fun _ => hAll⟩

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem exists_of_findDiscardTree?_eq_some {R₀ : RuleList S α} :
    ∀ {P Δ : XSystem S α ι} {β : Type} {c : FindCache S α ι}
      {f : {x // x ∈ discardTree R₀ P Δ} → FindCache S α ι → Option β × FindCache S α ι} {b : β},
      (findDiscardTree? R₀ P Δ c f).1 = some b →
        ∃ (x : XSystem S α ι × XSystem S α ι) (hx : x ∈ discardTree R₀ P Δ)
          (c' : FindCache S α ι), (f ⟨x, hx⟩ c').1 = some b := by
  intro P Δ
  refine discardTree.induct R₀ (fun P Δ => ∀ {β : Type} {c : FindCache S α ι}
    {f : {x // x ∈ discardTree R₀ P Δ} → FindCache S α ι → Option β × FindCache S α ι} {b : β},
    (findDiscardTree? R₀ P Δ c f).1 = some b →
      ∃ (x : XSystem S α ι × XSystem S α ι) (hx : x ∈ discardTree R₀ P Δ)
        (c' : FindCache S α ι), (f ⟨x, hx⟩ c').1 = some b) ?_ P Δ
  intro P Δ ih β c f b h
  rw [findDiscardTree?] at h
  split at h
  · exact nomatch h
  · dsimp only at h
    cases hres1 : depFindSomeS? (stepDiscard Δ) c (fun y c₁ =>
      findDiscardTree? R₀ (P ++ prunedExtras R₀ Δ) y.1 c₁ fun z c₂ =>
        f ⟨z.1, by
          rw [discardTree, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨⟨y.1, y.2⟩, List.mem_attach _ _, z.2⟩⟩ c₂) with
    | mk o1 c₁ =>
      rw [hres1] at h
      cases o1 with
      | some r =>
        dsimp only at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨y, hy, c', hyr⟩ := exists_of_depFindSomeS?_eq_some (by rw [hres1])
        obtain ⟨x, hx, c'', hfx⟩ := ih ⟨y, hy⟩ hyr
        exact ⟨x, by
          rw [discardTree, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨⟨y, hy⟩, List.mem_attach _ _, hx⟩, c'', hfx⟩
      | none =>
        dsimp only at h
        cases hres2 : f ⟨(Δ, P ++ prunedExtras R₀ Δ),
            by rw [discardTree]; exact List.mem_cons_self ..⟩ c₁ with
        | mk o2 c₂ =>
          rw [hres2] at h
          cases o2 with
          | some r =>
            dsimp only at h
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨(Δ, P ++ prunedExtras R₀ Δ),
              by rw [discardTree]; exact List.mem_cons_self .., c₁, by rw [hres2]⟩
          | none => exact nomatch h

/-- **Lazy, memoized traversal of `policyTree`**, delegating to `findDiscardTree?`. -/
def findPolicyTree? (R₀ : RuleList S α) (k : Nat) (P : XSystem S α ι) (Δ : XSystem S α ι)
    {β : Type} (c : FindCache S α ι)
    (f : {x // x ∈ policyTree R₀ k P Δ} → FindCache S α ι → Option β × FindCache S α ι) :
    Option β × FindCache S α ι :=
  match hpc : policyCut k Δ with
  | some (Λ₁, jt, Λ₂) =>
    depFindSomeS? (discardAt Λ₁ jt Λ₂) c fun y c₁ =>
      findDiscardTree? R₀ P y.1 c₁ fun z c₂ =>
        f ⟨z.1, by
          unfold policyTree
          rw [hpc]
          exact List.mem_flatMap.mpr ⟨y.1, y.2, z.2⟩⟩ c₂
  | none =>
    findDiscardTree? R₀ P Δ c fun z c₁ =>
      f ⟨z.1, by unfold policyTree; rw [hpc]; exact z.2⟩ c₁

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem findPolicyTree?_spec {R₀ : RuleList S α}
    {Pass : XSystem S α ι × XSystem S α ι → Prop}
    {k : Nat} {P Δ : XSystem S α ι} {β : Type} {c : FindCache S α ι}
    {f : {x // x ∈ policyTree R₀ k P Δ} → FindCache S α ι → Option β × FindCache S α ι}
    (hc : FindCache.Ok Pass R₀ c)
    (hf : ∀ (x : {x // x ∈ policyTree R₀ k P Δ}) (c' : FindCache S α ι),
      FindCache.Ok Pass R₀ c' →
        FindCache.Ok Pass R₀ (f x c').2 ∧ ((f x c').1 = none → Pass x.1)) :
    FindCache.Ok Pass R₀ (findPolicyTree? R₀ k P Δ c f).2 ∧
    ((findPolicyTree? R₀ k P Δ c f).1 = none → ∀ x ∈ policyTree R₀ k P Δ, Pass x) := by
  unfold findPolicyTree?
  split
  case h_1 Λ₁ jt Λ₂ hpc =>
    have h : FindCache.Ok Pass R₀ (depFindSomeS? (discardAt Λ₁ jt Λ₂) c fun y c₁ =>
        findDiscardTree? R₀ P y.1 c₁ fun z c₂ =>
          f ⟨z.1, by
            unfold policyTree; rw [hpc]
            exact List.mem_flatMap.mpr ⟨y.1, y.2, z.2⟩⟩ c₂).2 ∧
      ((depFindSomeS? (discardAt Λ₁ jt Λ₂) c fun y c₁ =>
        findDiscardTree? R₀ P y.1 c₁ fun z c₂ =>
          f ⟨z.1, by
            unfold policyTree; rw [hpc]
            exact List.mem_flatMap.mpr ⟨y.1, y.2, z.2⟩⟩ c₂).1 = none →
        ∀ y ∈ discardAt Λ₁ jt Λ₂, ∀ x ∈ discardTree R₀ P y, Pass x) :=
      depFindSomeS?_spec hc fun y c₁ hc₁ =>
        findDiscardTree?_spec hc₁ fun z c₂ hc₂ => hf ⟨z.1, _⟩ c₂ hc₂
    refine ⟨h.1, fun hn x hx => ?_⟩
    unfold policyTree at hx
    rw [hpc] at hx
    obtain ⟨Δ₂, hΔ₂, hz⟩ := List.mem_flatMap.mp hx
    exact h.2 hn Δ₂ hΔ₂ x hz
  case h_2 hpc =>
    have h : FindCache.Ok Pass R₀ (findDiscardTree? R₀ P Δ c fun z c₁ =>
        f ⟨z.1, by unfold policyTree; rw [hpc]; exact z.2⟩ c₁).2 ∧
      ((findDiscardTree? R₀ P Δ c fun z c₁ =>
        f ⟨z.1, by unfold policyTree; rw [hpc]; exact z.2⟩ c₁).1 = none →
        ∀ x ∈ discardTree R₀ P Δ, Pass x) :=
      findDiscardTree?_spec hc fun z c₁ hc₁ => hf ⟨z.1, _⟩ c₁ hc₁
    refine ⟨h.1, fun hn x hx => ?_⟩
    unfold policyTree at hx
    rw [hpc] at hx
    exact h.2 hn x hx

omit [∀ τ : S.Srt, Infinite (α τ)] in
theorem exists_of_findPolicyTree?_eq_some {R₀ : RuleList S α} {k : Nat} {P Δ : XSystem S α ι}
    {β : Type} {c : FindCache S α ι}
    {f : {x // x ∈ policyTree R₀ k P Δ} → FindCache S α ι → Option β × FindCache S α ι} {b : β}
    (h : (findPolicyTree? R₀ k P Δ c f).1 = some b) :
    ∃ (x : XSystem S α ι × XSystem S α ι) (hx : x ∈ policyTree R₀ k P Δ)
      (c' : FindCache S α ι), (f ⟨x, hx⟩ c').1 = some b := by
  unfold findPolicyTree? at h
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    obtain ⟨Δ₂, hΔ₂, c₁, h⟩ := exists_of_depFindSomeS?_eq_some h
    obtain ⟨x, hx, c₂, hfx⟩ := exists_of_findDiscardTree?_eq_some h
    exact ⟨x, by unfold policyTree; rw [hpc]; exact List.mem_flatMap.mpr ⟨Δ₂, hΔ₂, hx⟩, c₂, hfx⟩
  case h_2 hpc =>
    obtain ⟨x, hx, c₁, hfx⟩ := exists_of_findDiscardTree?_eq_some h
    exact ⟨x, by unfold policyTree; rw [hpc]; exact hx, c₁, hfx⟩

def findSteps4? (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e)
    (steps : List (XSystem S α ι)) (hsteps : ∀ Θ ∈ steps, Θ ∈ mainSteps₄ R₀ Γ)
    (test : XSystem S α ι → XSystem S α ι → Bool) (rec : RecF D E hsubE Γ)
    (c : FindCache S α ι) :
    Option {x // LeafGood E R₀ hsubE Γ P x} × FindCache S α ι :=
  depFindSomeS? steps c fun x c₁ =>
    have hx4 : x.1 ∈ mainSteps₄ R₀ Γ := hsteps x.1 x.2
    depFindSomeS? (pendSat x.1) c₁ fun y c₂ =>
      if hsub : subNTest Γ y.1 = true then (none, c₂)
      else if !aliveTest E R₀ hsubE y.1 then (none, c₂)
      else
        findDiscardTree? R₀ P y.1 c₂ fun z c₃ =>
          have hΘ : x.1 ∈ mainSteps R₀ Γ := mem_mainSteps_of_mainSteps₄ hx4
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := pendSat_sound y.2
          have hz : z.1.1 ∈ discardAll y.1 := mem_discardAll_of_mem_discardTree z.2
          have hall : ∀ z' ∈ discardAll y.1, SearchInv R₀ F z' := fun _ hz' =>
            hΓ.phase D hΘ y.2 hz'
          have hinv : SearchInv R₀ F z.1.1 := hall _ hz
          have hlt : measT D.R D.Z D.Cst z.1.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄N D hΓ hx4 (xKnowSize_le_of_mem_mainSteps₄ hx4) y.2 hz
              (Bool.eq_false_iff.mpr hsub)
          have hkeep : xKeep Γ ⊆ xKeep y.1 :=
            (xKeep_mono_of_xMainStep hstep).trans (xKeep_mono_of_xPreStar hrun.1)
          have hQ : ∀ e ∈ z.1.2, PendOk z.1.1 e :=
            pendOk_of_mem_discardTree hall (fun e he => (hP e he).mono hkeep) z.2
          let r := rec test z.1.1 hinv hlt z.1.2 hQ c₃
          (r.1.map (Leaf.ofPhase hΓ.ok hΓ.pre hstep hrun.1 hrun.2 hall hz
            (D.clos ▸ xSizePhase_of_mainSteps₄ D hΓ hx4 y.2 hz)
            (mem_of_mem_discardTree z.2).2.2), r.2)

def findFour? (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e)
    (test : XSystem S α ι → XSystem S α ι → Bool) (rec : RecF D E hsubE Γ)
    (c : FindCache S α ι) :
    Option {x // LeafGood E R₀ hsubE Γ P x} × FindCache S α ι :=
  findSteps4? D Γ hΓ P hP (mainSteps₄ R₀ Γ) (fun _ h => h) test rec c

/-- **One `Context-1` phase**, fused, lazy, and memoized over `policyTree`. -/
def findCtx₁? (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e)
    (test : XSystem S α ι → XSystem S α ι → Bool) (rec : RecF D E hsubE Γ)
    (c : FindCache S α ι) :
    Option {x // LeafGood E R₀ hsubE Γ P x} × FindCache S α ι :=
  depFindSomeS? (stepContext₁Data R₀ Γ) c fun x c₁ =>
    depFindSomeS? (pendSat x.1.2.2) c₁ fun y c₂ =>
      if hsub : subNTest Γ y.1 = true then (none, c₂)
      else if hpol : policyPruneN Γ (xFrameList x.1.1).length y.1 = true then (none, c₂)
      else if !aliveTest E R₀ hsubE y.1 then (none, c₂)
      else
        findPolicyTree? R₀ (xFrameList x.1.1).length P y.1 c₂ fun z c₃ =>
          have hΘ : x.1.2.2 ∈ mainSteps R₀ Γ :=
            mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1.2.2 := mainSteps_sound hΘ
          have hrun : XPreStar x.1.2.2 y.1 ∧ XPreResolved y.1 := pendSat_sound y.2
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
              e ∈ prunedExtras R₀ z' := fun e he =>
            ((mem_of_mem_policyTree z.2).2.2 e he).imp id fun ⟨z', hz', hxz', he'⟩ =>
              ⟨z', mem_discardAll_of_policyAll hz', hxz', he'⟩
          let r := rec test z.1.1 hinv hlt z.1.2 hQ c₃
          (r.1.map (Leaf.ofPhase hΓ.ok hΓ.pre hstep hrun.1 hrun.2 hall hz
            (D.clos ▸ xSizePhase_of_context₁Data D hΓ x.2 y.2 hzp) hcases), r.2)

/-- **The first leaf below a pre-resolved system failing the test**, by the same recursion on
§4.5's measure as `leavesFrom`, threading `FindCache`. Searches `Constrain`/`Narrowing` first, then
`Context-1`, and finally `Relate`/`Context-2` so decryption/refutation witnesses are found before
expanding the equation-saturation subtrees. -/
def findLeaf? (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (trigger test : XSystem S α ι → XSystem S α ι → Bool)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (P : XSystem S α ι) (hP : ∀ e ∈ P, PendOk Γ e) (c : FindCache S α ι) :
    Option {x // LeafGood E R₀ hsubE Γ P x} × FindCache S α ι :=
  if hres : resolvedTest E R₀ hsubE Γ = true then
    if c.containsLeaf Γ P then (none, c)
    else if test Γ P then (none, c.insertLeaf Γ P)
    else (some ⟨(Γ, P), ⟨⟨⟨Γ, .refl Γ, .refl Γ⟩, hres⟩, fun e he => ⟨hP e he, Or.inl he⟩⟩⟩, c)
  else if !aliveTest E R₀ hsubE Γ then
    (none, c)
  else if c.containsLeaf Γ P then
    (none, c)
  else
    let early : Option (Option {x // LeafGood E R₀ hsubE Γ P x} × FindCache S α ι) :=
      if trigger Γ P then
        match hv : decideSys D E hsubE Γ hΓ.ok hΓ.avoid hΓ.pre hΓ.tot hΓ.pf with
        | .unsat => some (none, c.insertLeaf Γ P)
        | .found Λ =>
          if test Λ P then none
          else
            have hgood : GoodT E R₀ hsubE Γ Λ :=
              decideSys_foundT D E hΓ.ok hΓ.avoid hΓ.pre hΓ.tot hΓ.pf hv
            have hkeep : xKeep Γ ⊆ xKeep Λ := xKeep_mono_of_xStdStar hgood.toGood.1
            some (some ⟨(Λ, P), ⟨hgood, fun e he => ⟨(hP e he).mono hkeep, Or.inl he⟩⟩⟩, c)
      else none
    match early with
    | some ans => ans
    | none =>
      let go : RecF D E hsubE Γ := fun t Δ' hΔ' _ Q hQ c' =>
        findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c'
      let res :=
        match findSteps4? D Γ hΓ P hP (mainStepsSat R₀ Γ)
            (fun _ h => mem_mainSteps₄_of_mainStepsSat h) test go c with
        | (some r, c₁) => (some r, c₁)
        | (none, c₁) =>
          match findCtx₁? D Γ hΓ P hP test go c₁ with
          | (some r, c₂) => (some r, c₂)
          | (none, c₂) =>
            findSteps4? D Γ hΓ P hP (stepRelate Γ ++ stepContext₂ R₀ Γ)
              (fun _ h => by
                rcases List.mem_append.mp h with h | h
                · exact mem_mainSteps₄_of_relate h
                · exact mem_mainSteps₄_of_context₂ h) test go c₂
      match res with
      | (some r, c') => (some r, c')
      | (none, c') => (none, c'.insertLeaf Γ P)
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

theorem findSteps4?_spec {D : TermData R₀ F} {Γ : XSystem S α ι} {hΓ : SearchInv R₀ F Γ}
    {P : XSystem S α ι} {hP : ∀ e ∈ P, PendOk Γ e}
    {steps : List (XSystem S α ι)} {hsteps : ∀ Θ ∈ steps, Θ ∈ mainSteps₄ R₀ Γ}
    {trigger test : XSystem S α ι → XSystem S α ι → Bool}
    {recF : RecF D E hsubE Γ} {c : FindCache S α ι}
    (hc : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c)
    (hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
      (hlt : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
      (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι),
      FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c' →
        FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
          (recF test Δ' hΔ' hlt Q hQ c').2 ∧
        ((recF test Δ' hΔ' hlt Q hQ c').1 = none →
          AllLeavesPass D E hsubE trigger test (Δ', Q))) :
    FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
      (findSteps4? D Γ hΓ P hP steps hsteps test recF c).2 ∧
    ((findSteps4? D Γ hΓ P hP steps hsteps test recF c).1 = none →
      ∀ x ∈ steps, ∀ u ∈ pendSat x, subNTest Γ u = false →
        ∀ z ∈ discardTree R₀ P u, AllLeavesPass D E hsubE trigger test z) := by
  unfold findSteps4?
  refine depFindSomeS?_spec (P := FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀)
    (Q := fun x => ∀ u ∈ pendSat x, subNTest Γ u = false →
      ∀ z ∈ discardTree R₀ P u, AllLeavesPass D E hsubE trigger test z) hc fun x c₁ hc₁ => ?_
  refine depFindSomeS?_spec (P := FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀)
    (Q := fun u => subNTest Γ u = false →
      ∀ z ∈ discardTree R₀ P u, AllLeavesPass D E hsubE trigger test z) hc₁ fun y c₂ hc₂ => ?_
  split
  · rename_i hsub
    exact ⟨hc₂, fun _ hsubF => absurd hsub (by rw [hsubF]; simp)⟩
  · split
    · rename_i hdead
      have hdeadF : aliveTest E R₀ hsubE y.1 = false := by simpa using hdead
      refine ⟨hc₂, fun _ _ z hz => allLeavesPass_of_aliveTest_false ?_⟩
      rw [aliveTest_of_xDiscardStar (discardAll_sound (mem_discardAll_of_mem_discardTree hz))]
      exact hdeadF
    · refine (fun hdt => ⟨hdt.1, fun hn _ => hdt.2 hn⟩)
        (findDiscardTree?_spec (Pass := AllLeavesPass D E hsubE trigger test) hc₂
          fun z c₃ hc₃ => ?_)
      refine (fun hr => ⟨hr.1, fun hn => hr.2 (Option.map_eq_none_iff.mp hn)⟩)
        (hrec z.1.1 _ _ z.1.2 _ c₃ hc₃)

/-- **And a `Context-1` phase likewise.** -/
theorem findCtx₁?_spec {D : TermData R₀ F} {Γ : XSystem S α ι} {hΓ : SearchInv R₀ F Γ}
    {P : XSystem S α ι} {hP : ∀ e ∈ P, PendOk Γ e}
    {trigger test : XSystem S α ι → XSystem S α ι → Bool}
    {recF : RecF D E hsubE Γ} {c : FindCache S α ι}
    (hc : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c)
    (hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
      (hlt : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
      (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι),
      FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c' →
        FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
          (recF test Δ' hΔ' hlt Q hQ c').2 ∧
        ((recF test Δ' hΔ' hlt Q hQ c').1 = none →
          AllLeavesPass D E hsubE trigger test (Δ', Q))) :
    FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
      (findCtx₁? D Γ hΓ P hP test recF c).2 ∧
    ((findCtx₁? D Γ hΓ P hP test recF c).1 = none →
      ∀ y ∈ leavesCtx₁ D Γ hΓ P hP
        (fun Δ' hΔ' _ Q hQ => leavesFrom D E hsubE trigger Δ' hΔ' Q hQ),
        test y.1.1 y.1.2 = true) := by
  have hmain : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
      (findCtx₁? D Γ hΓ P hP test recF c).2 ∧
    ((findCtx₁? D Γ hΓ P hP test recF c).1 = none →
      ∀ x ∈ stepContext₁Data R₀ Γ, ∀ u ∈ pendSat x.2.2, subNTest Γ u = false →
        policyPruneN Γ (xFrameList x.1).length u = false →
        ∀ z ∈ policyTree R₀ (xFrameList x.1).length P u,
          AllLeavesPass D E hsubE trigger test z) := by
    unfold findCtx₁?
    refine depFindSomeS?_spec (P := FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀)
      (Q := fun (x : XSystem S α ι × XItem S α ι × XSystem S α ι) =>
        ∀ u ∈ pendSat x.2.2, subNTest Γ u = false →
          policyPruneN Γ (xFrameList x.1).length u = false →
          ∀ z ∈ policyTree R₀ (xFrameList x.1).length P u,
            AllLeavesPass D E hsubE trigger test z)
      hc fun x c₁ hc₁ => ?_
    refine depFindSomeS?_spec (P := FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀)
      (Q := fun u => subNTest Γ u = false →
        policyPruneN Γ (xFrameList x.1.1).length u = false →
        ∀ z ∈ policyTree R₀ (xFrameList x.1.1).length P u,
          AllLeavesPass D E hsubE trigger test z)
      hc₁ fun y c₂ hc₂ => ?_
    split
    · rename_i hsub
      exact ⟨hc₂, fun _ hsubF => absurd hsub (by rw [hsubF]; simp)⟩
    · split
      · rename_i hpol
        exact ⟨hc₂, fun _ _ hpolF => absurd hpol (by rw [hpolF]; simp)⟩
      · split
        · rename_i hdead
          have hdeadF : aliveTest E R₀ hsubE y.1 = false := by simpa using hdead
          refine ⟨hc₂, fun _ _ _ z hz => allLeavesPass_of_aliveTest_false ?_⟩
          rw [aliveTest_of_xDiscardStar (discardAll_sound
            (mem_discardAll_of_policyAll (mem_policyAll_of_mem_policyTree hz)))]
          exact hdeadF
        · refine (fun hpt => ⟨hpt.1, fun hn _ _ => hpt.2 hn⟩)
            (findPolicyTree?_spec (Pass := AllLeavesPass D E hsubE trigger test) hc₂
              fun z c₃ hc₃ => ?_)
          refine (fun hr => ⟨hr.1, fun hn => hr.2 (Option.map_eq_none_iff.mp hn)⟩)
            (hrec z.1.1 _ _ z.1.2 _ c₃ hc₃)
  refine ⟨hmain.1, fun hn y hy => ?_⟩
  rw [leavesCtx₁] at hy
  obtain ⟨x, hx, hy⟩ := mem_of_depFlatMap hy
  obtain ⟨u, hu, hy⟩ := mem_of_depFlatMap hy
  split at hy
  · exact absurd hy (by simp)
  · rename_i hsub
    split at hy
    · exact absurd hy (by simp)
    · rename_i hpol
      obtain ⟨z, hz, hy⟩ := mem_of_depFlatMap hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact hmain.2 hn x hx u hu (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol)
        z hz _ _ w hw

/-- **The fused search preserves `FindCache.Ok`, and answers `none` only when every leaf
passes.** -/
theorem findLeaf?_spec (D : TermData R₀ F) (E : RuleList S α)
    (hsubE : SubtermProperty E.toRules) (trigger test : XSystem S α ι → XSystem S α ι → Bool)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι)
    (hP : ∀ e ∈ P, PendOk Γ e) (c : FindCache S α ι)
    (hc : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c) :
    FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
      (findLeaf? D E hsubE trigger test Γ hΓ P hP c).2 ∧
    ((findLeaf? D E hsubE trigger test Γ hΓ P hP c).1 = none →
      AllLeavesPass D E hsubE trigger test (Γ, P)) := by
  rw [findLeaf?]
  split
  · rename_i hres
    split
    · rename_i hhit
      exact ⟨hc, fun _ => hc.1 Γ P (FindCache.memLeaf_of_containsLeaf hhit)⟩
    · split
      · rename_i htest
        have hpass : AllLeavesPass D E hsubE trigger test (Γ, P) := by
          intro hΓ' hP' y hy
          rw [leavesFrom] at hy
          simp only [hres, ↓reduceDIte, List.mem_singleton] at hy
          subst hy
          exact htest
        exact ⟨FindCache.ok_insertLeaf hc hpass, fun _ => hpass⟩
      · exact ⟨hc, fun h => nomatch h⟩
  · rename_i hres
    split
    · rename_i hdead
      have hdeadF : aliveTest E R₀ hsubE Γ = false := by simpa using hdead
      exact ⟨hc, fun _ => allLeavesPass_of_aliveTest_false hdeadF⟩
    · rename_i hdead
      split
      · rename_i hhit
        exact ⟨hc, fun _ => hc.1 Γ P (FindCache.memLeaf_of_containsLeaf hhit)⟩
      · dsimp only
        have hmain : ∀ (ht : (trigger Γ P &&
            !(decideSys D E hsubE Γ hΓ.ok hΓ.avoid hΓ.pre hΓ.tot hΓ.pf).isFound) = false),
            let go : RecF D E hsubE Γ := fun t Δ' hΔ' _ Q hQ c' =>
              findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c'
            let res :=
              match findSteps4? D Γ hΓ P hP (mainStepsSat R₀ Γ)
                  (fun _ h => mem_mainSteps₄_of_mainStepsSat h) test go c with
              | (some r, c₁) => (some r, c₁)
              | (none, c₁) =>
                match findCtx₁? D Γ hΓ P hP test go c₁ with
                | (some r, c₂) => (some r, c₂)
                | (none, c₂) =>
                  findSteps4? D Γ hΓ P hP (stepRelate Γ ++ stepContext₂ R₀ Γ)
                    (fun _ h => by
                      rcases List.mem_append.mp h with h | h
                      · exact mem_mainSteps₄_of_relate h
                      · exact mem_mainSteps₄_of_context₂ h) test go c₂
            let out :=
              match res with
              | (some r, c') => (some r, c')
              | (none, c') => (none, c'.insertLeaf Γ P)
            FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ out.2 ∧
            (out.1 = none → AllLeavesPass D E hsubE trigger test (Γ, P)) := by
          intro ht
          dsimp only
          have hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
              (_ : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
              (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι),
              FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c' →
                FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
                  (findLeaf? D E hsubE trigger test Δ' hΔ' Q hQ c').2 ∧
                ((findLeaf? D E hsubE trigger test Δ' hΔ' Q hQ c').1 = none →
                  AllLeavesPass D E hsubE trigger test (Δ', Q)) :=
            fun Δ' hΔ' _ Q hQ c' hc' =>
              findLeaf?_spec D E hsubE trigger test Δ' hΔ' Q hQ c' hc'
          have hs1 := findSteps4?_spec (D := D) (Γ := Γ) (hΓ := hΓ) (P := P) (hP := hP)
            (steps := mainStepsSat R₀ Γ) (hsteps := fun _ h => mem_mainSteps₄_of_mainStepsSat h)
            (trigger := trigger) (test := test)
            (recF := fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c')
            hc hrec
          cases h1 : findSteps4? D Γ hΓ P hP (mainStepsSat R₀ Γ)
              (fun _ h => mem_mainSteps₄_of_mainStepsSat h) test
              (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c with
          | mk o1 c₁ =>
            rw [h1] at hs1
            cases o1 with
            | some r => exact ⟨hs1.1, fun h => nomatch h⟩
            | none =>
              dsimp only
              have hs2 := findCtx₁?_spec (D := D) (Γ := Γ) (hΓ := hΓ) (P := P) (hP := hP)
                (trigger := trigger) (test := test)
                (recF := fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c')
                hs1.1 hrec
              cases h2 : findCtx₁? D Γ hΓ P hP test
                  (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₁ with
              | mk o2 c₂ =>
                rw [h2] at hs2
                cases o2 with
                | some r => exact ⟨hs2.1, fun h => nomatch h⟩
                | none =>
                  dsimp only
                  have hs3 := findSteps4?_spec (D := D) (Γ := Γ) (hΓ := hΓ) (P := P) (hP := hP)
                    (steps := stepRelate Γ ++ stepContext₂ R₀ Γ)
                    (hsteps := fun _ h => by
                      rcases List.mem_append.mp h with h | h
                      · exact mem_mainSteps₄_of_relate h
                      · exact mem_mainSteps₄_of_context₂ h)
                    (trigger := trigger) (test := test)
                    (recF := fun t Δ' hΔ' _ Q hQ c' =>
                      findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c')
                    hs2.1 hrec
                  cases h3 : findSteps4? D Γ hΓ P hP (stepRelate Γ ++ stepContext₂ R₀ Γ)
                      (fun _ h => by
                        rcases List.mem_append.mp h with h | h
                        · exact mem_mainSteps₄_of_relate h
                        · exact mem_mainSteps₄_of_context₂ h) test
                      (fun t Δ' hΔ' _ Q hQ c' =>
                        findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₂ with
                  | mk o3 c₃ =>
                    rw [h3] at hs3
                    cases o3 with
                    | some r => exact ⟨hs3.1, fun h => nomatch h⟩
                    | none =>
                      dsimp only
                      have hpass : AllLeavesPass D E hsubE trigger test (Γ, P) := by
                        intro hΓ' hP' y hy
                        rw [leavesFrom] at hy
                        split at hy
                        · exact absurd ‹_› hres
                        · simp only [ht, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hy
                          rcases hy with hy | hy
                          · rw [leavesFour] at hy
                            obtain ⟨x, hx, hy⟩ := mem_of_depFlatMap hy
                            obtain ⟨u, hu, hy⟩ := mem_of_depFlatMap hy
                            split at hy
                            · exact absurd hy (by simp)
                            · rename_i hsub
                              obtain ⟨z, hz, hy⟩ := mem_of_depFlatMap hy
                              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
                              have hsubF : subNTest Γ u = false := Bool.eq_false_iff.mpr hsub
                              have hx' : x ∈ mainStepsSat R₀ Γ ∨
                                  x ∈ stepRelate Γ ++ stepContext₂ R₀ Γ := by
                                rw [mainSteps₄, List.mem_append, List.mem_append,
                                  List.mem_append] at hx
                                rw [mainStepsSat, List.mem_append, List.mem_append]
                                tauto
                              rcases hx' with hx1 | hx2
                              · exact hs1.2 rfl x hx1 u hu hsubF z hz _ _ w hw
                              · exact hs3.2 rfl x hx2 u hu hsubF z hz _ _ w hw
                          · exact hs2.2 rfl y hy
                      exact ⟨FindCache.ok_insertLeaf hs3.1 hpass, fun _ => hpass⟩
        split
        · rename_i ans heq
          split at heq
          · rename_i htrig
            split at heq
            · rename_i hv
              injection heq with heq; subst heq
              have hpass : AllLeavesPass D E hsubE trigger test (Γ, P) := by
                intro hΓ' hP' y hy
                rw [leavesFrom] at hy
                split at hy
                · exact absurd ‹_› hres
                · have hnil : (trigger Γ P &&
                      !(decideSys D E hsubE Γ hΓ'.ok hΓ'.avoid hΓ'.pre hΓ'.tot hΓ'.pf).isFound)
                      = true := by
                    simp [htrig, hv, Verdict.isFound]
                  simp only [hnil, ↓reduceIte] at hy
                  exact absurd hy List.not_mem_nil
              exact ⟨FindCache.ok_insertLeaf hc hpass, fun _ => hpass⟩
            · split at heq
              · exact nomatch heq
              · injection heq with heq; subst heq
                exact ⟨hc, fun h => nomatch h⟩
          · exact nomatch heq
        · rename_i heq
          refine hmain ?_
          split at heq
          · rename_i htrig
            split at heq
            · exact nomatch heq
            · rename_i Λ hv
              simp [htrig, hv, Verdict.isFound]
          · rename_i htrig
            simp [Bool.eq_false_iff.mpr htrig]
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The fused search answers `none` exactly when every leaf the list holds passes the test.**
This is what lets a decision read the fused answer: the two explore the same space. -/
theorem findLeaf?_eq_none (D : TermData R₀ F) (E : RuleList S α)
    (hsubE : SubtermProperty E.toRules) (trigger test : XSystem S α ι → XSystem S α ι → Bool)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι)
    (hP : ∀ e ∈ P, PendOk Γ e) (c : FindCache S α ι)
    (hc : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀ c)
    (h : (findLeaf? D E hsubE trigger test Γ hΓ P hP c).1 = none) :
    ∀ y ∈ leavesFrom D E hsubE trigger Γ hΓ P hP, test y.1.1 y.1.2 = true :=
  (findLeaf?_spec D E hsubE trigger test Γ hΓ P hP c hc).2 h hΓ hP

/-- **The leaves of the whole search**, from a system the opening `Discard` run starts at, every
end of that run being searched from with the pending equations the phases pruned at the systems on
its path would have added. -/
def leavesSys (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (trigger : XSystem S α ι → XSystem S α ι → Bool)
    (Γ₀ : XSystem S α ι) (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀) :
    Leaves E R₀ hsubE Γ₀ [] :=
  have hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z' := fun _ hz' =>
    ⟨hok.discardStar (discardAll_sound hz'),
      xPreResolved_of_discardStar (discardAll_sound hz') hpre, discardAll_avoids hz' hav,
      xTotStratSys_of_discardStar hok.wf (discardAll_sound hz') htot,
      hpf.discardStar (discardAll_sound hz')⟩
  depFlatMap (discardTree R₀ [] Γ₀) fun x =>
    have hx : x.1.1 ∈ discardAll Γ₀ := mem_discardAll_of_mem_discardTree x.2
    have hQ : ∀ e ∈ x.1.2, PendOk x.1.1 e :=
      pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) x.2
    have hcases : ∀ e ∈ x.1.2, ∃ z' ∈ discardAll Γ₀, x.1.1 ∈ discardAll z' ∧
        e ∈ prunedExtras R₀ z' := fun e he =>
      ((mem_of_mem_discardTree x.2).2.2 e he).resolve_left fun h => absurd h List.not_mem_nil
    Leaves.ofRoot hall hx hcases (leavesFrom D E hsubE trigger x.1.1 (hall _ hx) x.1.2 hQ)

theorem findSteps4?_eq_some {D : TermData R₀ F} {Γ : XSystem S α ι} {hΓ : SearchInv R₀ F Γ}
    {P : XSystem S α ι} {hP : ∀ e ∈ P, PendOk Γ e}
    {steps : List (XSystem S α ι)} {hsteps : ∀ Θ ∈ steps, Θ ∈ mainSteps₄ R₀ Γ}
    {test : XSystem S α ι → XSystem S α ι → Bool} {recF : RecF D E hsubE Γ}
    {c : FindCache S α ι}
    (hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
      (hlt : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
      (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι)
      (w : {x // LeafGood E R₀ hsubE Δ' Q x}),
      (recF test Δ' hΔ' hlt Q hQ c').1 = some w → test w.1.1 w.1.2 = false)
    {y : {x // LeafGood E R₀ hsubE Γ P x}}
    (h : (findSteps4? D Γ hΓ P hP steps hsteps test recF c).1 = some y) :
    test y.1.1 y.1.2 = false := by
  rw [findSteps4?] at h
  obtain ⟨x, hx, c₁, h⟩ := exists_of_depFindSomeS?_eq_some h
  dsimp only at h
  obtain ⟨u, hu, c₂, h⟩ := exists_of_depFindSomeS?_eq_some h
  dsimp only at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · obtain ⟨z, hz, c₃, h⟩ := exists_of_findDiscardTree?_eq_some h
      dsimp only at h
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      exact hrec _ _ _ _ _ c₃ w hw

/-- **And a `Context-1` phase likewise.** -/
theorem findCtx₁?_eq_some {D : TermData R₀ F} {Γ : XSystem S α ι} {hΓ : SearchInv R₀ F Γ}
    {P : XSystem S α ι} {hP : ∀ e ∈ P, PendOk Γ e}
    {test : XSystem S α ι → XSystem S α ι → Bool} {recF : RecF D E hsubE Γ}
    {c : FindCache S α ι}
    (hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
      (hlt : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
      (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι)
      (w : {x // LeafGood E R₀ hsubE Δ' Q x}),
      (recF test Δ' hΔ' hlt Q hQ c').1 = some w → test w.1.1 w.1.2 = false)
    {y : {x // LeafGood E R₀ hsubE Γ P x}}
    (h : (findCtx₁? D Γ hΓ P hP test recF c).1 = some y) : test y.1.1 y.1.2 = false := by
  rw [findCtx₁?] at h
  obtain ⟨x, hx, c₁, h⟩ := exists_of_depFindSomeS?_eq_some h
  dsimp only at h
  obtain ⟨u, hu, c₂, h⟩ := exists_of_depFindSomeS?_eq_some h
  dsimp only at h
  split at h
  · exact nomatch h
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · obtain ⟨z, hz, c₃, h⟩ := exists_of_findPolicyTree?_eq_some h
        dsimp only at h
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
        exact hrec _ _ _ _ _ c₃ w hw

/-- **And the leaf the fused search stops at is one the test fails at**, which is what a refutation
reads. -/
theorem findLeaf?_eq_some (D : TermData R₀ F) (E : RuleList S α)
    (hsubE : SubtermProperty E.toRules) (trigger test : XSystem S α ι → XSystem S α ι → Bool)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (P : XSystem S α ι)
    (hP : ∀ e ∈ P, PendOk Γ e) (c : FindCache S α ι) (y : {x // LeafGood E R₀ hsubE Γ P x})
    (h : (findLeaf? D E hsubE trigger test Γ hΓ P hP c).1 = some y) :
    test y.1.1 y.1.2 = false := by
  rw [findLeaf?] at h
  split at h
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · rename_i htest
        obtain rfl : y = ⟨(Γ, P), _⟩ := by simpa using h.symm
        simpa using htest
  · split at h
    · exact nomatch h
    · split at h
      · exact nomatch h
      · dsimp only at h
        have hmain : (match
            match findSteps4? D Γ hΓ P hP (mainStepsSat R₀ Γ)
                (fun _ h => mem_mainSteps₄_of_mainStepsSat h) test
                (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c with
            | (some r, c₁) => (some r, c₁)
            | (none, c₁) =>
              match findCtx₁? D Γ hΓ P hP test
                  (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₁ with
              | (some r, c₂) => (some r, c₂)
              | (none, c₂) =>
                findSteps4? D Γ hΓ P hP (stepRelate Γ ++ stepContext₂ R₀ Γ)
                  (fun _ h => by
                    rcases List.mem_append.mp h with h | h
                    · exact mem_mainSteps₄_of_relate h
                    · exact mem_mainSteps₄_of_context₂ h) test
                  (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₂
            with | (some r, c') => (some r, c') | (none, c') => (none, c'.insertLeaf Γ P)).1
            = some y → test y.1.1 y.1.2 = false := by
          intro hm
          have hrec : ∀ (Δ' : XSystem S α ι) (hΔ' : SearchInv R₀ F Δ')
              (_ : measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default)
              (Q : XSystem S α ι) (hQ : ∀ e ∈ Q, PendOk Δ' e) (c' : FindCache S α ι)
              (w : {x // LeafGood E R₀ hsubE Δ' Q x}),
              (findLeaf? D E hsubE trigger test Δ' hΔ' Q hQ c').1 = some w →
                test w.1.1 w.1.2 = false :=
            fun Δ' hΔ' _ Q hQ c' w hs =>
              findLeaf?_eq_some D E hsubE trigger test Δ' hΔ' Q hQ c' w hs
          cases h1 : findSteps4? D Γ hΓ P hP (mainStepsSat R₀ Γ)
              (fun _ h => mem_mainSteps₄_of_mainStepsSat h) test
              (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c with
          | mk o1 c₁ =>
            rw [h1] at hm
            cases o1 with
            | some q =>
              dsimp only at hm
              simp only [Option.some.injEq] at hm; subst hm
              exact findSteps4?_eq_some hrec (by rw [h1])
            | none =>
              dsimp only at hm
              cases h2 : findCtx₁? D Γ hΓ P hP test
                  (fun t Δ' hΔ' _ Q hQ c' => findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₁ with
              | mk o2 c₂ =>
                rw [h2] at hm
                cases o2 with
                | some q =>
                  dsimp only at hm
                  simp only [Option.some.injEq] at hm; subst hm
                  exact findCtx₁?_eq_some hrec (by rw [h2])
                | none =>
                  dsimp only at hm
                  cases h3 : findSteps4? D Γ hΓ P hP (stepRelate Γ ++ stepContext₂ R₀ Γ)
                      (fun _ h => by
                        rcases List.mem_append.mp h with h | h
                        · exact mem_mainSteps₄_of_relate h
                        · exact mem_mainSteps₄_of_context₂ h) test
                      (fun t Δ' hΔ' _ Q hQ c' =>
                        findLeaf? D E hsubE trigger t Δ' hΔ' Q hQ c') c₂ with
                  | mk o3 c₃ =>
                    rw [h3] at hm
                    cases o3 with
                    | some q =>
                      dsimp only at hm
                      simp only [Option.some.injEq] at hm; subst hm
                      exact findSteps4?_eq_some hrec (by rw [h3])
                    | none => exact nomatch hm
        split at h
        · rename_i ans heq
          split at heq
          · split at heq
            · injection heq with heq; subst heq; exact nomatch h
            · split at heq
              · exact nomatch heq
              · rename_i Λ _ htest
                injection heq with heq; subst heq
                obtain rfl : y = ⟨(Λ, P), _⟩ := by simpa using h.symm
                simpa using htest
          · exact nomatch heq
        · exact hmain h
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The whole search, fused, lazy, and memoized over `discardTree`**: the opening `Discard`
run's ends searched in turn, stopping at the first leaf the test fails at. -/
def findSys? (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (trigger test : XSystem S α ι → XSystem S α ι → Bool)
    (Γ₀ : XSystem S α ι) (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀) :
    Option {x // LeafGood E R₀ hsubE Γ₀ [] x} :=
  if !aliveTest E R₀ hsubE Γ₀ then none
  else
    have hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z' := fun _ hz' =>
      ⟨hok.discardStar (discardAll_sound hz'),
        xPreResolved_of_discardStar (discardAll_sound hz') hpre, discardAll_avoids hz' hav,
        xTotStratSys_of_discardStar hok.wf (discardAll_sound hz') htot,
        hpf.discardStar (discardAll_sound hz')⟩
    (findDiscardTree? R₀ [] Γ₀ FindCache.empty fun x c =>
      have hx : x.1.1 ∈ discardAll Γ₀ := mem_discardAll_of_mem_discardTree x.2
      have hQ : ∀ e ∈ x.1.2, PendOk x.1.1 e :=
        pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) x.2
      have hcases : ∀ e ∈ x.1.2, ∃ z' ∈ discardAll Γ₀, x.1.1 ∈ discardAll z' ∧
          e ∈ prunedExtras R₀ z' := fun e he =>
        ((mem_of_mem_discardTree x.2).2.2 e he).resolve_left fun h => absurd h List.not_mem_nil
      let r := findLeaf? D E hsubE trigger test x.1.1 (hall _ hx) x.1.2 hQ c
      (r.1.map (Leaf.ofRoot hall hx hcases), r.2)).1

/-- **It answers `none` exactly when every leaf of the search passes the test.** -/
theorem findSys?_eq_none {D : TermData R₀ F} {E : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {trigger test : XSystem S α ι → XSystem S α ι → Bool}
    {Γ₀ : XSystem S α ι} {hok : XSysOk Γ₀} {hav : XAvoids F Γ₀} {hpre : XPreResolved Γ₀}
    {htot : XTotStratSys Γ₀} {hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀}
    (h : findSys? D E hsubE trigger test Γ₀ hok hav hpre htot hpf = none) :
    ∀ y ∈ leavesSys D E hsubE trigger Γ₀ hok hav hpre htot hpf, test y.1.1 y.1.2 = true := by
  intro y hy
  rw [leavesSys] at hy
  obtain ⟨x, hx, hy⟩ := mem_of_depFlatMap hy
  rw [Leaves.ofRoot] at hy
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
  rw [findSys?] at h
  split at h
  · rename_i hdead
    have hdeadF : aliveTest E R₀ hsubE Γ₀ = false := by simpa using hdead
    have hdeadX : aliveTest E R₀ hsubE x.1 = false := by
      rw [aliveTest_of_xDiscardStar (discardAll_sound (mem_discardAll_of_mem_discardTree hx))]
      exact hdeadF
    rw [leavesFrom_eq_nil_of_aliveTest_false hdeadX] at hw
    exact absurd hw List.not_mem_nil
  · have hdt : FindCache.Ok (AllLeavesPass D E hsubE trigger test) R₀
        (findDiscardTree? R₀ [] Γ₀ FindCache.empty fun z c =>
          let hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z' := fun _ hz' =>
            ⟨hok.discardStar (discardAll_sound hz'),
              xPreResolved_of_discardStar (discardAll_sound hz') hpre, discardAll_avoids hz' hav,
              xTotStratSys_of_discardStar hok.wf (discardAll_sound hz') htot,
              hpf.discardStar (discardAll_sound hz')⟩
          have hz : z.1.1 ∈ discardAll Γ₀ := mem_discardAll_of_mem_discardTree z.2
          have hQ : ∀ e ∈ z.1.2, PendOk z.1.1 e :=
            pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) z.2
          have hcases : ∀ e ∈ z.1.2, ∃ z' ∈ discardAll Γ₀, z.1.1 ∈ discardAll z' ∧
              e ∈ prunedExtras R₀ z' := fun e he =>
            ((mem_of_mem_discardTree z.2).2.2 e he).resolve_left fun h =>
              absurd h List.not_mem_nil
          let r := findLeaf? D E hsubE trigger test z.1.1 (hall _ hz) z.1.2 hQ c
          (r.1.map (Leaf.ofRoot hall hz hcases), r.2)).2 ∧
        ((findDiscardTree? R₀ [] Γ₀ FindCache.empty fun z c =>
          let hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z' := fun _ hz' =>
            ⟨hok.discardStar (discardAll_sound hz'),
              xPreResolved_of_discardStar (discardAll_sound hz') hpre, discardAll_avoids hz' hav,
              xTotStratSys_of_discardStar hok.wf (discardAll_sound hz') htot,
              hpf.discardStar (discardAll_sound hz')⟩
          have hz : z.1.1 ∈ discardAll Γ₀ := mem_discardAll_of_mem_discardTree z.2
          have hQ : ∀ e ∈ z.1.2, PendOk z.1.1 e :=
            pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) z.2
          have hcases : ∀ e ∈ z.1.2, ∃ z' ∈ discardAll Γ₀, z.1.1 ∈ discardAll z' ∧
              e ∈ prunedExtras R₀ z' := fun e he =>
            ((mem_of_mem_discardTree z.2).2.2 e he).resolve_left fun h =>
              absurd h List.not_mem_nil
          let r := findLeaf? D E hsubE trigger test z.1.1 (hall _ hz) z.1.2 hQ c
          (r.1.map (Leaf.ofRoot hall hz hcases), r.2)).1 = none →
          ∀ z ∈ discardTree R₀ [] Γ₀, AllLeavesPass D E hsubE trigger test z) :=
      findDiscardTree?_spec (FindCache.ok_empty _ _) fun z c hc => by
        refine (fun hr => ⟨hr.1, fun hn => hr.2 (Option.map_eq_none_iff.mp hn)⟩)
          (findLeaf?_spec D E hsubE trigger test z.1.1 _ z.1.2 _ c hc)
    exact hdt.2 h x hx _ _ w hw

/-- **And the leaf it stops at fails it.** -/
theorem findSys?_eq_some {D : TermData R₀ F} {E : RuleList S α}
    {hsubE : SubtermProperty E.toRules} {trigger test : XSystem S α ι → XSystem S α ι → Bool}
    {Γ₀ : XSystem S α ι} {hok : XSysOk Γ₀} {hav : XAvoids F Γ₀} {hpre : XPreResolved Γ₀}
    {htot : XTotStratSys Γ₀} {hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀}
    {y : {x // LeafGood E R₀ hsubE Γ₀ [] x}}
    (h : findSys? D E hsubE trigger test Γ₀ hok hav hpre htot hpf = some y) :
    test y.1.1 y.1.2 = false := by
  rw [findSys?] at h
  split at h
  · exact nomatch h
  · obtain ⟨x, hx, c, h⟩ := exists_of_findDiscardTree?_eq_some h
    dsimp only at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    exact findLeaf?_eq_some _ _ _ _ _ _ _ _ _ c w hw

end Search

end Compute
