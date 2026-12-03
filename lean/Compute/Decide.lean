import Compute.TermSide
import Procedure.Resume
import Compute.LevelTest
import Compute.SubsumeTest
import Compute.Names
import Compute.Complete
import Procedure.Progress
import Procedure.DiscardPhase

/-!
# The decision: a total search over §4.5's measure

`search` (`Compute/Search.lean`) recurses on a depth and a number of phases, so its negative answer
means *not found within the bounds* and nothing about the problem. The search here recurses on
§4.5's termination measure instead (`measT`, `Procedure/TermMeasure.lean`), which `lem:term_princ`
makes drop along every phase of a standard derivation that respects the stopping condition
(`measT_lt_of_phase`). So the recursion is total, and when it exhausts the space its answer is about
the problem (`PLAN-TOOL.md`, layer 6f).

**What a phase of the search is.** From a pre-resolved system `Γ` carrying the invariants the
measure lemmas read — `XSysOk`, and the names of the reserved set absent (`SearchInv`) — one main
step `Θ` of the five enumerators, the pre-resolution rules to saturation (`preSat`), which yields
the pre-resolved systems `Δ` the thesis' phase ends its pre-run at, and a `Discard` run of any
length (`discardAll`), which yields the systems `Δ'` the phase can end at. The search recurses on
each `Δ'`.

**Where the stopping condition is tested.** `lem:term_princ` spends it at two systems per phase and
nowhere else (`measT_lt_of_phase_testedΔ_renClosureInj`, `measT_lt_context₁_cut_renClosureInj`): at
`Δ`, and for a `Context-1` step at `Δ` **cut** at the item standing where the block's rule was
inserted — the cut whose first half has as many non-slack items as the cut the step was made at
(`ruleCut`). A phase whose `Δ` the source subsumes is pruned, since nothing the measure lemmas prove
is lost — its completeness, `lem:comp_std` (`exists_noLoop_xSubsumes`), is layer 6b's business.

**Clause (3) at the cut.** A `Context-1` phase's `Discard` run is ordered as the thesis orders it
(procedure.tex:1752–1754): if the rule standing at the cut has a non-variable recipe and `Discard`
can remove it, the runs explored remove it first (`policyAll`, the search's reading of
`XPolicyRun`), and when the source subsumes the pre-resolved system without that rule the phase is
pruned outright (`policyPrune`) — every run the clause allows being pruned at its first step. That
is where `lem:term_princ`'s `Context-1` case spends the clause, and the completeness side builds its
derivations in that order (`exists_phase_of_context₁`, `XStdEnum.phaseCtx₁`), so the pruning is
complete (`Compute/Prune.lean`).

**The verdicts, and what each claims.** `found Λ` exhibits a standard derivation to the resolved
system `Λ`, and that is soundness (`Good`), carried with the verdict (`Ver`) so that it is built
where the derivation is built. The verdicts of a list are joined **in order and lazily**
(`Ver.joinOver`, `Ver.joinThen`): a system found ends the search, so a satisfiable input costs the
derivations up to the first resolved system and only an unsatisfiable one the whole space. `unsat`
says every phase was explored or pruned — the claim that the system has no solution rests on layer
6b. There is no third verdict — the oracles are total, the unifier by well-founded recursion on
§2.2's measure and the normaliser on `prop:term_theorie_st`'s under the subterm property the search
carries as a hypothesis — and no `stuck` one either: §4.5's `Context-1` case asks, when the
**first three components** of the measure have not moved across the phase — which the search
computes (`narrFinset`, `cCount`, `levelSumTest`: `Compute/NarrTest.lean`,
`Compute/LevelTest.lean`) — that the rule standing at the block's cut be one the thesis' clause (3)
discards first, its recipe not a variable and `Discard` able to remove it (`policyCut`); the
`Discard` run then removes it first (`policyAll`), the source must not subsume the pre-resolved
system without it (`policyPrune`), and every rule left at the end is an old rule's image. That a
rule the clause names does stand at the cut is a theorem (`exists_xDiscardable_of_context₁Prem`,
`Procedure/DiscardPhase.lean`), and
`policyCut_eq_some_of_context₁Data` is its reading at the search's data — so the branch the search
used to answer `stuck` at is empty. The invariants that theorem reads at the source — total
stratification and the parameter-free invariant — travel with `SearchInv`.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The verdicts -/

section Verdict

/-- **What the search answers.** -/
inductive Verdict (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- A resolved system a standard derivation reaches. -/
    found (Λ : XSystem S α ι) : Verdict S α ι
  | /-- Every phase explored or pruned. -/
    unsat : Verdict S α ι

/-- **Two verdicts combined**: a resolved system wins, `unsat` is neutral. -/
def Verdict.join : Verdict S α ι → Verdict S α ι → Verdict S α ι
  | .found Λ, _ => .found Λ
  | .unsat, v => v

/-- A combined verdict exhibits a system only if one of the two did. -/
theorem Verdict.join_eq_found {a b : Verdict S α ι} {Λ : XSystem S α ι}
    (h : a.join b = .found Λ) : a = .found Λ ∨ b = .found Λ := by
  cases a <;> cases b <;> simp_all [Verdict.join]

/-- **Whether a verdict exhibits a system**, which is where a search stops. -/
def Verdict.isFound : Verdict S α ι → Bool
  | .found _ => true
  | _ => false

theorem Verdict.isFound_eq_true {v : Verdict S α ι} (h : v.isFound = true) :
    ∃ Λ : XSystem S α ι, v = .found Λ := by
  cases v with
  | found Λ => exact ⟨Λ, rfl⟩
  | _ => exact absurd h (by simp [Verdict.isFound])

end Verdict

/-! ## The cut a `Context-1` phase is tested at

`lem:term_princ`'s `Context-1` case reads the pre-resolved system the phase reaches cut before the
item standing where the block's rule was inserted: as many **frame** items before it — parameters,
rules, equality and disequality constraints, the items no pre-resolution rule creates or removes
(`XItem.isFrame`) — as the cut the step was made at (`measT_lt_or_cut_context₁_renClosureInj`).
That position pins the cut, so the search computes it. -/

section Cut

/-- **The cut before the `k`-th frame item** (counting from zero), if there is one: the items
before it, the item, the items after. -/
def cutAt : Nat → XSystem S α ι → Option (XSystem S α ι × XItem S α ι × XSystem S α ι)
  | _, [] => none
  | 0, it :: Δ =>
    if it.isFrame then some ([], it, Δ) else (cutAt 0 Δ).map (fun c => (it :: c.1, c.2.1, c.2.2))
  | k + 1, it :: Δ =>
    (cutAt (if it.isFrame then k else k + 1) Δ).map fun c => (it :: c.1, c.2.1, c.2.2)

/-- **What the cut is**: the system split at a frame item with `k` frame items before. -/
theorem cutAt_spec : ∀ {k : Nat} {Δ Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι},
    cutAt k Δ = some (Λ₁, it, Λ₂) →
      Δ = Λ₁ ++ it :: Λ₂ ∧ it.isFrame = true ∧ (xFrameList Λ₁).length = k
  | _, [], _, _, _, h => by simp [cutAt] at h
  | 0, jt :: Δ, Λ₁, Λ₂, it, h => by
    rw [cutAt] at h
    split at h
    case isTrue hs =>
      rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, hs, rfl⟩
    case isFalse hs =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨Λ₁', it', Λ₂'⟩, hc, h⟩ := h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      exact ⟨rfl, hit, by rw [xFrameList_cons_not_frame (Bool.eq_false_iff.mpr hs), hlen]⟩
  | k + 1, jt :: Δ, Λ₁, Λ₂, it, h => by
    rw [cutAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨Λ₁', it', Λ₂'⟩, hc, h⟩ := h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    split at hc
    case isTrue hs =>
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      refine ⟨rfl, hit, ?_⟩
      rw [xFrameList_cons_frame hs, List.length_cons, hlen]
    case isFalse hs =>
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      exact ⟨rfl, hit, by rw [xFrameList_cons_not_frame (Bool.eq_false_iff.mpr hs), hlen]⟩

/-- **And the cut is the only one**: a system split at a frame item with `k` frame items before is
what `cutAt k` computes. -/
theorem cutAt_eq_of {it : XItem S α ι} (hit : it.isFrame = true) :
    ∀ {Λ₁ : XSystem S α ι} {k : Nat} (Λ₂ : XSystem S α ι), (xFrameList Λ₁).length = k →
      cutAt k (Λ₁ ++ it :: Λ₂) = some (Λ₁, it, Λ₂)
  | [], k, Λ₂, hlen => by
    rw [xFrameList, List.filter_nil, List.length_nil] at hlen
    subst hlen
    rw [List.nil_append, cutAt]
    split
    case isTrue => rfl
    case isFalse hs => exact absurd hit hs
  | jt :: Λ₁, k, Λ₂, hlen => by
    rw [List.cons_append]
    by_cases hs : jt.isFrame = true
    · rw [xFrameList_cons_frame hs, List.length_cons] at hlen
      cases k with
      | zero => exact absurd hlen (by omega)
      | succ k =>
        rw [cutAt]
        split
        case isTrue => rw [cutAt_eq_of hit Λ₂ (Nat.succ_injective hlen)]; rfl
        case isFalse h => exact absurd hs h
    · rw [Bool.not_eq_true] at hs
      rw [xFrameList_cons_not_frame hs] at hlen
      cases k with
      | zero =>
        rw [cutAt]
        split
        case isTrue h => rw [hs] at h; exact Bool.noConfusion h
        case isFalse => rw [cutAt_eq_of hit Λ₂ hlen]; rfl
      | succ k =>
        rw [cutAt]
        split
        case isTrue h => rw [hs] at h; exact Bool.noConfusion h
        case isFalse => rw [cutAt_eq_of hit Λ₂ hlen]; rfl

/-- **The cut, if a rule stands there**: the `Context-1` case has nothing to test otherwise. -/
def ruleCut (k : Nat) (Δ : XSystem S α ι) :
    Option (XSystem S α ι × XItem S α ι × XSystem S α ι) :=
  match cutAt k Δ with
  | some (Λ₁, .know M t, Λ₂) => some (Λ₁, .know M t, Λ₂)
  | _ => none

/-- A rule at the position is found. -/
theorem ruleCut_eq_some {Δ Λ₁ Λ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} {k : Nat} (hΔ : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hlen : (xFrameList Λ₁).length = k) :
    ruleCut k Δ = some (Λ₁, XItem.know M t, Λ₂) := by
  rw [ruleCut, hΔ, cutAt_eq_of rfl Λ₂ hlen]

/-- And what is found is a rule at the position. -/
theorem ruleCut_spec {Δ Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι} {k : Nat}
    (h : ruleCut k Δ = some (Λ₁, it, Λ₂)) :
    Δ = Λ₁ ++ it :: Λ₂ ∧ (xFrameList Λ₁).length = k := by
  rw [ruleCut] at h
  split at h
  case h_1 Λ₁' τ M t Λ₂' hc =>
    rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨(cutAt_spec hc).1, (cutAt_spec hc).2.2⟩
  case h_2 => exact absurd h (by simp)

end Cut


/-! ## The two runs to saturation

A phase's pre-resolution run ends at a pre-resolved system and its `Discard` run anywhere. Both
runs terminate by §4.1.3's measure with `Discard`'s own line in front (`prioMeas`,
`prioMeas_lt_of_xPrioStep`), so neither needs a depth. -/

section Sat

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **The pre-resolved systems the pre-resolution rules reach**, every one of them: the system
itself if it is pre-resolved, and whatever the systems one step away reach. -/
def preSat [Nonempty ι] [Subsingleton ι] (Θ : XSystem S α ι) :
    List (XSystem S α ι) :=
  (if preResolvedTest Θ then [Θ] else []) ++
    (preSteps Θ).attach.flatMap fun x => preSat x.1
termination_by prioMeas Θ
decreasing_by exact prioMeas_lt_of_xPrioStep (XPrioStep.pre (preSteps_sound x.2))

variable [Nonempty ι] [Subsingleton ι]

theorem preSat_sound : ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat Θ →
    XPreStar Θ Δ ∧ XPreResolved Δ := by
  intro Θ
  refine preSat.induct (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat Θ →
    XPreStar Θ Δ ∧ XPreResolved Δ) ?_ Θ
  intro Θ ih Δ h
  rw [preSat, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨x, -, h⟩
  · split at h
    case isTrue hpre =>
      rw [List.mem_singleton] at h
      subst h
      exact ⟨XPreStar.refl _, preResolved_of_test hpre⟩
    case isFalse => exact absurd h (by simp)
  · obtain ⟨hrun, hres⟩ := ih x h
    exact ⟨XPreStar.head (preSteps_sound x.2) hrun, hres⟩

theorem preSat_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) :
    ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat Θ → XAvoids F Θ → XAvoids F Δ := by
  intro Θ
  refine preSat.induct (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat Θ →
    XAvoids F Θ → XAvoids F Δ) ?_ Θ
  intro Θ ih Δ h hΘ
  rw [preSat, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨x, -, h⟩
  · split at h
    case isTrue =>
      rw [List.mem_singleton] at h
      exact h ▸ hΘ
    case isFalse => exact absurd h (by simp)
  · exact ih x h (xAvoids_of_names hF hΘ (preSteps_names x.2))

/-- **And the run keeps the reservations**, which is what `XPhaseResvd.pre` asks. -/
theorem preSat_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F) :
    ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat Θ → XAvoids F Θ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ := by
  intro Θ
  refine preSat.induct (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat Θ →
    XAvoids F Θ → Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ) ?_ Θ
  intro Θ ih Δ h hΘ
  rw [preSat, List.mem_append, List.mem_flatMap] at h
  rcases h with h | ⟨x, -, h⟩
  · split at h
    case isTrue =>
      rw [List.mem_singleton] at h
      exact h ▸ Relation.ReflTransGen.refl
    case isFalse => exact absurd h (by simp)
  · have hx : XAvoids F x.1 := xAvoids_of_names hF hΘ (preSteps_names x.2)
    exact Relation.ReflTransGen.head ⟨preSteps_sound x.2, xResvd_of_xAvoids hsub hx⟩
      (ih x h hx)

end Sat

section DiscardAll

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι]

/-- **The systems `Discard` runs reach**, every one of them: the system itself, and whatever the
systems one `Discard` away reach. A standard derivation's phase ends at any of them, so all are
searched from; the thesis' phase ends at a saturated one, which is among them. -/
def discardAll [Nonempty ι] [Subsingleton ι] (Δ : XSystem S α ι) : List (XSystem S α ι) :=
  Δ :: (stepDiscard Δ).attach.flatMap fun x => discardAll x.1
termination_by prioMeas Δ
decreasing_by exact prioMeas_lt_of_xPrioStep (stepDiscard_sound x.2)

variable [Nonempty ι] [Subsingleton ι]

theorem discardAll_sound : ∀ {Δ Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ → XDiscardStar Δ Δ' := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ →
    XDiscardStar Δ Δ') ?_ Δ
  intro Δ ih Δ' h
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, -, h⟩
  · exact XDiscardStar.refl _
  · exact XDiscardStar.head (stepDiscard_discardStep x.2) (ih x h)

theorem self_mem_discardAll (Δ : XSystem S α ι) : Δ ∈ discardAll Δ := by
  rw [discardAll]
  exact List.mem_cons_self ..

/-- **Reaching is closed under one more `Discard`.** -/
theorem mem_discardAll_of_step : ∀ {Δ Δ' Θ : XSystem S α ι}, Δ' ∈ discardAll Δ →
    Θ ∈ stepDiscard Δ' → Θ ∈ discardAll Δ := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' Θ : XSystem S α ι}, Δ' ∈ discardAll Δ →
    Θ ∈ stepDiscard Δ' → Θ ∈ discardAll Δ) ?_ Δ
  intro Δ ih Δ' Θ h hΘ
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rw [discardAll, List.mem_cons, List.mem_flatMap]
  rcases h with rfl | ⟨x, hx, h⟩
  · exact Or.inr ⟨⟨Θ, hΘ⟩, List.mem_attach _ _, self_mem_discardAll Θ⟩
  · exact Or.inr ⟨x, hx, ih x h hΘ⟩

/-- **And every `Discard` run's end is reached**, which is what completeness spends. -/
theorem discardAll_complete {Δ Δ' : XSystem S α ι} (h : XDiscardStar Δ Δ') :
    Δ' ∈ discardAll Δ := by
  induction h with
  | refl => exact self_mem_discardAll _
  | tail _ hstep ih => exact mem_discardAll_of_step ih (stepDiscard_of_discardStep hstep)

theorem discardAll_avoids {F : Set (Sigma α)} :
    ∀ {Δ Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ → XAvoids F Δ → XAvoids F Δ' := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ →
    XAvoids F Δ → XAvoids F Δ') ?_ Δ
  intro Δ ih Δ' h hΔ
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, -, h⟩
  · exact hΔ
  · exact ih x h fun p hp => hΔ p (stepDiscard_names x.2 p hp)

/-- **And the run keeps the reservations**, which is what `XPhaseResvd.disc` asks. -/
theorem discardAll_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hsub : xResvdSet R Z ⊆ F) :
    ∀ {Δ Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ → XAvoids F Δ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Δ' := by
  intro Δ
  refine discardAll.induct (fun Δ => ∀ {Δ' : XSystem S α ι}, Δ' ∈ discardAll Δ →
    XAvoids F Δ → Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Δ') ?_ Δ
  intro Δ ih Δ' h hΔ
  rw [discardAll, List.mem_cons, List.mem_flatMap] at h
  rcases h with rfl | ⟨x, -, h⟩
  · exact Relation.ReflTransGen.refl
  · have hx : XAvoids F x.1 := fun p hp => hΔ p (stepDiscard_names x.2 p hp)
    exact Relation.ReflTransGen.head
      ⟨stepDiscard_discardStep x.2, xResvd_of_xAvoids hsub hx⟩ (ih x h hx)

end DiscardAll

/-! ## Clause (3) at the cut

The thesis' standard derivations apply `Discard` "en priorité aux règles d'environnement les plus
récemment ajoutées" (procedure.tex:1752–1754), and `lem:term_princ`'s `Context-1` case is where the
clause is spent: when the measure's first three components have not moved, the item standing at the
cut is a rule the source subsumes the system around, and the pruning is complete only if the
derivation removes that rule first (`Compute/Prune.lean`). The search imposes exactly that order
(`XPolicyRun`): at the pre-resolved system, if the rule at the cut has a non-variable recipe and
`Discard` can remove it, the `Discard` runs explored are those that remove it first; and when the
source subsumes the system without that rule, every such run is pruned at its first step
(`xSubsumes_cons_slack_mid`), so the phase is pruned outright. -/

section Policy

/-- Whether a term is a variable. -/
def termIsVar {τ : S.Srt} : Term S α τ → Bool
  | .var _ => true
  | .app _ _ _ => false

theorem termIsVar_eq_false_iff {τ : S.Srt} {M : Term S α τ} :
    termIsVar M = false ↔ ∀ y : α τ, M ≠ Term.var y := by
  cases M with
  | var x => simp [termIsVar]
  | app f hf ts => simp [termIsVar]

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι]

/-- **The rule clause (3) discards first**, if any: the rule standing at cut `k` of `Δ`, when its
recipe is not a variable and `Discard` can remove it (`discardAt` lists a step). -/
def policyCut (k : Nat) (Δ : XSystem S α ι) :
    Option (XSystem S α ι × XItem S α ι × XSystem S α ι) :=
  match ruleCut k Δ with
  | some (Λ₁, .know M t, Λ₂) =>
    if termIsVar M then none
    else if (discardAt Λ₁ (.know M t) Λ₂).isEmpty then none else some (Λ₁, .know M t, Λ₂)
  | _ => none

/-- **The `Discard` runs respecting clause (3) at cut `k`**: through a first step at the rule the
clause names when there is one, any run otherwise. -/
def policyAll [Nonempty ι] [Subsingleton ι] (k : Nat) (Δ : XSystem S α ι) :
    List (XSystem S α ι) :=
  match policyCut k Δ with
  | some (Λ₁, jt, Λ₂) => (discardAt Λ₁ jt Λ₂).flatMap discardAll
  | none => discardAll Δ

/-- **Clause (3)'s pruning at the cut**: the rule standing at the cut is one the clause discards
first, and the source subsumes the pre-resolved system without it. -/
def policyPrune (Γ : XSystem S α ι) (k : Nat) (Δ : XSystem S α ι) : Bool :=
  match policyCut k Δ with
  | some (Λ₁, _, Λ₂) => subsumesTest Γ (Λ₁ ++ Λ₂)
  | none => false

/-- **What the position test says** when it names a rule. -/
theorem policyCut_eq_some {k : Nat} {Δ Λ₁ Λ₂ : XSystem S α ι} {jt : XItem S α ι}
    (h : policyCut k Δ = some (Λ₁, jt, Λ₂)) :
    ∃ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), jt = XItem.know M t ∧
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ ∧ (xFrameList Λ₁).length = k ∧
      (∀ y : α τ, M ≠ Term.var y) ∧ discardAt Λ₁ (XItem.know M t) Λ₂ ≠ [] := by
  unfold policyCut at h
  split at h
  case h_1 Λ₁' τ M t Λ₂' hrc =>
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse hnv =>
      split at h
      case isTrue => exact absurd h (by simp)
      case isFalse hne =>
        rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hΔ, hlen⟩ := ruleCut_spec hrc
        refine ⟨τ, M, t, rfl, hΔ, hlen, termIsVar_eq_false_iff.mp (Bool.eq_false_iff.mpr hnv),
          fun hc => hne ?_⟩
        rw [hc]
        rfl
  case h_2 => exact absurd h (by simp)

/-- **What the pruning test says**: the clause names a rule at the cut, and the source subsumes
the system around it. -/
theorem policyPrune_eq_true {Γ : XSystem S α ι} {k : Nat} {Δ : XSystem S α ι}
    (h : policyPrune Γ k Δ = true) :
    ∃ (Λ₁ Λ₂ : XSystem S α ι) (jt : XItem S α ι), policyCut k Δ = some (Λ₁, jt, Λ₂) ∧
      subsumesTest Γ (Λ₁ ++ Λ₂) = true := by
  unfold policyPrune at h
  split at h
  case h_1 Λ₁ jt Λ₂ hpc => exact ⟨Λ₁, Λ₂, jt, hpc, h⟩
  case h_2 => exact absurd h (by simp)

/-- **And what its failing says**: the clause's rule at the cut, if any, leaves a system the
source does not subsume. -/
theorem policyPrune_eq_false_of {Γ : XSystem S α ι} {k : Nat} {Δ Λ₁ Λ₂ : XSystem S α ι}
    {jt : XItem S α ι} (h : policyPrune Γ k Δ = false) (hpc : policyCut k Δ = some (Λ₁, jt, Λ₂)) :
    subsumesTest Γ (Λ₁ ++ Λ₂) = false := by
  unfold policyPrune at h
  rw [hpc] at h
  exact h

variable [Subsingleton ι]

/-- **A `Discard` step at a position, as the enumerator lists it**: a recipe with the step's three
premises there, the item replaced by the equation. -/
theorem mem_discardAt_know_iff {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} {Δ : XSystem S α ι} :
    Δ ∈ discardAt Γ₁ (XItem.know M t) Γ₂ ↔
      ∃ N : Term S α τ, XDiscardable Γ₁ M t Γ₂ N ∧ Δ = Γ₁ ++ XItem.eqn [] N M :: Γ₂ := by
  rw [discardAt_know, List.mem_filterMap]
  constructor
  · rintro ⟨N, hN, h⟩
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      rw [Option.some.injEq] at h
      exact ⟨N, ⟨XDed.mono (fun G hG => mem_factList hG) (deduce_sound hN), htests.1, htests.2⟩,
        h.symm⟩
  · rintro ⟨N, ⟨hded, hopen, hprec⟩, rfl⟩
    refine ⟨N, deduce_complete (hded.mono fun G hG => mem_factList_of_mem hG), ?_⟩
    split
    · rfl
    · next hc => exact absurd ⟨hopen, hprec⟩ hc

/-- **And when it names none**, no rule at the cut is one the clause speaks of. -/
theorem policyCut_eq_none {k : Nat} {Δ : XSystem S α ι} (h : policyCut k Δ = none)
    {Λ₁ Λ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hΔ : Δ = Λ₁ ++ XItem.know M t :: Λ₂) (hlen : (xFrameList Λ₁).length = k)
    (hnv : ∀ y : α τ, M ≠ Term.var y) {N : Term S α τ} (hN : XDiscardable Λ₁ M t Λ₂ N) :
    False := by
  unfold policyCut at h
  rw [ruleCut_eq_some hΔ hlen] at h
  simp only [termIsVar_eq_false_iff.mpr hnv, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  case isTrue hemp =>
    rw [List.isEmpty_iff] at hemp
    exact List.not_mem_nil (hemp ▸ discardAt_complete hN.1 hN.2.1 hN.2.2)
  case isFalse => exact absurd h (by simp)

variable [Nonempty ι]

/-- **Soundness**: what the list holds is a run respecting the clause. -/
theorem policyAll_sound {k : Nat} {Δ Δ' : XSystem S α ι} (h : Δ' ∈ policyAll k Δ) :
    XPolicyRun k Δ Δ' := by
  unfold policyAll at h
  split at h
  case h_1 Λ₁ jt Λ₂ hpc =>
    obtain ⟨τ, M, t, rfl, hΔ, hlen, -, -⟩ := policyCut_eq_some hpc
    rw [List.mem_flatMap] at h
    obtain ⟨Δ₁, hΔ₁, h⟩ := h
    obtain ⟨N, hN, rfl⟩ := mem_discardAt_know_iff.mp hΔ₁
    exact xPolicyRun_of_step hΔ hlen hN (discardAll_sound h)
  case h_2 hpc =>
    exact ⟨discardAll_sound h, fun Λ₁ Λ₂ τ M t hΔ hlen hnv ⟨N, hN⟩ =>
      (policyCut_eq_none hpc hΔ hlen hnv hN).elim⟩

/-- **Completeness**: every run respecting the clause is listed. -/
theorem policyAll_complete {k : Nat} {Δ Δ' : XSystem S α ι} (h : XPolicyRun k Δ Δ') :
    Δ' ∈ policyAll k Δ := by
  unfold policyAll
  split
  case h_1 Λ₁ jt Λ₂ hpc =>
    obtain ⟨τ, M, t, rfl, hΔ, hlen, hnv, hne⟩ := policyCut_eq_some hpc
    obtain ⟨Δ₁, hΔ₁⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨N₀, hN₀, -⟩ := mem_discardAt_know_iff.mp hΔ₁
    obtain ⟨N, hN, hrun⟩ := h.2 Λ₁ Λ₂ τ M t hΔ hlen hnv ⟨N₀, hN₀⟩
    exact List.mem_flatMap.mpr ⟨_, mem_discardAt_know_iff.mpr ⟨N, hN, rfl⟩,
      discardAll_complete hrun⟩
  case h_2 => exact discardAll_complete h.1

/-- A run respecting the clause is a `Discard` run. -/
theorem mem_discardAll_of_policyAll {k : Nat} {Δ Δ' : XSystem S α ι} (h : Δ' ∈ policyAll k Δ) :
    Δ' ∈ discardAll Δ :=
  discardAll_complete (policyAll_sound h).1

/-- **And the list is closed under further `Discard` steps**, the clause speaking of the first
only. -/
theorem mem_policyAll_trans {k : Nat} {Δ Δ' Δ'' : XSystem S α ι} (h : Δ' ∈ policyAll k Δ)
    (h' : Δ'' ∈ discardAll Δ') : Δ'' ∈ policyAll k Δ :=
  policyAll_complete ((policyAll_sound h).trans (discardAll_sound h'))

end Policy


/-! ## A renamed copy of the rules

The measure is read at a copy of the input rules whose variables are reserved (`PLAN-TOOL.md`,
layer 6c): finitely many, with the subterm property, and with the input's closure
(`renClosureInj_rulesRen`). -/

section RulesRen

/-- Finitely many rules renamed are finitely many. -/
theorem rulesRen_finite {R : Rules S α} (ρ : Ren S α) (h : R.Finite) : (rulesRen ρ R).Finite := by
  refine (h.image fun r : Rule S α =>
    (⟨r.sort, r.lhs.subst ρ.toSubst, r.rhs.subst ρ.toSubst⟩ : Rule S α)).subset ?_
  rintro q ⟨r, hr, rfl⟩
  exact ⟨r, hr, rfl⟩

/-- **The subterm property survives an invertible renaming**: a renaming keeps a proper subterm
proper. -/
theorem subtermProperty_rulesRen {R : Rules S α} {ρ : Ren S α}
    (hsub : SubtermProperty R) : SubtermProperty (rulesRen ρ R) := by
  classical
  rintro q ⟨r, hr, rfl⟩
  exact (hsub r hr).subst ρ.toSubst

end RulesRen

/-! ## What the recursion is justified by

The measure is read at a copy `R` of the input rules with the same closure
(`renClosureInj_rulesRen`), at witnesses `Z` and closed constants `Cst`, over a set `F` of names the
supply avoids and the reservations sit inside (`PLAN-TOOL.md`, layer 6c). None of it is consulted
at run time: the structure is data only so that the measure can be stated. -/

section Data

variable [Kinds S] [DecidableEq (Sigma α)] [Fresh S α]

/-- **What the termination argument is read at.** -/
structure TermData (R₀ : RuleList S α) (F : Set (Sigma α)) : Type where
  /-- The rules the measure counts over: a renamed copy of the input's. -/
  R : Rules S α
  /-- The witnesses the sixth component is read at. -/
  Z : (q : Sigma (Hole S α)) → α q.1
  /-- The closed constants the sixth component is read at. -/
  Cst : (τ : S.Srt) → Term S α τ
  /-- Finitely many rules. -/
  fin : R.Finite
  /-- With the subterm property. -/
  subt : SubtermProperty R
  /-- And so has the input, which the `Narrowing` reading asks of it directly. -/
  subt₀ : SubtermProperty R₀.toRules
  /-- The constants are closed. -/
  cst : ∀ τ : S.Srt, (Cst τ).varFinset = ∅
  /-- The copy has the input's closure, so the enumerators' steps are steps over it. -/
  clos : renClosureInj R = renClosureInj R₀.toRules
  /-- The reserved names are inside the set the supply avoids. -/
  resvd : xResvdSet R Z ⊆ F
  /-- And the supply avoids it. -/
  avoid : FreshAvoids F

/-- **What the search carries from system to system**: §4.5's bundle, pre-resolvedness, no name of
the avoided set, and the two invariants the `Context-1` case's discardability reads at the source —
total stratification (`prop:total_strat_regles`) and the parameter-free invariant, read at the
input's closure, which is the data's. -/
structure SearchInv (R₀ : RuleList S α) (F : Set (Sigma α)) (Γ : XSystem S α ι) : Prop where
  /-- `XSysOk`. -/
  ok : XSysOk Γ
  /-- Pre-resolved, as every system a main rule fires on is. -/
  pre : XPreResolved Γ
  /-- Clear of the avoided names. -/
  avoid : XAvoids F Γ
  /-- Every environment rule totally stratified. -/
  tot : XTotStratSys Γ
  /-- Every parameter-free recipe has a closed public value in normal form. -/
  pf : XParFreePub (renClosureInj R₀.toRules) Γ

end Data

section PhaseSide

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **And each has §4.5's reading.** -/
theorem mainSteps₄_termSide {R₀ : RuleList S α} (i : ι) (hsubt : SubtermProperty R₀.toRules)
    {Γ Θ : XSystem S α ι} (h : Θ ∈ mainSteps₄ R₀ Γ) (Λ₁ Λ : XSystem S α ι) :
    XTermSide (renClosureInj R₀.toRules) i Γ Θ Λ₁ Λ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact stepConstrain_termSide i h Λ₁ Λ
  · exact stepNarrow_termSide i hsubt h Λ₁ Λ
  · exact stepRelate_termSide i h Λ₁ Λ
  · exact stepContext₂_termSide i h Λ₁ Λ

end PhaseSide

section PhaseInv

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {R₀ : RuleList S α} {F : Set (Sigma α)}

/-- **The phase carries §4.1's reservations** (`XPhaseResvd`), the enumerators minting only names
the supply avoids. -/
theorem xPhaseResvd_of_sat (D : TermData R₀ F) {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : XAvoids F Γ) (hΘ : Θ ∈ mainSteps R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    (hΔ' : Δ' ∈ discardAll Δ) : XPhaseResvd D.R D.Z Θ Δ Δ' where
  start := xResvd_of_xAvoids D.resvd (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ))
  pre := pendSat_resvdRun D.avoid D.resvd hΔ (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ))
  disc := discardAll_resvdRun D.resvd hΔ'
    (pendSat_avoids D.avoid hΔ (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ)))

/-- **And the invariants travel along it**: total stratification is restored at the pre-resolved
system by every main rule (`xTotStratSys_phase`), and the parameter-free invariant is kept by every
rule (`XParFreePub.mainStep`). -/
theorem SearchInv.phase (D : TermData R₀ F) {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    (hΔ' : Δ' ∈ discardAll Δ) : SearchInv R₀ F Δ' where
  ok := ((hΓ.ok.mainStep (mainSteps_sound hΘ)).preStar (pendSat_sound hΔ).1).discardStar
    (discardAll_sound hΔ')
  pre := xPreResolved_of_discardStar (discardAll_sound hΔ') (pendSat_sound hΔ).2
  avoid := discardAll_avoids hΔ'
    (pendSat_avoids D.avoid hΔ (xAvoids_of_names D.avoid hΓ.avoid (mainSteps_names hΘ)))
  tot := xTotStratSys_of_discardStar
    ((hΓ.ok.mainStep (mainSteps_sound hΘ)).preStar (pendSat_sound hΔ).1).wf (discardAll_sound hΔ')
    (xTotStratSys_phase hΓ.ok hΓ.tot (mainSteps_sound hΘ) (pendSat_sound hΔ).1 (pendSat_sound hΔ).2)
  pf := ((hΓ.pf.mainStep (mainSteps_sound hΘ)).preStar
    (hΓ.ok.mainStep (mainSteps_sound hΘ)).wf (pendSat_sound hΔ).1).discardStar
    (discardAll_sound hΔ')

end PhaseInv

/-- **The first component, read by the search**: `narrFinset`'s cardinality at the input's rules is
`narr` at the data's renamed copy, the two closures being one and the component not reading the
closure. -/
theorem xNarr_data_eq_card [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] {R₀ : RuleList S α} {F : Set (Sigma α)}
    (D : TermData R₀ F)
    (Γ : XSystem S α ι) :
    xNarr D.R Γ default = (narrFinset R₀ Γ default).card := by
  rw [← xNarr_renClosureInj (R := D.R), D.clos, xNarr_renClosureInj, card_narrFinset]

/-- **And the third**: `levelSumTest` at the input's rules is `ℓ` at the data's copy, for the same
reason. -/
theorem xLevelSum_data_eq [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt]
    [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Fintype ι] [Inhabited ι]
    [Subsingleton ι] {R₀ : RuleList S α} {F : Set (Sigma α)} (D : TermData R₀ F)
    (Γ : XSystem S α ι) : xLevelSum D.R Γ = levelSumTest R₀ Γ := by
  rw [← xLevelSum_renClosureInj (R := D.R), D.clos, xLevelSum_renClosureInj, levelSumTest_eq]

section ContextDisc

/-- **Clause (3)'s premise at the search's data**: once the first and third components have not
moved across a `Context-1` phase — read at the data's rules, which the search computes at the
input's (`xNarr_data_eq_card`, `xLevelSum_data_eq`) — the added rule's image stands at the block's
cut and
whatever rule stands there can be discarded (`exists_xDiscardable_of_context₁Prem`, read at the
data's rules through `TermData.clos`, with the source's invariants from `SearchInv`). -/
theorem context₁Data_disc [Kinds S] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι]
    [Subsingleton ι] {R₀ : RuleList S α} {F : Set (Sigma α)} (D : TermData R₀ F)
    {c₁ Γ₂ Θ Δ Δ' : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α}
    {zc : Subst S α α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hΓ : SearchInv R₀ F (c₁ ++ Γ₂))
    (hprem : XContext₁Prem (renClosureInj R₀.toRules) c₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs)
    (hΘ : Θ = xSubstFo μ (c₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
    (hmain : XMainStep (renClosureInj R₀.toRules) (c₁ ++ Γ₂) Θ)
    (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
    (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂)) :
    (∃ (Λ₁ Λ₂ : XSystem S α ι) (ρ ν : Subst S α α),
      Δ = Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂ ∧
      (xFrameList Λ₁).length = (xFrameList c₁).length) ∧
    ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList c₁).length →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N := by
  subst hΘ
  have hprem' : XContext₁Prem (renClosureInj D.R) c₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs := by
    rw [D.clos]
    exact hprem
  have hpf : XParFreePub D.R (c₁ ++ Γ₂) := by
    refine xParFreePub_renClosureInj_iff.mp ?_
    rw [D.clos]
    exact hΓ.pf
  exact exists_xDiscardable_of_context₁Prem default D.fin hprem' hΓ.ok hΓ.pre hΓ.tot hpf
    (hΓ.ok.mainStep hmain) hphase hresΔ hdis hn hl

/-- **The clause names a rule at the cut**, when the first three components have not moved: the
rule standing there has a non-variable recipe (the decomposition's context being no bare hole) and
`Discard` can remove it, so the position test does not answer `none`
(`policyCut_eq_none`). -/
theorem policyCut_eq_some_of_context₁Data [Kinds S] [DecidablePred (Kinds.Pub (S := S))]
    [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι]
    [Fintype ι] [Nonempty ι] [Subsingleton ι] {R₀ : RuleList S α} {F : Set (Sigma α)}
    (D : TermData R₀ F) {Γ c₁ Θ Δ Δ' : XSystem S α ι} {it : XItem S α ι}
    (hΓ : SearchInv R₀ F Γ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ)
    (hn : (narrFinset R₀ Δ' default).card = (narrFinset R₀ Γ default).card)
    (hl : levelSumTest R₀ Δ' = levelSumTest R₀ Γ) :
    ∃ (Λ₁ Λ₂ : XSystem S α ι) (jt : XItem S α ι),
      policyCut (xFrameList c₁).length Δ = some (Λ₁, jt, Λ₂) := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, -, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  obtain ⟨⟨Λ₁, Λ₂, ρ, ν, hΔeq, hlen⟩, hdisc⟩ := context₁Data_disc D hΓ hprem rfl hmain hphase
    hresΔ (policyAll_sound hΔ').1
    (by rw [← xNarr_data_eq_card D, ← xNarr_data_eq_card D] at hn; exact hn)
    (by rw [← xLevelSum_data_eq D, ← xLevelSum_data_eq D] at hl; exact hl)
  obtain ⟨N, hN⟩ := hdisc Λ₁ Λ₂ τ₀ _ _ hΔeq hlen
  rcases hpc : policyCut (xFrameList c₁).length Δ with _ | ⟨Λ₁', jt, Λ₂'⟩
  · exact (policyCut_eq_none hpc hΔeq hlen
      (fun y => Term.subst_ne_var_of_ne_var (ctx_subst_ne_var d hprem.hproper) y) hN).elim
  · exact ⟨Λ₁', Λ₂', jt, rfl⟩

end ContextDisc

section PhaseDrop

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

/-! ## The phases the search itself walks

The covering is only needed where the derivation's step is a *renaming* of an enumerated one. The
systems the **search** walks are the enumerators' own outputs, and there §4.5's readings are read
off the step's own data with nothing to transfer — which closes the `Context-1` case too, the
enumerator's cut being the step's own split, the clause-(3) run being at that cut and the
discardability being `context₁Data_disc`. So every phase the search takes is a phase §4.6's count
reads (`XSizePhase`), and the size bound holds along the search's own exploration.
-/

/-- **A phase of one of the four rules that add no environment rule is one the count reads.** -/
theorem xSizePhase_of_mainSteps₄ (D : TermData R₀ F) {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps₄ R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    (hΔ' : Δ' ∈ discardAll Δ) : XSizePhase (renClosureInj D.R) default Γ Δ' := by
  have hside := mainSteps₄_termSide default D.subt₀ hΘ Δ Δ'
  rw [← D.clos] at hside
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  exact ⟨Θ, Δ, hΓ.pre, D.clos ▸ mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ), hphase, hresΔ,
    discardAll_sound hΔ', hside.toW⟩

omit [∀ τ : S.Srt, Infinite (α τ)] in
/-- **And a `Context-1` phase is one too**, which is the case the covering could not carry
(`PLAN-CH4.md`'s finding 167): the step is the enumerator's own, so its cut is the split §4.5's
reading is stated at, the clause-(3) run is at that cut (`policyAll_sound`), the position is a zone
end (`stepContext₁Data_prem`) and the rule standing at the cut is discardable once the first and
third components have not moved (`context₁Data_disc`) — which is exactly the conditional premise
the reading asks for. -/
theorem xSizePhase_of_context₁Data (D : TermData R₀ F) {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv R₀ F Γ)
    (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ) :
    XSizePhase (renClosureInj D.R) default Γ Δ' := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  have hside : XTermSideW (renClosureInj D.R) default (c₁ ++ Γ₂)
      (xSubstFo μ (c₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ' := by
    rw [D.clos]
    refine xTermSideW_context₁_of_rule default d hprem.hproper hprem.hR hprem.hr hprem.hrules
      hprem.hsame hprem.hunif hprem.hsupp hprem.hxs hprem.hqfresh
      (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc))) hprem.hmgu hprem.hμfix
      (policyAll_sound hΔ') (fun hn _ hl => ?_) hzone
    exact (context₁Data_disc D hΓ hprem rfl hmain hphase hresΔ (policyAll_sound hΔ').1
      (by rw [← D.clos] at hn; rwa [xNarr_renClosureInj, xNarr_renClosureInj] at hn)
      (by rw [← D.clos] at hl; rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj] at hl)).2
  exact ⟨_, Δ, hΓ.pre, D.clos ▸ hmain, hphase, hresΔ, (policyAll_sound hΔ').1, hside⟩

/-- **The measure drops along a phase of one of the four**, the stopping condition tested at the
pre-resolved system the pre-run reaches. -/
theorem measT_lt_of_mainSteps₄ (D : TermData R₀ F) {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps₄ R₀ Γ) (hknow : xKnowSize Θ ≤ xKnowSize Γ)
    (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subsumesTest Γ Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  have hside := mainSteps₄_termSide default D.subt₀ hΘ Δ Δ'
  rw [← D.clos] at hside
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  refine measT_lt_of_phase_testedΔ_renClosureInj default D.fin D.subt D.cst hside hknow hΓ.ok hΓ.pre
    (hΓ.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ)))
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_mainSteps₄ hΘ) hΔ hΔ') hphase hresΔ
    (discardAll_sound hΔ') fun hsub => ?_
  have hsub' := xSubsumes_of_subN hsub
  rw [← subsumesTest_iff, hstop] at hsub'
  exact Bool.false_ne_true hsub'

/-- **And along a `Context-1` phase**: the `Discard` run respects clause (3) at the block's cut
(`policyAll`), the stopping condition is tested at the pre-resolved system and, when the first
three components have not moved — which the search computes — the clause names a rule at the cut
(`policyCut_eq_some_of_context₁Data`), whose cut the source must not subsume (`policyPrune`), the
rule being discardable (`context₁Data_disc`). When one of the three dropped nothing more is asked,
the measure dropping with it. -/
theorem measT_lt_of_context₁Data (D : TermData R₀ F) {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv R₀ F Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data R₀ Γ)
    (hΔ : Δ ∈ pendSat Θ) (hΔ' : Δ' ∈ policyAll (xFrameList c₁).length Δ)
    (hstop : subsumesTest Γ Δ = false)
    (hpol : policyPrune Γ (xFrameList c₁).length Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := pendSat_sound hΔ
  have hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hprem.hr
  -- the clause's premise at the cut, under the two equalities
  have hdisc := fun (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
      (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂)) =>
    context₁Data_disc D hΓ hprem rfl hmain hphase hresΔ (policyAll_sound hΔ').1 hn hl
  -- and the subsumption test at the cut, which `policyPrune` failing says is false
  have hcut : ∀ (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
      (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂))
      (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList c₁).length →
      subsumesTest (c₁ ++ Γ₂) (Λ₁ ++ Λ₂) = false := by
    intro hn hl Λ₁ Λ₂ τ M t hΔeq hlen
    obtain ⟨⟨Λ₁₀, Λ₂₀, ρ, ν, hΔeq₀, hlen₀⟩, hdisc'⟩ := hdisc hn hl
    obtain ⟨N₀, hN₀⟩ := hdisc' Λ₁₀ Λ₂₀ τ₀ _ _ hΔeq₀ hlen₀
    rcases hpc : policyCut (xFrameList c₁).length Δ with _ | ⟨Λ₁', jt, Λ₂'⟩
    · exact (policyCut_eq_none hpc hΔeq₀ hlen₀
        (fun y => Term.subst_ne_var_of_ne_var (ctx_subst_ne_var d hprem.hproper) y) hN₀).elim
    · have hfalse := policyPrune_eq_false_of hpol hpc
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
  have hsub' := xSubsumes_of_subN hsub
  rw [← subsumesTest_iff, hfalse] at hsub'
  exact Bool.false_ne_true hsub'

end PhaseDrop

/-! ## Global unsatisfiability subsumption cache -/

section Cache

/-- Structural signature of one item (invariant under variable renaming, using only constructors
and term sizes). -/
def itemSig [Inhabited ι] : XItem S α ι → Nat
  | .pub _ => 1
  | .ded _ t => 3 + 7 * (t default).size
  | .eq u v => 5 + 11 * (u default).size + 13 * (v default).size
  | .neq u v => 7 + 17 * (u default).size + 19 * (v default).size
  | .know M t => 11 + 23 * M.size + 29 * (t default).size
  | .eqn Zs M N => 13 + 31 * Zs.length + 37 * M.size + 41 * N.size
  | .norm t => 17 + 43 * (t default).size
  | .solFo _ t => 19 + 47 * (t default).size
  | .solSo _ M => 23 + 53 * M.size

/-- Structural signature of a system for hash bucketing. -/
def sysSig [Inhabited ι] (Γ : XSystem S α ι) : Nat :=
  Γ.foldl (fun h it => h * 131 + itemSig it) 0

/-- Hash-bucketed cache of systems already proved unsatisfiable, keyed by non-slack signature. -/
structure UnsatCache (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- Fixed-size hash table of unsatisfiable systems indexed by `sysSigNonSlack`. -/
  buckets : Array (List (XSystem S α ι)) := Array.replicate 256 []

namespace UnsatCache

def empty : UnsatCache S α ι := ⟨Array.replicate 256 []⟩

def Mem (c : UnsatCache S α ι) (Δ : XSystem S α ι) : Prop :=
  ∃ (i : Nat) (hi : i < c.buckets.size), Δ ∈ c.buckets[i]

def bucketOf [Inhabited ι] (c : UnsatCache S α ι) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  let n := c.buckets.size
  if h : 0 < n then c.buckets[sysSig (xDropSlack Γ) % n]'(Nat.mod_lt _ h) else []

theorem mem_of_mem_bucketOf [Inhabited ι] {c : UnsatCache S α ι} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ c.bucketOf Γ) : c.Mem Δ := by
  unfold bucketOf at h
  dsimp only at h
  split at h
  · rename_i hpos
    exact ⟨sysSig (xDropSlack Γ) % c.buckets.size, Nat.mod_lt _ hpos, h⟩
  · exact absurd h List.not_mem_nil

def contains [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (c : UnsatCache S α ι) (Γ : XSystem S α ι) : Bool :=
  (c.bucketOf Γ).any fun Δ => subsumesTest Δ Γ

theorem exists_subsumes_of_contains [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Inhabited ι] [Subsingleton ι] {c : UnsatCache S α ι} {Γ : XSystem S α ι}
    (h : c.contains Γ = true) : ∃ Δ, c.Mem Δ ∧ XSubsumes Δ Γ := by
  obtain ⟨Δ, hΔ, hsub⟩ := List.any_eq_true.mp h
  exact ⟨Δ, mem_of_mem_bucketOf hΔ, xSubsumes_of_subsumesTest hsub⟩

def insertOne [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (c : UnsatCache S α ι) (z : XSystem S α ι) : UnsatCache S α ι :=
  let n := c.buckets.size
  if h : 0 < n then
    let idx := sysSig (xDropSlack z) % n
    let b := c.buckets[idx]'(Nat.mod_lt _ h)
    if b.any (fun Δ => subsumesTest Δ z) then c
    else ⟨c.buckets.set idx (z :: b) (Nat.mod_lt _ h)⟩
  else c

theorem mem_insertOne [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    {c : UnsatCache S α ι} {z Δ : XSystem S α ι} (h : (c.insertOne z).Mem Δ) :
    c.Mem Δ ∨ Δ = z := by
  unfold insertOne at h
  dsimp only at h
  split at h
  · rename_i hpos
    split at h
    · exact Or.inl h
    · obtain ⟨i, hlt, hi⟩ := h
      simp only [Array.getElem_set] at hi
      split at hi
      · rcases List.mem_cons.mp hi with rfl | hmem
        · exact Or.inr rfl
        · exact Or.inl ⟨sysSig (xDropSlack z) % c.buckets.size, Nat.mod_lt _ hpos, hmem⟩
      · exact Or.inl ⟨i, by simpa using hlt, hi⟩
  · exact Or.inl h

def insertAll [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
    (L : List (XSystem S α ι)) (c : UnsatCache S α ι) : UnsatCache S α ι :=
  L.foldl insertOne c

theorem mem_insertAll [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] :
    ∀ (L : List (XSystem S α ι)) {c : UnsatCache S α ι} {Δ : XSystem S α ι},
      (insertAll L c).Mem Δ → c.Mem Δ ∨ Δ ∈ L
  | [], _, _, h => Or.inl h
  | z :: zs, c, Δ, h => by
    rcases mem_insertAll zs h with h1 | h2
    · rcases mem_insertOne h1 with hc | rfl
      · exact Or.inl hc
      · exact Or.inr (List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h2)

theorem not_mem_empty (Δ : XSystem S α ι) : ¬ (empty : UnsatCache S α ι).Mem Δ := by
  rintro ⟨i, hlt, hi⟩
  simp only [empty, Array.getElem_replicate] at hi
  exact List.not_mem_nil hi

end UnsatCache

end Cache

/-! ## The search -/

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **What a positive verdict at `Γ` claims**: a standard derivation from `Γ` to the system, which
passes the resolvedness test — and so is resolved, once the theory the test normalises under is
confluent (`resolved_of_test`), a hypothesis the search has no use for and leaves to its caller. -/
def Good (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ Λ : XSystem S α ι) : Prop :=
  XStdStar (renClosureInj R₀.toRules) Γ Λ ∧ resolvedTest E R₀ hsubE Λ = true

/-- **What the satisfiability search claims, which is more**: the derivation read as §4.6's count
reads it — an opening run of `Discard` and then phases of `XSizePhase` — so that the size bound
applies to the system found. The `Context-1` case is why this is the search's claim and not the
construction's: the enumerated step's cut is the split §4.5's reading is stated at, and clause (3)'s
run is at that cut (`xSizePhase_of_context₁Data`). -/
def GoodT (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ Λ : XSystem S α ι) : Prop :=
  (∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧ XStdTermStar R₀.toRules default Δ₀ Λ) ∧
    resolvedTest E R₀ hsubE Λ = true

omit [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] in
/-- **And it is the claim above**, the run being a standard derivation. -/
theorem GoodT.toGood {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules}
    {Γ Λ : XSystem S α ι} (h : GoodT E R₀ hsubE Γ Λ) : Good E R₀ hsubE Γ Λ := by
  obtain ⟨⟨Δ₀, hd, hrun⟩, htest⟩ := h
  exact ⟨hrun.toStdStar (.start hd), htest⟩

/-- **A verdict with its claim**, so that soundness is built where the derivation is. -/
abbrev Ver (E R₀ : RuleList S α) (hsubE : SubtermProperty E.toRules) (Γ : XSystem S α ι) :
    Type :=
  {v : Verdict S α ι // ∀ Λ : XSystem S α ι, v = .found Λ → GoodT E R₀ hsubE Γ Λ}

variable {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules}

/-- Two claimed verdicts combined. -/
def Ver.join {Γ : XSystem S α ι} (a b : Ver E R₀ hsubE Γ) : Ver E R₀ hsubE Γ :=
  ⟨a.1.join b.1, fun Λ h => (Verdict.join_eq_found h).elim (a.2 Λ) (b.2 Λ)⟩

/-- **Two claimed verdicts combined, the second computed only if the first exhibits no system**:
a resolved system ends the search, so what follows it is never explored. -/
def Ver.joinThen {Γ : XSystem S α ι} (a : Ver E R₀ hsubE Γ) (b : Unit → Ver E R₀ hsubE Γ) :
    Ver E R₀ hsubE Γ :=
  if a.1.isFound then a else a.join (b ())

/-- **State-threading lazy join**: threads the `UnsatCache` across branches when the first side
returns `unsat`. -/
def Ver.joinThenS {Γ : XSystem S α ι} (a : Ver E R₀ hsubE Γ × UnsatCache S α ι)
    (b : UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι) :
    Ver E R₀ hsubE Γ × UnsatCache S α ι :=
  if a.1.1.isFound then a
  else
    let r := b a.2
    (a.1.join r.1, r.2)

/-- **The verdicts of a list, joined in order and stopping at the first that exhibits a system**:
each is computed from the element and its membership, and only an exhausted list is `unsat`. -/
def Ver.joinOver {Γ : XSystem S α ι} {β : Type} :
    (L : List β) → ({x // x ∈ L} → Ver E R₀ hsubE Γ) → Ver E R₀ hsubE Γ
  | [], _ => ⟨.unsat, fun _ h => nomatch h⟩
  | x :: xs, f =>
    Ver.joinThen (f ⟨x, List.mem_cons_self ..⟩)
      fun _ => Ver.joinOver xs fun y => f ⟨y.1, List.mem_cons_of_mem x y.2⟩

/-- **State-threading lazy join over a list**, propagating the `UnsatCache` across siblings. -/
def Ver.joinOverS {Γ : XSystem S α ι} {β : Type} :
    (L : List β) → UnsatCache S α ι →
    ({x // x ∈ L} → UnsatCache S α ι → Ver E R₀ hsubE Γ × UnsatCache S α ι) →
    Ver E R₀ hsubE Γ × UnsatCache S α ι
  | [], seen, _ => (⟨.unsat, fun _ h => nomatch h⟩, seen)
  | x :: xs, seen, f =>
    Ver.joinThenS (f ⟨x, List.mem_cons_self ..⟩ seen) fun seen' =>
      Ver.joinOverS xs seen' fun y s => f ⟨y.1, List.mem_cons_of_mem x y.2⟩ s

/-- A verdict claiming nothing. -/
def Ver.silent {Γ : XSystem S α ι} (v : Verdict S α ι) (h : ∀ Λ, v ≠ .found Λ) :
    Ver E R₀ hsubE Γ :=
  ⟨v, fun Λ hv => absurd hv (h Λ)⟩

/-- **A verdict at the phase's end, read at the phase's start**: the derivation it claims is
extended by the phase in front, and whatever `Discard` steps its own opening run takes are absorbed
into that phase's own run (`XSizePhase.extend`). -/
def Ver.ofPhase {Γ Δ' : XSystem S α ι} (hok : XSysOk Γ)
    (hsize : XSizePhase (renClosureInj R₀.toRules) default Γ Δ') (v : Ver E R₀ hsubE Δ') :
    Ver E R₀ hsubE Γ :=
  ⟨v.1, fun Λ h =>
    let ⟨⟨_, hd, hrun⟩, htest⟩ := v.2 Λ h
    ⟨⟨Γ, .refl Γ,
      hrun.head (hsize.extend default (List.finite_toSet R₀) hok hd)⟩, htest⟩⟩

variable {F : Set (Sigma α)}

/-- **The recursion a phase continues with**: the search at a system the measure is smaller at,
with the invariants and the `UnsatCache`. -/
abbrev Rec (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Type :=
  ∀ Δ' : XSystem S α ι, SearchInv R₀ F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default →
    UnsatCache S α ι → Ver E R₀ hsubE Δ' × UnsatCache S α ι

/-- **One phase of the two non-rule-adding rules needed for satisfiability** (`Constrain` and
`Narrowing`, omitting `Relate` and `Context-2` per `Procedure/SatComplete.lean`): pending-set
pre-resolution to saturation, the stopping condition tested at the pre-resolved system, `Discard`
to any length, and recursion at every system reached — recording exhausted `Discard` closures into
the `UnsatCache`. -/
def phaseFour (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (rec : Rec D E hsubE Γ) (seen : UnsatCache S α ι) :
    Ver E R₀ hsubE Γ × UnsatCache S α ι :=
  Ver.joinOverS (mainStepsSat R₀ Γ) seen fun x seen₁ =>
    Ver.joinOverS (pendSat x.1) seen₁ fun y seen₂ =>
      if hsub : subsumesTest Γ y.1 = true then
        (Ver.silent .unsat (fun _ h => nomatch h), seen₂)
      else
        let r := Ver.joinOverS (discardAll y.1) seen₂ fun z seen₃ =>
          have h₄ : x.1 ∈ mainSteps₄ R₀ Γ := mem_mainSteps₄_of_mainStepsSat x.2
          have hΘ : x.1 ∈ mainSteps R₀ Γ := mem_mainSteps_of_mainSteps₄ h₄
          have hinv : SearchInv R₀ F z.1 := hΓ.phase D hΘ y.2 z.2
          have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄ D hΓ h₄ (xKnowSize_le_of_mem_mainSteps₄ h₄) y.2 z.2
              (Bool.eq_false_iff.mpr hsub)
          let r' := rec z.1 hinv hlt seen₃
          (Ver.ofPhase hΓ.ok (D.clos ▸ xSizePhase_of_mainSteps₄ D hΓ h₄ y.2 z.2) r'.1, r'.2)
        if r.1.1.isFound then r
        else (r.1, UnsatCache.insertAll (discardAll y.1) r.2)

/-- **One end of a `Context-1` phase's `Discard` run respecting clause (3)**. -/
def ctx₁End (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (rec : Rec D E hsubE Γ)
    (x : {x // x ∈ stepContext₁Data R₀ Γ}) (y : {y // y ∈ pendSat x.1.2.2})
    (hsub : subsumesTest Γ y.1 = false) (hpol : policyPrune Γ (xFrameList x.1.1).length y.1 = false)
    (z : {z // z ∈ policyAll (xFrameList x.1.1).length y.1}) (seen : UnsatCache S α ι) :
    Ver E R₀ hsubE Γ × UnsatCache S α ι :=
  let r' := rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2
      (mem_discardAll_of_policyAll z.2))
    (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub hpol) seen
  (Ver.ofPhase hΓ.ok (D.clos ▸ xSizePhase_of_context₁Data D hΓ x.2 y.2 z.2) r'.1, r'.2)

/-- **One `Context-1` phase**: the pre-resolution rules to saturation, the stopping condition
tested at the pre-resolved system, clause (3)'s pruning at the cut (`policyPrune`), and every end
of a `Discard` run respecting the clause from there (`policyAll`, `ctx₁End`) — recording exhausted
closures into the `UnsatCache`. -/
def phaseCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ)
    (rec : Rec D E hsubE Γ) (seen : UnsatCache S α ι) :
    Ver E R₀ hsubE Γ × UnsatCache S α ι :=
  Ver.joinOverS (stepContext₁Data R₀ Γ) seen fun x seen₁ =>
    Ver.joinOverS (pendSat x.1.2.2) seen₁ fun y seen₂ =>
      if hsub : subsumesTest Γ y.1 = true then
        (Ver.silent .unsat (fun _ h => nomatch h), seen₂)
      else if hpol : policyPrune Γ (xFrameList x.1.1).length y.1 = true then
        (Ver.silent .unsat (fun _ h => nomatch h), seen₂)
      else
        let r := Ver.joinOverS (policyAll (xFrameList x.1.1).length y.1) seen₂
          (ctx₁End D Γ hΓ rec x y (Bool.eq_false_iff.mpr hsub) (Bool.eq_false_iff.mpr hpol))
        if r.1.1.isFound then r
        else (r.1, UnsatCache.insertAll (policyAll (xFrameList x.1.1).length y.1) r.2)

/-- **The search from a pre-resolved system**, by well-founded recursion on §4.5's measure read at
the data `D`: the resolvedness test, early dead-branch tests, global `UnsatCache` subsumption check,
and otherwise `Constrain`/`Narrowing` followed by `Context-1`. -/
def decideFrom (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) (hΓ : SearchInv R₀ F Γ) (seen : UnsatCache S α ι) :
    Ver E R₀ hsubE Γ × UnsatCache S α ι :=
  if hres : resolvedTest E R₀ hsubE Γ = true then
    (⟨.found Γ, fun Λ h => by
      cases h
      exact ⟨⟨Γ, .refl Γ, .refl Γ⟩, hres⟩⟩, seen)
  else if !(normTest R₀ Γ && neqTest E hsubE Γ && eqTest E hsubE Γ) then
    (Ver.silent .unsat (fun _ h => nomatch h), seen)
  else if seen.contains Γ then
    (Ver.silent .unsat (fun _ h => nomatch h), seen)
  else
    Ver.joinThenS (phaseFour D Γ hΓ (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) seen)
      fun seen' => phaseCtx₁ D Γ hΓ (fun Δ' hΔ' _ s => decideFrom D E hsubE Δ' hΔ' s) seen'
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The decision**, from a system the opening `Discard` run starts at: every system that run can
end at is searched from, sharing the `UnsatCache` across roots. -/
def decideSys (D : TermData R₀ F) (E : RuleList S α) (hsubE : SubtermProperty E.toRules)
    (Γ₀ : XSystem S α ι)
    (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀) (htot : XTotStratSys Γ₀)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀) : Verdict S α ι :=
  (Ver.joinOverS (discardAll Γ₀) UnsatCache.empty fun x seen =>
    have hinv : SearchInv R₀ F x.1 := ⟨hok.discardStar (discardAll_sound x.2),
      xPreResolved_of_discardStar (discardAll_sound x.2) hpre, discardAll_avoids x.2 hav,
      xTotStratSys_of_discardStar hok.wf (discardAll_sound x.2) htot,
      hpf.discardStar (discardAll_sound x.2)⟩
    let r := decideFrom D E hsubE x.1 hinv seen
    ((⟨r.1.1, fun Λ h =>
      let ⟨⟨Δ₀, hd, hrun⟩, htest⟩ := r.1.2 Λ h
      ⟨⟨Δ₀, (discardAll_sound x.2).trans hd, hrun⟩, htest⟩⟩ :
        Ver E R₀ hsubE Γ₀), r.2)).1.1

/-- **Soundness**: a system the decision exhibits is reached from the start by a standard
derivation — read as §4.6's count reads it, so that the size bound applies to it — and passes the
resolvedness test, which is the claim the verdict carries. -/
theorem decideSys_foundT (D : TermData R₀ F) (E : RuleList S α) {hsubE : SubtermProperty E.toRules}
    {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (h : decideSys D E hsubE Γ₀ hok hav hpre htot hpf = .found Λ) : GoodT E R₀ hsubE Γ₀ Λ :=
  (Ver.joinOverS _ _ _).1.2 Λ h

/-- **And the weaker claim with it**, which is what the tool's soundness reads. -/
theorem decideSys_found (D : TermData R₀ F) (E : RuleList S α) {hsubE : SubtermProperty E.toRules}
    {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (h : decideSys D E hsubE Γ₀ hok hav hpre htot hpf = .found Λ) : Good E R₀ hsubE Γ₀ Λ :=
  (decideSys_foundT D E hok hav hpre htot hpf h).toGood

end Search

end Compute
