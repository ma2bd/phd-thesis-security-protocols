import Compute.TermSide
import Compute.LevelTest
import Compute.SubsumeTest
import Compute.Names
import Compute.Complete
import Procedure.Progress

/-!
# The decision: a total search over §4.5's measure

`search` (`Compute/Search.lean`) recurses on a depth and a number of phases, so its negative answer
means *not found within the bounds* and nothing about the problem. The search here recurses on
§4.5's termination measure instead (`measT`, `Procedure/TermMeasure.lean`), which `lem:term_princ`
makes drop along every phase of a standard derivation that respects the stopping condition
(`measT_lt_of_phase`). So the recursion is total, and when it exhausts the space its answer is
about the problem (`PLAN-TOOL.md`, layer 6f).

**What a phase of the search is.** From a pre-resolved system `Γ` carrying the invariants the
measure lemmas read — `XSysOk`, and the names of the reserved set absent (`SearchInv`) — one main
step `Θ` of the five enumerators, the pre-resolution rules to saturation (`preSat`), which yields
the pre-resolved systems `Δ` the thesis' phase ends its pre-run at, and a `Discard` run of any
length (`discardAll`), which yields the systems `Δ'` the phase can end at. The search recurses on
each `Δ'`.

**Where the stopping condition is tested.** `lem:term_princ` spends it at two systems per phase and
nowhere else (`measT_lt_of_phase_testedΔ`, `measT_lt_context₁_cut_renClosureInj`): at `Δ`, and
for a `Context-1` step at `Δ` **cut** at the item standing where the block's rule was inserted —
the cut whose first half has as many non-slack items as the cut the step was made at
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
6b. `outOfFuel` is the rewriting oracle's third value: the unifier always answers (`unifyT`), so
only `resolvedTest?` can run dry. And `stuck` is where §4.5's
`Context-1` case asks for something the search cannot see established. The case asks it only when
the **first three components** of the measure have not moved across the phase, and the search
computes them (`narrFinset`, `cCount`, `levelSumTest`: `Compute/NarrTest.lean`,
`Compute/LevelTest.lean`): when one dropped, the measure dropped and the search recurses; when none
did, the case reads two things more — that the rule the step added is gone by the phase's end or
was there already (`hadded`, decided by `addedTest`), and that the source does not subsume the cut.
With the clause imposed, the second fails only at a rule `Discard` cannot remove or whose recipe is
a variable, and the first only when an instance of the added rule outlived the run: the thesis
closes both by its claim that the added rule is then discardable, which the development does not
prove (`PLAN-TOOL.md`, layer 6e). A `stuck` verdict claims nothing; it marks a case the
formalisation has not closed.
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
  | /-- Every phase explored or pruned, none stuck, no oracle out of fuel. -/
    unsat : Verdict S α ι
  | /-- A `Context-1` phase whose readings the search could not establish. -/
    stuck : Verdict S α ι
  | /-- The rewriting oracle ran dry somewhere. -/
    outOfFuel : Verdict S α ι

/-- **Two verdicts combined**: a resolved system wins, `unsat` is neutral, and `stuck` beats
`outOfFuel` — both say the search cannot claim unsatisfiability, and `stuck` names the open case. -/
def Verdict.join : Verdict S α ι → Verdict S α ι → Verdict S α ι
  | .found Λ, _ => .found Λ
  | .unsat, v => v
  | .stuck, .found Λ => .found Λ
  | .stuck, _ => .stuck
  | .outOfFuel, .found Λ => .found Λ
  | .outOfFuel, .stuck => .stuck
  | .outOfFuel, _ => .outOfFuel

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

/-! ## The rule a `Context-1` step adds, at the phase's end

`lem:term_princ`'s `Context-1` case asks that the rule the step added, as the phase substitutes it,
be gone from the system the phase ends at — or that the system the step started from had it already
(`hadded`). The search decides a stronger statement: every rule of the end whose recipe and value
are instances of the added rule's is the added rule, which the source had. -/

section Added

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- Whether a term is an instance of another, across sorts. -/
def instOf {τ τ' : S.Srt} (M : Term S α τ) (M' : Term S α τ') : Bool :=
  if h : τ = τ' then (matchTerm? (h ▸ M) M').isSome else false

theorem instOf_subst {τ : S.Srt} (M : Term S α τ) (ρ : Subst S α α) :
    instOf M (M.subst ρ) = true := by
  rw [instOf]
  split
  case isFalse h => exact absurd rfl h
  case isTrue h =>
    change (matchTerm? M (M.subst ρ)).isSome = true
    obtain ⟨σ, hσ⟩ := matchTerm?_isSome (l := M) (θ := ρ) rfl
    rw [hσ]
    rfl

variable [Inhabited ι]

/-- Whether the system holds the rule, read at `default`. -/
def knowMem (Γ : XSystem S α ι) {υ : S.Srt} (M : Term S α υ) (t : Val S α ι υ) : Bool :=
  Γ.any fun it =>
    match it with
    | .know M₀ t₀ =>
      decide ((⟨_, M₀⟩ : STerm S α) = ⟨υ, M⟩ ∧ (⟨_, t₀ default⟩ : STerm S α) = ⟨υ, t default⟩)
    | _ => false

/-- **The test**: every rule of `Δ'` whose recipe and value instantiate the added rule's is excused
by the source holding the added rule. -/
def addedTest (Γ : XSystem S α ι) (it : XItem S α ι) (Δ' : XSystem S α ι) : Bool :=
  match it with
  | .know M t =>
    Δ'.all fun jt =>
      match jt with
      | .know M'' t'' => (!(instOf M M'' && instOf (t default) (t'' default))) || knowMem Γ M t
      | _ => true
  | _ => true

variable [Subsingleton ι]

theorem knowMem_sound {Γ : XSystem S α ι} {υ : S.Srt} {M : Term S α υ} {t : Val S α ι υ}
    (h : knowMem Γ M t = true) : XItem.know M t ∈ Γ := by
  rw [knowMem, List.any_eq_true] at h
  obtain ⟨it, hit, h⟩ := h
  cases it with
  | know M₀ t₀ =>
    rw [decide_eq_true_eq] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [Sigma.mk.inj_iff] at h₁ h₂
    obtain ⟨rfl, h₁⟩ := h₁
    rw [heq_iff_eq] at h₁
    rw [heq_iff_eq] at h₂
    subst h₁
    have ht : t₀ = t := funext fun j => by
      rw [Subsingleton.elim j default]
      exact h₂.2
    subst ht
    exact hit
  | _ => exact absurd h (by simp)

/-- **The test decides `hadded`**: an instance of the added rule at the phase's end puts the added
rule in the source. -/
theorem hadded_of_addedTest {Γ Δ' : XSystem S α ι} {υ : S.Srt} {M : Term S α υ}
    {t : Val S α ι υ} (h : addedTest Γ (XItem.know M t) Δ' = true) :
    ∀ ρ₁ ν₁ : Subst S α α,
      XItem.know (M.subst ρ₁) (Val.isubst (diag ν₁) t) ∈ Δ' → XItem.know M t ∈ Γ := by
  intro ρ₁ ν₁ hmem
  rw [addedTest, List.all_eq_true] at h
  have h' := h _ hmem
  rw [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h'
  rcases h' with h' | h'
  · exfalso
    rcases h' with h' | h'
    · rw [instOf_subst] at h'
      exact Bool.noConfusion h'
    · have : instOf (t default) (Val.isubst (diag ν₁) t default) = true :=
        instOf_subst (t default) ν₁
      rw [this] at h'
      exact Bool.noConfusion h'
  · exact knowMem_sound h'

end Added

/-! ## The two runs to saturation

A phase's pre-resolution run ends at a pre-resolved system and its `Discard` run anywhere. Both
runs terminate by §4.1.3's measure with `Discard`'s own line in front (`prioMeas`,
`prioMeas_lt_of_xPrioStep`), so neither needs a depth. -/

section Sat

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **The pre-resolved systems the pre-resolution rules reach**, every one of them: the system
itself if it is pre-resolved, and whatever the systems one step away reach. -/
def preSat [Nonempty ι] [Subsingleton ι] (fuel : Nat) (Θ : XSystem S α ι) :
    List (XSystem S α ι) :=
  (if preResolvedTest Θ then [Θ] else []) ++
    (preSteps fuel Θ).attach.flatMap fun x => preSat fuel x.1
termination_by prioMeas Θ
decreasing_by exact prioMeas_lt_of_xPrioStep (XPrioStep.pre (preSteps_sound x.2))

variable [Nonempty ι] [Subsingleton ι]

theorem preSat_sound {fuel : Nat} : ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
    XPreStar Θ Δ ∧ XPreResolved Δ := by
  intro Θ
  refine preSat.induct fuel (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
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

theorem preSat_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) {fuel : Nat} :
    ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ → XAvoids F Θ → XAvoids F Δ := by
  intro Θ
  refine preSat.induct fuel (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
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
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F) {fuel : Nat} :
    ∀ {Θ Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ → XAvoids F Θ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ := by
  intro Θ
  refine preSat.induct fuel (fun Θ => ∀ {Δ : XSystem S α ι}, Δ ∈ preSat fuel Θ →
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
proper and does not touch a closed right-hand side, and the renamed rules rewrite as the rules
do. -/
theorem subtermProperty_rulesRen {R : Rules S α} {ρ σ : Ren S α} (hinv : RenInv ρ σ)
    (hsub : SubtermProperty R) : SubtermProperty (rulesRen ρ R) := by
  classical
  rintro q ⟨r, hr, rfl⟩
  rcases hsub r hr with hps | ⟨hg, hn⟩
  · exact Or.inl (hps.subst ρ.toSubst)
  · refine Or.inr ⟨?_, ?_⟩
    · change IsGround (r.rhs.subst ρ.toSubst)
      rw [hg ρ.toSubst]
      exact hg
    · change Normal (rulesRen ρ R) (r.rhs.subst ρ.toSubst)
      rw [hg ρ.toSubst]
      refine normal_renClosureInj_iff.mp ?_
      rw [renClosureInj_rulesRen hinv]
      exact normal_renClosureInj_iff.mpr hn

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

/-- **What the search carries from system to system**: §4.5's bundle, pre-resolvedness, and no name
of the avoided set. -/
structure SearchInv (F : Set (Sigma α)) (Γ : XSystem S α ι) : Prop where
  /-- `XSysOk`. -/
  ok : XSysOk Γ
  /-- Pre-resolved, as every system a main rule fires on is. -/
  pre : XPreResolved Γ
  /-- Clear of the avoided names. -/
  avoid : XAvoids F Γ

end Data

section PhaseSide

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **And each has §4.5's reading.** -/
theorem mainSteps₄_termSide {R₀ : RuleList S α} (i : ι) (hsubt : SubtermProperty R₀.toRules)
    {fuel : Nat} {Γ Θ : XSystem S α ι} (h : Θ ∈ mainSteps₄ fuel R₀ Γ) (Λ₁ Λ : XSystem S α ι) :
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
theorem xPhaseResvd_of_sat (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : XAvoids F Γ) (hΘ : Θ ∈ mainSteps fuel R₀ Γ) (hΔ : Δ ∈ preSat fuel Θ)
    (hΔ' : Δ' ∈ discardAll Δ) : XPhaseResvd D.R D.Z Θ Δ Δ' where
  start := xResvd_of_xAvoids D.resvd (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ))
  pre := preSat_resvdRun D.avoid D.resvd hΔ (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ))
  disc := discardAll_resvdRun D.resvd hΔ'
    (preSat_avoids D.avoid hΔ (xAvoids_of_names D.avoid hΓ (mainSteps_names hΘ)))

/-- **And the invariants travel along it.** -/
theorem SearchInv.phase (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv F Γ) (hΘ : Θ ∈ mainSteps fuel R₀ Γ) (hΔ : Δ ∈ preSat fuel Θ)
    (hΔ' : Δ' ∈ discardAll Δ) : SearchInv F Δ' where
  ok := ((hΓ.ok.mainStep (mainSteps_sound hΘ)).preStar (preSat_sound hΔ).1).discardStar
    (discardAll_sound hΔ')
  pre := xPreResolved_of_discardStar (discardAll_sound hΔ') (preSat_sound hΔ).2
  avoid := discardAll_avoids hΔ'
    (preSat_avoids D.avoid hΔ (xAvoids_of_names D.avoid hΓ.avoid (mainSteps_names hΘ)))

end PhaseInv

/-- **The first component, read by the search**: `narrFinset`'s cardinality at the input's rules is
`narr` at the data's renamed copy, the two closures being one and the component not reading the
closure. -/
theorem xNarr_data_eq_card [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
    [Fresh S α] [Inhabited ι] {R₀ : RuleList S α} {F : Set (Sigma α)} (D : TermData R₀ F)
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

section PhaseDrop

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R₀ : RuleList S α} {F : Set (Sigma α)}

/-- **The measure drops along a phase of one of the four**, the stopping condition tested at the
pre-resolved system the pre-run reaches. -/
theorem measT_lt_of_mainSteps₄ (D : TermData R₀ F) {fuel : Nat} {Γ Θ Δ Δ' : XSystem S α ι}
    (hΓ : SearchInv F Γ) (hΘ : Θ ∈ mainSteps₄ fuel R₀ Γ) (hknow : xKnowSize Θ ≤ xKnowSize Γ)
    (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subsumesTest Γ Δ = false) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  have hside := mainSteps₄_termSide default D.subt₀ hΘ Δ Δ'
  rw [← D.clos] at hside
  obtain ⟨hphase, hresΔ⟩ := preSat_sound hΔ
  refine measT_lt_of_phase_testedΔ default D.fin D.subt D.cst hside hknow hΓ.ok hΓ.pre
    (hΓ.ok.mainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ)))
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_mainSteps₄ hΘ) hΔ hΔ') hphase hresΔ
    (discardAll_sound hΔ') fun hsub => ?_
  rw [← subsumesTest_iff, hstop] at hsub
  exact Bool.false_ne_true hsub

/-- **And along a `Context-1` phase**: the stopping condition tested at the pre-resolved system
and, only when the first three components have not moved — which the search computes — at the cut
before the item standing where the block's rule was inserted, together with the rule's survival at
the phase's end. When one of the three dropped nothing more is asked, the measure dropping with
it. -/
theorem measT_lt_of_context₁Data (D : TermData R₀ F) {fuel : Nat} {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv F Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Γ)
    (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subsumesTest Γ Δ = false)
    (hcond : (narrFinset R₀ Δ' default).card = (narrFinset R₀ Γ default).card →
      cCount Δ' = cCount Γ → levelSumTest R₀ Δ' = levelSumTest R₀ Γ →
      (∀ (Λ₁ Λ₂ : XSystem S α ι) (jt : XItem S α ι),
        ruleCut (xFrameList c₁).length Δ = some (Λ₁, jt, Λ₂) →
          subsumesTest Γ (Λ₁ ++ Λ₂) = false) ∧
      addedTest Γ it Δ' = true) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hcond' := fun (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default)
      (hc : cCount Δ' = cCount (c₁ ++ Γ₂)) (hl : xLevelSum D.R Δ' = xLevelSum D.R (c₁ ++ Γ₂)) =>
    hcond (by rw [← xNarr_data_eq_card D, ← xNarr_data_eq_card D]; exact hn) hc
      (by rw [← xLevelSum_data_eq D, ← xLevelSum_data_eq D]; exact hl)
  have hmain := mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ))
  obtain ⟨hphase, hresΔ⟩ := preSat_sound hΔ
  have hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal D.R r) := by
    refine hprem.hr.imp id (And.imp id fun hn => normal_renClosureInj_iff.mp ?_)
    rw [D.clos]
    exact hn
  refine measT_lt_context₁_cut_renClosureInj default D.fin D.subt D.cst d hprem.hproper
    (by rw [D.clos]; exact hprem.hR) hr hprem.hrules hprem.hsame hprem.hunif hprem.hsupp hprem.hxs
    hprem.hqfresh (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc)))
    (fun p hp q hq => (hprem.hμimg p hp q hq).1)
    (fun hinst => suppl_or_xNres_lt_context₁ default d (hprem.hmgu default) hprem.hunif
      hprem.hsupp hprem.hxs hprem.hrules hprem.hqfresh hprem.hr (hprem.hμfix default) hinst)
    (fun hn hc hl => hadded_of_addedTest (hcond' hn hc hl).2) hΓ.ok hΓ.pre
    (hΓ.ok.mainStep hmain)
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)) hΔ
      hΔ')
    hphase hresΔ (discardAll_sound hΔ') hzone fun hn hc hl Λ₁ Λ₂ υ₀ M t hΔeq hlen hsub => ?_
  have hrc := ruleCut_eq_some hΔeq hlen
  have hfalse := (hcond' hn hc hl).1 Λ₁ Λ₂ _ hrc
  rw [← subsumesTest_iff, hfalse] at hsub
  exact Bool.false_ne_true hsub

end PhaseDrop

/-! ## The search -/

section Search

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **What a positive verdict at `Γ` claims**: a standard derivation from `Γ` to the system, which
passes the resolvedness test — and so is resolved, once the theory the test normalises under is
confluent (`resolved_of_test`), a hypothesis the search has no use for and leaves to its caller. -/
def Good (E R₀ : RuleList S α) (fuel : Nat) (Γ Λ : XSystem S α ι) : Prop :=
  XStdStar (renClosureInj R₀.toRules) Γ Λ ∧ resolvedTest? fuel E R₀ Λ = some true

/-- **A verdict with its claim**, so that soundness is built where the derivation is. -/
abbrev Ver (E R₀ : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι) : Type :=
  {v : Verdict S α ι // ∀ Λ : XSystem S α ι, v = .found Λ → Good E R₀ fuel Γ Λ}

variable {E R₀ : RuleList S α} {fuel : Nat}

/-- Two claimed verdicts combined. -/
def Ver.join {Γ : XSystem S α ι} (a b : Ver E R₀ fuel Γ) : Ver E R₀ fuel Γ :=
  ⟨a.1.join b.1, fun Λ h => (Verdict.join_eq_found h).elim (a.2 Λ) (b.2 Λ)⟩

/-- **Two claimed verdicts combined, the second computed only if the first exhibits no system**:
a resolved system ends the search, so what follows it is never explored. -/
def Ver.joinThen {Γ : XSystem S α ι} (a : Ver E R₀ fuel Γ) (b : Unit → Ver E R₀ fuel Γ) :
    Ver E R₀ fuel Γ :=
  if a.1.isFound then a else a.join (b ())

/-- **The verdicts of a list, joined in order and stopping at the first that exhibits a system**:
each is computed from the element and its membership, and only an exhausted list is `unsat`. The
search folds this over every list it explores, so a satisfiable system costs the derivations up to
the first found and an unsatisfiable one the whole space. -/
def Ver.joinOver {Γ : XSystem S α ι} {β : Type} :
    (L : List β) → ({x // x ∈ L} → Ver E R₀ fuel Γ) → Ver E R₀ fuel Γ
  | [], _ => ⟨.unsat, fun _ h => nomatch h⟩
  | x :: xs, f =>
    Ver.joinThen (f ⟨x, List.mem_cons_self ..⟩)
      fun _ => Ver.joinOver xs fun y => f ⟨y.1, List.mem_cons_of_mem x y.2⟩

/-- A verdict claiming nothing. -/
def Ver.silent {Γ : XSystem S α ι} (v : Verdict S α ι) (h : ∀ Λ, v ≠ .found Λ) :
    Ver E R₀ fuel Γ :=
  ⟨v, fun Λ hv => absurd hv (h Λ)⟩

/-- **A verdict at the phase's end, read at the phase's start**: the derivation it claims is
extended by the phase in front. -/
def Ver.ofPhase {Γ Θ Δ Δ' : XSystem S α ι} (hpre : XPreResolved Γ)
    (hstep : XMainStep (renClosureInj R₀.toRules) Γ Θ) (hrun : XPreStar Θ Δ)
    (hres : XPreResolved Δ) (hdis : XDiscardStar Δ Δ') (v : Ver E R₀ fuel Δ') :
    Ver E R₀ fuel Γ :=
  ⟨v.1, fun Λ h => ⟨(XStdStar.phase (.refl Γ) hpre hstep hrun hres hdis).trans (v.2 Λ h).1,
    (v.2 Λ h).2⟩⟩

variable {F : Set (Sigma α)}

/-- **The recursion a phase continues with**: the search at a system the measure is smaller at,
with the invariants. -/
abbrev Rec (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι) : Type :=
  ∀ Δ' : XSystem S α ι, SearchInv F Δ' →
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default → Ver E R₀ fuel Δ'

/-- **One phase of each of the four main rules that add no environment rule**: the pre-resolution
rules to saturation, the stopping condition tested at the pre-resolved system, `Discard` to
a `Discard` run of any length, and the recursion at every system reached. -/
def phaseFour (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv F Γ)
    (rec : Rec D E fuel Γ) : Ver E R₀ fuel Γ :=
  Ver.joinOver (mainSteps₄ fuel R₀ Γ) fun x =>
    if hknow : xKnowSize x.1 ≤ xKnowSize Γ then
      Ver.joinOver (preSat fuel x.1) fun y =>
        if hsub : subsumesTest Γ y.1 = true then Ver.silent .unsat fun _ h => nomatch h
        else Ver.joinOver (discardAll y.1) fun z =>
          have hΘ : x.1 ∈ mainSteps fuel R₀ Γ := mem_mainSteps_of_mainSteps₄ x.2
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hdis : XDiscardStar y.1 z.1 := discardAll_sound z.2
          have hinv : SearchInv F z.1 := hΓ.phase D hΘ y.2 z.2
          have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄ D hΓ x.2 hknow y.2 z.2 (Bool.eq_false_iff.mpr hsub)
          Ver.ofPhase hΓ.pre hstep hrun.1 hrun.2 hdis (rec z.1 hinv hlt)
    else Ver.silent .stuck fun _ h => nomatch h

/-- **One end of a `Context-1` phase's `Discard` run.** The first three components are computed at
the end and at the source (`narrFinset`, `cCount`, `levelSumTest`): if one dropped, the measure
dropped and the search recurses; if none did, `lem:term_princ`'s two further readings decide — the
cut the source must not subsume, and the rule's survival (`addedTest`). Where the first fails the
phase is `stuck`: clause (3) prunes it when the rule at the cut can be discarded (`policyPrune`,
tested before this), so what is left is a rule at the cut that `Discard` cannot remove, or whose
recipe is a variable; where the second fails, an instance of the added rule outlived the run. -/
def ctx₁End (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv F Γ) (rec : Rec D E fuel Γ)
    (x : {x // x ∈ stepContext₁Data fuel R₀ Γ}) (y : {y // y ∈ preSat fuel x.1.2.2})
    (hsub : subsumesTest Γ y.1 = false) (z : {z // z ∈ discardAll y.1}) : Ver E R₀ fuel Γ :=
  if hall : (narrFinset R₀ z.1 default).card = (narrFinset R₀ Γ default).card ∧
      cCount z.1 = cCount Γ ∧ levelSumTest R₀ z.1 = levelSumTest R₀ Γ then
    match hrc : ruleCut (xFrameList x.1.1).length y.1 with
    | some (Λ₁, _, Λ₂) =>
      if hcut : subsumesTest Γ (Λ₁ ++ Λ₂) = true then Ver.silent .stuck fun _ h => nomatch h
      else if hadd : addedTest Γ x.1.2.1 z.1 = true then
        Ver.ofPhase hΓ.pre
          (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)))
          (preSat_sound y.2).1 (preSat_sound y.2).2 (discardAll_sound z.2)
          (rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2 z.2)
            (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun _ _ _ =>
              ⟨fun Λ₁' Λ₂' jt' h => by
                rw [hrc, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -, rfl⟩ := h
                exact Bool.eq_false_iff.mpr hcut, hadd⟩))
      else Ver.silent .stuck fun _ h => nomatch h
    | none =>
      if hadd : addedTest Γ x.1.2.1 z.1 = true then
        Ver.ofPhase hΓ.pre
          (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)))
          (preSat_sound y.2).1 (preSat_sound y.2).2 (discardAll_sound z.2)
          (rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2 z.2)
            (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun _ _ _ =>
              ⟨fun Λ₁' Λ₂' jt' h => by
                rw [hrc] at h
                exact absurd h (by simp), hadd⟩))
      else Ver.silent .stuck fun _ h => nomatch h
  else
    Ver.ofPhase hΓ.pre
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)))
      (preSat_sound y.2).1 (preSat_sound y.2).2 (discardAll_sound z.2)
      (rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2 z.2)
        (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun hn hc hl => absurd ⟨hn, hc, hl⟩ hall))

/-- **One `Context-1` phase**: the pre-resolution rules to saturation, the stopping condition
tested at the pre-resolved system, clause (3)'s pruning at the cut (`policyPrune`), and every end
of a `Discard` run respecting the clause from there (`policyAll`, `ctx₁End`). -/
def phaseCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv F Γ)
    (rec : Rec D E fuel Γ) : Ver E R₀ fuel Γ :=
  Ver.joinOver (stepContext₁Data fuel R₀ Γ) fun x =>
    Ver.joinOver (preSat fuel x.1.2.2) fun y =>
      if hsub : subsumesTest Γ y.1 = true then Ver.silent .unsat fun _ h => nomatch h
      else if policyPrune Γ (xFrameList x.1.1).length y.1 = true then
        Ver.silent .unsat fun _ h => nomatch h
      else Ver.joinOver (policyAll (xFrameList x.1.1).length y.1) fun z =>
        ctx₁End D Γ hΓ rec x y (Bool.eq_false_iff.mpr hsub)
          ⟨z.1, mem_discardAll_of_policyAll z.2⟩

/-- **The search from a pre-resolved system**, by well-founded recursion on §4.5's measure read at
the data `D`: the resolvedness test, and if it fails one phase of each enumerated main step — the
four rules that add no environment rule, then `Context-1` — the recursion continuing at every
system a phase ends at, where the measure is smaller. -/
def decideFrom (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ : XSystem S α ι)
    (hΓ : SearchInv F Γ) : Ver E R₀ fuel Γ :=
  match hres : resolvedTest? fuel E R₀ Γ with
  | some true => ⟨.found Γ, fun Λ h => by
      cases h
      exact ⟨.refl Γ, hres⟩⟩
  | none => Ver.silent .outOfFuel fun _ h => nomatch h
  | some false =>
    Ver.joinThen (phaseFour D Γ hΓ fun Δ' hΔ' _ => decideFrom D E fuel Δ' hΔ')
      fun _ => phaseCtx₁ D Γ hΓ fun Δ' hΔ' _ => decideFrom D E fuel Δ' hΔ'
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The decision**, from a system the opening `Discard` run starts at: every system that run can
end at is searched from, once the start is seen to be pre-resolved — as every encoded input is. -/
def decideSys (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ₀ : XSystem S α ι)
    (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) : Verdict S α ι :=
  if hpre : preResolvedTest Γ₀ = true then
    (Ver.joinOver (discardAll Γ₀) fun x =>
      have hinv : SearchInv F x.1 := ⟨hok.discardStar (discardAll_sound x.2),
        xPreResolved_of_discardStar (discardAll_sound x.2) (preResolved_of_test hpre),
        discardAll_avoids x.2 hav⟩
      have v : Ver E R₀ fuel x.1 := decideFrom D E fuel x.1 hinv
      (⟨v.1, fun Λ h => ⟨(XStdStar.start (discardAll_sound x.2)).trans (v.2 Λ h).1,
        (v.2 Λ h).2⟩⟩ : Ver E R₀ fuel Γ₀) : Ver E R₀ fuel Γ₀).1
  else .stuck

/-- **Soundness**: a system the decision exhibits is reached from the start by a standard
derivation and passes the resolvedness test — the claim the verdict carries. -/
theorem decideSys_found (D : TermData R₀ F) (E : RuleList S α) {fuel : Nat}
    {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀)
    (h : decideSys D E fuel Γ₀ hok hav = .found Λ) : Good E R₀ fuel Γ₀ Λ := by
  rw [decideSys] at h
  split at h
  case isTrue => exact (Ver.joinOver _ _).2 Λ h
  case isFalse => exact absurd h (by simp)

end Search

end Compute
