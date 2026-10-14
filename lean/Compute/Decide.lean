import Compute.TermSide
import Compute.NarrTest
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

**The verdicts, and what each claims.** `found Λ` exhibits a standard derivation to the resolved
system `Λ`, and that is soundness (`Good`), carried with the verdict (`Ver`) so that it is built
where the derivation is built. `unsat` says every phase was explored or pruned — the claim that the
system has no solution rests on layer 6b. `outOfFuel` is the rewriting oracle's third value: the
unifier always answers (`unifyT`), so only `resolvedTest?` can run dry. And `stuck` is where §4.5's
`Context-1` case asks for something the search cannot see established. The case asks it only when
the **first component** of the measure has not moved across the phase, and the search computes that
component (`narrFinset`, `Compute/NarrTest.lean`): when it dropped, the measure dropped and the
search recurses; when it did not, the case reads two things more — that the rule the step added is
gone by the phase's end or was there already (`hadded`, decided by `addedTest`), and — when the
source subsumes the cut — that the phase may be pruned, which the thesis' clause (3) on the order of
`Discard` steps secures (procedure.tex:7212–7217) and the development does not yet prove
(`PLAN-TOOL.md`, layer 6e). A `stuck` verdict claims nothing; it marks a case the formalisation has
not closed.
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

/-- **A list of verdicts combined**, the empty list being `unsat`: nothing to explore. -/
def Verdict.joinList : List (Verdict S α ι) → Verdict S α ι
  | [] => .unsat
  | v :: vs => v.join (joinList vs)

theorem Verdict.joinList_eq_found {vs : List (Verdict S α ι)} {Λ : XSystem S α ι}
    (h : Verdict.joinList vs = .found Λ) : Verdict.found Λ ∈ vs := by
  induction vs with
  | nil => exact absurd h (by simp [Verdict.joinList])
  | cons v vs ih =>
    rcases Verdict.join_eq_found h with h' | h'
    · exact h' ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h')

end Verdict

/-! ## The cut a `Context-1` phase is tested at

`lem:term_princ`'s `Context-1` case reads the pre-resolved system the phase reaches cut before the
item standing where the block's rule was inserted: as many non-slack items before it as the cut the
step was made at (`measT_lt_or_cut_context₁_renClosureInj`). That position pins the cut, so the
search computes it. -/

section Cut

/-- **The cut before the `k`-th non-slack item** (counting from zero), if there is one: the items
before it, the item, the items after. -/
def cutAt : Nat → XSystem S α ι → Option (XSystem S α ι × XItem S α ι × XSystem S α ι)
  | _, [] => none
  | 0, it :: Δ =>
    if it.isSlack then (cutAt 0 Δ).map (fun c => (it :: c.1, c.2.1, c.2.2)) else some ([], it, Δ)
  | k + 1, it :: Δ =>
    (cutAt (if it.isSlack then k + 1 else k) Δ).map fun c => (it :: c.1, c.2.1, c.2.2)

/-- **What the cut is**: the system split at a non-slack item with `k` non-slack items before. -/
theorem cutAt_spec : ∀ {k : Nat} {Δ Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι},
    cutAt k Δ = some (Λ₁, it, Λ₂) →
      Δ = Λ₁ ++ it :: Λ₂ ∧ it.isSlack = false ∧ (xDropSlack Λ₁).length = k
  | _, [], _, _, _, h => by simp [cutAt] at h
  | 0, jt :: Δ, Λ₁, Λ₂, it, h => by
    rw [cutAt] at h
    split at h
    case isTrue hs =>
      rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨Λ₁', it', Λ₂'⟩, hc, h⟩ := h
      rw [Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      exact ⟨rfl, hit, by rw [xDropSlack_cons_slack hs, hlen]⟩
    case isFalse hs =>
      rw [Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, Bool.eq_false_iff.mpr hs, rfl⟩
  | k + 1, jt :: Δ, Λ₁, Λ₂, it, h => by
    rw [cutAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨Λ₁', it', Λ₂'⟩, hc, h⟩ := h
    rw [Prod.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    split at hc
    case isTrue hs =>
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      exact ⟨rfl, hit, by rw [xDropSlack_cons_slack hs, hlen]⟩
    case isFalse hs =>
      obtain ⟨rfl, hit, hlen⟩ := cutAt_spec hc
      refine ⟨rfl, hit, ?_⟩
      rw [xDropSlack_cons_not_slack (Bool.eq_false_iff.mpr hs), List.length_cons, hlen]

/-- **And the cut is the only one**: a system split at a non-slack item with `k` non-slack items
before is what `cutAt k` computes. -/
theorem cutAt_eq_of {it : XItem S α ι} (hit : it.isSlack = false) :
    ∀ {Λ₁ : XSystem S α ι} {k : Nat} (Λ₂ : XSystem S α ι), (xDropSlack Λ₁).length = k →
      cutAt k (Λ₁ ++ it :: Λ₂) = some (Λ₁, it, Λ₂)
  | [], k, Λ₂, hlen => by
    rw [xDropSlack, List.filter_nil, List.length_nil] at hlen
    subst hlen
    rw [List.nil_append, cutAt]
    split
    case isTrue hs => rw [hit] at hs; exact Bool.noConfusion hs
    case isFalse => rfl
  | jt :: Λ₁, k, Λ₂, hlen => by
    rw [List.cons_append]
    by_cases hs : jt.isSlack = true
    · rw [xDropSlack_cons_slack hs] at hlen
      cases k with
      | zero =>
        rw [cutAt]
        split
        case isTrue => rw [cutAt_eq_of hit Λ₂ hlen]; rfl
        case isFalse h => exact absurd hs h
      | succ k =>
        rw [cutAt]
        split
        case isTrue => rw [cutAt_eq_of hit Λ₂ hlen]; rfl
        case isFalse h => exact absurd hs h
    · rw [Bool.not_eq_true] at hs
      rw [xDropSlack_cons_not_slack hs, List.length_cons] at hlen
      cases k with
      | zero => exact absurd hlen (by omega)
      | succ k =>
        rw [cutAt]
        split
        case isTrue h => rw [hs] at h; exact Bool.noConfusion h
        case isFalse => rw [cutAt_eq_of hit Λ₂ (Nat.succ_injective hlen)]; rfl

/-- **The cut, if a rule stands there**: the `Context-1` case has nothing to test otherwise. -/
def ruleCut (k : Nat) (Δ : XSystem S α ι) :
    Option (XSystem S α ι × XItem S α ι × XSystem S α ι) :=
  match cutAt k Δ with
  | some (Λ₁, .know M t, Λ₂) => some (Λ₁, .know M t, Λ₂)
  | _ => none

/-- A rule at the position is found. -/
theorem ruleCut_eq_some {Δ Λ₁ Λ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} {k : Nat} (hΔ : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hlen : (xDropSlack Λ₁).length = k) :
    ruleCut k Δ = some (Λ₁, XItem.know M t, Λ₂) := by
  rw [ruleCut, hΔ, cutAt_eq_of rfl Λ₂ hlen]

/-- And what is found is a rule at the position. -/
theorem ruleCut_spec {Δ Λ₁ Λ₂ : XSystem S α ι} {it : XItem S α ι} {k : Nat}
    (h : ruleCut k Δ = some (Λ₁, it, Λ₂)) :
    Δ = Λ₁ ++ it :: Λ₂ ∧ (xDropSlack Λ₁).length = k := by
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

/-! ## The subterm property, decided

The chapter assumes it of `ℛ` (Definition 2.2); a tool can check it, each right-hand side being
either a node of the left-hand side's dag other than the root, or closed and irreducible. -/

section SubtermLemmas

/-- **A node of the dag other than the root is a proper subterm.** -/
theorem isProperSubterm_of_mem_subterms {τ : S.Srt} {a : Term S α τ} :
    ∀ {τ' : S.Srt} {b : Term S α τ'}, (⟨τ, a⟩ : STerm S α) ∈ b.subterms →
      (⟨τ, a⟩ : STerm S α) ≠ ⟨τ', b⟩ → IsProperSubterm a b
  | _, .var x, h, hne => by
    rw [Term.subterms_var, Set.mem_singleton_iff] at h
    exact absurd h hne
  | _, .app f hf ts, h, hne => by
    rw [Term.subterms_app, Set.mem_insert_iff] at h
    rcases h with h | h
    · exact absurd h hne
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      by_cases heq : (⟨τ, a⟩ : STerm S α) = ⟨_, ts i⟩
      · obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp heq
        rw [heq_iff_eq] at h₂
        subst h₂
        exact IsProperSubterm.direct hf ts i
      · exact IsProperSubterm.nested hf ts i (isProperSubterm_of_mem_subterms hi heq)

end SubtermLemmas

section Ground

variable [DecidableEq (Sigma α)]

/-- **A term without variables is closed**: no substitution moves it. -/
theorem isGround_of_varFinset_eq_empty : ∀ {τ : S.Srt} {t : Term S α τ}, t.varFinset = ∅ →
    IsGround t
  | _, .var x, h => by
    rw [Term.varFinset_var] at h
    exact absurd h (Finset.singleton_ne_empty _)
  | _, .app f hf ts, h => by
    intro σ
    rw [Term.subst_app]
    congr 1
    funext i
    refine isGround_of_varFinset_eq_empty ?_ σ
    rw [Term.varFinset_app] at h
    have hsub := Finset.subset_biUnion_of_mem (s := Finset.univ) (fun j => (ts j).varFinset)
      (Finset.mem_univ i)
    rw [h] at hsub
    exact Finset.subset_empty.mp hsub

end Ground

section SubtermTest

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- Whether `a` is a proper subterm of `b`. -/
def properSubtermTest {τ τ' : S.Srt} (a : Term S α τ) (b : Term S α τ') : Bool :=
  decide ((⟨τ, a⟩ : STerm S α) ∈ Term.subtermsFinset b ∧ (⟨τ, a⟩ : STerm S α) ≠ ⟨τ', b⟩)

/-- **Whether the rules have the subterm property**, each right-hand side a proper subterm of its
left-hand side or closed and irreducible — the latter by the oracle `step?`, which is complete for
irreducibility (`step?_eq_none`). -/
def subtermPropertyTest (R : RuleList S α) : Bool :=
  R.all fun p => properSubtermTest p.rhs p.lhs ||
    (decide (p.rhs.varFinset = ∅) && (step? R p.rhs).isNone)

theorem subtermProperty_of_test {R : RuleList S α} (h : subtermPropertyTest R = true) :
    SubtermProperty R.toRules := by
  intro p hp
  have h := List.all_eq_true.mp h p (RuleList.mem_toRules.mp hp)
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · rw [properSubtermTest, decide_eq_true_eq] at h
    exact Or.inl (isProperSubterm_of_mem_subterms (Term.mem_subtermsFinset.mp h.1) h.2)
  · rw [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
    exact Or.inr ⟨isGround_of_varFinset_eq_empty h.1, step?_eq_none h.2⟩

end SubtermTest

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

section Phase

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **The four main rules that add no environment rule**, `Context-1` being enumerated apart with
the data its reading needs. -/
def mainSteps₄ (fuel : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain fuel Γ ++ stepNarrow fuel R₀ Γ ++ stepRelate Γ ++ stepContext₂ fuel R₀ Γ

theorem mem_mainSteps_of_mainSteps₄ {fuel : Nat} {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainSteps₄ fuel R₀ Γ) : Θ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact mem_mainSteps_of_constrain h
  · exact mem_mainSteps_of_narrow h
  · exact mem_mainSteps_of_relate h
  · exact mem_mainSteps_of_context₂ h

end Phase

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
and, only when the first component has not moved — which the search computes — at the cut before
the item standing where the block's rule was inserted, together with the rule's survival at the
phase's end. When the first component dropped nothing more is asked, the measure dropping with
it. -/
theorem measT_lt_of_context₁Data (D : TermData R₀ F) {fuel : Nat} {Γ c₁ Θ Δ Δ' : XSystem S α ι}
    {it : XItem S α ι} (hΓ : SearchInv F Γ) (hΘ : (c₁, it, Θ) ∈ stepContext₁Data fuel R₀ Γ)
    (hΔ : Δ ∈ preSat fuel Θ) (hΔ' : Δ' ∈ discardAll Δ) (hstop : subsumesTest Γ Δ = false)
    (hcond : (narrFinset R₀ Δ' default).card = (narrFinset R₀ Γ default).card →
      (∀ (Λ₁ Λ₂ : XSystem S α ι) (jt : XItem S α ι),
        ruleCut (xDropSlack c₁).length Δ = some (Λ₁, jt, Λ₂) →
          subsumesTest Γ (Λ₁ ++ Λ₂) = false) ∧
      addedTest Γ it Δ' = true) :
    measT D.R D.Z D.Cst Δ' default < measT D.R D.Z D.Cst Γ default := by
  obtain ⟨Γ₂, τ₀, l, r, d, rcp, rcp', zc, tv, Ys, μ, xs, rfl, hzone, rfl, rfl, hprem⟩ :=
    stepContext₁Data_prem hΘ
  have hcond' := fun (hn : xNarr D.R Δ' default = xNarr D.R (c₁ ++ Γ₂) default) =>
    hcond (by rw [← xNarr_data_eq_card D, ← xNarr_data_eq_card D]; exact hn)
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
    (fun hn => hadded_of_addedTest (hcond' hn).2) hΓ.ok hΓ.pre (hΓ.ok.mainStep hmain)
    (xPhaseResvd_of_sat D hΓ.avoid (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)) hΔ
      hΔ')
    hphase hresΔ (discardAll_sound hΔ') hzone fun hn Λ₁ Λ₂ υ₀ M t hΔeq hlen hsub => ?_
  have hrc := ruleCut_eq_some hΔeq hlen
  have hfalse := (hcond' hn).1 Λ₁ Λ₂ _ hrc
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

/-- A list of them combined. -/
def Ver.joinList {Γ : XSystem S α ι} : List (Ver E R₀ fuel Γ) → Ver E R₀ fuel Γ
  | [] => ⟨.unsat, fun _ h => nomatch h⟩
  | v :: vs => v.join (Ver.joinList vs)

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
  Ver.joinList ((mainSteps₄ fuel R₀ Γ).attach.map fun (x : {x // x ∈ mainSteps₄ fuel R₀ Γ}) =>
    if hknow : xKnowSize x.1 ≤ xKnowSize Γ then
      Ver.joinList ((preSat fuel x.1).attach.map fun (y : {y // y ∈ preSat fuel x.1}) =>
        if hsub : subsumesTest Γ y.1 = true then Ver.silent .unsat fun _ h => nomatch h
        else Ver.joinList ((discardAll y.1).attach.map fun (z : {z // z ∈ discardAll y.1}) =>
          have hΘ : x.1 ∈ mainSteps fuel R₀ Γ := mem_mainSteps_of_mainSteps₄ x.2
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ x.1 := mainSteps_sound hΘ
          have hrun : XPreStar x.1 y.1 ∧ XPreResolved y.1 := preSat_sound y.2
          have hdis : XDiscardStar y.1 z.1 := discardAll_sound z.2
          have hinv : SearchInv F z.1 := hΓ.phase D hΘ y.2 z.2
          have hlt : measT D.R D.Z D.Cst z.1 default < measT D.R D.Z D.Cst Γ default :=
            measT_lt_of_mainSteps₄ D hΓ x.2 hknow y.2 z.2 (Bool.eq_false_iff.mpr hsub)
          Ver.ofPhase hΓ.pre hstep hrun.1 hrun.2 hdis (rec z.1 hinv hlt)))
    else Ver.silent .stuck fun _ h => nomatch h)

/-- **One end of a `Context-1` phase's `Discard` run.** The first component is computed at the end
and at the source (`narrFinset`): if it dropped, the measure dropped and the search recurses; if
not, `lem:term_princ`'s two further readings decide — the cut the source must not subsume, `stuck`
if it does, pruning there being complete only through clause (3) of the thesis' standard
derivations (layer 6e), and the rule's survival (`addedTest`), `stuck` when it survives. -/
def ctx₁End (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv F Γ) (rec : Rec D E fuel Γ)
    (x : {x // x ∈ stepContext₁Data fuel R₀ Γ}) (y : {y // y ∈ preSat fuel x.1.2.2})
    (hsub : subsumesTest Γ y.1 = false) (z : {z // z ∈ discardAll y.1}) : Ver E R₀ fuel Γ :=
  if hnarr : (narrFinset R₀ z.1 default).card = (narrFinset R₀ Γ default).card then
    match hrc : ruleCut (xDropSlack x.1.1).length y.1 with
    | some (Λ₁, _, Λ₂) =>
      if hcut : subsumesTest Γ (Λ₁ ++ Λ₂) = true then Ver.silent .stuck fun _ h => nomatch h
      else if hadd : addedTest Γ x.1.2.1 z.1 = true then
        Ver.ofPhase hΓ.pre
          (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)))
          (preSat_sound y.2).1 (preSat_sound y.2).2 (discardAll_sound z.2)
          (rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2 z.2)
            (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun _ =>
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
            (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun _ =>
              ⟨fun Λ₁' Λ₂' jt' h => by
                rw [hrc] at h
                exact absurd h (by simp), hadd⟩))
      else Ver.silent .stuck fun _ h => nomatch h
  else
    Ver.ofPhase hΓ.pre
      (mainSteps_sound (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)))
      (preSat_sound y.2).1 (preSat_sound y.2).2 (discardAll_sound z.2)
      (rec z.1 (hΓ.phase D (mem_mainSteps_of_context₁ (mem_stepContext₁_of_data x.2)) y.2 z.2)
        (measT_lt_of_context₁Data D hΓ x.2 y.2 z.2 hsub fun h => absurd h hnarr))

/-- **One `Context-1` phase**: the pre-resolution rules to saturation, the stopping condition
tested at the pre-resolved system, and every end of a `Discard` run from there (`ctx₁End`). -/
def phaseCtx₁ (D : TermData R₀ F) (Γ : XSystem S α ι) (hΓ : SearchInv F Γ)
    (rec : Rec D E fuel Γ) : Ver E R₀ fuel Γ :=
  Ver.joinList ((stepContext₁Data fuel R₀ Γ).attach.map
      fun (x : {x // x ∈ stepContext₁Data fuel R₀ Γ}) =>
    Ver.joinList ((preSat fuel x.1.2.2).attach.map fun (y : {y // y ∈ preSat fuel x.1.2.2}) =>
      if hsub : subsumesTest Γ y.1 = true then Ver.silent .unsat fun _ h => nomatch h
      else Ver.joinList ((discardAll y.1).attach.map fun (z : {z // z ∈ discardAll y.1}) =>
        ctx₁End D Γ hΓ rec x y (Bool.eq_false_iff.mpr hsub) z)))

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
    Ver.join (phaseFour D Γ hΓ fun Δ' hΔ' _ => decideFrom D E fuel Δ' hΔ')
      (phaseCtx₁ D Γ hΓ fun Δ' hΔ' _ => decideFrom D E fuel Δ' hΔ')
termination_by measT D.R D.Z D.Cst Γ default
decreasing_by all_goals assumption

/-- **The decision**, from a system the opening `Discard` run starts at: every system that run can
end at is searched from, once the start is seen to be pre-resolved — as every encoded input is. -/
def decideSys (D : TermData R₀ F) (E : RuleList S α) (fuel : Nat) (Γ₀ : XSystem S α ι)
    (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) : Verdict S α ι :=
  if hpre : preResolvedTest Γ₀ = true then
    (Ver.joinList ((discardAll Γ₀).attach.map fun (x : {x // x ∈ discardAll Γ₀}) =>
      have hinv : SearchInv F x.1 := ⟨hok.discardStar (discardAll_sound x.2),
        xPreResolved_of_discardStar (discardAll_sound x.2) (preResolved_of_test hpre),
        discardAll_avoids x.2 hav⟩
      have v : Ver E R₀ fuel x.1 := decideFrom D E fuel x.1 hinv
      (⟨v.1, fun Λ h => ⟨(XStdStar.start (discardAll_sound x.2)).trans (v.2 Λ h).1,
        (v.2 Λ h).2⟩⟩ : Ver E R₀ fuel Γ₀)) : Ver E R₀ fuel Γ₀).1
  else .stuck

/-- **Soundness**: a system the decision exhibits is reached from the start by a standard
derivation and passes the resolvedness test — the claim the verdict carries. -/
theorem decideSys_found (D : TermData R₀ F) (E : RuleList S α) {fuel : Nat}
    {Γ₀ Λ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀)
    (h : decideSys D E fuel Γ₀ hok hav = .found Λ) : Good E R₀ fuel Γ₀ Λ := by
  rw [decideSys] at h
  split at h
  case isTrue => exact (Ver.joinList _).2 Λ h
  case isFalse => exact absurd h (by simp)

end Search

end Compute
