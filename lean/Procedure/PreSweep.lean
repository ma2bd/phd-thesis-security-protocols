import Procedure.PrePhase

/-!
# Pending-set pre-resolution sweep

Pre-resolution over an ordered constraint system `(Σ, P)`, where `P : Finset (Sigma α)` names the
second-order variables of constraints that are still *pending*. Keeping the item sequence fixed
preserves `XSysWF` and positional arities throughout, with no segments, no frontier rewinds, and no
drain phase (`PLAN-CH4.md`, "Item 3, design (A) validated").

**The sweep.** Given `(Γ, P)`, locate the leftmost deduction constraint `X ▷? t` in `Γ` with
`X ∈ P` (`findPending Γ P`):

* If none exists, every constraint of `Γ` is outside `P`, and the invariant `XPendInv Γ P` yields
  `XPreResolved Γ` directly (`xPreResolved_of_findPending_none`).
* If another constraint `X' ▷? t` in `Γ` carries the same value `t` (searching left of `X` first,
  then right of `X`), apply the deterministic `Coalesce` resolving the later of the two to the
  earlier.
* Otherwise, if `t` is an application, apply `Imitate`, `Project`, or `Fail` at this single
  position — removing the *which-item* search entirely.
* Otherwise `t` is a variable that no other constraint shares: drop `X` from `P` (`P.erase X`),
  leaving `Γ` unchanged and preserving `XPendInv`.

**Re-opening.** After any transformation `Γ ⟹ Δ`, `XPendNext Γ Δ P P'` says that every constraint
of `Δ` not already present unchanged in `Γ` — newly created constraints and constraints whose value
a unifier moved — belongs to `P'`. That single condition preserves `XPendInv` uniformly across all
ten rules (`XPendInv.of_next`), and is met both by the computable `pendNext` of `Compute/PreSweep`
and by the explicit syntactic re-opening clauses of §4.1.

**Completeness.** `exists_pendResolved_of_preData` and `exists_pendResolved_of_single` reassemble
the pre-resolution phase over the leftmost-pending sweep by well-founded induction on
`(preMeas Γ, P.card)`, reusing `Procedure/PrePhase.lean`'s per-position lemmas
`exists_pre_step_of_same` and `exists_pre_step_of_app` unchanged.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Pending-set invariant and re-opening -/

section Invariant

variable [DecidableEq (Sigma α)]

/-- The second-order variables of deduction constraints in `Γ`, as a finite set. -/
def xDedVars (Γ : XSystem S α ι) : Finset (Sigma α) :=
  (Γ.filterMap XItem.dedVar).toFinset

@[simp] theorem mem_xDedVars {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xDedVars Γ ↔ p ∈ xDed Γ := by
  simp only [xDedVars, xDed, List.mem_toFinset, List.mem_filterMap, List.mem_map,
    Set.mem_ofPred_eq]

/-- **The pending-set invariant**: every constraint outside `P` has a variable right-hand side, and
any two constraints outside `P` at distinct positions cover disjoint variables. When no constraint
of `Γ` lies in `P`, this coincides with `XPreResolved Γ`. -/
structure XPendInv (Γ : XSystem S α ι) (P : Finset (Sigma α)) : Prop where
  /-- Every non-pending constraint has a variable right-hand side. -/
  varRhs : ∀ {τ : S.Srt} (X : α τ) (t : Val S α ι τ),
    XItem.ded X t ∈ Γ → (⟨τ, X⟩ : Sigma α) ∉ P → XItem.VarRhs (XItem.ded X t)
  /-- Distinct non-pending constraints cover disjoint variables. -/
  disj : ∀ {τ₁ τ₂ : S.Srt} (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (X₁ : α τ₁) (t₁ : Val S α ι τ₁)
    (X₂ : α τ₂) (t₂ : Val S α ι τ₂),
    Γ = Γ₁ ++ XItem.ded X₁ t₁ :: (Γ₂ ++ XItem.ded X₂ t₂ :: Γ₃) →
    (⟨τ₁, X₁⟩ : Sigma α) ∉ P → (⟨τ₂, X₂⟩ : Sigma α) ∉ P →
    Disjoint (XItem.covered (XItem.ded X₁ t₁)) (XItem.covered (XItem.ded X₂ t₂))

/-- Every pre-resolved system satisfies `XPendInv` for any pending set (in particular `∅`). -/
theorem xPendInv_of_preResolved {Γ : XSystem S α ι} (hpre : XPreResolved Γ)
    (P : Finset (Sigma α)) : XPendInv Γ P where
  varRhs _ _ hit _ := hpre.varRhs _ hit
  disj Γ₁ Γ₂ Γ₃ _ _ _ _ hdec _ _ := hpre.disj Γ₁ Γ₂ Γ₃ _ _ hdec

/-- Marking all constraints of `Γ` pending trivially satisfies `XPendInv`. -/
theorem xPendInv_all (Γ : XSystem S α ι) : XPendInv Γ (xDedVars Γ) where
  varRhs X _ hit hnot :=
    absurd (mem_xDedVars.mpr (mem_xDed_of_mem hit)) hnot
  disj _ _ _ X₁ t₁ _ _ hdec hnot _ := by
    have hit : XItem.ded X₁ t₁ ∈ Γ := by
      rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
    exact absurd (mem_xDedVars.mpr (mem_xDed_of_mem hit)) hnot

/-- **When no constraint is pending, `XPendInv` is pre-resolvedness.** -/
theorem xPreResolved_of_xPendInv {Γ : XSystem S α ι} {P : Finset (Sigma α)}
    (hinv : XPendInv Γ P)
    (hnone : ∀ it ∈ Γ, ∀ p : Sigma α, XItem.dedVar it = some p → p ∉ P) :
    XPreResolved Γ where
  varRhs it hit := by
    cases it with
    | ded X t => exact hinv.varRhs X t hit (hnone _ hit _ rfl)
    | _ => trivial
  disj Γ₁ Γ₂ Γ₃ it it' hdec := by
    cases it with
    | ded X₁ t₁ =>
      cases it' with
      | ded X₂ t₂ =>
        have h1 : XItem.ded X₁ t₁ ∈ Γ := by
          rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have h2 : XItem.ded X₂ t₂ ∈ Γ := by
          rw [hdec]
          exact List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
        exact hinv.disj Γ₁ Γ₂ Γ₃ X₁ t₁ X₂ t₂ hdec (hnone _ h1 _ rfl) (hnone _ h2 _ rfl)
      | _ => simp [XItem.covered]
    | _ => simp [XItem.covered]

/-- **Sound re-opening across a step `Γ ⟹ Δ`**: every constraint of `Δ` not in `P'` was already
present unchanged in `Γ` and already outside `P`. -/
def XPendNext (Γ Δ : XSystem S α ι) (P P' : Finset (Sigma α)) : Prop :=
  ∀ {τ : S.Srt} (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Δ →
    (⟨τ, X⟩ : Sigma α) ∉ P' → XItem.ded X t ∈ Γ ∧ (⟨τ, X⟩ : Sigma α) ∉ P

/-- Two distinct items in a list occur in one of the two orders. -/
private theorem exists_split_two_of_ne {α' : Type*} {L : List α'} {a b : α'}
    (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) :
    (∃ L₁ L₂ L₃, L = L₁ ++ a :: (L₂ ++ b :: L₃)) ∨
      (∃ L₁ L₂ L₃, L = L₁ ++ b :: (L₂ ++ a :: L₃)) := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with h | hb'
      · exact absurd h.symm hne
      · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem hb'
        exact Or.inl ⟨[], L₂, L₃, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem ha'
        exact Or.inr ⟨[], L₂, L₃, rfl⟩
      · rcases ih ha' hb' with ⟨L₁, L₂, L₃, rfl⟩ | ⟨L₁, L₂, L₃, rfl⟩
        · exact Or.inl ⟨x :: L₁, L₂, L₃, rfl⟩
        · exact Or.inr ⟨x :: L₁, L₂, L₃, rfl⟩

/-- Distinct positions in a well-formed system carry distinct constraint variables. -/
theorem ded_ne_of_split [Kinds S] {Γ Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ₁ τ₂ : S.Srt}
    {X₁ : α τ₁} {t₁ : Val S α ι τ₁} {X₂ : α τ₂} {t₂ : Val S α ι τ₂}
    (hwf : XSysWF Γ) (hdec : Γ = Γ₁ ++ XItem.ded X₁ t₁ :: (Γ₂ ++ XItem.ded X₂ t₂ :: Γ₃)) :
    (⟨τ₁, X₁⟩ : Sigma α) ≠ ⟨τ₂, X₂⟩ := by
  intro heq
  have h1 : (⟨τ₁, X₁⟩ : Sigma α) ∉ xIntro (Γ₂ ++ XItem.ded X₂ t₂ :: Γ₃) :=
    (not_mem_xIntro_of_intro (hdec ▸ hwf) (by simp [XItem.intro, XItem.bound])).2
  refine h1 (heq ▸ mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_self ..)) ?_)
  simp [XItem.intro, XItem.bound]

/-- **Universal preservation of `XPendInv`**: any sound re-opening `XPendNext Γ Δ P P'` preserves
the invariant whenever `Δ` is well formed — one theorem for all ten rules. -/
theorem XPendInv.of_next [Kinds S] {Γ Δ : XSystem S α ι} {P P' : Finset (Sigma α)}
    (hinv : XPendInv Γ P) (hwf : XSysWF Δ) (hnext : XPendNext Γ Δ P P') : XPendInv Δ P' where
  varRhs X t hit hnot :=
    let ⟨hitΓ, hnotP⟩ := hnext X t hit hnot
    hinv.varRhs X t hitΓ hnotP
  disj Δ₁ Δ₂ Δ₃ X₁ t₁ X₂ t₂ hdec hnot₁ hnot₂ := by
    have hit₁ : XItem.ded X₁ t₁ ∈ Δ := by
      rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hit₂ : XItem.ded X₂ t₂ ∈ Δ := by
      rw [hdec]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨h1Γ, h1P⟩ := hnext X₁ t₁ hit₁ hnot₁
    obtain ⟨h2Γ, h2P⟩ := hnext X₂ t₂ hit₂ hnot₂
    have hneV : (⟨_, X₁⟩ : Sigma α) ≠ ⟨_, X₂⟩ := ded_ne_of_split hwf hdec
    have hne : (XItem.ded X₁ t₁ : XItem S α ι) ≠ XItem.ded X₂ t₂ := by
      intro hc
      exact hneV (by rw [← Option.some.injEq]; exact congrArg XItem.dedVar hc)
    rcases exists_split_two_of_ne h1Γ h2Γ hne with ⟨A, B, C, hΓ⟩ | ⟨A, B, C, hΓ⟩
    · exact hinv.disj A B C X₁ t₁ X₂ t₂ hΓ h1P h2P
    · exact (hinv.disj A B C X₂ t₂ X₁ t₁ hΓ h2P h1P).symm

/-- **Syntactic re-opening for any first-order substitution**: constraints of `Γ` whose value
mentions a variable in `xs` are re-opened, and every other constraint is unchanged. -/
def xReopenFo (Γ : XSystem S α ι) (xs : Finset (Sigma α)) [Fintype ι] : Finset (Sigma α) :=
  (Γ.filterMap fun
    | .ded X t => if (Val.varsFinset t ∩ xs).Nonempty then some ⟨_, X⟩ else none
    | _ => none).toFinset

theorem mem_xReopenFo [Fintype ι] {Γ : XSystem S α ι} {xs : Finset (Sigma α)}
    {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (hit : XItem.ded X t ∈ Γ)
    {p : Sigma α} (hp : p ∈ Val.vars t) (hpx : p ∈ xs) :
    (⟨τ, X⟩ : Sigma α) ∈ xReopenFo Γ xs := by
  rw [xReopenFo, List.mem_toFinset, List.mem_filterMap]
  refine ⟨XItem.ded X t, hit, ?_⟩
  have hne : (Val.varsFinset t ∩ xs).Nonempty :=
    ⟨p, Finset.mem_inter.mpr ⟨Val.mem_varsFinset hp, hpx⟩⟩
  simp [hne]

/-- Applying a first-order substitution `μ` supported in `xs` satisfies `XPendNext` when
`xReopenFo Γ xs` is added to `P`. -/
theorem xPendNext_substFo [Fintype ι] {Γ recs : XSystem S α ι} {μ : Subst S α α}
    {xs P : Finset (Sigma α)} (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hrecs : ∀ {τ : S.Srt} (X : α τ) (t : Val S α ι τ), XItem.ded X t ∉ recs) :
    XPendNext Γ (xSubstFo μ Γ ++ recs) P (P ∪ xReopenFo Γ xs) := by
  intro τ X t hit hnot
  rw [Finset.mem_union, not_or] at hnot
  rcases List.mem_append.mp hit with hmem | hmem
  · obtain ⟨it, hitΓ, heq⟩ := List.mem_map.mp hmem
    cases it with
    | @ded υ Y u =>
      simp only [XItem.substFo, XItem.ded.injEq] at heq
      obtain ⟨rfl, hYX, hut⟩ := heq
      cases eq_of_heq hYX
      cases eq_of_heq hut
      have hfix : Val.isubst (diag μ) u = u := by
        funext i
        refine Term.subst_eq_self_of_eq_var fun q hq => ?_
        refine hsupp q fun hqx => hnot.2 (mem_xReopenFo hitΓ ?_ hqx)
        exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hq⟩
      rw [hfix]
      exact ⟨hitΓ, hnot.1⟩
    | _ => simp [XItem.substFo] at heq
  · exact absurd hmem (hrecs X t)

end Invariant

/-! ## Finding the leftmost pending constraint -/

section FindPending

variable [DecidableEq (Sigma α)]

/-- **Locate the leftmost pending constraint in `Γ`**: the first `XItem.ded X t` whose variable
belongs to `P`, splitting `Γ` at that position. -/
def findPending : XSystem S α ι → Finset (Sigma α) →
    Option (XSystem S α ι × XItem S α ι × XSystem S α ι)
  | [], _ => none
  | it :: rest, P =>
    match XItem.dedVar it with
    | some p =>
      if p ∈ P then some ([], it, rest)
      else (findPending rest P).map fun s => (it :: s.1, s.2.1, s.2.2)
    | none => (findPending rest P).map fun s => (it :: s.1, s.2.1, s.2.2)

/-- Specification of `findPending = some`: exact decomposition, pending deduction item, and no
pending deduction item in the prefix. -/
theorem findPending_eq_some : ∀ {Γ Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    {P : Finset (Sigma α)}, findPending Γ P = some (Γ₁, it, Γ₂) →
    Γ = Γ₁ ++ it :: Γ₂ ∧
      (∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
        it = XItem.ded X t ∧ (⟨τ, X⟩ : Sigma α) ∈ P) ∧
      ∀ jt ∈ Γ₁, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ P
  | [], _, _, _, _, h => by simp [findPending] at h
  | x :: rest, Γ₁, Γ₂, it, P, h => by
    unfold findPending at h
    cases hdv : XItem.dedVar x with
    | none =>
      rw [hdv] at h
      obtain ⟨⟨A, j, B⟩, hf, heq⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ heq
      obtain ⟨hrest, hded, hpre⟩ := findPending_eq_some hf
      refine ⟨by rw [hrest]; rfl, hded, fun jt hjt p hp => ?_⟩
      rcases List.mem_cons.mp hjt with rfl | hjt'
      · rw [hdv] at hp; simp at hp
      · exact hpre jt hjt' p hp
    | some q =>
      rw [hdv] at h
      by_cases hq : q ∈ P
      · simp only [hq, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ h
        cases x with
        | ded X t =>
          simp only [XItem.dedVar, Option.some.injEq] at hdv
          subst hdv
          exact ⟨rfl, ⟨_, X, t, rfl, hq⟩, fun _ hm => by simp at hm⟩
        | _ => simp [XItem.dedVar] at hdv
      · simp only [hq, ↓reduceIte] at h
        obtain ⟨⟨A, j, B⟩, hf, heq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ heq
        obtain ⟨hrest, hded, hpre⟩ := findPending_eq_some hf
        refine ⟨by rw [hrest]; rfl, hded, fun jt hjt p hp => ?_⟩
        rcases List.mem_cons.mp hjt with rfl | hjt'
        · rw [hdv, Option.some.injEq] at hp; exact hp ▸ hq
        · exact hpre jt hjt' p hp

/-- Specification of `findPending = none`: no constraint in `Γ` belongs to `P`. -/
theorem findPending_eq_none : ∀ {Γ : XSystem S α ι} {P : Finset (Sigma α)},
    findPending Γ P = none ↔ ∀ it ∈ Γ, ∀ p : Sigma α, XItem.dedVar it = some p → p ∉ P
  | [], _ => by simp [findPending]
  | x :: rest, P => by
    unfold findPending
    cases hdv : XItem.dedVar x with
    | none =>
      simp only [Option.map_eq_none_iff, findPending_eq_none]
      constructor
      · intro h it hit p hp
        rcases List.mem_cons.mp hit with rfl | hit'
        · rw [hdv] at hp; simp at hp
        · exact h it hit' p hp
      · intro h it hit p hp
        exact h it (List.mem_cons_of_mem _ hit) p hp
    | some q =>
      by_cases hq : q ∈ P
      · simp only [hq, ↓reduceIte, reduceCtorEq, false_iff, not_forall, Classical.not_not]
        exact ⟨x, List.mem_cons_self .., q, hdv, hq⟩
      · simp only [hq, ↓reduceIte, Option.map_eq_none_iff, findPending_eq_none]
        constructor
        · intro h it hit p hp
          rcases List.mem_cons.mp hit with rfl | hit'
          · rw [hdv, Option.some.injEq] at hp; exact hp ▸ hq
          · exact h it hit' p hp
        · intro h it hit p hp
          exact h it (List.mem_cons_of_mem _ hit) p hp

/-- **When `findPending Γ P = none`, the invariant makes `Γ` pre-resolved.** -/
theorem xPreResolved_of_findPending_none {Γ : XSystem S α ι} {P : Finset (Sigma α)}
    (hinv : XPendInv Γ P) (hnone : findPending Γ P = none) : XPreResolved Γ :=
  xPreResolved_of_xPendInv hinv (findPending_eq_none.mp hnone)

end FindPending

/-! ## Leftmost `Coalesce` partner and dropping a settled constraint -/

section PartnerDef

/-- A constraint `X' ▷? t` in `Γ₁` is the **leftmost partner** of `X ▷? t` when `X' ≠ X` and no
earlier constraint in `Γ₁` carries `t` with a variable different from `X`. -/
def IsLeftPartner (Γ₁ : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ)
    (A B : XSystem S α ι) (X' : α τ) : Prop :=
  Γ₁ = A ++ XItem.ded X' t :: B ∧ (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ ∧
    ∀ (Y : α τ), XItem.ded Y t ∈ A → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩

/-- A constraint `X' ▷? t` in `Γ₂` is the **leftmost right partner** of `X ▷? t` when no partner
stands in `Γ₁`, `X' ≠ X`, and no earlier constraint in `Γ₂` carries `t` with a variable different
from `X`. -/
def IsRightPartner (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ)
    (B C : XSystem S α ι) (X' : α τ) : Prop :=
  Γ₂ = B ++ XItem.ded X' t :: C ∧ (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ ∧
    (∀ (Y : α τ), XItem.ded Y t ∈ Γ₁ → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩) ∧
    (∀ (Y : α τ), XItem.ded Y t ∈ B → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩)

/-- No other constraint in `Γ₁` or `Γ₂` asks for the same value `t`. -/
def NoPartner (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) : Prop :=
  (∀ (Y : α τ), XItem.ded Y t ∈ Γ₁ → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩) ∧
    (∀ (Y : α τ), XItem.ded Y t ∈ Γ₂ → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩)

private theorem exists_leftmost_in_list {L : XSystem S α ι} {τ : S.Srt} (X : α τ)
    (t : Val S α ι τ) :
    (∃ A B X', L = A ++ XItem.ded X' t :: B ∧ (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ ∧
      ∀ Y : α τ, XItem.ded Y t ∈ A → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩) ∨
      (∀ Y : α τ, XItem.ded Y t ∈ L → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩) := by
  classical
  induction L with
  | nil => exact Or.inr fun _ h => by simp at h
  | cons it rest ih =>
    by_cases hhead : ∃ X' : α τ, it = XItem.ded X' t ∧ (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩
    · obtain ⟨X', rfl, hne⟩ := hhead
      exact Or.inl ⟨[], rest, X', rfl, hne, fun _ h => by simp at h⟩
    · rcases ih with ⟨A, B, X', rfl, hne, hA⟩ | hnone
      · refine Or.inl ⟨it :: A, B, X', rfl, hne, fun Y hY => ?_⟩
        rcases List.mem_cons.mp hY with rfl | hY'
        · by_contra hc; exact hhead ⟨Y, rfl, hc⟩
        · exact hA Y hY'
      · refine Or.inr fun Y hY => ?_
        rcases List.mem_cons.mp hY with rfl | hY'
        · by_contra hc; exact hhead ⟨Y, rfl, hc⟩
        · exact hnone Y hY'

/-- **Trichotomy for a constraint in hand**: either it has a leftmost partner to its left, or none
to its left and a leftmost partner to its right, or no partner anywhere in the system. -/
theorem partner_trichotomy (Γ₁ Γ₂ : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    (∃ A B X', IsLeftPartner Γ₁ X t A B X') ∨
      (∃ B C X', IsRightPartner Γ₁ Γ₂ X t B C X') ∨
      NoPartner Γ₁ Γ₂ X t := by
  rcases exists_leftmost_in_list (L := Γ₁) X t with ⟨A, B, X', h1, h2, h3⟩ | hnoL
  · exact Or.inl ⟨A, B, X', h1, h2, h3⟩
  · rcases exists_leftmost_in_list (L := Γ₂) X t with ⟨B, C, X', h1, h2, h3⟩ | hnoR
    · exact Or.inr (Or.inl ⟨B, C, X', h1, h2, hnoL, h3⟩)
    · exact Or.inr (Or.inr ⟨hnoL, hnoR⟩)

end PartnerDef

section Partner

variable [DecidableEq (Sigma α)]

/-- **Dropping a variable constraint with no partner preserves `XPendInv`.** -/
theorem XPendInv.erase_of_noPartner [Kinds S] [Nonempty ι] {Γ Γ₁ Γ₂ : XSystem S α ι}
    {P : Finset (Sigma α)} {τ : S.Srt} {X x : α τ}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun _ => Term.var x) :: Γ₂)
    (hinv : XPendInv Γ P) (hwf : XSysWF Γ)
    (hno : NoPartner Γ₁ Γ₂ X (fun _ => Term.var x)) :
    XPendInv Γ (P.erase ⟨τ, X⟩) where
  varRhs Y u hit hnot := by
    rw [Finset.mem_erase, not_and_or] at hnot
    rcases hnot with hEq | hnotP
    · rw [Classical.not_not] at hEq
      have hXmem : XItem.ded X (fun _ => Term.var x) ∈ Γ := by
        rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hsame : (XItem.ded Y u : XItem S α ι) = XItem.ded X (fun _ => Term.var x) := by
        by_contra hne
        rcases exists_split_two_of_ne hit hXmem hne with ⟨A, B, C, hΓ⟩ | ⟨A, B, C, hΓ⟩
        · exact ded_ne_of_split hwf hΓ hEq
        · exact ded_ne_of_split hwf hΓ hEq.symm
      rw [hsame]
      exact ⟨x, rfl⟩
    · exact hinv.varRhs Y u hit hnotP
  disj A B C X₁ t₁ X₂ t₂ hsplit hnot₁ hnot₂ := by
    have hne : (⟨_, X₁⟩ : Sigma α) ≠ ⟨_, X₂⟩ := ded_ne_of_split hwf hsplit
    rw [Finset.mem_erase, not_and_or] at hnot₁ hnot₂
    have hitOf (υ : S.Srt) (Y : α υ) (u : Val S α ι υ) (hmem : XItem.ded Y u ∈ Γ)
        (hEq : (⟨υ, Y⟩ : Sigma α) = ⟨τ, X⟩) :
        (XItem.ded Y u : XItem S α ι) = XItem.ded X (fun _ => Term.var x) := by
      have hXmem : XItem.ded X (fun _ => Term.var x) ∈ Γ := by
        rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
      by_contra hneq
      rcases exists_split_two_of_ne hmem hXmem hneq with ⟨D, E, F, hΓ⟩ | ⟨D, E, F, hΓ⟩
      · exact ded_ne_of_split hwf hΓ hEq
      · exact ded_ne_of_split hwf hΓ hEq.symm
    have hmem₁ : XItem.ded X₁ t₁ ∈ Γ := by
      rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hmem₂ : XItem.ded X₂ t₂ ∈ Γ := by
      rw [hsplit]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    have hdisjWithX (υ : S.Srt) (Y : α υ) (u : Val S α ι υ) (hmem : XItem.ded Y u ∈ Γ)
        (hnotY : (⟨υ, Y⟩ : Sigma α) ∉ P) (hneY : (⟨υ, Y⟩ : Sigma α) ≠ ⟨τ, X⟩) :
        Disjoint (XItem.covered (XItem.ded X (fun _ : ι => Term.var x)))
          (XItem.covered (XItem.ded Y u)) := by
      obtain ⟨y, rfl⟩ := hinv.varRhs Y u hmem hnotY
      rw [Set.disjoint_left]
      intro p hpX hpY
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpX
      obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hpY
      simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hpi hpj
      subst hpi
      obtain ⟨rfl, hxy⟩ := Sigma.mk.injEq .. ▸ hpj
      cases eq_of_heq hxy
      rw [hdec, List.mem_append, List.mem_cons] at hmem
      rcases hmem with hL | hEq | hR
      · exact hneY (hno.1 Y hL)
      · exact hneY (by rw [← Option.some.injEq]; exact congrArg XItem.dedVar hEq)
      · exact hneY (hno.2 Y hR)
    rcases hnot₁ with h1Eq | h1P
    · rw [Classical.not_not] at h1Eq
      rcases hnot₂ with h2Eq | h2P
      · rw [Classical.not_not] at h2Eq
        exact absurd (h1Eq.trans h2Eq.symm) hne
      · rw [hitOf _ X₁ t₁ hmem₁ h1Eq]
        exact hdisjWithX _ X₂ t₂ hmem₂ h2P (fun hc => hne (h1Eq.trans hc.symm))
    · rcases hnot₂ with h2Eq | h2P
      · rw [Classical.not_not] at h2Eq
        rw [hitOf _ X₂ t₂ hmem₂ h2Eq]
        exact (hdisjWithX _ X₁ t₁ hmem₁ h1P (fun hc => hne (hc.trans h2Eq.symm))).symm
      · exact hinv.disj A B C X₁ t₁ X₂ t₂ hsplit h1P h2P

end Partner

/-! ## Completeness of the pending-set sweep

`exists_pendResolved_of_preData` and `exists_pendResolved_of_single` are the pending-set twins of
`Procedure/PrePhase.lean`'s `exists_preResolved_of_preData` and `exists_preResolved_of_single`:
every step acts on the **leftmost pending constraint**, checking for a leftmost `Coalesce` partner
first, then `Imitate`/`Project`, and dropping bare-variable constraints with no partner from `P`.
-/

section SweepSpec

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **What the pending-set sweep reports to its caller**: a re-opening function `nextP` that
satisfies `XPendNext` on every `XStep`, a run predicate `Run Γ P Λ`, and position-scoped coverings
for the leftmost pending constraint's three cases. -/
structure PreSweepSpec
    (lvv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop)
    (Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop)
    (nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α))
    (Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop) : Prop where
  /-- The unifier for any equation `lvv` solves (used by `Project`, `Constrain`, and `Narrowing`).
  -/
  unifier : ∀ {υ : S.Srt} {t t₀ : Val S α ι υ}, Val.isubst lvv t = Val.isubst lvv t₀ →
    ∃ (μ : Subst S α α) (xs : List (Sigma α)), QP t t₀ μ xs ∧
      Val.isubst (diag μ) t = Val.isubst (diag μ) t₀ ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars t₀) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars t₀) ∧
      compFo μ lvv = lvv ∧ ∀ i : ι, Mgu μ [(⟨υ, t i, t₀ i⟩ : Rule S α)]
  /-- `nextP` is a sound re-opening for every pre-resolution step. -/
  next : ∀ {Γ Δ : XSystem S α ι} (P : Finset (Sigma α)),
    XStep Γ (some Δ) → XPendNext Γ Δ P (nextP Γ Δ P)
  /-- Base case: no pending constraint remains and the system is pre-resolved. -/
  done : ∀ (Γ : XSystem S α ι) (P : Finset (Sigma α)),
    findPending Γ P = none → XPreResolved Γ → Run Γ P Γ
  /-- Drop case: the leftmost pending constraint is a variable with no partner. -/
  drop : ∀ {Γ Γ₁ Γ₂ Λ : XSystem S α ι} {τ : S.Srt} {X x : α τ} {P : Finset (Sigma α)},
    findPending Γ P = some (Γ₁, XItem.ded X (fun _ => Term.var x), Γ₂) →
    NoPartner Γ₁ Γ₂ X (fun _ => Term.var x) →
    Run Γ (P.erase ⟨τ, X⟩) Λ → Run Γ P Λ
  /-- Rule step case: a covered pre-resolution step advances `(Γ, P)` to `(Δ, nextP Γ Δ P)`. -/
  head : ∀ {Γ Δ Λ : XSystem S α ι} {P : Finset (Sigma α)},
    XStep Γ (some Δ) → Cov Γ P Δ → Run Δ (nextP Γ Δ P) Λ → Run Γ P Λ
  /-- Covering for a leftmost left-partner `Coalesce`. -/
  coalLeft : ∀ {Γ Γ₁ Γ₂ A B : XSystem S α ι} {τ : S.Srt} {X X' : α τ} {t : Val S α ι τ}
    {P : Finset (Sigma α)},
    findPending Γ P = some (Γ₁, XItem.ded X t, Γ₂) →
    IsLeftPartner Γ₁ X t A B X' →
    Cov Γ P (xSubstSo (oneSubst X (Term.var X'))
      (A ++ XItem.ded X' t :: (B ++ XItem.solSo X (Term.var X') :: Γ₂)))
  /-- Covering for a leftmost right-partner `Coalesce`. -/
  coalRight : ∀ {Γ Γ₁ Γ₂ B C : XSystem S α ι} {τ : S.Srt} {X X' : α τ} {t : Val S α ι τ}
    {P : Finset (Sigma α)},
    findPending Γ P = some (Γ₁, XItem.ded X t, Γ₂) →
    IsRightPartner Γ₁ Γ₂ X t B C X' →
    Cov Γ P (xSubstSo (oneSubst X' (Term.var X))
      (Γ₁ ++ XItem.ded X t :: (B ++ XItem.solSo X' (Term.var X) :: C)))
  /-- Position-scoped covering for `Imitate`/`Project` when no partner exists and the RHS is an
  application. -/
  atApp : ∀ {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {P : Finset (Sigma α)},
    findPending Γ P = some (Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂) →
    NoPartner Γ₁ Γ₂ X (fun j => Term.app f hf fun i => ts i j) →
    PreCovAt Γ₁ Γ₂ X hf ts lvv QP (fun Γ' Δ' => Cov Γ' P Δ')

/-- Adapting a global `PreCovSpec` (which ignores `P`) into a `PreSweepSpec` using the trivial
re-opening `nextP _ Δ _ := xDedVars Δ`. -/
theorem PreSweepSpec.ofPreCovSpec
    {lvv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov Run : XSystem S α ι → XSystem S α ι → Prop}
    (hrefl : ∀ Θ : XSystem S α ι, Run Θ Θ)
    (hhead : ∀ {Θ Δ Λ : XSystem S α ι}, XStep Θ (some Δ) → Cov Θ Δ → Run Δ Λ → Run Θ Λ)
    (hcov : ∀ Θ : XSystem S α ι, PreCovSpec Θ lvv QP Cov) :
    PreSweepSpec lvv QP (fun Θ _ Δ => Cov Θ Δ) (fun _ Δ _ => xDedVars Δ)
      (fun Θ _ Λ => Run Θ Λ) where
  unifier heq := (hcov []).unifier heq
  next _ _ _ _ _ hit hnot := absurd (mem_xDedVars.mpr (mem_xDed_of_mem hit)) hnot
  done Γ _ _ _ := hrefl Γ
  drop _ _ h := h
  head hstep hcov' hrun := hhead hstep hcov' hrun
  coalLeft {Γ Γ₁ Γ₂ A B τ X X' t P} hfp hpart := by
    obtain ⟨hdec, -, -⟩ := findPending_eq_some hfp
    have hsplit : Γ = A ++ XItem.ded X' t :: (B ++ XItem.ded X t :: Γ₂) := by
      rw [hdec, hpart.1, List.append_assoc]; rfl
    exact (hcov Γ).coalesce hsplit hpart.2.1
  coalRight {Γ Γ₁ Γ₂ B C τ X X' t P} hfp hpart := by
    obtain ⟨hdec, -, -⟩ := findPending_eq_some hfp
    have hsplit : Γ = Γ₁ ++ XItem.ded X t :: (B ++ XItem.ded X' t :: C) := by
      rw [hdec, hpart.1]
    exact (hcov Γ).coalesce hsplit hpart.2.1.symm
  atApp hfp _ := (hcov _).atApp (findPending_eq_some hfp).1

end SweepSpec

section SweepMeasSec

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- Measure for the pending-set sweep: §4.1.3's pre-resolution measure, then `|P|`. -/
private abbrev SweepMeas (S : Signature) (α : S.Srt → Type) (ι : Type) :=
  XSystem S α ι × Finset (Sigma α)

private def sweepLt : SweepMeas S α ι → SweepMeas S α ι → Prop :=
  Prod.Lex (InvImage (Prod.Lex (· < ·) (· < ·)) (preMeas (S := S) (α := α) (ι := ι)))
    (InvImage (· < ·) Finset.card)

private theorem wellFounded_sweepLt : WellFounded (sweepLt (S := S) (α := α) (ι := ι)) :=
  WellFounded.prod_lex wellFounded_preMeas (InvImage.wf _ wellFounded_lt)

end SweepMeasSec

section SweepComplete

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α}

/-- **The pending-set pre-resolution phase.** Starting from `(Γ, P)` satisfying `XPendInv Γ P`,
a satisfied system carrying `XPhaseOkBut` and `XPreRun` reaches a pre-resolved system by the
leftmost-pending sweep, keeping the solution, the invariants, and the measure. -/
theorem exists_pendResolved_of_preData (i₀ : ι) {Q : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hQ : SubClosed i₀ Q) (Γ : XSystem S α ι) (P : Finset (Sigma α)) (rc : Subst S α α)
    (hinvP : XPendInv Γ P) (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun Q k Γ rc lv b)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP Cov nextP Run) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ P Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun Q k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  refine (wellFounded_sweepLt (S := S) (α := α) (ι := ι)).induction
    (C := fun st => ∀ rc₀ : Subst S α α, XPendInv st.1 st.2 → XPhaseOkBut st.1 rc₀ →
      RcOk rc₀ st.1 → XSatBy E R false rc₀ lv st.1 → XPreRun Q k st.1 rc₀ lv b →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar st.1 Λ ∧ Run st.1 st.2 Λ ∧
        XPreResolved Λ ∧ XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        XPreRun Q k Λ rc' lv b ∧
        (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv st.1) ∧
          rFun Λ rc' lv ≤ rFun st.1 rc₀ lv) ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv st.1) ∧ XLinkStep rc₀ st.1 rc' Λ)
    (Γ, P) ?_ rc hinvP hinv hrc hsat hdata
  intro ⟨Θ, P₀⟩ ih rc₀ hinvP₀ hinvΘ hrcΘ hsatΘ hdataΘ
  cases hfp : findPending Θ P₀ with
  | none =>
    have hpre : XPreResolved Θ := xPreResolved_of_findPending_none hinvP₀ hfp
    exact ⟨Θ, rc₀, .refl Θ, hspec.done Θ P₀ hfp hpre, hpre, hinvΘ, hrcΘ, hsatΘ, hdataΘ,
      fun _ => ⟨MeasLe.refl _, le_refl _⟩, MultiLe.refl, XLinkStep.refl _ _⟩
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨hdec, ⟨τ, X, t, rfl, hXP⟩, -⟩ := findPending_eq_some hfp
    -- extract the restricted derivations once, for any step we take on `Θ`
    have mkStep (hnotpre : ¬ XPreResolved Θ) :
        ∀ {Δ : XSystem S α ι} {rc₁ : Subst S α α},
          XStep Θ (some Δ) → Cov Θ P₀ Δ → XPhaseOkBut Δ rc₁ → RcOk rc₁ Δ →
          XSatBy E R false rc₁ lv Δ → XPreRun Q k Δ rc₁ lv b →
          (b → MeasLe R (measOf R rc₁ lv Δ) (measOf R rc₀ lv Θ) ∧
            rFun Δ rc₁ lv ≤ rFun Θ rc₀ lv) →
          MultiLe R (tMulti R lv Δ) (tMulti R lv Θ) → XLinkStep rc₀ Θ rc₁ Δ →
          ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Θ Λ ∧ Run Θ P₀ Λ ∧
            XPreResolved Λ ∧ XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
            XPreRun Q k Λ rc' lv b ∧
            (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧
              rFun Λ rc' lv ≤ rFun Θ rc₀ lv) ∧
            MultiLe R (tMulti R lv Λ) (tMulti R lv Θ) ∧ XLinkStep rc₀ Θ rc' Λ := by
      intro Δ rc₁ hstep hcov hokΔ hrcΔ hsatΔ hdataΔ hmeasΔ htΔ hlinkΔ
      have hinvP₁ : XPendInv Δ (nextP Θ Δ P₀) :=
        hinvP₀.of_next hokΔ.wf (hspec.next P₀ hstep)
      have hlt : sweepLt (Δ, nextP Θ Δ P₀) (Θ, P₀) :=
        Prod.Lex.left _ _ (preMeas_lt_of_xStep hstep)
      obtain ⟨Λ, rc₂, hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hmeasΛ, htΛ, hlinkΛ⟩ :=
        ih (Δ, nextP Θ Δ P₀) hlt rc₁ hinvP₁ hokΔ hrcΔ hsatΔ hdataΔ
      exact ⟨Λ, rc₂, XPreStar.head hstep hrun, hspec.head hstep hcov hrunc, hpreΛ, hokΛ, hrcΛ,
        hsatΛ, hdataΛ,
        fun hb => ⟨MeasLe.trans (hmeasΛ hb).1 (hmeasΔ hb).1,
          le_trans (hmeasΛ hb).2 (hmeasΔ hb).2⟩,
        MultiLe.trans htΛ htΔ, hlinkΔ.trans hlinkΛ⟩
    -- helper for the `XPreRun` plumbing shared by the three rule branches
    have hrunStep (hnotpre : ¬ XPreResolved Θ) :
        ∀ {Ψ : XSystem S α ι} {exc : Option ((ν : S.Srt) × Term S α ν)},
          XPreData Q k Ψ Θ rc₀ lv exc → (b → exc = none) →
          ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Θ →
            (⟨υ, u⟩ : XVal S α ι) ∈ xNps Θ →
            ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc₀ = rc₀ υ Y ∧
              Val.isubst lv w = Val.isubst lv u ∧ XDed (xFactsAway Θ k exc) N w := by
      intro Ψ exc hdata _ υ Y u hit hnps
      cases exc with
      | none =>
        exact exists_xDed_restricted (xTotStratSys_of_but_none hinvΘ.wf hdata.tot) hrcΘ hsatΘ
          hinvΘ.levels hit (hdata.arity ⟨υ, Y⟩ (mem_xVnps.mpr ⟨u, hit, Or.inl hnps⟩))
      | some _ =>
        exact exists_dedF_of_xVnps hinvΘ.wf hdata.tot hrcΘ hsatΘ hinvΘ.levels hdata.away
          hdata.arity υ Y u hit hnps
    rcases partner_trichotomy Γ₁ Γ₂ X t with
      ⟨A, B, X', hpart⟩ | ⟨B, C, X', hpart⟩ | hno
    · -- **Case 1a**: leftmost partner `X'` stands to the left of `X` in `Γ₁`
      have hsplit : Θ = A ++ XItem.ded X' t :: (B ++ XItem.ded X t :: Γ₂) := by
        rw [hdec, hpart.1, List.append_assoc]; rfl
      have hit₁ : XItem.ded X' t ∈ Θ := by
        rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hit₂ : XItem.ded X t ∈ Θ := by
        rw [hsplit]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      have hnps : (⟨τ, t⟩ : XVal S α ι) ∈ xNps Θ :=
        Or.inr ⟨X', X, hit₁, hit₂, fun hc => hpart.2.1 (by rw [hc])⟩
      have hnotpre : ¬ XPreResolved Θ := fun hpre => by
        have := xNps_eq_empty_of_preResolved hpre
        rw [this] at hnps; exact Set.notMem_empty _ hnps
      obtain ⟨Ψ, exc, hdata, hb⟩ := hdataΘ
      obtain ⟨Δ, rc₁, hstep, hcov, hrc₁, hsat₁, hmeas₁, ht₁, hlevels₁, havoids₁, ⟨μ, hvals, hlv⟩,
          hlink₁, Ψ', exc', heqn', hbut', haway', hnone', htr⟩ :=
        exists_pre_step_of_same i₀ hsplit hpart.2.1 hinvΘ.wf hinvΘ.strat hrcΘ hdata.tot hdata.away
          hdata.eqns hinvΘ.levels hinvΘ.avoids (P := Q) (k := k) hQ.arg (hdata.empty hnotpre)
          (hdata.nps _ hnps) (hrunStep hnotpre hdata hb) hsatΘ
          (Cov := fun Γ' Δ' => Cov Γ' P₀ Δ') (hspec.coalLeft hfp hpart)
      exact mkStep hnotpre hstep hcov (hinvΘ.step hstep hlevels₁ havoids₁) hrc₁ hsat₁
        ⟨Ψ', exc', ⟨heqn', hbut', haway',
          dedLevel_le_of_step hinvΘ.wf (xSysWF_of_step hinvΘ.wf hstep) hinvΘ.strat hstep
            hdata.arity,
          fun _ q hq => htr q.1 q.2 (hdata.empty hnotpre q hq),
          hQ.valsIn hlv hvals hdata.nps⟩, fun hb' => hnone' (hb hb')⟩
        (fun hb' => hmeas₁ (hb hb')) ht₁ hlink₁
    · -- **Case 1b**: leftmost partner `X'` stands to the right of `X` in `Γ₂`
      have hsplit : Θ = Γ₁ ++ XItem.ded X t :: (B ++ XItem.ded X' t :: C) := by
        rw [hdec, hpart.1]
      have hit₁ : XItem.ded X t ∈ Θ := by
        rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hit₂ : XItem.ded X' t ∈ Θ := by
        rw [hsplit]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
      have hne : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, X'⟩ := hpart.2.1.symm
      have hnps : (⟨τ, t⟩ : XVal S α ι) ∈ xNps Θ :=
        Or.inr ⟨X, X', hit₁, hit₂, fun hc => hne (by rw [hc])⟩
      have hnotpre : ¬ XPreResolved Θ := fun hpre => by
        have := xNps_eq_empty_of_preResolved hpre
        rw [this] at hnps; exact Set.notMem_empty _ hnps
      obtain ⟨Ψ, exc, hdata, hb⟩ := hdataΘ
      obtain ⟨Δ, rc₁, hstep, hcov, hrc₁, hsat₁, hmeas₁, ht₁, hlevels₁, havoids₁, ⟨μ, hvals, hlv⟩,
          hlink₁, Ψ', exc', heqn', hbut', haway', hnone', htr⟩ :=
        exists_pre_step_of_same i₀ hsplit hne hinvΘ.wf hinvΘ.strat hrcΘ hdata.tot hdata.away
          hdata.eqns hinvΘ.levels hinvΘ.avoids (P := Q) (k := k) hQ.arg (hdata.empty hnotpre)
          (hdata.nps _ hnps) (hrunStep hnotpre hdata hb) hsatΘ
          (Cov := fun Γ' Δ' => Cov Γ' P₀ Δ') (hspec.coalRight hfp hpart)
      exact mkStep hnotpre hstep hcov (hinvΘ.step hstep hlevels₁ havoids₁) hrc₁ hsat₁
        ⟨Ψ', exc', ⟨heqn', hbut', haway',
          dedLevel_le_of_step hinvΘ.wf (xSysWF_of_step hinvΘ.wf hstep) hinvΘ.strat hstep
            hdata.arity,
          fun _ q hq => htr q.1 q.2 (hdata.empty hnotpre q hq),
          hQ.valsIn hlv hvals hdata.nps⟩, fun hb' => hnone' (hb hb')⟩
        (fun hb' => hmeas₁ (hb hb')) ht₁ hlink₁
    · -- **Cases 2 & 3**: no partner anywhere in `Θ`; inspect `t i₀`
      cases ht₀ : t i₀ with
      | var x =>
        -- **Case 3**: variable RHS with no partner → drop `X` from `P₀`
        have hteq : t = fun _ => Term.var x := by
          funext j; rw [Subsingleton.elim j i₀, ht₀]
        subst hteq
        have hinvP₁ : XPendInv Θ (P₀.erase ⟨τ, X⟩) :=
          hinvP₀.erase_of_noPartner hdec hinvΘ.wf hno
        have hlt : sweepLt (Θ, P₀.erase ⟨τ, X⟩) (Θ, P₀) :=
          Prod.Lex.right _ (Finset.card_erase_lt_of_mem hXP)
        obtain ⟨Λ, rc', hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hmeasΛ, htΛ, hlinkΛ⟩ :=
          ih (Θ, P₀.erase ⟨τ, X⟩) hlt rc₀ hinvP₁ hinvΘ hrcΘ hsatΘ hdataΘ
        exact ⟨Λ, rc', hrun, hspec.drop hfp hno hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ,
          hmeasΛ, htΛ, hlinkΛ⟩
      | app f hf args =>
        -- **Case 2**: application RHS with no partner → `Imitate` or `Project` at this position
        have hteq : t = fun _ => Term.app f hf fun i => (fun i (_ : ι) => args i) i i₀ := by
          funext j; rw [Subsingleton.elim j i₀, ht₀]
        set ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i) := fun i _ => args i
        have hteq' : t = fun j => Term.app f hf fun i => ts i j := by
          funext j; rw [Subsingleton.elim j i₀, ht₀]
        subst hteq'
        have hnps : (⟨τ, fun j => Term.app f hf fun i => ts i j⟩ : XVal S α ι) ∈ xNps Θ :=
          nps_of_dec i₀ hdec
        have hnotpre : ¬ XPreResolved Θ := fun hpre => by
          have := xNps_eq_empty_of_preResolved hpre
          rw [this] at hnps; exact Set.notMem_empty _ hnps
        obtain ⟨Ψ, exc, hdata, hb⟩ := hdataΘ
        obtain ⟨Δ, rc₁, hstep, hcov, hrc₁, hsat₁, hmeas₁, ht₁, hlevels₁, havoids₁,
            ⟨μ, hvals, hlv, -⟩, hlink₁, Ψ', exc', heqn', hbut', haway', hnone', htr⟩ :=
          exists_pre_step_of_app i₀ hdec hinvΘ.wf hinvΘ.strat hdata.tot hdata.away hrcΘ hsatΘ
            hinvΘ.sep hinvΘ.levels hinvΘ.avoids hdata.eqns
            (hrunStep hnotpre hdata hb τ X _ (mem_ded_of_dec hdec) hnps)
            (hspec.atApp hfp hno)
        exact mkStep hnotpre hstep hcov (hinvΘ.step hstep hlevels₁ havoids₁) hrc₁ hsat₁
          ⟨Ψ', exc', ⟨heqn', hbut', haway',
            dedLevel_le_of_step hinvΘ.wf (xSysWF_of_step hinvΘ.wf hstep) hinvΘ.strat hstep
              hdata.arity,
            fun _ q hq => htr q.1 q.2 (hdata.empty hnotpre q hq),
            hQ.valsIn hlv hvals hdata.nps⟩, fun hb' => hnone' (hb hb')⟩
          (fun hb' => hmeas₁ (hb hb')) ht₁ hlink₁

/-- **The pending-set sweep for `Relate`'s phase** (`exists_preResolved_of_single`'s twin):
starting from `(Γ, P)` where `Γ` has a single non-pre-resolved value `t₀` asked for by at most one
constraint, the sweep drops already-settled constraints from `P`, takes the first `Imitate` or
`Project` step on `t₀` (landing strictly below `t₀`), and hands off to
`exists_pendResolved_of_preData`. -/
theorem exists_pendResolved_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (P : Finset (Sigma α))
    (rc : Subst S α α) {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ₀ : S.Srt} {t₀ : Val S α ι τ₀}
    {k : ℕ}
    (hinvP : XPendInv Γ P) (hinv : XPhaseOkBut Γ rc) (htot : XTotStratSys Γ)
    (heqn : XEqnsOk Ψ Γ) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP Cov nextP Run) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ P Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
        ∀ i, Normal R (q.2 i)) k Λ rc' lv True ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  refine (InvImage.wf Finset.card wellFounded_lt).induction
    (C := fun P₀ => XPendInv Γ P₀ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ Run Γ P₀ Λ ∧ XPreResolved Λ ∧
        XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
          ∀ i, Normal R (q.2 i)) k Λ rc' lv True ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ)
    P ?_ hinvP
  intro P₀ ih hinvP₀
  cases hfp : findPending Γ P₀ with
  | none =>
    have hpre : XPreResolved Γ := xPreResolved_of_findPending_none hinvP₀ hfp
    refine ⟨Γ, rc, .refl Γ, hspec.done Γ P₀ hfp hpre, hpre, hinv, hrc, hsat,
      ⟨Ψ, none, ⟨heqn, htot.but, by simp [XAwayOk], harity, fun hc => absurd hpre hc,
        fun q hq => ?_⟩, fun _ => rfl⟩,
      MeasLe.refl _, le_refl _, MultiLe.refl, XLinkStep.refl _ _⟩
    rw [xNps_eq_empty_of_preResolved hpre] at hq
    exact absurd hq (Set.notMem_empty _)
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨hdec, ⟨τ, X, t, rfl, hXP⟩, -⟩ := findPending_eq_some hfp
    -- `hsingle` + `hone` rule out any `Coalesce` partner in `Γ`
    have hno : NoPartner Γ₁ Γ₂ X t := by
      have noOf : ∀ Y : α τ, XItem.ded Y t ∈ Γ → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩ := by
        intro Y hY
        by_contra hne
        have hX : XItem.ded X t ∈ Γ := by
          rw [hdec]; exact List.mem_append_right _ (List.mem_cons_self ..)
        have hnps : (⟨τ, t⟩ : XVal S α ι) ∈ xNps Γ :=
          Or.inr ⟨Y, X, hY, hX, fun hc => hne (by rw [hc])⟩
        have heq := hsingle _ hnps
        obtain ⟨rfl, ht'⟩ := Sigma.mk.injEq .. ▸ heq
        cases eq_of_heq ht'
        exact hne (by rw [hone Y X hY hX])
      exact ⟨fun Y hY => noOf Y (by rw [hdec]; exact List.mem_append_left _ hY),
        fun Y hY => noOf Y (by
          rw [hdec]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hY))⟩
    cases ht₀ : t i₀ with
    | var x =>
      have hteq : t = fun _ => Term.var x := by
        funext j; rw [Subsingleton.elim j i₀, ht₀]
      subst hteq
      have hinvP₁ : XPendInv Γ (P₀.erase ⟨τ, X⟩) :=
        hinvP₀.erase_of_noPartner hdec hinv.wf hno
      obtain ⟨Λ, rc', hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hle, hr, ht, hlink⟩ :=
        ih (P₀.erase ⟨τ, X⟩) (Finset.card_erase_lt_of_mem hXP) hinvP₁
      exact ⟨Λ, rc', hrun, hspec.drop hfp hno hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ,
        hle, hr, ht, hlink⟩
    | app f hf args =>
      set ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i) := fun i _ => args i
      have hteq : t = fun j => Term.app f hf fun i => ts i j := by
        funext j; rw [Subsingleton.elim j i₀, ht₀]
      subst hteq
      have hit := mem_ded_of_dec hdec
      have hnps := nps_of_dec i₀ hdec
      obtain ⟨Δ, rc₁, hstep, hcov, hrc₁, hsat₁, hmeas₁, ht₁, hlevels₁, havoids₁,
          ⟨μ, -, hlv, hstrict⟩, hlink₁, Ψ', exc', heqn', -, -, hnone', htr⟩ :=
        exists_pre_step_of_app i₀ (exc := none) hdec hinv.wf hinv.strat htot.but
          (by simp [XAwayOk]) hrc hsat hinv.sep hinv.levels hinv.avoids heqn
          (exists_xDed_restricted htot hrc hsat hinv.levels hit
            (harity ⟨τ, X⟩ (mem_xVnps.mpr ⟨_, hit, Or.inl hnps⟩)))
          (hspec.atApp hfp hno)
      obtain ⟨hle₁, hr₁⟩ := hmeas₁ rfl
      obtain rfl : exc' = none := hnone' rfl
      have hokΔ := hinv.step hstep hlevels₁ havoids₁
      have hinvP₁ : XPendInv Δ (nextP Γ Δ P₀) := hinvP₀.of_next hokΔ.wf (hspec.next P₀ hstep)
      have hdataΔ : XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
            ∀ i, Normal R (q.2 i)) k Δ rc₁ lv True :=
        ⟨Ψ', none, ⟨heqn',
          xTotStratSys_of_step hinv.wf (xSysWF_of_step hinv.wf hstep) hinv.strat hstep htot |>.but,
          by simp [XAwayOk],
          dedLevel_le_of_step hinv.wf (xSysWF_of_step hinv.wf hstep) hinv.strat hstep harity,
          fun _ q hq => htr q.1 q.2 (hempty q.1 q.2 hq.1 hq.2),
          fun q hq => by
            obtain ⟨j, hj⟩ := isProperSubterm_of_valsInStrict hlv (hstrict τ₀ t₀ hsingle hone hΦ)
              hq i₀
            exact ⟨by rwa [Subsingleton.elim j i₀] at hj,
              fun i => normal_of_mem_xNps hsat₁ hokΔ.nps
                (fun u _ a b => by rw [Subsingleton.elim a b]) hq i⟩⟩, fun _ => rfl⟩
      obtain ⟨Λ, rc₂, hrun, hrunc, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hmeasΛ, htΛ, hlinkΛ⟩ :=
        exists_pendResolved_of_preData i₀
          ((subClosed_properSubterm i₀ (Val.isubst lv t₀)).and (subClosed_normal i₀ R))
          Δ (nextP Γ Δ P₀) rc₁ hinvP₁ hokΔ hrc₁ hsat₁ hdataΔ hspec
      exact ⟨Λ, rc₂, XPreStar.head hstep hrun, hspec.head hstep hcov hrunc, hpreΛ, hokΛ, hrcΛ,
        hsatΛ, hdataΛ, MeasLe.trans (hmeasΛ trivial).1 hle₁, le_trans (hmeasΛ trivial).2 hr₁,
        MultiLe.trans htΛ ht₁, hlink₁.trans hlinkΛ⟩

/-- **The priority phase using the pending-set sweep**, starting from all constraints pending
(`xDedVars Γ`), followed by `Discard` to exhaustion. -/
theorem exists_pendPrio_seq_of_preData (i₀ : ι) {Q : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hQ : SubClosed i₀ Q) (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOkBut Γ rc)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun Q k Γ rc lv b)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP Cov nextP Run) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ (xDedVars Γ) Λ₁ ∧
      XPreResolved Λ₁ ∧ XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ XPreRun Q k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hmeas₁, ht₁, hlink₁⟩ :=
    exists_pendResolved_of_preData i₀ hQ Γ (xDedVars Γ) rc (xPendInv_all Γ) hinv hrc hsat hdata
      hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂,
    fun hb => ⟨MeasLe.trans hle₂ (hmeas₁ hb).1, le_trans hr₂ (hmeas₁ hb).2⟩,
    MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

/-- **The same, with `Discard` respecting clause (3) at a cut** (`Context-1`'s phase). -/
theorem exists_pendPrio_seq_policy (i₀ : ι) {Q : SVal S α ι → Prop} {k : ℕ} {b : Prop}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (kc : ℕ) (hQ : SubClosed i₀ Q) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XPreRun Q k Γ rc lv b)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP Cov nextP Run) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ (xDedVars Γ) Λ₁ ∧
      XPreResolved Λ₁ ∧ XPolicyRun kc Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ XPreRun Q k Λ rc' lv b ∧
      (b → MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧
        rFun Λ rc' lv ≤ rFun Γ rc lv) ∧ MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧
      XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hmeas₁, ht₁, hlink₁⟩ :=
    exists_pendResolved_of_preData i₀ hQ Γ (xDedVars Γ) rc (xPendInv_all Γ) hinv hrc hsat hdata
      hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_policy i₀ kc Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂,
    fun hb => ⟨MeasLe.trans hle₂ (hmeas₁ hb).1, le_trans hr₂ (hmeas₁ hb).2⟩,
    MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

/-- **The priority phase for `Relate` using the pending-set sweep**, starting from `xDedVars Γ`. -/
theorem exists_pendPrio_seq_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (rc : Subst S α α)
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} {k : ℕ}
    (hinv : XPhaseOkBut Γ rc) (htot : XTotStratSys Γ) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (harity : ∀ p ∈ xVnps Γ, dedLevel Γ p ≤ k)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsBelow Γ k) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (htotsys : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratSys Λ₁)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁)
    {QP : ∀ {υ : S.Srt}, Val S α ι υ → Val S α ι υ → Subst S α α → List (Sigma α) → Prop}
    {Cov : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    {nextP : XSystem S α ι → XSystem S α ι → Finset (Sigma α) → Finset (Sigma α)}
    {Run : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop}
    (hspec : PreSweepSpec lv QP Cov nextP Run) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ Run Γ (xDedVars Γ) Λ₁ ∧
      XPreResolved Λ₁ ∧ XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Λ := by
  obtain ⟨Λ₁, rc₁, hrun, hrunc, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hle₁, hr₁, ht₁, hlink₁⟩ :=
    exists_pendResolved_of_single i₀ Γ Ψ (xDedVars Γ) rc (xPendInv_all Γ) hinv htot heqn hrc hsat
      harity hempty hsingle hone hΦ hspec
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hle₂, hr₂, ht₂, hlink₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁
      ⟨hinv₁, htotsys Λ₁ hrun hpre₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁ hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hrunc, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂,
    MeasLe.trans hle₂ hle₁, le_trans hr₂ hr₁, MultiLe.trans ht₂ ht₁, hlink₁.trans hlink₂⟩

end SweepComplete

/-! ## `Discard`, folded into a `Context-1` variant

`Context-1` is `Context-2` plus the rule it derives, and `Discard` is the converse move. Fusing a
`Context-1` whose derived rule is already derivable with the `Discard` that would remove it gives
`Decomp.block₁'`, leaving clause (3) of `def:std_deriv` nothing to require while `Discard` itself
stays for rules that become redundant later. -/

section Fuse

variable [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **The block the fused step inserts**: `Context-2`'s constraints, normalisation conditions and
equation, plus the equation recording that the rule `Context-1` would have added is already
reachable by the recipe `N` — and not the rule. -/
def Decomp.block₁' (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (N : Term S α τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.eqn [] N (d.ctx.subst rcp'),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]

/-- **`block₁` cut at the rule it derives.** -/
theorem append_block₁_eq (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) (A B : XSystem S α ι) :
    A ++ d.block₁ Ys rcp rcp' r ++ B
      = (A ++ d.constraints (ι := ι) Ys ++ d.norms)
          ++ XItem.know (d.ctx.subst rcp') (fun _ => r)
            :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B := by
  simp [Decomp.block₁, List.append_assoc]

/-- **And `block₁'` cut at the equation that replaces it.** -/
theorem append_block₁'_eq (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (N : Term S α τ₀) (A B : XSystem S α ι) :
    A ++ d.block₁' Ys rcp rcp' N ++ B
      = (A ++ d.constraints (ι := ι) Ys ++ d.norms)
          ++ XItem.eqn [] N (d.ctx.subst rcp')
            :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B := by
  simp [Decomp.block₁', List.append_assoc]

/-- **The fused block is what a `Discard` makes of `Context-1`'s.** -/
theorem xDiscardStep_block₁ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) (N : Term S α τ₀)
    (A B : XSystem S α ι)
    (hded : XDed (xFactsSyn ((A ++ d.constraints (ι := ι) Ys ++ d.norms)
        ++ XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B))
      N (fun _ => r))
    (hN : XRecipeOpen (A ++ d.constraints (ι := ι) Ys ++ d.norms) N)
    (hprec : XPrec ((A ++ d.constraints (ι := ι) Ys ++ d.norms)
        ++ XItem.know (d.ctx.subst rcp') (fun _ => r)
          :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B)
      N (d.ctx.subst rcp')) :
    XDiscardStep (A ++ d.block₁ Ys rcp rcp' r ++ B) (A ++ d.block₁' Ys rcp rcp' N ++ B) := by
  rw [append_block₁_eq, append_block₁'_eq]
  exact XDiscardStep.mk hded hN hprec

end Fuse

end Procedure
