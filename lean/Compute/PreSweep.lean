import Compute.Names
import Compute.Search
import Procedure.PreSweep
import Procedure.Replay
import Procedure.Resume

/-!
# Pending-set pre-resolution driver

The executable counterpart of `Procedure/PreSweep.lean`: given an extended constraint system `Θ`,
`pendSat Θ` runs pre-resolution from `(Θ, xDedVars Θ)` by always acting on the **leftmost pending
constraint** (`findPending Γ P`):

1. If none remains, emit `[Γ]` when `preResolvedTest Γ = true` (which `XPendInv` guarantees for
   every well-formed system).
2. If another constraint asks for the same value `t` (searching left of `X` first, then right of
   `X`, via `findPartnerIn`), fire the single deterministic `Coalesce` step resolving the later
   variable to the earlier.
3. Otherwise, if `t` is an application, branch over `Imitate` and `Project` at this single position
   (or fail cleanly with `[]` when neither applies).
4. Otherwise `t` is a variable with no partner: drop `X` from `P` without modifying `Γ`.

After any rule step `Γ ⟹ Δ`, `pendNext Γ Δ P` retains every still-present constraint of `P` and
adds any constraint of `Δ` not already present unchanged in `Γ`. That single rule satisfies
`XPendNext`, is equivariant under invertible renamings (`pendNext_ren`), and is invariant under
slack differences (`pendNext_subN`), so completeness (`pendSat_complete`) and replay under
subsumption (`Compute/Prune.lean`) both go through without case splitting on the rule.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Renaming a finite set of variables -/

section RenFinset

variable [DecidableEq (Sigma α)]

/-- Image of a finite set of variables under a renaming `ρ`. -/
def renFinset (ρ : Ren S α) (P : Finset (Sigma α)) : Finset (Sigma α) :=
  P.image fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)

theorem mem_renFinset_iff {ρ σ : Ren S α} (hinv : RenInv ρ σ) {P : Finset (Sigma α)}
    {p : Sigma α} : p ∈ renFinset ρ P ↔ (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∈ P := by
  rw [renFinset, Finset.mem_image]
  constructor
  · rintro ⟨⟨τ, x⟩, hx, hpe⟩
    subst hpe
    simpa [hinv.left] using hx
  · intro hp
    exact ⟨⟨p.1, σ p.1 p.2⟩, hp, by obtain ⟨τ, x⟩ := p; simp [hinv.right]⟩

theorem mem_renFinset_apply_iff {ρ σ : Ren S α} (hinv : RenInv ρ σ) {P : Finset (Sigma α)}
    {p : Sigma α} : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∈ renFinset ρ P ↔ p ∈ P := by
  rw [mem_renFinset_iff hinv]
  obtain ⟨τ, x⟩ := p
  simp [hinv.left]

theorem renFinset_renFinset {ρ₁ ρ₂ : Ren S α} (h : ∀ τ x, ρ₂ τ (ρ₁ τ x) = x)
    (P : Finset (Sigma α)) : renFinset ρ₂ (renFinset ρ₁ P) = P := by
  ext ⟨τ, x⟩
  simp only [renFinset, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨⟨υ, y⟩, hy, rfl⟩, heq⟩
    simp only [h] at heq
    exact heq ▸ hy
  · intro hx
    exact ⟨⟨τ, ρ₁ τ x⟩, ⟨⟨τ, x⟩, hx, rfl⟩, by simp [h]⟩

theorem renFinset_comp {ρ₁ ρ₂ : Ren S α} (P : Finset (Sigma α)) :
    renFinset (fun τ x => ρ₂ τ (ρ₁ τ x)) P = renFinset ρ₂ (renFinset ρ₁ P) := by
  ext p
  simp only [renFinset, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨⟨q.1, ρ₁ q.1 q.2⟩, ⟨q, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, rfl⟩

theorem renFinset_congr {ρ₁ ρ₂ : Ren S α} {P : Finset (Sigma α)}
    (h : ∀ p ∈ P, ρ₁ p.1 p.2 = ρ₂ p.1 p.2) : renFinset ρ₁ P = renFinset ρ₂ P := by
  ext p
  simp only [renFinset, Finset.mem_image]
  constructor <;> rintro ⟨q, hq, rfl⟩
  · exact ⟨q, hq, by simp [h q hq]⟩
  · exact ⟨q, hq, by simp [h q hq]⟩

theorem renFinset_union (ρ : Ren S α) (P Q : Finset (Sigma α)) :
    renFinset ρ (P ∪ Q) = renFinset ρ P ∪ renFinset ρ Q :=
  Finset.image_union ..

theorem renFinset_inter {ρ σ : Ren S α} (hinv : RenInv ρ σ) (P Q : Finset (Sigma α)) :
    renFinset ρ (P ∩ Q) = renFinset ρ P ∩ renFinset ρ Q := by
  ext p
  simp only [Finset.mem_inter, mem_renFinset_iff hinv]

theorem renFinset_erase {ρ σ : Ren S α} (hinv : RenInv ρ σ) (P : Finset (Sigma α))
    {τ : S.Srt} (X : α τ) :
    renFinset ρ (P.erase ⟨τ, X⟩) = (renFinset ρ P).erase ⟨τ, ρ τ X⟩ := by
  ext p
  simp only [Finset.mem_erase, mem_renFinset_iff hinv]
  constructor
  · rintro ⟨hne, hp⟩
    refine ⟨fun hc => hne ?_, hp⟩
    subst hc
    simp [hinv.left]
  · rintro ⟨hne, hp⟩
    refine ⟨fun hc => hne ?_, hp⟩
    obtain ⟨υ, y⟩ := p
    obtain ⟨rfl, hy⟩ := Sigma.mk.injEq .. ▸ hc
    have hy' : σ υ y = X := eq_of_heq hy
    simp [← hy', hinv.right]

theorem xDedVars_xRen {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ : XSystem S α ι) :
    xDedVars (xRen ρ Γ) = renFinset ρ (xDedVars Γ) := by
  ext p
  rw [mem_xDedVars, mem_renFinset_iff hinv, mem_xDedVars, xDed_xRen]
  constructor
  · rintro ⟨q, hq, hqe⟩
    subst hqe
    simpa [hinv.left] using hq
  · intro hp
    exact ⟨⟨p.1, σ p.1 p.2⟩, hp, by obtain ⟨τ, x⟩ := p; simp [hinv.right]⟩

theorem xDedVars_congr {Γ Δ : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Δ) :
    xDedVars Γ = xDedVars Δ := by
  ext p
  rw [mem_xDedVars, mem_xDedVars, xDed_congr h]

theorem xDedVars_subset_xVars {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDedVars Γ) :
    p ∈ xVars Γ :=
  mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (mem_xDedVars.mp hp)))

theorem xRen_congr_vars {ρ₁ ρ₂ : Ren S α} {Γ : XSystem S α ι}
    (h : ∀ p ∈ xVars Γ, ρ₁ p.1 p.2 = ρ₂ p.1 p.2) : xRen ρ₁ Γ = xRen ρ₂ Γ := by
  refine List.map_congr_left fun it hit => ?_
  have hvar : ∀ p ∈ XItem.allVars it, ρ₁ p.1 p.2 = ρ₂ p.1 p.2 :=
    fun p hp => h p (mem_xVars_of_mem_allVars hit hp)
  have hterm : ∀ {υ : S.Srt} (M : Term S α υ),
      (∀ p ∈ M.varFinset, ρ₁ p.1 p.2 = ρ₂ p.1 p.2) → M.subst ρ₁.toSubst = M.subst ρ₂.toSubst := by
    intro υ M
    induction M with
    | var x =>
      intro hM
      simp only [Term.subst_var, Ren.toSubst_apply]
      exact congrArg Term.var (hM ⟨_, x⟩ (by simp))
    | app f hf args ih =>
      intro hM
      simp only [Term.subst_app]
      congr 1; funext i
      exact ih i fun p hp => hM p (by
        rw [Term.varFinset_app, Finset.mem_biUnion]; exact ⟨i, Finset.mem_univ _, hp⟩)
  have hval : ∀ {υ : S.Srt} (t : Val S α ι υ),
      (∀ p ∈ Val.vars t, ρ₁ p.1 p.2 = ρ₂ p.1 p.2) →
      Val.isubst (diag ρ₁.toSubst) t = Val.isubst (diag ρ₂.toSubst) t := by
    intro υ t ht
    funext i
    exact hterm (t i) fun p hp => ht p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩)
  cases it with
  | pub w =>
    simp only [XItem.ren, XItem.pub.injEq, heq_eq_eq, true_and]
    exact hvar ⟨_, w⟩ (Or.inr rfl)
  | ded X t =>
    simp only [XItem.ren, XItem.ded.injEq, heq_eq_eq, true_and]
    exact ⟨hvar ⟨_, X⟩ (mem_allVars_ded.mpr (Or.inr rfl)),
      hval t fun p hp => hvar p (mem_allVars_ded.mpr (Or.inl hp))⟩
  | know M t =>
    simp only [XItem.ren, XItem.know.injEq, heq_eq_eq, true_and]
    exact ⟨hterm M fun p hp => hvar p (mem_allVars_know.mpr (Or.inl hp)),
      hval t fun p hp => hvar p (mem_allVars_know.mpr (Or.inr hp))⟩
  | eq u v =>
    simp only [XItem.ren, XItem.eq.injEq, heq_eq_eq, true_and]
    exact ⟨hval u fun p hp => hvar p (mem_allVars_eq.mpr (Or.inl hp)),
      hval v fun p hp => hvar p (mem_allVars_eq.mpr (Or.inr hp))⟩
  | neq u v =>
    simp only [XItem.ren, XItem.neq.injEq, heq_eq_eq, true_and]
    have hmem : ∀ {p}, p ∈ Val.vars u ∨ p ∈ Val.vars v → p ∈ XItem.allVars (XItem.neq u v) :=
      fun hp => Or.inl (Or.inl hp)
    exact ⟨hval u fun p hp => hvar p (hmem (Or.inl hp)),
      hval v fun p hp => hvar p (hmem (Or.inr hp))⟩
  | norm t =>
    simp only [XItem.ren, XItem.norm.injEq, heq_eq_eq, true_and]
    exact hval t fun p hp => hvar p (mem_allVars_norm.mpr hp)
  | eqn Zs M N =>
    simp only [XItem.ren, XItem.eqn.injEq, heq_eq_eq, true_and]
    refine ⟨List.map_congr_left fun p hp => ?_,
      hterm M fun p hp => hvar p (mem_allVars_eqn.mpr (Or.inl hp)),
      hterm N fun p hp => hvar p (mem_allVars_eqn.mpr (Or.inr (Or.inl hp)))⟩
    simp [hvar p (mem_allVars_eqn.mpr (Or.inr (Or.inr hp)))]
  | solFo x t =>
    simp only [XItem.ren, XItem.solFo.injEq, heq_eq_eq, true_and]
    exact ⟨hvar ⟨_, x⟩ (mem_allVars_solFo.mpr (Or.inr rfl)),
      hval t fun p hp => hvar p (mem_allVars_solFo.mpr (Or.inl hp))⟩
  | solSo X M =>
    simp only [XItem.ren, XItem.solSo.injEq, heq_eq_eq, true_and]
    exact ⟨hvar ⟨_, X⟩ (mem_allVars_solSo.mpr (Or.inr rfl)),
      hterm M fun p hp => hvar p (mem_allVars_solSo.mpr (Or.inl hp))⟩

end RenFinset

private theorem val_isubst_diag_ren_inv {ρ₁ ρ₂ : Ren S α} (h : ∀ τ x, ρ₂ τ (ρ₁ τ x) = x)
    {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (Procedure.diag ρ₂.toSubst) (Val.isubst (Procedure.diag ρ₁.toSubst) t) = t := by
  classical
  funext i
  simp only [Val.isubst, Procedure.diag, Term.subst_subst]
  exact Term.subst_eq_self_of_eq_var fun p _ => by
    simp only [Term.subst_var, Ren.toSubst_apply, h]

/-! ## Computable pending-set update `pendNext` -/

section PendNext

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-- Whether `X ▷? t` is already an item of `Γ` unchanged. -/
def hasDed (Γ : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) : Bool :=
  Γ.any fun
    | .ded (τ := τ') X' t' =>
      decide ((⟨τ', X'⟩ : Sigma α) = ⟨τ, X⟩) &&
        decide ((⟨τ', t'⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩)
    | _ => false

theorem hasDed_eq_true {Γ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ} :
    hasDed Γ X t = true ↔ XItem.ded X t ∈ Γ := by
  rw [hasDed, List.any_eq_true]
  constructor
  · rintro ⟨it, hit, hcond⟩
    cases it with
    | ded X' t' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hX, ht⟩ := hcond
      obtain ⟨rfl, hX'⟩ := Sigma.mk.injEq .. ▸ hX
      obtain ⟨-, ht'⟩ := Sigma.mk.injEq .. ▸ ht
      cases eq_of_heq hX'
      cases eq_of_heq ht'
      exact hit
    | _ => simp at hcond
  · intro hit
    exact ⟨XItem.ded X t, hit, by simp⟩

/-- Deduction constraints of `Δ` not already present unchanged in `Γ`. -/
def pendChanged (Γ Δ : XSystem S α ι) : Finset (Sigma α) :=
  (Δ.filterMap fun
    | .ded X t => if hasDed Γ X t then none else some ⟨_, X⟩
    | _ => none).toFinset

theorem mem_pendChanged_iff {Γ Δ : XSystem S α ι} {p : Sigma α} :
    p ∈ pendChanged Γ Δ ↔ ∃ (t : Val S α ι p.1),
      XItem.ded p.2 t ∈ Δ ∧ XItem.ded p.2 t ∉ Γ := by
  rw [pendChanged, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | ded X t =>
      by_cases hd : hasDed Γ X t = true
      · simp [hd] at h
      · simp only [Bool.not_eq_true] at hd
        simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨t, hit, fun hc => by rw [← hasDed_eq_true] at hc; simp [hd] at hc⟩
    | _ => simp at h
  · rintro ⟨t, hΔ, hΓ⟩
    refine ⟨XItem.ded p.2 t, hΔ, ?_⟩
    have hd : hasDed Γ p.2 t = false := by
      rw [Bool.eq_false_iff]; intro hc; exact hΓ (hasDed_eq_true.mp hc)
    simp [hd]

/-- **Pending-set update across a step `Γ ⟹ Δ`**: keep still-present pending constraints and add
every constraint of `Δ` that is new or whose right-hand side changed. -/
def pendNext (Γ Δ : XSystem S α ι) (P : Finset (Sigma α)) : Finset (Sigma α) :=
  (P ∪ pendChanged Γ Δ) ∩ xDedVars Δ

theorem pendNext_subset_xDedVars (Γ Δ : XSystem S α ι) (P : Finset (Sigma α)) :
    pendNext Γ Δ P ⊆ xDedVars Δ :=
  Finset.inter_subset_right

/-- `pendNext` satisfies `XPendNext` unconditionally. -/
theorem xPendNext_pendNext (Γ Δ : XSystem S α ι) (P : Finset (Sigma α)) :
    XPendNext Γ Δ P (pendNext Γ Δ P) := by
  intro τ X t hit hnot
  rw [pendNext, Finset.mem_inter, not_and] at hnot
  have hmem : (⟨τ, X⟩ : Sigma α) ∈ xDedVars Δ := mem_xDedVars.mpr (mem_xDed_of_mem hit)
  have h1 := hnot
  have h2 : (⟨τ, X⟩ : Sigma α) ∉ P ∪ pendChanged Γ Δ := fun hc => h1 hc hmem
  rw [Finset.mem_union, not_or] at h2
  refine ⟨?_, h2.1⟩
  by_contra hΓ
  exact h2.2 (mem_pendChanged_iff.mpr ⟨t, hit, hΓ⟩)

/-- `pendChanged` is equivariant under invertible renamings. -/
theorem pendChanged_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ Δ : XSystem S α ι) :
    pendChanged (xRen ρ Γ) (xRen ρ Δ) = renFinset ρ (pendChanged Γ Δ) := by
  ext ⟨τ, X⟩
  rw [mem_pendChanged_iff, mem_renFinset_iff hinv, mem_pendChanged_iff]
  constructor
  · rintro ⟨t, hΔ, hΓ⟩
    refine ⟨Val.isubst (diag σ.toSubst) t, ?_, ?_⟩
    · have h' : XItem.ren σ (XItem.ded X t) ∈ xRen σ (xRen ρ Δ) :=
        List.mem_map.mpr ⟨_, hΔ, rfl⟩
      rwa [xRen_xRen hinv.left] at h'
    · intro hc
      have h' : XItem.ren ρ (XItem.ded (σ τ X) (Val.isubst (diag σ.toSubst) t)) ∈ xRen ρ Γ :=
        List.mem_map.mpr ⟨_, hc, rfl⟩
      simp only [XItem.ren, hinv.right, val_isubst_diag_ren_inv hinv.right] at h'
      exact hΓ h'
  · rintro ⟨t, hΔ, hΓ⟩
    refine ⟨Val.isubst (diag ρ.toSubst) t, ?_, ?_⟩
    · have h' : XItem.ren ρ (XItem.ded (σ τ X) t) ∈ xRen ρ Δ := List.mem_map.mpr ⟨_, hΔ, rfl⟩
      simpa [XItem.ren, hinv.right] using h'
    · intro hc
      have h' : XItem.ren σ (XItem.ded X (Val.isubst (diag ρ.toSubst) t)) ∈ xRen σ (xRen ρ Γ) :=
        List.mem_map.mpr ⟨_, hc, rfl⟩
      rw [xRen_xRen hinv.left] at h'
      simp only [XItem.ren, val_isubst_diag_ren_inv hinv.left] at h'
      exact hΓ h'

/-- **`pendNext` is equivariant under invertible renamings.** -/
theorem pendNext_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ Δ : XSystem S α ι)
    (P : Finset (Sigma α)) :
    pendNext (xRen ρ Γ) (xRen ρ Δ) (renFinset ρ P) = renFinset ρ (pendNext Γ Δ P) := by
  simp only [pendNext, pendChanged_ren hinv, xDedVars_xRen hinv, renFinset_union,
    renFinset_inter hinv]

/-- **`pendNext` is invariant under slack differences** (`ded` items are non-slack). -/
theorem pendNext_congr {Γ Γ' Δ Δ' : XSystem S α ι} (hΓ : xDropSlack Γ = xDropSlack Γ')
    (hΔ : xDropSlack Δ = xDropSlack Δ') (P : Finset (Sigma α)) :
    pendNext Γ Δ P = pendNext Γ' Δ' P := by
  have hmem : ∀ {A B : XSystem S α ι}, xDropSlack A = xDropSlack B →
      ∀ {τ : S.Srt} {X : α τ} {t : Val S α ι τ}, XItem.ded X t ∈ A ↔ XItem.ded X t ∈ B := by
    intro A B hAB τ X t
    have h1 := mem_xDropSlack_iff (Γ := A) (it := XItem.ded X t)
    have h2 := mem_xDropSlack_iff (Γ := B) (it := XItem.ded X t)
    simp only [XItem.isSlack, and_true] at h1 h2
    rw [← h1, hAB, h2]
  have hch : pendChanged Γ Δ = pendChanged Γ' Δ' := by
    ext p
    simp only [mem_pendChanged_iff, hmem hΓ, hmem hΔ]
  simp only [pendNext, hch, xDedVars_congr hΔ]

end PendNext

/-! ## Finding the leftmost `Coalesce` partner -/

section FindPartner

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-- Find the leftmost constraint `X' ▷? t` in `L` with `X' ≠ X`, splitting `L` around it. -/
def findPartnerIn {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    XSystem S α ι → Option (XSystem S α ι × α τ × XSystem S α ι)
  | [] => none
  | it :: rest =>
    match it with
    | .ded (τ := τ') X' t' =>
      if h : (⟨τ', t'⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩ then
        let X'' : α τ := cast (congrArg α (congrArg Sigma.fst h)) X'
        if (⟨τ, X''⟩ : Sigma α) = ⟨τ, X⟩ then
          (findPartnerIn X t rest).map fun s => (it :: s.1, s.2.1, s.2.2)
        else some ([], X'', rest)
      else (findPartnerIn X t rest).map fun s => (it :: s.1, s.2.1, s.2.2)
    | _ => (findPartnerIn X t rest).map fun s => (it :: s.1, s.2.1, s.2.2)

theorem findPartnerIn_eq_some {τ : S.Srt} {X X' : α τ} {t : Val S α ι τ} :
    ∀ {L A B : XSystem S α ι}, findPartnerIn X t L = some (A, X', B) ↔
      L = A ++ XItem.ded X' t :: B ∧ (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ ∧
        ∀ Y : α τ, XItem.ded Y t ∈ A → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩
  | [], A, B => by
    simp only [findPartnerIn, reduceCtorEq, false_iff, not_and]
    intro h; cases A <;> simp at h
  | it :: rest, A, B => by
    constructor
    · intro h
      unfold findPartnerIn at h
      cases it with
      | @ded τ' X₀ t₀ =>
        dsimp only at h
        by_cases ht : (⟨τ', t₀⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩
        · obtain ⟨rfl, ht'⟩ := Sigma.mk.injEq .. ▸ ht
          cases eq_of_heq ht'
          simp only [↓reduceDIte, cast_eq] at h
          by_cases hX : (⟨τ', X₀⟩ : Sigma α) = ⟨τ', X⟩
          · simp only [hX, ↓reduceIte] at h
            obtain ⟨⟨A', X₁, B'⟩, hf, heq⟩ := Option.map_eq_some_iff.mp h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ heq
            obtain ⟨hrest, hne, hA'⟩ := (findPartnerIn_eq_some).mp hf
            refine ⟨by rw [hrest]; rfl, hne, fun Y hY => ?_⟩
            rcases List.mem_cons.mp hY with hY' | hY'
            · obtain ⟨-, hYX, -⟩ := XItem.ded.injEq .. ▸ hY'
              cases eq_of_heq hYX
              exact hX
            · exact hA' Y hY'
          · simp only [hX, ↓reduceIte, Option.some.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ h
            exact ⟨rfl, hX, fun _ hm => by simp at hm⟩
        · simp only [ht, ↓reduceDIte] at h
          obtain ⟨⟨A', X₁, B'⟩, hf, heq⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ heq
          obtain ⟨hrest, hne, hA'⟩ := (findPartnerIn_eq_some).mp hf
          refine ⟨by rw [hrest]; rfl, hne, fun Y hY => ?_⟩
          rcases List.mem_cons.mp hY with hY' | hY'
          · obtain ⟨rfl, -, ht'⟩ := XItem.ded.injEq .. ▸ hY'
            cases eq_of_heq ht'
            exact absurd rfl ht
          · exact hA' Y hY'
      | _ =>
        dsimp only at h
        obtain ⟨⟨A', X₁, B'⟩, hf, heq⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ Prod.mk.injEq .. ▸ heq
        obtain ⟨hrest, hne, hA'⟩ := (findPartnerIn_eq_some).mp hf
        refine ⟨by rw [hrest]; rfl, hne, fun Y hY => ?_⟩
        rcases List.mem_cons.mp hY with hY' | hY'
        · simp at hY'
        · exact hA' Y hY'
    · rintro ⟨hdec, hne, hA⟩
      cases A with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hdec
        obtain ⟨rfl, rfl⟩ := hdec
        simp [findPartnerIn, hne]
      | cons a A' =>
        simp only [List.cons_append, List.cons.injEq] at hdec
        obtain ⟨rfl, rfl⟩ := hdec
        have hih : findPartnerIn X t (A' ++ XItem.ded X' t :: B) = some (A', X', B) :=
          (findPartnerIn_eq_some).mpr ⟨rfl, hne, fun Y hY => hA Y (List.mem_cons_of_mem _ hY)⟩
        unfold findPartnerIn
        cases it with
        | @ded τ' X₀ t₀ =>
          dsimp only
          by_cases ht : (⟨τ', t₀⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩
          · obtain ⟨rfl, ht'⟩ := Sigma.mk.injEq .. ▸ ht
            cases eq_of_heq ht'
            have hX : (⟨τ', X₀⟩ : Sigma α) = ⟨τ', X⟩ := hA X₀ (List.mem_cons_self ..)
            simp [hX, hih]
          · simp [ht, hih]
        | _ => simp [hih]

theorem findPartnerIn_eq_none {τ : S.Srt} {X : α τ} {t : Val S α ι τ} :
    ∀ {L : XSystem S α ι}, findPartnerIn X t L = none ↔
      ∀ Y : α τ, XItem.ded Y t ∈ L → (⟨τ, Y⟩ : Sigma α) = ⟨τ, X⟩
  | [] => by simp [findPartnerIn]
  | it :: rest => by
    constructor
    · intro h Y hY
      unfold findPartnerIn at h
      cases it with
      | @ded τ' X₀ t₀ =>
        dsimp only at h
        by_cases ht : (⟨τ', t₀⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩
        · obtain ⟨rfl, ht'⟩ := Sigma.mk.injEq .. ▸ ht
          cases eq_of_heq ht'
          simp only [↓reduceDIte, cast_eq] at h
          by_cases hX : (⟨τ', X₀⟩ : Sigma α) = ⟨τ', X⟩
          · simp only [hX, ↓reduceIte, Option.map_eq_none_iff] at h
            rcases List.mem_cons.mp hY with hY' | hY'
            · obtain ⟨-, hYX, -⟩ := XItem.ded.injEq .. ▸ hY'
              cases eq_of_heq hYX; exact hX
            · exact (findPartnerIn_eq_none).mp h Y hY'
          · simp [hX] at h
        · simp only [ht, ↓reduceDIte, Option.map_eq_none_iff] at h
          rcases List.mem_cons.mp hY with hY' | hY'
          · obtain ⟨rfl, -, ht'⟩ := XItem.ded.injEq .. ▸ hY'
            cases eq_of_heq ht'; exact absurd rfl ht
          · exact (findPartnerIn_eq_none).mp h Y hY'
      | _ =>
        dsimp only at h
        rw [Option.map_eq_none_iff] at h
        rcases List.mem_cons.mp hY with hY' | hY'
        · simp at hY'
        · exact (findPartnerIn_eq_none).mp h Y hY'
    · intro hall
      have hih : findPartnerIn X t rest = none :=
        (findPartnerIn_eq_none).mpr fun Y hY => hall Y (List.mem_cons_of_mem _ hY)
      unfold findPartnerIn
      cases it with
      | @ded τ' X₀ t₀ =>
        dsimp only
        by_cases ht : (⟨τ', t₀⟩ : (υ : S.Srt) × Val S α ι υ) = ⟨τ, t⟩
        · obtain ⟨rfl, ht'⟩ := Sigma.mk.injEq .. ▸ ht
          cases eq_of_heq ht'
          have hX : (⟨τ', X₀⟩ : Sigma α) = ⟨τ', X⟩ := hall X₀ (List.mem_cons_self ..)
          simp [hX, hih]
        · simp [ht, hih]
      | _ => simp [hih]

theorem isLeftPartner_iff_findPartnerIn {Γ₁ A B : XSystem S α ι} {τ : S.Srt} {X X' : α τ}
    {t : Val S α ι τ} :
    IsLeftPartner Γ₁ X t A B X' ↔ findPartnerIn X t Γ₁ = some (A, X', B) :=
  findPartnerIn_eq_some.symm

theorem isRightPartner_iff_findPartnerIn {Γ₁ Γ₂ B C : XSystem S α ι} {τ : S.Srt} {X X' : α τ}
    {t : Val S α ι τ} :
    IsRightPartner Γ₁ Γ₂ X t B C X' ↔
      findPartnerIn X t Γ₁ = none ∧ findPartnerIn X t Γ₂ = some (B, X', C) := by
  rw [IsRightPartner, findPartnerIn_eq_none, findPartnerIn_eq_some]
  tauto

theorem noPartner_iff_findPartnerIn {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} :
    NoPartner Γ₁ Γ₂ X t ↔ findPartnerIn X t Γ₁ = none ∧ findPartnerIn X t Γ₂ = none := by
  rw [NoPartner, findPartnerIn_eq_none, findPartnerIn_eq_none]

theorem findPartnerIn_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (L : XSystem S α ι) :
    findPartnerIn (ρ τ X) (Val.isubst (diag ρ.toSubst) t) (xRen ρ L) =
      (findPartnerIn X t L).map fun s => (xRen ρ s.1, ρ τ s.2.1, xRen ρ s.2.2) := by
  cases hf : findPartnerIn X t L with
  | none =>
    rw [Option.map_none, findPartnerIn_eq_none]
    intro Y hY
    have hY' : XItem.ded (σ τ Y) t ∈ L := by
      have h' : XItem.ren σ (XItem.ded Y (Val.isubst (diag ρ.toSubst) t)) ∈ xRen σ (xRen ρ L) :=
        List.mem_map.mpr ⟨_, hY, rfl⟩
      rw [xRen_xRen hinv.left] at h'
      simpa [XItem.ren, val_isubst_diag_ren_inv hinv.left] using h'
    have hEq := (findPartnerIn_eq_none.mp hf) (σ τ Y) hY'
    obtain ⟨-, hYX⟩ := Sigma.mk.injEq .. ▸ hEq
    have hYX' : σ τ Y = X := eq_of_heq hYX
    simp [← hYX', hinv.right]
  | some s =>
    obtain ⟨A, X', B⟩ := s
    obtain ⟨hdec, hne, hA⟩ := findPartnerIn_eq_some.mp hf
    rw [Option.map_some, findPartnerIn_eq_some]
    refine ⟨by rw [hdec, xRen_append, xRen_cons]; rfl, Ren.sigma_ne hinv.injective hne,
      fun Y hY => ?_⟩
    have hY' : XItem.ded (σ τ Y) t ∈ A := by
      have h' : XItem.ren σ (XItem.ded Y (Val.isubst (diag ρ.toSubst) t)) ∈ xRen σ (xRen ρ A) :=
        List.mem_map.mpr ⟨_, hY, rfl⟩
      rw [xRen_xRen hinv.left] at h'
      simpa [XItem.ren, val_isubst_diag_ren_inv hinv.left] using h'
    have hEq := hA (σ τ Y) hY'
    obtain ⟨-, hYX⟩ := Sigma.mk.injEq .. ▸ hEq
    have hYX' : σ τ Y = X := eq_of_heq hYX
    simp [← hYX', hinv.right]

theorem findPartnerIn_subN_none {L' L : XSystem S α ι} (hdrop : xDropSlack L' = xDropSlack L)
    {τ : S.Srt} {X : α τ} {t : Val S α ι τ} :
    findPartnerIn X t L' = none ↔ findPartnerIn X t L = none := by
  have hmem : ∀ Y : α τ, XItem.ded Y t ∈ L' ↔ XItem.ded Y t ∈ L := fun Y => by
    have h1 := mem_xDropSlack_iff (Γ := L') (it := XItem.ded Y t)
    have h2 := mem_xDropSlack_iff (Γ := L) (it := XItem.ded Y t)
    simp only [XItem.isSlack, and_true] at h1 h2
    rw [← h1, hdrop, h2]
  simp only [findPartnerIn_eq_none, hmem]

theorem findPartnerIn_subN_some {L' L A B : XSystem S α ι} (hdrop : xDropSlack L' = xDropSlack L)
    {τ : S.Srt} {X X' : α τ} {t : Val S α ι τ}
    (hf : findPartnerIn X t L = some (A, X', B)) :
    ∃ A' B' : XSystem S α ι, findPartnerIn X t L' = some (A', X', B') ∧
      L' = A' ++ XItem.ded X' t :: B' ∧ xDropSlack A' = xDropSlack A ∧
      xDropSlack B' = xDropSlack B := by
  obtain ⟨hdec, hne, hA⟩ := findPartnerIn_eq_some.mp hf
  obtain ⟨A', B', hL', hA', hB'⟩ := exists_split_cons_of_dropSlack (hdec ▸ hdrop) rfl
  refine ⟨A', B', findPartnerIn_eq_some.mpr ⟨hL', hne, fun Y hY => ?_⟩, hL', hA', hB'⟩
  have hmem : XItem.ded Y t ∈ A := by
    have h1 := mem_xDropSlack_iff (Γ := A') (it := XItem.ded Y t)
    have h2 := mem_xDropSlack_iff (Γ := A) (it := XItem.ded Y t)
    simp only [XItem.isSlack, and_true] at h1 h2
    exact h2.mp (hA' ▸ h1.mpr hY)
  exact hA Y hmem

end FindPartner

/-! ## Equivariance and slack-invariance of `findPending` -/

section FindPendingEquiv

variable [DecidableEq (Sigma α)]

theorem findPending_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ : XSystem S α ι)
    (P : Finset (Sigma α)) :
    findPending (xRen ρ Γ) (renFinset ρ P) =
      (findPending Γ P).map fun s => (xRen ρ s.1, XItem.ren ρ s.2.1, xRen ρ s.2.2) := by
  induction Γ with
  | nil => rfl
  | cons x rest ih =>
    rw [xRen_cons]
    unfold findPending
    cases hdv : XItem.dedVar x with
    | none =>
      have hdv' : XItem.dedVar (XItem.ren ρ x) = none := by
        cases x <;> simp_all [XItem.dedVar, XItem.ren]
      rw [hdv', ih]
      cases findPending rest P <;> rfl
    | some q =>
      cases x with
      | ded X t =>
        simp only [XItem.dedVar, Option.some.injEq] at hdv
        subst hdv
        have hiff : (⟨_, ρ _ X⟩ : Sigma α) ∈ renFinset ρ P ↔ (⟨_, X⟩ : Sigma α) ∈ P :=
          mem_renFinset_apply_iff hinv (p := ⟨_, X⟩)
        by_cases hq : (⟨_, X⟩ : Sigma α) ∈ P
        · simp [XItem.ren, XItem.dedVar, hiff.mpr hq, hq]
        · have hq' : (⟨_, ρ _ X⟩ : Sigma α) ∉ renFinset ρ P := fun hc => hq (hiff.mp hc)
          simp only [XItem.ren, XItem.dedVar, hq', hq, ↓reduceIte, ih]
          cases findPending rest P <;> rfl
      | _ => simp [XItem.dedVar] at hdv

theorem findPending_subN_none {Γ' Γ : XSystem S α ι} (hdrop : xDropSlack Γ' = xDropSlack Γ)
    (P : Finset (Sigma α)) :
    findPending Γ' P = none ↔ findPending Γ P = none := by
  simp only [findPending_eq_none]
  have hmem : ∀ (τ : S.Srt) (X : α τ) (t : Val S α ι τ), XItem.ded X t ∈ Γ' ↔ XItem.ded X t ∈ Γ :=
    fun τ X t => by
      have h1 := mem_xDropSlack_iff (Γ := Γ') (it := XItem.ded X t)
      have h2 := mem_xDropSlack_iff (Γ := Γ) (it := XItem.ded X t)
      simp only [XItem.isSlack, and_true] at h1 h2
      rw [← h1, hdrop, h2]
  constructor
  · intro h it hit p hp
    cases it with
    | ded X t =>
      simp only [XItem.dedVar, Option.some.injEq] at hp; subst hp
      exact h _ ((hmem _ X t).mpr hit) _ rfl
    | _ => simp [XItem.dedVar] at hp
  · intro h it hit p hp
    cases it with
    | ded X t =>
      simp only [XItem.dedVar, Option.some.injEq] at hp; subst hp
      exact h _ ((hmem _ X t).mp hit) _ rfl
    | _ => simp [XItem.dedVar] at hp

theorem findPending_eq_some_iff {Γ Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    {P : Finset (Sigma α)} :
    findPending Γ P = some (Γ₁, it, Γ₂) ↔
      Γ = Γ₁ ++ it :: Γ₂ ∧
        (∃ (τ : S.Srt) (X : α τ) (t : Val S α ι τ),
          it = XItem.ded X t ∧ (⟨τ, X⟩ : Sigma α) ∈ P) ∧
        ∀ jt ∈ Γ₁, ∀ p : Sigma α, XItem.dedVar jt = some p → p ∉ P := by
  constructor
  · exact findPending_eq_some
  · rintro ⟨rfl, ⟨τ, X, t, rfl, hXP⟩, hpre⟩
    induction Γ₁ with
    | nil => simp [findPending, XItem.dedVar, hXP]
    | cons a A' ih =>
      rw [List.cons_append]
      have hih := ih fun jt hjt => hpre jt (List.mem_cons_of_mem _ hjt)
      unfold findPending
      cases hdv : XItem.dedVar a with
      | none => simp [hih]
      | some q =>
        have hq : q ∉ P := hpre a (List.mem_cons_self ..) q hdv
        simp [hq, hih]

theorem findPending_subN_some {Γ' Γ Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι}
    (hdrop : xDropSlack Γ' = xDropSlack Γ) {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, it, Γ₂)) :
    ∃ Γ₁' Γ₂' : XSystem S α ι, findPending Γ' P = some (Γ₁', it, Γ₂') ∧
      Γ' = Γ₁' ++ it :: Γ₂' ∧ xDropSlack Γ₁' = xDropSlack Γ₁ ∧
      xDropSlack Γ₂' = xDropSlack Γ₂ := by
  obtain ⟨hdec, ⟨τ, X, t, rfl, hXP⟩, hpre⟩ := findPending_eq_some hfp
  obtain ⟨Γ₁', Γ₂', hΓ', h1, h2⟩ := exists_split_cons_of_dropSlack (hdec ▸ hdrop) rfl
  refine ⟨Γ₁', Γ₂', findPending_eq_some_iff.mpr ⟨hΓ', ⟨τ, X, t, rfl, hXP⟩, ?_⟩, hΓ', h1, h2⟩
  intro jt hjt p hp
  cases jt with
  | ded Y u =>
    have hmem : XItem.ded Y u ∈ Γ₁ := by
      have ha := mem_xDropSlack_iff (Γ := Γ₁') (it := XItem.ded Y u)
      have hb := mem_xDropSlack_iff (Γ := Γ₁) (it := XItem.ded Y u)
      simp only [XItem.isSlack, and_true] at ha hb
      exact hb.mp (h1 ▸ ha.mpr hjt)
    exact hpre _ hmem p hp
  | _ => simp [XItem.dedVar] at hp

end FindPendingEquiv

/-! ## Single-position step enumerator `pendStepsAt` and saturation `pendSat` -/

section Sweep

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **Single-position pre-resolution steps** at the leftmost pending constraint of `(Γ, P)`. -/
def pendStepsAt (Γ : XSystem S α ι) (P : Finset (Sigma α)) : List (XSystem S α ι) :=
  match findPending Γ P with
  | none => []
  | some (Γ₁, .ded X t, Γ₂) =>
    match findPartnerIn X t Γ₁ with
    | some (A, X', B) =>
      [xSubstSo (oneSubst X (Term.var X'))
        (A ++ XItem.ded X' t :: (B ++ XItem.solSo X (Term.var X') :: Γ₂))]
    | none =>
      match findPartnerIn X t Γ₂ with
      | some (B, X', C) =>
        [xSubstSo (oneSubst X' (Term.var X))
          (Γ₁ ++ XItem.ded X t :: (B ++ XItem.solSo X' (Term.var X) :: C))]
      | none =>
        match t default with
        | .var _ => []
        | .app _ _ _ =>
          imitateAt (xVarsFinset Γ) Γ₁ (XItem.ded X t) Γ₂ ++
            Γ.flatMap fun itR => projectAt Γ Γ₁ (XItem.ded X t) itR Γ₂
  | some _ => []

/-- **Every step of `pendStepsAt` is a step of `preSteps`.** This immediately inherits soundness
and name preservation from `Compute/Steps.lean` and `Compute/Names.lean`. -/
theorem pendStepsAt_subset_preSteps {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : Δ ∈ pendStepsAt Γ P) : Δ ∈ preSteps Γ := by
  unfold pendStepsAt at h
  cases hfp : findPending Γ P with
  | none => rw [hfp] at h; simp at h
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    rw [hfp] at h
    obtain ⟨hdec, ⟨τ, X, t, rfl, -⟩, -⟩ := findPending_eq_some hfp
    dsimp only at h
    cases hL : findPartnerIn X t Γ₁ with
    | some sL =>
      obtain ⟨A, X', B⟩ := sL
      rw [hL, List.mem_singleton] at h
      subst h
      obtain ⟨hΓ₁, hne, -⟩ := findPartnerIn_eq_some.mp hL
      rw [hdec, hΓ₁, List.append_assoc, List.cons_append]
      rw [preSteps, List.mem_append, List.mem_append]
      exact Or.inl (Or.inl (stepCoalesce_complete hne))
    | none =>
      rw [hL] at h
      cases hR : findPartnerIn X t Γ₂ with
      | some sR =>
        obtain ⟨B, X', C⟩ := sR
        rw [hR, List.mem_singleton] at h
        subst h
        obtain ⟨hΓ₂, hne, -⟩ := findPartnerIn_eq_some.mp hR
        rw [hdec, hΓ₂]
        rw [preSteps, List.mem_append, List.mem_append]
        exact Or.inl (Or.inl (stepCoalesce_complete hne.symm))
      | none =>
        rw [hR] at h
        cases ht : t default with
        | var x => rw [ht] at h; simp at h
        | app f hf args =>
          rw [ht, List.mem_append] at h
          rw [preSteps, List.mem_append, List.mem_append]
          rcases h with h | h
          · refine Or.inl (Or.inr ?_)
            rw [stepImitate, List.mem_flatMap]
            exact ⟨(Γ₁, XItem.ded X t, Γ₂), hdec ▸ mem_splits_of_eq .., h⟩
          · refine Or.inr ?_
            rw [stepProject, List.mem_flatMap]
            exact ⟨(Γ₁, XItem.ded X t, Γ₂), hdec ▸ mem_splits_of_eq .., h⟩

theorem pendStepsAt_sound [Subsingleton ι] {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : Δ ∈ pendStepsAt Γ P) : XStep Γ (some Δ) :=
  preSteps_sound (pendStepsAt_subset_preSteps h)

theorem pendStepsAt_names [Subsingleton ι] {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : Δ ∈ pendStepsAt Γ P) : ∀ p ∈ xVars Δ, OldOrMinted Γ p :=
  preSteps_names (pendStepsAt_subset_preSteps h)

end Sweep

section DropVar

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι]

/-- If the leftmost pending constraint is a bare variable with no partner, return its variable;
otherwise `none`. -/
def pendDropVar (Γ : XSystem S α ι) (P : Finset (Sigma α)) : Option (Sigma α) :=
  match findPending Γ P with
  | some (Γ₁, .ded (τ := τ) X t, Γ₂) =>
    match findPartnerIn X t Γ₁, findPartnerIn X t Γ₂, t default with
    | none, none, .var _ => some ⟨τ, X⟩
    | _, _, _ => none
  | _ => none

theorem pendDropVar_mem {Γ : XSystem S α ι} {P : Finset (Sigma α)} {p : Sigma α}
    (h : pendDropVar Γ P = some p) : p ∈ P := by
  unfold pendDropVar at h
  cases hfp : findPending Γ P with
  | none => rw [hfp] at h; simp at h
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨-, ⟨τ, X, t, rfl, hXP⟩, -⟩ := findPending_eq_some hfp
    rw [hfp] at h; dsimp only at h
    cases hL : findPartnerIn X t Γ₁ <;> rw [hL] at h
    · cases hR : findPartnerIn X t Γ₂ <;> rw [hR] at h
      · cases ht : t default <;> rw [ht] at h
        · rw [Option.some.injEq] at h; exact h ▸ hXP
        · simp at h
      · simp at h
    · simp at h

theorem pendDropVar_eq_some_of_drop {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X x : α τ}
    {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X (fun _ => Term.var x), Γ₂))
    (hno : NoPartner Γ₁ Γ₂ X (fun _ => Term.var x)) :
    pendDropVar Γ P = some ⟨τ, X⟩ := by
  obtain ⟨hL, hR⟩ := noPartner_iff_findPartnerIn.mp hno
  unfold pendDropVar
  simp [hfp, hL, hR]

theorem pendDropVar_subN {Γ' Γ : XSystem S α ι} (hdrop : xDropSlack Γ' = xDropSlack Γ)
    (P : Finset (Sigma α)) : pendDropVar Γ' P = pendDropVar Γ P := by
  cases hfp : findPending Γ P with
  | none =>
    have hfp' : findPending Γ' P = none := (findPending_subN_none hdrop P).mpr hfp
    simp [pendDropVar, hfp, hfp']
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨-, ⟨τ, X, t, rfl, -⟩, -⟩ := findPending_eq_some hfp
    obtain ⟨Γ₁', Γ₂', hfp', -, h1, h2⟩ := findPending_subN_some hdrop hfp
    unfold pendDropVar; rw [hfp, hfp']; dsimp only
    cases hL : findPartnerIn X t Γ₁ with
    | some sL =>
      obtain ⟨_, _, hL', -, -, -⟩ := findPartnerIn_subN_some h1 hL
      simp [hL']
    | none =>
      have hL' : findPartnerIn X t Γ₁' = none := (findPartnerIn_subN_none h1).mpr hL
      rw [hL']
      cases hR : findPartnerIn X t Γ₂ with
      | some sR =>
        obtain ⟨_, _, hR', -, -, -⟩ := findPartnerIn_subN_some h2 hR
        simp [hR']
      | none =>
        have hR' : findPartnerIn X t Γ₂' = none := (findPartnerIn_subN_none h2).mpr hR
        rw [hR']

theorem pendDropVar_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) (Γ : XSystem S α ι)
    (P : Finset (Sigma α)) :
    pendDropVar (xRen ρ Γ) (renFinset ρ P) =
      (pendDropVar Γ P).map fun p => ⟨p.1, ρ p.1 p.2⟩ := by
  unfold pendDropVar
  rw [findPending_ren hinv]
  cases hfp : findPending Γ P with
  | none => rfl
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨-, ⟨τ, X, t, rfl, -⟩, -⟩ := findPending_eq_some hfp
    simp only [Option.map_some, XItem.ren, findPartnerIn_ren hinv]
    cases findPartnerIn X t Γ₁ <;> cases findPartnerIn X t Γ₂
    · have ht : Val.isubst (Procedure.diag ρ.toSubst) t default = (t default).subst ρ.toSubst :=
        rfl
      rw [ht]
      cases t default <;> simp [Ren.toSubst_apply]
    · rfl
    · rfl
    · rfl

end DropVar

section SatGo

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

theorem pendDropVar_eq_none_of_step {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)}
    (hstep : Δ ∈ pendStepsAt Γ P) : findPending Γ P ≠ none ∧ pendDropVar Γ P = none := by
  unfold pendStepsAt at hstep
  cases hfp : findPending Γ P with
  | none => rw [hfp] at hstep; simp at hstep
  | some s =>
    obtain ⟨Γ₁, it, Γ₂⟩ := s
    obtain ⟨-, ⟨τ, X, t, rfl, -⟩, -⟩ := findPending_eq_some hfp
    rw [hfp] at hstep; dsimp only at hstep
    refine ⟨by simp, ?_⟩
    unfold pendDropVar; rw [hfp]; dsimp only
    cases hL : findPartnerIn X t Γ₁
    · rw [hL] at hstep
      cases hR : findPartnerIn X t Γ₂
      · rw [hR] at hstep
        cases ht : t default
        · rw [ht] at hstep; simp at hstep
        · rfl
      · rfl
    · rfl

/-- **Pending-set pre-resolution to saturation**, starting from `(Γ, P)`.
Terminates lexicographically on `(prioMeas Γ, P.card)`. -/
def pendSatGo [Nonempty ι] [Subsingleton ι] (Γ : XSystem S α ι) (P : Finset (Sigma α)) :
    List (XSystem S α ι) :=
  if findPending Γ P = none then
    if preResolvedTest Γ then [Γ] else []
  else if h : (pendDropVar Γ P).isSome then
    pendSatGo Γ (P.erase ((pendDropVar Γ P).get h))
  else
    (pendStepsAt Γ P).attach.flatMap fun x => pendSatGo x.1 (pendNext Γ x.1 P)
termination_by (prioMeas Γ, P.card)
decreasing_by
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (pendDropVar_mem (Option.some_get h).symm))
  · exact Prod.Lex.left _ _ (prioMeas_lt_of_xPrioStep (XPrioStep.pre (pendStepsAt_sound x.2)))

/-- **Top-level pending-set pre-resolution to saturation** from `Θ`, marking all deduction
constraints of `Θ` initially pending (`xDedVars Θ`). -/
def pendSat [Nonempty ι] [Subsingleton ι] (Θ : XSystem S α ι) : List (XSystem S α ι) :=
  pendSatGo Θ (xDedVars Θ)

variable [Nonempty ι] [Subsingleton ι]

/-- Base case membership in `pendSatGo`. -/
theorem self_mem_pendSatGo {Γ : XSystem S α ι} {P : Finset (Sigma α)}
    (hfp : findPending Γ P = none) (hres : preResolvedTest Γ = true) :
    Γ ∈ pendSatGo Γ P := by
  rw [pendSatGo]
  simp [hfp, hres]

/-- Drop case membership in `pendSatGo`. -/
theorem mem_pendSatGo_of_drop {Γ Γ₁ Γ₂ Λ : XSystem S α ι} {τ : S.Srt} {X x : α τ}
    {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X (fun _ => Term.var x), Γ₂))
    (hno : NoPartner Γ₁ Γ₂ X (fun _ => Term.var x))
    (hΛ : Λ ∈ pendSatGo Γ (P.erase ⟨τ, X⟩)) : Λ ∈ pendSatGo Γ P := by
  rw [pendSatGo]
  have hne : findPending Γ P ≠ none := by simp [hfp]
  have hd : pendDropVar Γ P = some ⟨τ, X⟩ := pendDropVar_eq_some_of_drop hfp hno
  simp [hne, hd, hΛ]

/-- Step case membership in `pendSatGo`. -/
theorem mem_pendSatGo_of_step {Γ Δ Λ : XSystem S α ι} {P : Finset (Sigma α)}
    (hstep : Δ ∈ pendStepsAt Γ P) (hΛ : Λ ∈ pendSatGo Δ (pendNext Γ Δ P)) :
    Λ ∈ pendSatGo Γ P := by
  obtain ⟨hne, hnd⟩ := pendDropVar_eq_none_of_step hstep
  rw [pendSatGo]
  simp only [hne, hnd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte,
    List.mem_flatMap]
  exact ⟨⟨Δ, hstep⟩, List.mem_attach _ _, hΛ⟩

/-- **Soundness of `pendSatGo`**: every output is a pre-resolved system reachable by `XPreStar`. -/
theorem pendSatGo_sound : ∀ {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)},
    Δ ∈ pendSatGo Γ P → XPreStar Γ Δ ∧ XPreResolved Δ := by
  intro Γ Δ P h
  induction Γ, P using pendSatGo.induct with
  | case1 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp only [hfp, hpre, ↓reduceIte, List.mem_singleton] at h
    subst h
    exact ⟨XPreStar.refl _, preResolved_of_test hpre⟩
  | case2 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp [hfp, hpre] at h
  | case3 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte, ↓reduceDIte] at h
    exact ih h
  | case4 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte] at h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨hrun, hres⟩ := ih x hx
    exact ⟨XPreStar.head (pendStepsAt_sound x.2) hrun, hres⟩

/-- **Soundness of `pendSat`**: every system returned by the pending-set pre-resolution sweep is
reached by a `XPreStar` derivation and is pre-resolved. -/
theorem pendSat_sound {Θ Δ : XSystem S α ι} (h : Δ ∈ pendSat Θ) :
    XPreStar Θ Δ ∧ XPreResolved Δ :=
  pendSatGo_sound h

theorem pendSatGo_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) :
    ∀ {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)},
      Δ ∈ pendSatGo Γ P → XAvoids F Γ → XAvoids F Δ := by
  intro Γ Δ P h hΓ
  induction Γ, P using pendSatGo.induct with
  | case1 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp only [hfp, hpre, ↓reduceIte, List.mem_singleton] at h
    exact h ▸ hΓ
  | case2 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp [hfp, hpre] at h
  | case3 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte, ↓reduceDIte] at h
    exact ih h hΓ
  | case4 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte] at h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
    exact ih x hx (xAvoids_of_names hF hΓ (pendStepsAt_names x.2))

theorem pendSat_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) {Θ Δ : XSystem S α ι}
    (h : Δ ∈ pendSat Θ) (hΘ : XAvoids F Θ) : XAvoids F Δ :=
  pendSatGo_avoids hF h hΘ

theorem pendSatGo_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F) :
    ∀ {Γ Δ : XSystem S α ι} {P : Finset (Sigma α)}, Δ ∈ pendSatGo Γ P → XAvoids F Γ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Γ Δ := by
  intro Γ Δ P h hΓ
  induction Γ, P using pendSatGo.induct with
  | case1 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp only [hfp, hpre, ↓reduceIte, List.mem_singleton] at h
    exact h ▸ Relation.ReflTransGen.refl
  | case2 Γ P hfp hpre =>
    rw [pendSatGo] at h
    simp [hfp, hpre] at h
  | case3 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte, ↓reduceDIte] at h
    exact ih h hΓ
  | case4 Γ P hfp hdrop ih =>
    rw [pendSatGo] at h
    simp only [hfp, hdrop, ↓reduceIte] at h
    obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
    have hxA : XAvoids F x.1 := xAvoids_of_names hF hΓ (pendStepsAt_names x.2)
    exact Relation.ReflTransGen.head ⟨pendStepsAt_sound x.2, xResvd_of_xAvoids hsub hxA⟩
      (ih x hx hxA)

theorem pendSat_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F)
    {Θ Δ : XSystem S α ι} (h : Δ ∈ pendSat Θ) (hΘ : XAvoids F Θ) :
    Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ :=
  pendSatGo_resvdRun hF hsub h hΘ

end SatGo

/-! ## Coverings and completeness for `pendSat` -/

section PendComplete

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι]

/-- **What a pending-set sweep step's covering says**: at any invertible renaming `ρ` of `(Γ, P)`
fixing `V`, `pendStepsAt (xRen ρ Γ) (renFinset ρ P)` contains a renaming `xRen ρ' Δ` of `Δ`
whose renaming `ρ'` agrees with `ρ` on every variable of `Γ` (hence keeps `V`, `Γ`, and `P`). -/
def PendCovered (Γ : XSystem S α ι) (P : Finset (Sigma α)) (Δ : XSystem S α ι) : Prop :=
  ∀ (ρ σ : Ren S α), RenInv ρ σ →
    ∃ (Δ' : XSystem S α ι) (ρ' σ' : Ren S α),
      Δ' ∈ pendStepsAt (xRen ρ Γ) (renFinset ρ P) ∧
      RenInv ρ' σ' ∧ (∀ p ∈ xVars Γ, ρ' p.1 p.2 = ρ p.1 p.2) ∧ Δ' = xRen ρ' Δ

/-- **A pending-set sweep run whose steps `pendStepsAt` covers.** -/
inductive XPendEnum : XSystem S α ι → Finset (Sigma α) → XSystem S α ι → Prop
  | /-- No pending constraint remains and the system is pre-resolved. -/
    done (Γ : XSystem S α ι) (P : Finset (Sigma α))
      (hfp : findPending Γ P = none) (hpre : XPreResolved Γ) : XPendEnum Γ P Γ
  | /-- Leftmost pending constraint is a variable with no partner: drop it from `P`. -/
    drop {Γ Γ₁ Γ₂ Λ : XSystem S α ι} {τ : S.Srt} {X x : α τ} {P : Finset (Sigma α)}
      (hfp : findPending Γ P = some (Γ₁, XItem.ded X (fun _ => Term.var x), Γ₂))
      (hno : NoPartner Γ₁ Γ₂ X (fun _ => Term.var x))
      (hrest : XPendEnum Γ (P.erase ⟨τ, X⟩) Λ) : XPendEnum Γ P Λ
  | /-- One covered step at the leftmost pending constraint, advancing `P` by `pendNext`. -/
    head {Γ Δ Λ : XSystem S α ι} {P : Finset (Sigma α)}
      (hstep : XStep Γ (some Δ)) (hcov : PendCovered Γ P Δ)
      (hrest : XPendEnum Δ (pendNext Γ Δ P) Λ) : XPendEnum Γ P Λ

/-- Every `XPendEnum` run is an `XPreStar` run. -/
theorem XPendEnum.toPreStar {Γ Λ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : XPendEnum Γ P Λ) : XPreStar Γ Λ := by
  induction h with
  | done => exact XPreStar.refl _
  | drop _ _ _ ih => exact ih
  | head hstep _ _ ih => exact XPreStar.head hstep ih

/-- **Left-partner `Coalesce` covering** for `pendStepsAt`. -/
theorem pendCovered_coalLeft {Γ Γ₁ Γ₂ A B : XSystem S α ι} {τ : S.Srt} {X X' : α τ}
    {t : Val S α ι τ} {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X t, Γ₂))
    (hpart : IsLeftPartner Γ₁ X t A B X') :
    PendCovered Γ P (xSubstSo (oneSubst X (Term.var X'))
      (A ++ XItem.ded X' t :: (B ++ XItem.solSo X (Term.var X') :: Γ₂))) := by
  intro ρ σ hinv
  have hfp' : findPending (xRen ρ Γ) (renFinset ρ P) =
      some (xRen ρ Γ₁, XItem.ded (ρ τ X) (Val.isubst (diag ρ.toSubst) t), xRen ρ Γ₂) := by
    rw [findPending_ren hinv, hfp]; rfl
  have hL : findPartnerIn (ρ τ X) (Val.isubst (diag ρ.toSubst) t) (xRen ρ Γ₁) =
      some (xRen ρ A, ρ τ X', xRen ρ B) := by
    rw [findPartnerIn_ren hinv, isLeftPartner_iff_findPartnerIn.mp hpart]; rfl
  refine ⟨xSubstSo (oneSubst (ρ τ X) (Term.var (ρ τ X')))
    (xRen ρ A ++ XItem.ded (ρ τ X') (Val.isubst (Procedure.diag ρ.toSubst) t) ::
      (xRen ρ B ++ XItem.solSo (ρ τ X) (Term.var (ρ τ X')) :: xRen ρ Γ₂)),
    ρ, σ, ?_, hinv, fun _ _ => rfl, ?_⟩
  · unfold pendStepsAt
    simp only [hfp', hL, List.mem_singleton]
  · rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
    simp [xRen_append, xRen_cons, XItem.ren, Term.subst_var, Ren.toSubst_apply]

/-- **Right-partner `Coalesce` covering** for `pendStepsAt`. -/
theorem pendCovered_coalRight {Γ Γ₁ Γ₂ B C : XSystem S α ι} {τ : S.Srt} {X X' : α τ}
    {t : Val S α ι τ} {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X t, Γ₂))
    (hpart : IsRightPartner Γ₁ Γ₂ X t B C X') :
    PendCovered Γ P (xSubstSo (oneSubst X' (Term.var X))
      (Γ₁ ++ XItem.ded X t :: (B ++ XItem.solSo X' (Term.var X) :: C))) := by
  intro ρ σ hinv
  obtain ⟨hnoL, hR0⟩ := isRightPartner_iff_findPartnerIn.mp hpart
  have hfp' : findPending (xRen ρ Γ) (renFinset ρ P) =
      some (xRen ρ Γ₁, XItem.ded (ρ τ X) (Val.isubst (diag ρ.toSubst) t), xRen ρ Γ₂) := by
    rw [findPending_ren hinv, hfp]; rfl
  have hL : findPartnerIn (ρ τ X) (Val.isubst (diag ρ.toSubst) t) (xRen ρ Γ₁) = none := by
    rw [findPartnerIn_ren hinv, hnoL]; rfl
  have hR : findPartnerIn (ρ τ X) (Val.isubst (diag ρ.toSubst) t) (xRen ρ Γ₂) =
      some (xRen ρ B, ρ τ X', xRen ρ C) := by
    rw [findPartnerIn_ren hinv, hR0]; rfl
  refine ⟨xSubstSo (oneSubst (ρ τ X') (Term.var (ρ τ X)))
    (xRen ρ Γ₁ ++ XItem.ded (ρ τ X) (Val.isubst (Procedure.diag ρ.toSubst) t) ::
      (xRen ρ B ++ XItem.solSo (ρ τ X') (Term.var (ρ τ X)) :: xRen ρ C)),
    ρ, σ, ?_, hinv, fun _ _ => rfl, ?_⟩
  · unfold pendStepsAt
    simp only [hfp', hL, hR, List.mem_singleton]
  · rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
    simp [xRen_append, xRen_cons, XItem.ren, Term.subst_var, Ren.toSubst_apply]

section SubsingletonCov

variable [Subsingleton ι]

/-- **`Imitate` covering** at the leftmost pending constraint with no partner. -/
theorem pendCovered_imitate {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)} {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂))
    (hno : NoPartner Γ₁ Γ₂ X (fun j => Term.app f hf fun i => ts i j))
    (hpub : Kinds.Pub f)
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ)
    (hinj : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    PendCovered Γ P (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  intro ρ σ hinv
  obtain ⟨hdec, -, -⟩ := findPending_eq_some hfp
  obtain ⟨hnoL, hnoR⟩ := noPartner_iff_findPartnerIn.mp hno
  set ts' : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i) :=
    fun i => Val.isubst (diag ρ.toSubst) (ts i)
  have ht' : Val.isubst (diag ρ.toSubst) (fun j => Term.app f hf fun i => ts i j) =
      fun j => Term.app f hf fun i => ts' i j := by
    funext j; simp [Val.isubst, Procedure.diag, Term.subst_app, ts']
  have hfp' : findPending (xRen ρ Γ) (renFinset ρ P) =
      some (xRen ρ Γ₁, XItem.ded (ρ τ X) (fun j => Term.app f hf fun i => ts' i j), xRen ρ Γ₂) := by
    rw [findPending_ren hinv, hfp]; simp [XItem.ren, ht']
  have hL : findPartnerIn (ρ τ X) (fun j => Term.app f hf fun i => ts' i j) (xRen ρ Γ₁) = none := by
    rw [← ht', findPartnerIn_ren hinv, hnoL]; rfl
  have hR : findPartnerIn (ρ τ X) (fun j => Term.app f hf fun i => ts' i j) (xRen ρ Γ₂) = none := by
    rw [← ht', findPartnerIn_ren hinv, hnoR]; rfl
  have hdec' : xRen ρ Γ =
      xRen ρ Γ₁ ++ XItem.ded (ρ τ X) (fun j => Term.app f hf fun i => ts' i j) :: xRen ρ Γ₂ := by
    rw [hdec, xRen_append, xRen_cons]; simp [XItem.ren, ht']
  set Ys : (i : Fin (S.arity f)) → α (S.argSort f i) :=
    freshFam (xVarsFinset (xRen ρ Γ)) fun i => S.argSort f i
  set Δ₀ := xSubstSo (oneSubst (ρ τ X) (Term.app f hf fun i => Term.var (Ys i)))
    (xRen ρ Γ₁ ++ (List.ofFn fun i => XItem.ded (Ys i) (ts' i)) ++
      XItem.solSo (ρ τ X) (Term.app f hf fun i => Term.var (Ys i)) :: xRen ρ Γ₂)
  have hmem : Δ₀ ∈ pendStepsAt (xRen ρ Γ) (renFinset ρ P) := by
    unfold pendStepsAt
    simp only [hfp', hL, hR, List.mem_append]
    refine Or.inl ?_
    rw [imitateAt_ded_app]
    have hts' : (fun i (_ : ι) => ts' i (default : ι)) = ts' :=
      funext fun i => (val_eq_diag (ts' i) default).symm
    rw [hts', imitateOne]
    simp [hpub, Ys, Δ₀]
  have hfresh' : ∀ i, (⟨S.argSort f i, ρ _ (Xs i)⟩ : Sigma α) ∉ xVars (xRen ρ Γ) :=
    fun i => not_mem_xVars_ren hinv (hfresh i)
  have hinj' : ∀ i j, (⟨S.argSort f i, ρ _ (Xs i)⟩ : Sigma α) = ⟨S.argSort f j, ρ _ (Xs j)⟩ →
      i = j :=
    fun i j hc => hinj i j (Ren.sigma_injective hinv.injective (by simpa using hc))
  have hYfresh : ∀ i, (⟨S.argSort f i, Ys i⟩ : Sigma α) ∉ xVars (xRen ρ Γ) :=
    fun i hc => freshFam_notMem _ (xVarsFinset (xRen ρ Γ)) i (mem_xVarsFinset.mpr hc)
  have hYinj : ∀ i j, (⟨S.argSort f i, Ys i⟩ : Sigma α) = ⟨S.argSort f j, Ys j⟩ → i = j :=
    freshFam_inj _ (xVarsFinset (xRen ρ Γ))
  obtain ⟨ω, ω', hinvω, hfixω, hΔ₀⟩ :=
    xRenEq_imitate (V := xVars (xRen ρ Γ)) (Γ := xRen ρ Γ) (Γ₁ := xRen ρ Γ₁) (Γ₂ := xRen ρ Γ₂)
      (X := ρ τ X) (hf := hf) (ts := ts') (Xs := fun i => ρ _ (Xs i)) (Xs' := Ys)
      hdec' hfresh' hfresh' hinj' hYfresh hYfresh hYinj
  have heq : xRen ρ (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) =
      xSubstSo (oneSubst (ρ τ X) (Term.app f hf fun i => Term.var (ρ _ (Xs i))))
        (xRen ρ Γ₁ ++ (List.ofFn fun i => XItem.ded (ρ _ (Xs i)) (ts' i)) ++
          XItem.solSo (ρ τ X) (Term.app f hf fun i => Term.var (ρ _ (Xs i))) :: xRen ρ Γ₂) := by
    rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
    simp only [XItem.ren, Term.subst_app, Term.subst_var, Ren.toSubst_apply, xRen, List.map_append,
      List.map_cons, List.map_ofFn, ts']
    rfl
  refine ⟨Δ₀, fun υ x => ω υ (ρ υ x), fun υ x => σ υ (ω' υ x), hmem,
    ⟨fun υ x => by simp [hinvω.left, hinv.left], fun υ x => by simp [hinv.right, hinvω.right]⟩,
    fun p hp => hfixω ⟨p.1, ρ p.1 p.2⟩ (by rw [xVars_xRen]; exact ⟨p, hp, rfl⟩), ?_⟩
  have hvalComp : ∀ {υ : S.Srt} (u : Val S α ι υ),
      Val.isubst (Procedure.diag ω.toSubst) (Val.isubst (Procedure.diag ρ.toSubst) u) =
        Val.isubst (Procedure.diag (Ren.toSubst fun ν y => ω ν (ρ ν y))) u := by
    intro υ u; funext i
    simp only [Val.isubst, Procedure.diag, Term.subst_subst]
    rfl
  have htermComp : ∀ {υ : S.Srt} (M : Term S α υ),
      (M.subst ρ.toSubst).subst ω.toSubst =
        M.subst (Ren.toSubst fun ν y => ω ν (ρ ν y)) := by
    intro υ M
    simp only [Term.subst_subst]
    rfl
  dsimp only [Δ₀]
  rw [hΔ₀, ← heq]
  simp only [xRen, List.map_map]
  refine List.map_congr_left fun it _ => ?_
  cases it <;> simp [XItem.ren, hvalComp, htermComp, Function.comp_def]

/-- **`Project` covering** at the leftmost pending constraint with no partner. -/
theorem pendCovered_project {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {t : Val S α ι τ} {M : Term S α τ} {μ : Subst S α α} {σa : Assoc S α} {P : Finset (Sigma α)}
    (hfp : findPending Γ P = some (Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂))
    (hno : NoPartner Γ₁ Γ₂ X (fun j => Term.app f hf fun i => ts i j))
    (hu : unify [(⟨τ, t default, Term.app f hf fun i => ts i default⟩ : Rule S α)] [] = .success σa)
    (hmgu : Mgu μ [(⟨τ, t default, Term.app f hf fun i => ts i default⟩ : Rule S α)])
    (hsupp : ∀ p : Sigma α, p ∉ Assoc.dom σa → μ p.1 p.2 = Term.var p.2)
    (himgdom : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ Assoc.dom σa)
    (hitR : XItem.know M t ∈ Γ)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ₁)
    (hintro : ∀ p ∈ Assoc.dom σa, p ∉ xIntro Γ)
    (himgsol : ∀ p ∈ Assoc.dom σa, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xSolved Γ)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) :
    PendCovered Γ P (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo (Assoc.dom σa) μ) := by
  intro ρ σ hinv
  obtain ⟨hdec, -, -⟩ := findPending_eq_some hfp
  obtain ⟨hnoL, hnoR⟩ := noPartner_iff_findPartnerIn.mp hno
  set tX : Val S α ι τ := fun j => Term.app f hf fun i => ts i j
  set tX' : Val S α ι τ := Val.isubst (diag ρ.toSubst) tX
  set t' : Val S α ι τ := Val.isubst (diag ρ.toSubst) t
  set M' : Term S α τ := M.subst ρ.toSubst
  have htX'app : tX' default = Term.app f hf fun i => (ts i default).subst ρ.toSubst := by
    rw [show tX' default = (tX default).subst ρ.toSubst from
      isubst_diag_eq ρ.toSubst tX default default]
    exact Term.subst_app ..
  have heqn : [(⟨τ, t' default, tX' default⟩ : Rule S α)] =
      eqnsRen ρ [(⟨τ, t default, tX default⟩ : Rule S α)] := by
    simp only [eqnsRen, tX', t', isubst_diag_eq ρ.toSubst _ default default]
    rfl
  have hu₂ : unify [(⟨τ, t' default, tX' default⟩ : Rule S α)] [] =
      .success (Assoc.ren ρ σa) := by
    rw [heqn, show ([] : Assoc S α) = Assoc.ren ρ [] from rfl, unify_ren hinv.left, hu]; rfl
  have hdom : Assoc.dom (Assoc.ren ρ σa) =
      (Assoc.dom σa).map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α) := Assoc.dom_ren ρ σa
  have hmemdom : ∀ p : Sigma α, p ∈ Assoc.dom (Assoc.ren ρ σa) ↔
      (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∈ Assoc.dom σa := by
    intro p
    rw [hdom, List.mem_map]
    refine ⟨fun ⟨⟨τ', y⟩, hq, hqe⟩ => ?_, fun h => ⟨⟨p.1, σ p.1 p.2⟩, h, ?_⟩⟩
    · obtain ⟨rfl, hy⟩ := Sigma.mk.injEq .. ▸ hqe.symm
      simpa [eq_of_heq hy, hinv.left] using hq
    · obtain ⟨τ', y⟩ := p; simp [hinv.right]
  have hfp' : findPending (xRen ρ Γ) (renFinset ρ P) =
      some (xRen ρ Γ₁, XItem.ded (ρ τ X) tX', xRen ρ Γ₂) := by
    rw [findPending_ren hinv, hfp]; rfl
  have hL : findPartnerIn (ρ τ X) tX' (xRen ρ Γ₁) = none := by
    rw [findPartnerIn_ren hinv, hnoL]; rfl
  have hR : findPartnerIn (ρ τ X) tX' (xRen ρ Γ₂) = none := by
    rw [findPartnerIn_ren hinv, hnoR]; rfl
  have hsplit : xRen ρ Γ = xRen ρ Γ₁ ++ XItem.ded (ρ τ X) tX' :: xRen ρ Γ₂ := by
    rw [hdec, xRen_append, xRen_cons]; rfl
  have hshape : xRen ρ (xSubstFo μ (xSubstSo (oneSubst X M)
        (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++ xRecordsFo (Assoc.dom σa) μ) =
      xSubstFo (rcRen ρ σ μ) (xSubstSo (oneSubst (ρ τ X) M')
        (xRen ρ Γ₁ ++ XItem.solSo (ρ τ X) M' :: xRen ρ Γ₂)) ++
      xRecordsFo (Assoc.dom (Assoc.ren ρ σa)) (rcRen ρ σ μ) := by
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hdom,
      ← xSubstSo_ren hinv.left, rcRen_oneSubst hinv]
    simp [xRen_append, xRen_cons, XItem.ren, M']
  refine ⟨_, ρ, σ, ?_, hinv, fun _ _ => rfl, rfl⟩
  unfold pendStepsAt
  simp only [hfp', hL, hR, htX'app, List.mem_append]
  refine Or.inr (List.mem_flatMap.mpr ⟨XItem.know M' t', List.mem_map.mpr ⟨_, hitR, rfl⟩, ?_⟩)
  rw [projectAt_ded_know, htX'app]
  simp only [isApp, ↓reduceIte]
  rw [hsplit, hshape]
  refine projectOne_complete hu₂ (Mgu.ren hinv hmgu) (fun p hp => ?_) (fun p hp q hq => ?_)
    (xRecipeOpen_ren hleg) ?_ ?_ (fun p hp => ?_) (fun p hp q hq => ?_) ?_
  · have hσ : (⟨p.1, σ p.1 p.2⟩ : Sigma α) ∉ Assoc.dom σa := fun hc => hp ((hmemdom p).mpr hc)
    rw [rcRen, hsupp _ hσ, Term.subst_var, Ren.toSubst_apply, hinv.right]
  · obtain ⟨τ', y⟩ := p
    have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
    rw [rcRen, Term.varFinset_subst] at hq
    obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
    simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
    subst hqr
    intro hc
    have hc' := (hmemdom _).mp hc
    simp only [hinv.left] at hc'
    exact himgdom _ hy _ hr hc'
  · intro hc
    rw [Term.varFinset_ren'] at hc
    obtain ⟨⟨τ', y⟩, hq, hqe⟩ := Finset.mem_image.mp hc
    obtain ⟨rfl, hy⟩ := Sigma.mk.injEq .. ▸ hqe
    obtain rfl : y = X := by rw [← hinv.left _ y, eq_of_heq hy, hinv.left]
    exact hX hq
  · rw [Val.vars_ren, xCovered_xRen]
    exact Set.image_mono hcovt
  · obtain ⟨τ', y⟩ := p
    have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
    have hni := not_mem_xIntro_ren (ρ := ρ) (σ := σ) hinv (hintro _ hy)
    simp only [hinv.right] at hni
    rwa [hsplit] at hni
  · obtain ⟨τ', y⟩ := p
    have hy : (⟨τ', σ τ' y⟩ : Sigma α) ∈ Assoc.dom σa := (hmemdom _).mp hp
    rw [rcRen, Term.varFinset_subst] at hq
    obtain ⟨r, hr, hqr⟩ := Finset.mem_biUnion.mp hq
    simp only [Ren.toSubst, Term.varFinset_var, Finset.mem_singleton] at hqr
    subst hqr
    have hns := not_mem_xSolved_ren hinv (himgsol _ hy _ hr)
    rwa [hsplit] at hns
  · have hf' := foOk_ren hinv.left hμ
    rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv] at hf'
    simp only [xRen_append, xRen_cons, XItem.ren, M'] at hf' ⊢
    exact hf'

end SubsingletonCov

end PendComplete

section PendSatComplete

private theorem xPars_subset_of_xStep [Kinds S] [DecidableEq (Sigma α)] {Γ Δ : XSystem S α ι}
    (h : XStep Γ (some Δ)) : xPars Γ ⊆ xPars Δ := by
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

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι] [Nonempty ι]

/-- **Completeness of `pendSatGo`**: every `XPendEnum Γ P Λ` run (with `P ⊆ xDedVars Γ`) is
reached by `pendSatGo` from any renaming of `(Γ, P)`, up to a renaming fixing
`V ⊆ xPars Γ ∪ xSoDom Γ`. -/
theorem pendSatGo_complete {Γ Λ : XSystem S α ι} {P : Finset (Sigma α)}
    (h : XPendEnum Γ P Λ) (hP : P ⊆ xDedVars Γ) {V : Set (Sigma α)}
    (hV : V ⊆ xPars Γ ∪ xSoDom Γ)
    {ρ σ : Ren S α} (hinv : RenInv ρ σ) (hfix : ∀ p ∈ V, ρ p.1 p.2 = p.2) :
    ∃ Λ' ∈ pendSatGo (xRen ρ Γ) (renFinset ρ P), XRenEq V Λ Λ' := by
  induction h generalizing ρ σ with
  | done Γ P hfp hpre =>
    refine ⟨xRen ρ Γ, self_mem_pendSatGo ?_ ?_, ⟨ρ, σ, hinv, hfix, rfl⟩⟩
    · rw [findPending_ren hinv, hfp]; rfl
    · exact test_of_preResolved (xPreResolved_ren hinv.injective hpre)
  | @drop Γ Γ₁ Γ₂ Λ τ X x P hfp hno hrest ih =>
    have hP' : P.erase ⟨τ, X⟩ ⊆ xDedVars Γ := (Finset.erase_subset ..).trans hP
    obtain ⟨Λ', hΛ', hren⟩ := ih hP' hV hinv hfix
    have hfp' : findPending (xRen ρ Γ) (renFinset ρ P) =
        some (xRen ρ Γ₁, XItem.ded (ρ τ X) (fun _ => Term.var (ρ τ x)), xRen ρ Γ₂) := by
      rw [findPending_ren hinv, hfp]; rfl
    have hno' : NoPartner (xRen ρ Γ₁) (xRen ρ Γ₂) (ρ τ X) (fun _ => Term.var (ρ τ x)) := by
      obtain ⟨hL, hR⟩ := noPartner_iff_findPartnerIn.mp hno
      rw [noPartner_iff_findPartnerIn]
      have hl := findPartnerIn_ren hinv (X := X) (t := fun _ => Term.var x) Γ₁
      have hr := findPartnerIn_ren hinv (X := X) (t := fun _ => Term.var x) Γ₂
      simp only [hL, hR, Option.map_none] at hl hr
      exact ⟨hl, hr⟩
    rw [renFinset_erase hinv] at hΛ'
    exact ⟨Λ', mem_pendSatGo_of_drop hfp' hno' hΛ', hren⟩
  | @head Γ Δ Λ P hstep hcov hrest ih =>
    obtain ⟨Δ', ρ', σ', hΔ', hinv', hagree, rfl⟩ := hcov ρ σ hinv
    have hVvars : V ⊆ xVars Γ := by
      rintro p hp
      rcases hV hp with hp | hp
      · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hp))
      · exact xSoDom_subset_xVars Γ hp
    have hfix' : ∀ p ∈ V, ρ' p.1 p.2 = p.2 := fun p hp => by
      rw [hagree p (hVvars hp), hfix p hp]
    have hV' : V ⊆ xPars Δ ∪ xSoDom Δ :=
      hV.trans (Set.union_subset_union (xPars_subset_of_xStep hstep) (xSoDom_mono_of_xStep hstep))
    have hΓeq : xRen ρ' Γ = xRen ρ Γ := xRen_congr_vars hagree
    have hPeq : renFinset ρ' P = renFinset ρ P :=
      renFinset_congr fun p hp => hagree p (xDedVars_subset_xVars (hP hp))
    have hnext : pendNext (xRen ρ Γ) (xRen ρ' Δ) (renFinset ρ P) =
        renFinset ρ' (pendNext Γ Δ P) := by
      rw [← hΓeq, ← hPeq, pendNext_ren hinv']
    obtain ⟨Λ', hΛ', hren⟩ := ih (pendNext_subset_xDedVars Γ Δ P) hV' hinv' hfix'
    rw [← hnext] at hΛ'
    exact ⟨Λ', mem_pendSatGo_of_step hΔ' hΛ', hren⟩

/-- **Top-level completeness of `pendSat`**: every enumerated pending-set sweep from
`(Θ, xDedVars Θ)` is reached by `pendSat` from any renaming of `Θ`, up to a renaming fixing
`V ⊆ xPars Θ ∪ xSoDom Θ`. -/
theorem pendSat_complete {Θ Λ : XSystem S α ι} (h : XPendEnum Θ (xDedVars Θ) Λ)
    {V : Set (Sigma α)} (hV : V ⊆ xPars Θ ∪ xSoDom Θ) {Θ' : XSystem S α ι}
    (hren : XRenEq V Θ Θ') : ∃ Λ' ∈ pendSat Θ', XRenEq V Λ Λ' := by
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  obtain ⟨Λ', hΛ', hren'⟩ := pendSatGo_complete h Finset.Subset.rfl hV hinv hfix
  rw [← xDedVars_xRen hinv] at hΛ'
  exact ⟨Λ', hΛ', hren'⟩

end PendSatComplete

end Compute
