import Procedure.Nps

/-!
# `prop:inv_calN`: what the normalisation constraints bound

The second half of §4.3.1. `lem:nps` says a pre-resolution step replaces the non-pre-resolved terms
by subterms of themselves; this file says what they are subterms *of*, all along a derivation:

```
nps(Σ) ⊆ st(𝒩)     and     xσ ∈ st(𝒩) for every x ∈ supp(σ)
```

which is the thesis' `prop:inv_calN`. Both halves are needed: the rules that unify apply `μ` to the
whole system, and the second half is what keeps the records of `σ` inside the bound the first one
gives.

The proof is one induction over a derivation, with nine cases. Two shapes carry all of them:

* `xNpsOk_of_ded` — a rule that inserts or deletes items without substituting (`Coalesce`,
  `Imitate`, `Relate`, `Discard`): what it must show is that the constraints it *adds* ask for
  terms already inside `st(𝒩)`.
* `xNpsOk_substFo` — a rule that unifies (`Project`, `Constrain`, `Narrowing`, `Context-1`,
  `Context-2`): the same, plus the unifier's own bindings, which `lem:nps`'s `valsIn_varImg` places
  inside `st(𝒩')` as soon as one of the two terms it unified is normalised by the rule.

Three side conditions of `tab:proc_rules2` earn their place here, and this file is why they are
stated in `XMainStep`: `Narrowing` asks that the term it rewrites is *not* in `st(𝒩)` — otherwise
the replacement would move the very terms the invariant bounds — and that the rule's left-hand side
is not a variable; and the rules that unify ask that the unifier creates no variables (§4.1's
convention). The `Context` rules need no freshness assumption: `def:decomp` already asks that each
`yᵢ` be a variable of one of the `lᵢ`, and the `lᵢ` are exactly what the step adds to `𝒩`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

/-! ## The values a system records -/

/-- The terms the records of `σ` bind: the thesis' `supp(σ)σ`. -/
def xSolVals (Γ : XSystem S α) : Set (XVal S α) :=
  {p | ∃ x : α p.1, XItem.solFo x p.2 ∈ Γ}

theorem xSolVals_mono {Γ Δ : XSystem S α} (h : Γ ⊆ Δ) : xSolVals Γ ⊆ xSolVals Δ :=
  fun _ ⟨x, hx⟩ => ⟨x, h hx⟩

theorem mem_xNormVals {Γ : XSystem S α} {p : XVal S α} :
    p ∈ xNormVals Γ ↔ XItem.norm p.2 ∈ Γ := Iff.rfl

/-- **The invariant of §4.3.1.** -/
structure XNpsOk (Γ : XSystem S α) : Prop where
  /-- Every non-pre-resolved term is a subterm of a normalised one. -/
  nps : ValsIn (xNps Γ) (xNormVals Γ)
  /-- And so is every term the records bind. -/
  sol : ValsIn (xSolVals Γ) (xNormVals Γ)

/-! ## Reading `nps`, `𝒩` and `σ` off a system the rules build -/

/-- **What inserting a block can add.** A term not pre-resolved in the new system is one of the
old ones, or one of the terms the block's own constraints ask for. -/
theorem xNps_insert {Γ Δ : XSystem S α} {T : Set (XVal S α)}
    (h : ∀ (τ : S.Srt) (X : α τ) (t : Term S α τ), XItem.ded X t ∈ Δ →
      XItem.ded X t ∈ Γ ∨ (⟨τ, t⟩ : XVal S α) ∈ T) :
    xNps Δ ⊆ xNps Γ ∪ T := by
  rintro p (⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩)
  · rcases h _ _ _ hmem with h' | h'
    · exact Or.inl (Or.inl ⟨X, h', hvar⟩)
    · exact Or.inr h'
  · rcases h _ _ _ hX with h' | h'
    · rcases h _ _ _ hY with h'' | h''
      · exact Or.inl (Or.inr ⟨X, Y, h', h'', hne⟩)
      · exact Or.inr h''
    · exact Or.inr h'

/-- The records a rule appends carry no constraint. -/
theorem xNps_append_records {Γ : XSystem S α} {μ : Subst S α α} {xs : List (Sigma α)} :
    xNps (Γ ++ xRecordsFo xs μ) ⊆ xNps Γ := by
  refine xNps_mono_ded fun υ Y u hmem => ?_
  rcases List.mem_append.mp hmem with h | h
  · exact h
  · obtain ⟨q, -, hq⟩ := List.mem_map.mp h
    exact absurd hq (by simp)

/-- Substituting normalises the substituted terms. -/
theorem xNormVals_substFo {Γ : XSystem S α} {μ : Subst S α α} :
    valImg μ (xNormVals Γ) ⊆ xNormVals (xSubstFo μ Γ) := by
  rintro q ⟨p, hp, rfl⟩
  exact List.mem_map.mpr ⟨XItem.norm p.2, hp, rfl⟩

/-- **A normality condition of a system whose recipes are substituted is one of the system.** -/
theorem mem_norm_of_mem_substSo {ρ : Subst S α α} {L : XSystem S α} {q : XVal S α}
    (h : XItem.norm q.2 ∈ xSubstSo ρ L) : XItem.norm q.2 ∈ L := by
  obtain ⟨it, hit, he⟩ := List.mem_map.mp h
  obtain rfl : it = XItem.norm q.2 := by cases it <;> simp_all [XItem.substSo]
  exact hit

/-- **And `𝒩` is determined by them.** -/
theorem xNormVals_congr_of_norms {Γ Δ : XSystem S α}
    (h₁ : ∀ q : XVal S α, XItem.norm q.2 ∈ Γ → XItem.norm q.2 ∈ Δ)
    (h₂ : ∀ q : XVal S α, XItem.norm q.2 ∈ Δ → XItem.norm q.2 ∈ Γ) :
    xNormVals Δ = xNormVals Γ :=
  Set.Subset.antisymm (fun q hq => h₂ q hq) fun q hq => h₁ q hq

/-- **An item that is no normality condition does not change `𝒩`.** -/
theorem xNormVals_insert_of_ne {X Y : XSystem S α} {it : XItem S α}
    (h : ∀ q : XVal S α, it ≠ XItem.norm q.2) :
    xNormVals (X ++ it :: Y) = xNormVals (X ++ Y) := by
  refine (xNormVals_congr_of_norms (fun q hq => ?_) fun q hq => ?_).symm
  · rcases List.mem_append.mp hq with hc | hc
    · exact List.mem_append_left _ hc
    · rcases List.mem_cons.mp hc with he | hc'
      · exact absurd he.symm (h q)
      · exact List.mem_append_right _ hc'
  · rcases List.mem_append.mp hq with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)

/-- A record of a substituted system comes from a record of the system. -/
theorem mem_xSubstFo_solFo {Γ : XSystem S α} {μ : Subst S α α} {τ : S.Srt} {x : α τ}
    {v : Term S α τ} (h : XItem.solFo x v ∈ xSubstFo μ Γ) :
    ∃ t : Term S α τ, XItem.solFo x t ∈ Γ ∧ v = t.subst μ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | solFo x' t' =>
    rw [XItem.substFo] at heq
    simp only [XItem.solFo.injEq] at heq
    obtain ⟨rfl, h2, h3⟩ := heq
    refine ⟨t', ?_, (eq_of_heq h3).symm⟩
    rw [← eq_of_heq h2]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substFo])

/-- And substituting records the substituted bindings. -/
theorem xSolVals_substFo {Γ : XSystem S α} {μ : Subst S α α} :
    xSolVals (xSubstFo μ Γ) ⊆ valImg μ (xSolVals Γ) := by
  intro q hq
  obtain ⟨x, hx⟩ := hq
  obtain ⟨t, ht, hv⟩ := mem_xSubstFo_solFo hx
  exact ⟨⟨q.1, t⟩, ⟨x, ht⟩, by rw [← hv]⟩

/-- A record a rule appends binds one of the unifier's own images. -/
theorem xSolVals_xRecordsFo {μ : Subst S α α} {xs : List (Sigma α)} :
    xSolVals (xRecordsFo xs μ) ⊆ varImg μ xs := by
  rintro ⟨υ, u⟩ ⟨x, hx⟩
  obtain ⟨r, hr, heq⟩ := List.mem_map.mp hx
  simp only [XItem.solFo.injEq] at heq
  obtain ⟨rfl, h2, h3⟩ := heq
  exact ⟨r, hr, by rw [← eq_of_heq h3]⟩

/-! ## The two shapes of a step -/

/-- Reading `ValsIn` on a union. -/
theorem ValsIn.union {T T' T'' : Set (XVal S α)} (h : ValsIn T T'') (h' : ValsIn T' T'') :
    ValsIn (T ∪ T') T'' := by
  rintro p (hp | hp)
  · exact h p hp
  · exact h' p hp

theorem valImg_union {μ : Subst S α α} {T T' : Set (XVal S α)} :
    valImg μ (T ∪ T') ⊆ valImg μ T ∪ valImg μ T' := by
  rintro q ⟨p, hp | hp, rfl⟩
  · exact Or.inl (mem_valImg hp)
  · exact Or.inr (mem_valImg hp)

/-- **A rule that inserts and deletes items.** Its constraints are the old ones plus those of the
block it inserts, which must ask for terms the new system normalises. -/
theorem xNpsOk_of_ded {Γ Δ : XSystem S α} {T : Set (XVal S α)} (hok : XNpsOk Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (t : Term S α τ), XItem.ded X t ∈ Δ →
      XItem.ded X t ∈ Γ ∨ (⟨τ, t⟩ : XVal S α) ∈ T)
    (hsol : xSolVals Δ ⊆ xSolVals Γ) (hnorm : xNormVals Γ ⊆ xNormVals Δ)
    (hT : ValsIn T (xNormVals Δ)) : XNpsOk Δ where
  nps := (ValsIn.union (hok.nps.mono_right hnorm) hT).mono_left (xNps_insert hded)
  sol := (hok.sol.mono_right hnorm).mono_left hsol

/-- **The records half**, for a rule that unifies: the old bindings instantiated, and the
unifier's own. -/
theorem valsIn_xSolVals_substFo {Γ Δ : XSystem S α} {μ : Subst S α α} {xs : List (Sigma α)}
    (hok : XNpsOk Γ) (hsol : xSolVals Δ ⊆ xSolVals Γ) (hnorm : xNormVals Γ ⊆ xNormVals Δ)
    (hxs : ValsIn (varImg μ xs) (xNormVals (xSubstFo μ Δ))) :
    ValsIn (xSolVals (xSubstFo μ Δ ++ xRecordsFo xs μ))
      (xNormVals (xSubstFo μ Δ ++ xRecordsFo xs μ)) := by
  have hN : xNormVals (xSubstFo μ Δ) ⊆ xNormVals (xSubstFo μ Δ ++ xRecordsFo xs μ) :=
    xNormVals_mono (List.subset_append_left _ _)
  have h1 : xSolVals (xSubstFo μ Δ ++ xRecordsFo xs μ) ⊆
      valImg μ (xSolVals Γ) ∪ varImg μ xs := by
    intro p hp
    obtain ⟨x, hx⟩ := hp
    rcases List.mem_append.mp hx with h | h
    · exact Or.inl (valImg_mono hsol (xSolVals_substFo ⟨x, h⟩))
    · exact Or.inr (xSolVals_xRecordsFo ⟨x, h⟩)
  refine ((ValsIn.union ?_ hxs).mono_right hN).mono_left h1
  exact (hok.sol.subst μ).mono_right ((valImg_mono hnorm).trans xNormVals_substFo)

/-- **A rule that unifies.** On top of the same reading of its block, the unifier's own bindings
must land inside what the new system normalises — which is `valsIn_varImg`. This is `lem:subst_nps`,
read at the extended systems: the thesis states it of `nps(𝒞μ)` for a first-order `μ`, which is what
a unifying rule applies. -/
theorem xNpsOk_substFo {Γ Δ : XSystem S α} {T : Set (XVal S α)} {μ : Subst S α α}
    {xs : List (Sigma α)} (hok : XNpsOk Γ)
    (hded : ∀ (τ : S.Srt) (X : α τ) (t : Term S α τ), XItem.ded X t ∈ Δ →
      XItem.ded X t ∈ Γ ∨ (⟨τ, t⟩ : XVal S α) ∈ T)
    (hsol : xSolVals Δ ⊆ xSolVals Γ) (hnorm : xNormVals Γ ⊆ xNormVals Δ)
    (hT : ValsIn (valImg μ T) (xNormVals (xSubstFo μ Δ)))
    (hxs : ValsIn (varImg μ xs) (xNormVals (xSubstFo μ Δ)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) :
    XNpsOk (xSubstFo μ Δ ++ xRecordsFo xs μ) := by
  have hN : xNormVals (xSubstFo μ Δ) ⊆ xNormVals (xSubstFo μ Δ ++ xRecordsFo xs μ) :=
    xNormVals_mono (List.subset_append_left _ _)
  have hinst : ∀ T₀ : Set (XVal S α), ValsIn T₀ (xNormVals Γ) →
      ValsIn (valImg μ T₀) (xNormVals (xSubstFo μ Δ)) := fun T₀ h =>
    (h.subst μ).mono_right ((valImg_mono hnorm).trans xNormVals_substFo)
  refine ⟨?_, valsIn_xSolVals_substFo hok hsol hnorm hxs⟩
  -- the constraints: the old ones instantiated, the block's own, the unifier's bindings
  have h1 : xNps (xSubstFo μ Δ ++ xRecordsFo xs μ) ⊆
      (valImg μ (xNps Γ) ∪ valImg μ T) ∪ varImg μ xs := by
    intro p hp
    rcases xNps_xSubstFo hsupp (xNps_append_records hp) with h | h
    · exact Or.inl (valImg_union (valImg_mono (xNps_insert hded) h))
    · exact Or.inr h
  exact (((ValsIn.union (hinst _ hok.nps) hT).union hxs).mono_right hN).mono_left h1


/-! ## Plumbing: list surgery, and substituting the recipes -/

section Plumbing

variable {β : Type*}

/-- An item of a system other than the one at the split point sits in the two halves. -/
theorem mem_append_of_ne {l₁ l₂ : List β} {a b : β} (h : b ∈ l₁ ++ a :: l₂) (hne : b ≠ a) :
    b ∈ l₁ ++ l₂ := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append.mpr (Or.inl h')
  · rcases List.mem_cons.mp h' with rfl | h''
    · exact absurd rfl hne
    · exact List.mem_append.mpr (Or.inr h'')

/-- And an item of the two halves survives inserting one item between them. -/
theorem mem_cons_of_mem_append {l₁ l₂ : List β} {a b : β} (h : b ∈ l₁ ++ l₂) :
    b ∈ l₁ ++ a :: l₂ := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append.mpr (Or.inl h')
  · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h'))

/-- An item of a system with a block inserted, and not in the block, sits in the two halves. -/
theorem mem_append_of_not_mem {l₁ l₂ l : List β} {b : β} (h : b ∈ l₁ ++ l ++ l₂) (hne : b ∉ l) :
    b ∈ l₁ ++ l₂ := by
  rcases List.mem_append.mp h with h' | h'
  · rcases List.mem_append.mp h' with h'' | h''
    · exact List.mem_append.mpr (Or.inl h'')
    · exact absurd h'' hne
  · exact List.mem_append.mpr (Or.inr h')

/-- Or inserting a whole block. -/
theorem mem_insert_of_mem_append {l₁ l₂ l : List β} {b : β} (h : b ∈ l₁ ++ l₂) :
    b ∈ l₁ ++ l ++ l₂ := by
  rcases List.mem_append.mp h with h' | h'
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h')))
  · exact List.mem_append.mpr (Or.inr h')

end Plumbing

/-- Substituting the recipes changes no constraint. -/
theorem mem_xSubstSo_ded {ρ : Subst S α α} {Γ : XSystem S α} {τ : S.Srt} {X : α τ}
    {t : Term S α τ} (h : XItem.ded X t ∈ xSubstSo ρ Γ) : XItem.ded X t ∈ Γ := by
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp h
  cases it with
  | ded X' t' =>
    have heq' : XItem.ded X' t' = XItem.ded X t := heq
    simp only [XItem.ded.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    rw [← eq_of_heq h2, ← eq_of_heq h3]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- Nor any record of `σ`. -/
theorem xSolVals_xSubstSo {ρ : Subst S α α} {Γ : XSystem S α} :
    xSolVals (xSubstSo ρ Γ) ⊆ xSolVals Γ := by
  rintro ⟨υ, u⟩ ⟨x, hx⟩
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hx
  cases it with
  | solFo x' t' =>
    have heq' : XItem.solFo x' t' = XItem.solFo x u := heq
    simp only [XItem.solFo.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    refine ⟨x', ?_⟩
    rw [← eq_of_heq h3]
    exact hit
  | _ => exact absurd heq (by simp [XItem.substSo])

/-- Nor any normalisation condition. -/
theorem xNormVals_xSubstSo {ρ : Subst S α α} {Γ : XSystem S α} :
    xNormVals Γ ⊆ xNormVals (xSubstSo ρ Γ) :=
  fun p hp => List.mem_map.mpr ⟨XItem.norm p.2, hp, rfl⟩

/-! ## An initial system -/

/-- A constraint of an initial system asks for the variable it binds. -/
theorem ded_ofCSystem {Γ : CSystem S α Unit} {τ : S.Srt} {X : α τ} {v : Term S α τ}
    (h : XItem.ded X v ∈ ofCSystem Γ) : v = Term.var X := by
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp h
  cases it with
  | ded x =>
    have heq' : XItem.ded X v = XItem.ded x (Term.var x : Term S α _) := by
      simpa [ofItem] using heq
    simp only [XItem.ded.injEq] at heq'
    obtain ⟨rfl, h2, h3⟩ := heq'
    rw [eq_of_heq h3, eq_of_heq h2]
  | _ => exact absurd heq (by simp [ofItem])

/-- An initial system records nothing. -/
theorem xSolVals_ofCSystem (Γ : CSystem S α Unit) : xSolVals (ofCSystem Γ) = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx⟩
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp hx
  cases it <;> exact absurd heq (by simp [ofItem])

/-- **`prop:inv_calN`, the base case.** An initial system has no non-pre-resolved term — each of its
constraints asks for the variable it binds, so none asks for a term that is not a variable and no
two ask for the same one — and no record. -/
theorem xNpsOk_ofCSystem (Γ : CSystem S α Unit) : XNpsOk (ofCSystem Γ) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rcases hp with ⟨X, hmem, hvar⟩ | ⟨X, Y, hX, hY, hne⟩
    · exact absurd (ded_ofCSystem hmem) (hvar X)
    · have h1 := ded_ofCSystem hX
      have h2 := ded_ofCSystem hY
      rw [h1] at h2
      simp only [Term.var.injEq] at h2
      exact absurd h2 hne
  · rw [xSolVals_ofCSystem]
    exact fun p hp => absurd hp (Set.notMem_empty p)

/-! ## The pre-resolution rules -/

section Rules

variable [DecidableEq (Sigma α)]

/-- **Coalesce** preserves the invariant: it drops a constraint and touches no value. -/
theorem xNpsOk_coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α} {τ : S.Srt} {X₁ X₂ : α τ} {t : Term S α τ}
    (hok : XNpsOk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XNpsOk (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  have e1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
  have e2 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
  have hnorm : xNormVals (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      ⊆ xNormVals (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
    refine fun p hp => xNormVals_xSubstSo (mem_xNormVals.mpr ?_)
    rw [e1]
    rw [e2] at hp
    exact mem_cons_of_mem_append (mem_append_of_ne (mem_xNormVals.mp hp) (by simp))
  refine ⟨(hok.nps.mono_left xNps_coalesce).mono_right hnorm, ?_⟩
  refine (hok.sol.mono_right hnorm).mono_left fun q hq => ?_
  obtain ⟨x, hx⟩ := xSolVals_xSubstSo hq
  rw [e1] at hx
  rw [e2]
  exact ⟨x, mem_cons_of_mem_append (mem_append_of_ne hx (by simp))⟩

/-- **Imitate** preserves it: the constraints it creates ask for the arguments of the one it
removed, which `lem:nps` places inside the subterms of the old ones. -/
theorem xNpsOk_imitate {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hok : XNpsOk (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂)) :
    XNpsOk (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  have hnorm : xNormVals (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂)
      ⊆ xNormVals (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
    refine fun p hp => xNormVals_xSubstSo (mem_xNormVals.mpr ?_)
    exact mem_cons_of_mem_append (mem_insert_of_mem_append
      (mem_append_of_ne (mem_xNormVals.mp hp) (by simp)))
  refine ⟨(xNps_imitate.trans hok.nps).mono_right hnorm, ?_⟩
  refine (hok.sol.mono_right hnorm).mono_left fun q hq => ?_
  obtain ⟨x, hx⟩ := xSolVals_xSubstSo hq
  refine ⟨x, mem_cons_of_mem_append (mem_append_of_not_mem
    (mem_append_of_ne hx (by simp)) ?_)⟩
  intro hc
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
  exact absurd hi (by simp)

/-- **Project** preserves it: the old constraints are instantiated, and the unifier's bindings are
subterms of the instance of the constraint it read — which was not pre-resolved. -/
theorem xNpsOk_project {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {X : α τ} {t : Term S α τ}
    {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hunif : t.subst μ = (Term.app f hf ts).subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, p ∈ ↑t.varFinset ∪ ↑(Term.app f hf ts).varFinset)
    (hok : XNpsOk (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂)) :
    XNpsOk (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
      xRecordsFo xs μ) := by
  have hnorm : xNormVals (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂)
      ⊆ xNormVals (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) := by
    refine fun p hp => xNormVals_xSubstSo (mem_xNormVals.mpr ?_)
    exact mem_cons_of_mem_append (mem_append_of_ne (mem_xNormVals.mp hp) (by simp))
  have hsol : xSolVals (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ⊆ xSolVals (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) := by
    intro q hq
    obtain ⟨x, hx⟩ := xSolVals_xSubstSo hq
    exact ⟨x, mem_cons_of_mem_append (mem_append_of_ne hx (by simp))⟩
  have hN : valImg μ (xNormVals (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂))
      ⊆ xNormVals (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))) :=
    (valImg_mono hnorm).trans xNormVals_substFo
  have hNapp : xNormVals (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
      ⊆ xNormVals (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ) := xNormVals_mono (List.subset_append_left _ _)
  refine ⟨?_, valsIn_xSolVals_substFo hok hsol hnorm ?_⟩
  · exact ((((xNps_project hunif hsupp hxs).trans (hok.nps.subst μ)).mono_right hN).mono_right
      hNapp)
  · intro p hp
    have hold : (⟨τ, Term.app f hf ts⟩ : XVal S α)
        ∈ xNps (Γ₁ ++ XItem.ded X (Term.app f hf ts) :: Γ₂) :=
      Or.inl ⟨X, List.mem_append.mpr (Or.inr (List.mem_cons_self ..)),
        fun _ hx => by simp at hx⟩
    exact (((valsIn_varImg hunif hxs hold).trans (hok.nps.subst μ)).mono_right hN) p hp

/-- **So a pre-resolution step preserves the invariant.** -/
theorem xNpsOk_of_step [Kinds S] {Γ Γ' : XSystem S α} (hstep : XStep Γ (some Γ'))
    (hok : XNpsOk Γ) : XNpsOk Γ' := by
  cases hstep with
  | coalesce hne => exact xNpsOk_coalesce hok
  | imitate hf hpub Xs ts hXs hXsnd => exact xNpsOk_imitate hok
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact xNpsOk_project hunif hsupp hxs hok

end Rules

/-! ## The main rules that do not substitute -/

section MainRules

/-- **Relate** preserves the invariant: the constraint it adds asks for a term it normalises in the
same breath. -/
theorem xNpsOk_relate {Γ : XSystem S α} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Term S α τ} (hok : XNpsOk Γ) :
    XNpsOk (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have hnorm : xNormVals Γ
      ⊆ xNormVals (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) :=
    xNormVals_mono (List.subset_append_left _ _)
  refine xNpsOk_of_ded (T := {(⟨τ, t₀⟩ : XVal S α)}) hok ?_ ?_ hnorm ?_
  · intro υ Y u hmem
    rcases List.mem_append.mp hmem with h | h
    · exact Or.inl h
    · rcases List.mem_cons.mp h with heq | h
      · refine Or.inr (Set.mem_singleton_iff.mpr ?_)
        simp only [XItem.ded.injEq] at heq
        obtain ⟨rfl, h2, h3⟩ := heq
        rw [eq_of_heq h3]
      · rcases List.mem_cons.mp h with heq | h
        · exact absurd heq (by simp)
        · rcases List.mem_cons.mp h with heq | h
          · exact absurd heq (by simp)
          · exact absurd h (by simp)
  · intro q hq
    obtain ⟨x, hx⟩ := hq
    refine ⟨x, ?_⟩
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact absurd h (by simp)
  · refine ValsIn.of_subset fun p hp => ?_
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact mem_xNormVals.mpr (by simp)

/-- **Discard** preserves it: it replaces a rule of `Φ` by an equation and touches nothing
else. -/
theorem xNpsOk_discard {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {M N : Term S α τ} {t : Term S α τ}
    (hok : XNpsOk (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XNpsOk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  refine xNpsOk_of_ded (T := ∅) hok ?_ ?_ ?_ (fun p hp => absurd hp (Set.notMem_empty p))
  · exact fun υ Y u hmem =>
      Or.inl (mem_cons_of_mem_append (mem_append_of_ne hmem (by simp)))
  · intro q hq
    obtain ⟨x, hx⟩ := hq
    exact ⟨x, mem_cons_of_mem_append (mem_append_of_ne hx (by simp))⟩
  · exact fun p hp => mem_xNormVals.mpr
      (mem_cons_of_mem_append (mem_append_of_ne (mem_xNormVals.mp hp) (by simp)))

end MainRules

/-! ## Constrain -/

section Constrain

variable [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Constrain** preserves the invariant: it solves an equation by unification and normalises the
term it solved, which is exactly what bounds the unifier's own bindings. -/
theorem xNpsOk_constrain {Γ₁ Γ₂ : XSystem S α} {τ : S.Srt} {u v : Term S α τ}
    (hunif : u.subst μ = v.subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, p ∈ ↑u.varFinset ∪ ↑v.varFinset)
    (hok : XNpsOk (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XNpsOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have hnorm : xNormVals (Γ₁ ++ XItem.eq u v :: Γ₂)
      ⊆ xNormVals (Γ₁ ++ Γ₂ ++ [XItem.norm u]) := by
    intro p hp
    refine mem_xNormVals.mpr (List.mem_append.mpr (Or.inl ?_))
    exact mem_append_of_ne (mem_xNormVals.mp hp) (by simp)
  have hu : (⟨τ, u⟩ : XVal S α) ∈ xNormVals (Γ₁ ++ Γ₂ ++ [XItem.norm u]) :=
    mem_xNormVals.mpr (by simp)
  refine xNpsOk_substFo (T := ∅) hok ?_ ?_ hnorm
    (by rintro p ⟨q, hq, -⟩; exact absurd hq (Set.notMem_empty q)) ?_ hsupp
  · intro υ Y w hmem
    refine Or.inl (mem_cons_of_mem_append ?_)
    have h1 : XItem.ded Y w ∈ Γ₁ ++ Γ₂ ++ [] := mem_append_of_ne hmem (by simp)
    simpa using h1
  · intro q hq
    obtain ⟨x, hx⟩ := hq
    refine ⟨x, mem_cons_of_mem_append ?_⟩
    have h1 : XItem.solFo x q.2 ∈ Γ₁ ++ Γ₂ ++ [] := mem_append_of_ne hx (by simp)
    simpa using h1
  · refine (valsIn_varImg hunif.symm
        (fun p hp => Finset.mem_union.mpr (Finset.mem_union.mp (hxs p hp)).symm) hu).mono_right ?_
    exact xNormVals_substFo

end Constrain

/-! ## What the replacement of `Narrowing` leaves alone

`Narrowing` applies `{t₀ ↦ r}` to the facts and the constraints. The invariant is what says the
replacement never reaches a constraint: the terms the constraints ask for are the non-pre-resolved
ones and the variables, and `t₀` — which the rule asks to be outside `st(𝒩)` — occurs in neither.
-/

section Narrowing

variable {ρ : ElemRepl S α}

/-- **A syntactic replacement that finds nothing changes nothing.** -/
theorem eq_of_synReplaces {τ : S.Srt} {s s' : Term S α τ} (h : SynReplaces ρ s s') :
    (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (υ : S.Srt) × Term S α υ)
      ∉ s.subterms → s' = s := by
  induction h with
  | var x => exact fun _ => rfl
  | @hit υ w hτ hm =>
    intro hne
    exfalso
    obtain ⟨hτ', us, rfl, hall⟩ := hm
    have hus : us = ρ.args := funext fun i => conv_empty_iff.mp (hall i)
    subst hus
    cases hτ'
    exact hne (Term.self_mem_subterms _)
  | @miss υ f hf tss uss hnm hall ih =>
    intro hne
    refine congrArg (Term.app f hf) (funext fun i => ih i fun hc => ?_)
    exact hne (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hc⟩))

/-- **The replacement reaches no constraint.** A constraint of a system satisfying the invariant
asks either for a variable or for a term inside `st(𝒩)`, and `t₀` is in neither. -/
theorem not_mem_subterms_of_ded {Γ : XSystem S α} (hok : XNpsOk Γ)
    (hnorm₀ : ∀ (υ : S.Srt) (t : Term S α υ), XItem.norm t ∈ Γ →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ t.subterms)
    {υ : S.Srt} {X : α υ} {t : Term S α υ} (hmem : XItem.ded X t ∈ Γ) :
    (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
      ∉ t.subterms := by
  by_cases hx : ∃ x : α υ, t = Term.var x
  · obtain ⟨x, hx⟩ := hx
    intro hc
    simp only [hx, Term.subterms_var, Set.mem_singleton_iff, Sigma.mk.injEq] at hc
    obtain ⟨rfl, h⟩ := hc
    exact absurd (eq_of_heq h) (by simp)
  · intro hc
    obtain ⟨q, hq, hj⟩ := hok.nps ⟨υ, t⟩ (Or.inl ⟨X, hmem, fun x h => hx ⟨x, h⟩⟩)
    exact hnorm₀ q.1 q.2 hq (Term.subterms_subset hj hc)

/-- An item of the system the replacement produces comes from an item of the system. -/
theorem forall₂_narrows_mem : ∀ {Γ Γ' : XSystem S α},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' → ∀ it' ∈ Γ', ∃ it ∈ Γ, XItem.Narrows ρ it it'
  | _, _, .nil, it', hit' => absurd hit' (by simp)
  | _, _, .cons hhd htl, it', hit' => by
    rcases List.mem_cons.mp hit' with rfl | hit'
    · exact ⟨_, List.mem_cons_self .., hhd⟩
    · obtain ⟨it, hit, hnar⟩ := forall₂_narrows_mem htl it' hit'
      exact ⟨it, List.mem_cons_of_mem _ hit, hnar⟩

/-- And conversely. -/
theorem forall₂_narrows_mem' : ∀ {Γ Γ' : XSystem S α},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' → ∀ it ∈ Γ, ∃ it' ∈ Γ', XItem.Narrows ρ it it'
  | _, _, .nil, it, hit => absurd hit (by simp)
  | _, _, .cons hhd htl, it, hit => by
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨_, List.mem_cons_self .., hhd⟩
    · obtain ⟨it', hit', hnar⟩ := forall₂_narrows_mem' htl it hit
      exact ⟨it', List.mem_cons_of_mem _ hit', hnar⟩

/-- A constraint of the new system was a constraint of the old, its term replaced. -/
theorem XItem.Narrows.ded_inv {it : XItem S α} {τ : S.Srt} {X : α τ} {t' : Term S α τ}
    (h : XItem.Narrows ρ it (XItem.ded X t')) :
    ∃ t : Term S α τ, it = XItem.ded X t ∧ SynReplaces ρ t t' := by
  cases h with
  | ded X₀ h₀ => exact ⟨_, rfl, h₀⟩

/-- A normalisation condition is left alone. -/
theorem XItem.Narrows.norm_inv {it' : XItem S α} {τ : S.Srt} {t : Term S α τ}
    (h : XItem.Narrows ρ (XItem.norm t) it') : it' = XItem.norm t := by
  cases h with
  | norm t => rfl

/-- And so is a record of `σ`. -/
theorem XItem.Narrows.solFo_inv {it : XItem S α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    (h : XItem.Narrows ρ it (XItem.solFo x t)) : it = XItem.solFo x t := by
  cases h with
  | solFo x t => rfl

end Narrowing

/-! ## Narrowing -/

section NarrowingOk

variable [DecidableEq (Sigma α)] {ρ : ElemRepl S α} {μ : Subst S α α} {xs : List (Sigma α)}

/-- **Narrowing** preserves the invariant: it leaves the constraints alone, it normalises the
arguments of the term it rewrote, and the unifier binds nothing outside their subterms. -/
theorem xNpsOk_narrowing {Γ Γ' : XSystem S α} {l : Term S α (S.resSort ρ.head)}
    (hl : ∀ y : α (S.resSort ρ.head), l ≠ .var y)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ')
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hnorm₀ : ∀ (υ : S.Srt) (t : Term S α υ), XItem.norm t ∈ Γ →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ t.subterms)
    (hok : XNpsOk Γ) :
    XNpsOk (xSubstFo μ (Γ' ++ xNorms ρ) ++ xRecordsFo xs μ) := by
  refine xNpsOk_substFo (T := ∅) hok ?_ ?_ ?_
    (by rintro p ⟨q, hq, -⟩; exact absurd hq (Set.notMem_empty q)) ?_ hsupp
  · -- the constraints are the old ones: the replacement found nothing in them
    intro υ Y w hmem
    refine Or.inl ?_
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨it, hit, hnarrow⟩ := forall₂_narrows_mem hnar _ h
      obtain ⟨t, rfl, hrep⟩ := hnarrow.ded_inv
      have hw : w = t :=
        eq_of_synReplaces hrep (not_mem_subterms_of_ded hok hnorm₀ hit)
      rw [hw]
      exact hit
    · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h
      exact absurd hk (by simp)
  · -- and so are the records
    intro p hp
    obtain ⟨x, hx⟩ := hp
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨it, hit, hnarrow⟩ := forall₂_narrows_mem hnar _ h
      rw [hnarrow.solFo_inv] at hit
      exact ⟨x, hit⟩
    · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h
      exact absurd hk (by simp)
  · -- the normalisation conditions survive, the rule only adding to them
    intro p hp
    obtain ⟨it', hit', hnarrow⟩ := forall₂_narrows_mem' hnar _ (mem_xNormVals.mp hp)
    rw [hnarrow.norm_inv] at hit'
    exact mem_xNormVals.mpr (List.mem_append.mpr (Or.inl hit'))
  · -- the unifier binds each variable to a subterm of one of the arguments it normalised
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hp
    have key : ∃ k, (⟨q.1, μ q.1 q.2⟩ : (τ' : S.Srt) × Term S α τ')
        ∈ ((ρ.args k).subst μ).subterms := by
      rcases Finset.mem_union.mp (hxs q hq) with h | h
      · rw [Term.varFinset_app] at h
        obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp h
        exact ⟨k, mem_subterms_of_mem_varFinset hk⟩
      · cases l with
        | var y => exact absurd rfl (hl y)
        | app g hg ls =>
          rw [Term.subst_app, Term.subst_app] at hunif
          simp only [Term.app.injEq] at hunif
          obtain ⟨hg', hargs⟩ := hunif
          subst hg'
          rw [Term.varFinset_app] at h
          obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp h
          refine ⟨k, ?_⟩
          rw [congrFun (eq_of_heq hargs) k]
          exact mem_subterms_of_mem_varFinset hk
    obtain ⟨k, hk⟩ := key
    refine ⟨⟨S.argSort ρ.head k, (ρ.args k).subst μ⟩, ?_, hk⟩
    refine mem_xNormVals.mpr (List.mem_map.mpr ⟨XItem.norm (ρ.args k), ?_, rfl⟩)
    exact List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨k, rfl⟩))

end NarrowingOk

/-! ## The Context rules -/

section Context

variable [Kinds S] [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The `Context` rules preserve the invariant.** Both insert the same two lists — a constraint
`Yᵢ ▷? yᵢ` for each variable hole of the decomposition and a normalisation condition for each
matched subterm `lᵢ` — followed by a block that carries neither a constraint nor a record.
`def:decomp` asks that each `yᵢ` be a variable of one of the `lᵢ`, and the `lᵢ` are exactly what the
step normalises: that is why no freshness assumption is needed here. -/
theorem xNpsOk_context {Γ₁ Γ₂ B : XSystem S α} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {tv : ∀ τ : S.Srt, Term S α τ → Term S α τ}
    (hBded : ∀ (υ : S.Srt) (Y : α υ) (w : Term S α υ), XItem.ded Y w ∉ B)
    (hBsol : ∀ (υ : S.Srt) (x : α υ) (w : Term S α υ), XItem.solFo x w ∉ B)
    (hunif : ∀ q ∈ d.ls, (tv q.1 q.2).subst μ = (q.2).subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ ↑(tv q.1 q.2).varFinset ∪ ↑(q.2).varFinset)
    (hok : XNpsOk (Γ₁ ++ Γ₂)) :
    XNpsOk (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B) ++ Γ₂) ++
      xRecordsFo xs μ) := by
  have hnorms : ∀ q ∈ d.ls, XItem.norm q.2
      ∈ Γ₁ ++ (d.constraints Ys ++ d.norms ++ B) ++ Γ₂ := fun q hq =>
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr
      (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨q, hq, rfl⟩))))))))
  have hnormVals : ∀ q ∈ d.ls, (⟨q.1, (q.2).subst μ⟩ : XVal S α)
      ∈ xNormVals (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B) ++ Γ₂)) := fun q hq =>
    mem_xNormVals.mpr (List.mem_map.mpr ⟨XItem.norm q.2, hnorms q hq, rfl⟩)
  -- the unifier's bindings, and the block's own constraints, land in the same place
  have hone : ∀ p ∈ xs, (⟨p.1, μ p.1 p.2⟩ : XVal S α)
      ∈ termSubs (xNormVals (xSubstFo μ (Γ₁ ++ (d.constraints Ys ++ d.norms ++ B) ++ Γ₂))) := by
    intro p hp
    obtain ⟨q, hq, h⟩ := hxs p hp
    rcases Finset.mem_union.mp h with h | h
    · refine ⟨⟨q.1, (q.2).subst μ⟩, hnormVals q hq, ?_⟩
      dsimp only
      rw [← hunif q hq]
      exact mem_subterms_of_mem_varFinset h
    · exact ⟨⟨q.1, (q.2).subst μ⟩, hnormVals q hq, mem_subterms_of_mem_varFinset h⟩
  refine xNpsOk_substFo
    (T := {p : XVal S α | ∃ q ∈ d.ys, p = ⟨q.1, q.2⟩}) hok ?_ ?_ ?_ ?_ ?_ hsupp
  · -- the constraints: the old ones, and one for each variable hole
    intro υ Y w hmem
    rcases List.mem_append.mp hmem with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact Or.inl (List.mem_append.mpr (Or.inl h'))
      · rcases List.mem_append.mp h' with h'' | h''
        · rcases List.mem_append.mp h'' with h3 | h3
          · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h3
            simp only [XItem.ded.injEq] at heq
            obtain ⟨rfl, -, h3'⟩ := heq
            exact Or.inr ⟨q, hq, by rw [← eq_of_heq h3']⟩
          · obtain ⟨q, -, heq⟩ := List.mem_map.mp h3
            exact absurd heq (by simp)
        · exact absurd h'' (hBded υ Y w)
    · exact Or.inl (List.mem_append.mpr (Or.inr h))
  · -- the records are the old ones
    intro p hp
    obtain ⟨x, hx⟩ := hp
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h' | h'
      · exact ⟨x, List.mem_append.mpr (Or.inl h')⟩
      · rcases List.mem_append.mp h' with h'' | h''
        · rcases List.mem_append.mp h'' with h3 | h3
          · obtain ⟨q, -, heq⟩ := List.mem_map.mp h3
            exact absurd heq (by simp)
          · obtain ⟨q, -, heq⟩ := List.mem_map.mp h3
            exact absurd heq (by simp)
        · exact absurd h'' (hBsol p.1 x p.2)
    · exact ⟨x, List.mem_append.mpr (Or.inr h)⟩
  · -- the normalisation conditions survive
    exact fun p hp => mem_xNormVals.mpr (mem_insert_of_mem_append (mem_xNormVals.mp hp))
  · -- the block's constraints ask for variables of the terms it normalises
    rintro p ⟨p₀, ⟨q, hq, rfl⟩, rfl⟩
    obtain ⟨r, hr, y, hy, hyr⟩ := d.ysVar q hq
    refine ⟨⟨r.1, (r.2).subst μ⟩, hnormVals r hr, ?_⟩
    dsimp only
    rw [hy]
    exact mem_subterms_of_mem_varFinset hyr
  · -- and so does every binding of the unifier
    rintro p ⟨q, hq, rfl⟩
    exact hone q hq

/-- **Context-1** preserves the invariant. -/
theorem xNpsOk_context₁ {Γ₁ Γ₂ : XSystem S α} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {rcp rcp' : Subst S (Hole S α) α} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {tv : ∀ τ : S.Srt, Term S α τ → Term S α τ}
    (hunif : ∀ q ∈ d.ls, (tv q.1 q.2).subst μ = (q.2).subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ ↑(tv q.1 q.2).varFinset ∪ ↑(q.2).varFinset)
    (hok : XNpsOk (Γ₁ ++ Γ₂)) :
    XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  rw [Decomp.block₁]
  exact xNpsOk_context (by simp) (by simp) hunif hsupp hxs hok

/-- **Context-2** preserves it, for the same reason. -/
theorem xNpsOk_context₂ {Γ₁ Γ₂ : XSystem S α} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {tv : ∀ τ : S.Srt, Term S α τ → Term S α τ}
    (hunif : ∀ q ∈ d.ls, (tv q.1 q.2).subst μ = (q.2).subst μ)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ ↑(tv q.1 q.2).varFinset ∪ ↑(q.2).varFinset)
    (hok : XNpsOk (Γ₁ ++ Γ₂)) :
    XNpsOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  rw [Decomp.block₂]
  exact xNpsOk_context (by simp) (by simp) hunif hsupp hxs hok

end Context

/-! ## `prop:inv_calN` -/

/-- **`prop:inv_calN`.** Along any derivation from an initial system — following no strategy — the
terms that are not pre-resolved and the bindings the records of `σ` carry stay inside the subterms
of the normalisation constraints. -/
theorem xNpsOk_of_derivation' [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
    {Γs Γ : XSystem S α} (hbase : XNpsOk Γs) (hder : XTransStar R Γs Γ) :
    XNpsOk Γ := by
  induction hder with
  | refl => exact hbase
  | tail _ hstep ih =>
    cases hstep with
    | pre h =>
      cases h with
      | coalesce hne => exact xNpsOk_coalesce ih
      | imitate hf hpub Xs ts hXs => exact xNpsOk_imitate ih
      | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs =>
        exact xNpsOk_project hunif hsupp hxs ih
    | main h =>
      cases h with
      | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm =>
        exact xNpsOk_narrowing hl hunif hnar hsupp hxs hnorm ih
      | constrain hunif hμ hsupp hxs => exact xNpsOk_constrain hunif hsupp hxs ih
      | relate X₀ hrule hX₀ => exact xNpsOk_relate ih
      | discard hded => exact xNpsOk_discard ih
      | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ
          hsupp hxs => exact xNpsOk_context₁ hunif hsupp hxs ih
      | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp
          hxs => exact xNpsOk_context₂ hunif hsupp hxs ih

/-- The same, read from an initial system, which is where §4.4 uses it. -/
theorem xNpsOk_of_derivation [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
    {Γ₀ : CSystem S α Unit} {Γ : XSystem S α} (hder : XTransStar R (ofCSystem Γ₀) Γ) :
    XNpsOk Γ :=
  xNpsOk_of_derivation' (xNpsOk_ofCSystem Γ₀) hder

/-- **The corollary §4.4 uses.** On a reachable system the replacement of `Narrowing` leaves every
deduction constraint alone: the term a constraint asks for is either a variable or one of the
non-pre-resolved ones, hence inside `st(𝒩)`, and the rule asks `t₀` to be in neither. This is the
thesis' remark that `{t | (X ▷? t) ∈ 𝒞} ⊆ nps(Σ) ∪ 𝒳 ⊆ st(𝒩) ∪ 𝒳`. -/
theorem ded_eq_of_narrows [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ₀ : CSystem S α Unit}
    {Γ Γ' : XSystem S α} {ρ : ElemRepl S α} (hder : XTransStar R (ofCSystem Γ₀) Γ)
    (hnorm₀ : ∀ (υ : S.Srt) (t : Term S α υ), XItem.norm t ∈ Γ →
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ t.subterms)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') {τ : S.Srt} {X : α τ} {t : Term S α τ}
    (hmem : XItem.ded X t ∈ Γ') : XItem.ded X t ∈ Γ := by
  obtain ⟨it, hit, hnarrow⟩ := forall₂_narrows_mem hnar _ hmem
  obtain ⟨t', rfl, hrep⟩ := hnarrow.ded_inv
  have h : t = t' :=
    eq_of_synReplaces hrep (not_mem_subterms_of_ded (xNpsOk_of_derivation hder) hnorm₀ hit)
  rw [h]
  exact hit

end Procedure
