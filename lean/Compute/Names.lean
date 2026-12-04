import Compute.Search
import Procedure.Travel

/-!
# The names an enumerator puts in its target

§4.1 reserves two sets of names for the whole of a derivation: the witnesses `Z` a `Context`
block's offered recipe is counted at, and the variables of the rewrite rules — `XResvd`, carried
along a phase's own two runs as `XPhaseResvd`, which every measure lemma of §4.5 spends. The rules'
premises cannot locate such names: a fresh variable is only `∉ var(Σ)`. What can is the supply
the enumerators mint from. So this file proves, enumerator by enumerator, that **every name of a
target is a name of the source or a minted one** — the unifier's images and the recorded variables
staying inside the problem (`unify_vars`), the renamed rule's copy being minted (`ruleRen_minted`),
the `Context` blocks' names being the system's recipes and the minted `Ys` — and concludes that a
set the supply avoids (`FreshAvoids`) is avoided by every system the search reaches, which is
`XResvd` at every one of them once the reserved set is inside it (`xPhaseResvd_of_enum`).

The calculus is at the level of one item, `XItem.allVars` being `xVars` read at one item: the two
substitutions each move one of its three parts (`XItem.mem_allVars_substFo`, `_substSo`), a
replacement adds only the target's variables (`allVars_narrows_cases`), and the rest is the shape
of each enumerator's output, read off its `_success` equation as the soundness proofs read it.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type}

/-! ## The variables of a system, item by item -/

section Items

variable [DecidableEq (Sigma α)]

/-- **A variable of a system is a variable of one of its items**, the converse of
`mem_xVars_of_mem_allVars`. -/
theorem exists_allVars_of_mem_xVars {Γ : XSystem S α} {p : Sigma α} (hp : p ∈ xVars Γ) :
    ∃ it ∈ Γ, p ∈ XItem.allVars it := by
  rcases hp with (hp | hp) | hp
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨it, hit, Or.inl (Or.inl hp')⟩
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨it, hit, Or.inl (Or.inr hp')⟩
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact ⟨it, hit, Or.inr hp'⟩

theorem mem_xVars_iff {Γ : XSystem S α} {p : Sigma α} :
    p ∈ xVars Γ ↔ ∃ it ∈ Γ, p ∈ XItem.allVars it :=
  ⟨exists_allVars_of_mem_xVars, fun ⟨_, hit, hp⟩ => mem_xVars_of_mem_allVars hit hp⟩

theorem mem_xVars_append {Γ Δ : XSystem S α} {p : Sigma α} :
    p ∈ xVars (Γ ++ Δ) ↔ p ∈ xVars Γ ∨ p ∈ xVars Δ := by
  simp only [mem_xVars_iff, List.mem_append]
  constructor
  · rintro ⟨it, hit | hit, hp⟩
    exacts [Or.inl ⟨it, hit, hp⟩, Or.inr ⟨it, hit, hp⟩]
  · rintro (⟨it, hit, hp⟩ | ⟨it, hit, hp⟩)
    exacts [⟨it, Or.inl hit, hp⟩, ⟨it, Or.inr hit, hp⟩]

theorem mem_xVars_cons {it : XItem S α} {Γ : XSystem S α} {p : Sigma α} :
    p ∈ xVars (it :: Γ) ↔ p ∈ XItem.allVars it ∨ p ∈ xVars Γ := by
  simp only [mem_xVars_iff, List.mem_cons]
  constructor
  · rintro ⟨jt, rfl | hjt, hp⟩
    exacts [Or.inl hp, Or.inr ⟨jt, hjt, hp⟩]
  · rintro (hp | ⟨jt, hjt, hp⟩)
    exacts [⟨it, Or.inl rfl, hp⟩, ⟨jt, Or.inr hjt, hp⟩]

theorem not_mem_xVars_nil {p : Sigma α} : p ∉ xVars ([] : XSystem S α) := by
  rw [mem_xVars_iff]
  rintro ⟨it, hit, -⟩
  simp at hit

/-! ### The items, one constructor at a time -/

theorem mem_allVars_ded {τ : S.Srt} {X : α τ} {t : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.ded X t) ↔ p ∈ t.varFinset ∨ p = ⟨τ, X⟩ := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact Or.inl hp
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact Or.inr (Option.some.inj hp).symm
  · rintro (hp | rfl)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr rfl

theorem mem_allVars_know {τ : S.Srt} {M : Term S α τ} {t : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.know M t) ↔ p ∈ M.varFinset ∨ p ∈ t.varFinset := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact Or.inr hp
    · exact Or.inl hp
    · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · rintro (hp | hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inl (Or.inl hp)

theorem mem_allVars_eq {τ : S.Srt} {u v : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.eq u v) ↔ p ∈ u.varFinset ∨ p ∈ v.varFinset := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact hp
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · exact fun hp => Or.inl (Or.inl hp)

theorem mem_allVars_norm {τ : S.Srt} {t : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.norm t) ↔ p ∈ t.varFinset := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact hp
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · exact fun hp => Or.inl (Or.inl hp)

theorem mem_allVars_eqn {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.eqn Zs M N) ↔
      p ∈ M.varFinset ∨ p ∈ N.varFinset ∨ p ∈ Zs := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact absurd hp (by simp [XItem.valVars])
    · exact hp.imp id Or.inl
    · exact Or.inr (Or.inr hp)
  · rintro (hp | hp | hp)
    · exact Or.inl (Or.inr (Or.inl hp))
    · exact Or.inl (Or.inr (Or.inr hp))
    · exact Or.inr hp

theorem mem_allVars_solFo {τ : S.Srt} {x : α τ} {t : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.solFo x t) ↔ p ∈ t.varFinset ∨ p = ⟨τ, x⟩ := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact Or.inl hp
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact Or.inr (Option.some.inj hp).symm
  · rintro (hp | rfl)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr rfl

theorem mem_allVars_solSo {τ : S.Srt} {X : α τ} {M : Term S α τ} {p : Sigma α} :
    p ∈ XItem.allVars (XItem.solSo X M) ↔ p ∈ M.varFinset ∨ p = ⟨τ, X⟩ := by
  constructor
  · rintro ((hp | hp) | hp)
    · exact absurd hp (by simp [XItem.valVars])
    · exact Or.inl hp
    · exact Or.inr (Option.some.inj hp).symm
  · rintro (hp | rfl)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr rfl

end Items

/-! ## The two substitutions and the records -/

section Substs

variable [DecidableEq (Sigma α)]

/-- **A variable of a system whose values have been substituted** is one of the system's, or a
variable of the image of one of them. -/
theorem mem_xVars_xSubstFo {μ : Subst S α α} {Γ : XSystem S α} {p : Sigma α}
    (hp : p ∈ xVars (xSubstFo μ Γ)) :
    p ∈ xVars Γ ∨ ∃ q ∈ xVars Γ, p ∈ (μ q.1 q.2).varFinset := by
  obtain ⟨it, hit, hp⟩ := exists_allVars_of_mem_xVars hp
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rcases XItem.mem_allVars_substFo hp with ⟨q, hq, hpq⟩ | hp' | hp'
  · exact Or.inr ⟨q, mem_xVars_of_mem_allVars hjt (Or.inl (Or.inl hq)), hpq⟩
  · exact Or.inl (mem_xVars_of_mem_allVars hjt (Or.inl (Or.inr hp')))
  · exact Or.inl (mem_xVars_of_mem_allVars hjt (Or.inr hp'))

/-- **And the same for the recipes.** -/
theorem mem_xVars_xSubstSo {ρ : Subst S α α} {Γ : XSystem S α} {p : Sigma α}
    (hp : p ∈ xVars (xSubstSo ρ Γ)) :
    p ∈ xVars Γ ∨ ∃ q ∈ xVars Γ, p ∈ (ρ q.1 q.2).varFinset := by
  obtain ⟨it, hit, hp⟩ := exists_allVars_of_mem_xVars hp
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rcases XItem.mem_allVars_substSo hp with ⟨q, hq, hpq⟩ | hp' | hp'
  · exact Or.inr ⟨q, mem_xVars_of_mem_allVars hjt (Or.inl (Or.inr hq)), hpq⟩
  · exact Or.inl (mem_xVars_of_mem_allVars hjt (Or.inl (Or.inl hp')))
  · exact Or.inl (mem_xVars_of_mem_allVars hjt (Or.inr hp'))

/-- **A variable of the records** is a recorded one or a variable of a recorded one's image. -/
theorem mem_xVars_xRecordsFo {xs : List (Sigma α)} {μ : Subst S α α} {p : Sigma α}
    (hp : p ∈ xVars (xRecordsFo xs μ)) :
    p ∈ xs ∨ ∃ q ∈ xs, p ∈ (μ q.1 q.2).varFinset := by
  obtain ⟨it, hit, hp⟩ := exists_allVars_of_mem_xVars hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit
  obtain ⟨τ, x⟩ := q
  rcases mem_allVars_solFo.mp hp with hp | rfl
  · exact Or.inr ⟨⟨τ, x⟩, hq, hp⟩
  · exact Or.inl hq

end Substs

/-! ## What a unifier's result mentions

The enumerators that unify all build the same shape, `xSubstFo σ Γ' ++ xRecordsFo (dom σ) σ`,
and `unify_vars` says the unifier's domain and images stay inside the equations' variables. -/

section Unif

variable [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **A variable of a unifier's image** is the variable itself or one of the problem's. -/
theorem mem_varFinset_toSubst_of_unify {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) {q p : Sigma α}
    (hp : p ∈ (Assoc.toSubst σ q.1 q.2).varFinset) : p = q ∨ p ∈ eqnVars eqs := by
  obtain ⟨τ, x⟩ := q
  cases hf : Assoc.find? σ τ x with
  | none =>
    rw [Assoc.toSubst_eq_var_of_not_mem_dom (Assoc.not_mem_dom_of_find?_eq_none hf),
      Term.varFinset_var, Finset.mem_singleton] at hp
    exact Or.inl hp
  | some u =>
    rw [Assoc.toSubst_of_find?_eq_some hf] at hp
    rcases (unify_vars eqs [] σ h).2 _ (Assoc.mem_of_find?_eq_some hf) p hp with
      ⟨p₀, hp₀, -⟩ | hc
    · exact absurd hp₀ (by simp)
    · exact Or.inr hc

/-- **So a variable of what a unifying rule builds** is a variable of what it substituted into, or
one of the problem's. -/
theorem mem_xVars_unifResult {eqs : Eqns S α} {σ : Assoc S α}
    (h : unify eqs [] = .success σ) {Γ : XSystem S α} {p : Sigma α}
    (hp : p ∈ xVars (xSubstFo (Assoc.toSubst σ) Γ ++
      xRecordsFo (Assoc.dom σ) (Assoc.toSubst σ))) :
    p ∈ xVars Γ ∨ p ∈ eqnVars eqs := by
  rcases mem_xVars_append.mp hp with hp | hp
  · rcases mem_xVars_xSubstFo hp with hp | ⟨q, hq, hpq⟩
    · exact Or.inl hp
    · rcases mem_varFinset_toSubst_of_unify h hpq with rfl | hc
      exacts [Or.inl hq, Or.inr hc]
  · rcases mem_xVars_xRecordsFo hp with hp | ⟨q, hq, hpq⟩
    · exact Or.inr (unify_dom_subset h hp)
    · rcases mem_varFinset_toSubst_of_unify h hpq with rfl | hc
      exacts [Or.inr (unify_dom_subset h hq), Or.inr hc]

end Unif

/-! ## The names an enumerator may put in its target

Each enumerator's lemma has the same shape — a name of the target is a name of the source or a
minted one — and is read off the enumerator's output as its soundness proof reads it. `Coalesce`
and `Discard` mint nothing and are stated without the alternative. -/

section Grown

variable [DecidableEq (Sigma α)] [Fresh S α]

/-- **A name a step may put in its target**: one of the source's, or a minted one. -/
def OldOrMinted (Γ : XSystem S α) (p : Sigma α) : Prop := p ∈ xVars Γ ∨ Minted p

theorem OldOrMinted.of_mem {Γ : XSystem S α} {p : Sigma α} (h : p ∈ xVars Γ) :
    OldOrMinted Γ p := Or.inl h

theorem OldOrMinted.of_minted {Γ : XSystem S α} {p : Sigma α} (h : Minted p) :
    OldOrMinted Γ p := Or.inr h

theorem OldOrMinted.mono {Γ Δ : XSystem S α} (hsub : ∀ p ∈ xVars Γ, p ∈ xVars Δ)
    {p : Sigma α} (h : OldOrMinted Γ p) : OldOrMinted Δ p := h.imp (hsub p) id

/-- **A name of the source that is in a set the supply avoids is the only way into it**: a system
clear of the set has every step's target clear of it too. -/
theorem OldOrMinted.not_mem {F : Set (Sigma α)} (hF : FreshAvoids F) {Γ : XSystem S α}
    (hΓ : ∀ p ∈ xVars Γ, p ∉ F) {p : Sigma α} (h : OldOrMinted Γ p) : p ∉ F := by
  rcases h with h | h
  · exact hΓ p h
  · exact h.not_mem hF

end Grown

section Coalesce

variable [DecidableEq (Sigma α)] [DecidableEq S.Srt] [DecidableEq S.Op]

/-- **`Coalesce` mints nothing**: it resolves one of the system's names to another. -/
theorem stepCoalesce_names {Γ Δ : XSystem S α} (h : Δ ∈ stepCoalesce Γ) :
    ∀ p ∈ xVars Δ, p ∈ xVars Γ := by
  rw [stepCoalesce, List.mem_flatMap] at h
  obtain ⟨s₁, hs₁, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨s₂, hs₂, h⟩ := h
  rw [Option.mem_toList] at h
  have hΓ : Γ = s₁.1 ++ s₁.2.1 :: s₁.2.2 := eq_of_mem_splits hs₁
  have hrest : s₁.2.2 = s₂.1 ++ s₂.2.1 :: s₂.2.2 := eq_of_mem_splits hs₂
  rw [hΓ, hrest]
  obtain ⟨Γ₁, it₁, rest⟩ := s₁
  obtain ⟨Γ₂, it₂, Γ₃⟩ := s₂
  clear hΓ hrest hs₁ hs₂
  cases it₁ with
  | ded X₁ t₁ =>
    cases it₂ with
    | ded X₂ t₂ =>
      by_cases hv : (⟨_, t₂⟩ : (τ : S.Srt) × Term S α τ) = ⟨_, t₁⟩
      · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hv
        cases eq_of_heq hz
        rw [coalesceAt?_ded, coalesceOne?] at h
        split at h
        · exact absurd h (by simp)
        · obtain rfl : xSubstSo (oneSubst X₂ (Term.var X₁)) (Γ₁ ++ XItem.ded X₁ t₂ ::
              (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) = Δ := by
            simpa using h
          intro p hp
          have hX₁ : (⟨_, X₁⟩ : Sigma α) ∈
              xVars (Γ₁ ++ XItem.ded X₁ t₂ :: (Γ₂ ++ XItem.ded X₂ t₂ :: Γ₃)) :=
            mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
              (Or.inl (mem_allVars_ded.mpr (Or.inr rfl)))))
          have hsub : ∀ q ∈ xVars (Γ₁ ++ XItem.ded X₁ t₂ ::
              (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)),
              q ∈ xVars (Γ₁ ++ XItem.ded X₁ t₂ ::
                (Γ₂ ++ XItem.ded X₂ t₂ :: Γ₃)) := by
            intro q hq
            rw [mem_xVars_append, mem_xVars_cons, mem_xVars_append, mem_xVars_cons] at hq ⊢
            rcases hq with hq | hq | hq | hq | hq
            · exact Or.inl hq
            · exact Or.inr (Or.inl hq)
            · exact Or.inr (Or.inr (Or.inl hq))
            · rcases mem_allVars_solSo.mp hq with hq | rfl
              · rw [Term.varFinset_var, Finset.mem_singleton] at hq
                exact hq ▸ Or.inr (Or.inl (mem_allVars_ded.mpr (Or.inr rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_allVars_ded.mpr (Or.inr rfl)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr hq)))
          rcases mem_xVars_xSubstSo hp with hp | ⟨q, hq, hpq⟩
          · exact hsub p hp
          · obtain ⟨υ, z⟩ := q
            rcases varFinset_oneSubst_cases X₂ (Term.var X₁) z hpq with rfl | hpM
            · exact hsub _ hq
            · rw [Term.varFinset_var, Finset.mem_singleton] at hpM
              exact hpM ▸ hX₁
      · rw [coalesceAt?_ded_of_ne _ _ _ _ hv] at h
        exact absurd h (by simp)
    | _ => exact absurd h (by simp [coalesceAt?])
  | _ => exact absurd h (by simp [coalesceAt?])

end Coalesce

section Constrain

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- **`Constrain` mints nothing either**: its unifier's domain and images are variables of the two
values unified, and the normalisation condition it appends is on one of them. -/
theorem stepConstrain_names {Γ Δ : XSystem S α} (h : Δ ∈ stepConstrain Γ) :
    ∀ p ∈ xVars Δ, p ∈ xVars Γ := by
  rw [stepConstrain_eq, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  obtain ⟨Γ₁, it, Γ₂⟩ := s
  dsimp only at h ⊢
  cases it with
  | eq u v =>
    change Δ ∈ constrainAt Γ₁ u v Γ₂ at h
    cases hu : unify (eqnOf u v) [] with
    | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
    | success σ =>
      rw [constrainAt_success hu] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue =>
        rw [List.mem_singleton] at h
        subst h
        intro p hp
        have huv : ∀ q, q ∈ u.varFinset ∨ q ∈ v.varFinset →
            q ∈ xVars (Γ₁ ++ XItem.eq u v :: Γ₂) := fun q hq =>
          mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr (Or.inl (mem_allVars_eq.mpr hq))))
        rcases mem_xVars_unifResult hu hp with hp | hp
        · rw [mem_xVars_append, mem_xVars_append, mem_xVars_cons] at hp
          rcases hp with (hp | hp) | hp | hp
          · exact mem_xVars_append.mpr (Or.inl hp)
          · exact mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr (Or.inr hp)))
          · exact huv p (Or.inl (mem_allVars_norm.mp hp))
          · exact absurd hp not_mem_xVars_nil
        · rw [eqnOf, eqnVars_cons, eqnVars_nil, Finset.union_empty, Finset.mem_union] at hp
          exact huv p hp
  | _ => exact absurd h (by simp)

end Constrain

section Relate

variable [DecidableEq (Sigma α)] [Fresh S α]

/-- **`Relate` mints one name**, the constraint variable it introduces; the rest is the environment
rule's own recipe and value. -/
theorem stepRelate_names {Γ Δ : XSystem S α} (h : Δ ∈ stepRelate Γ) :
    ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [stepRelate, List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  cases itR with
  | know M t =>
    rw [relateAt_know, List.mem_singleton] at h
    subst h
    intro p hp
    have hMt : ∀ q, q ∈ M.varFinset ∨ q ∈ t.varFinset → q ∈ xVars Γ := fun q hq =>
      mem_xVars_of_mem_allVars hitR (mem_allVars_know.mpr hq)
    rw [mem_xVars_append, mem_xVars_cons, mem_xVars_cons, mem_xVars_cons] at hp
    rcases hp with hp | hp | hp | hp | hp
    · exact .of_mem hp
    · rcases mem_allVars_ded.mp hp with hp | rfl
      · exact .of_mem (hMt p (Or.inr hp))
      · exact .of_minted (minted_fresh _ _)
    · rcases mem_allVars_eqn.mp hp with hp | hp | hp
      · rw [Term.varFinset_var, Finset.mem_singleton] at hp
        exact hp ▸ .of_minted (minted_fresh _ _)
      · exact .of_mem (hMt p (Or.inl hp))
      · simp at hp
    · exact .of_mem (hMt p (Or.inr (mem_allVars_norm.mp hp)))
    · exact absurd hp not_mem_xVars_nil
  | _ => exact absurd h (by simp [relateAt])

end Relate

section Imitate

variable [DecidableEq (Sigma α)] [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [Fresh S α]

/-- **`Imitate` mints the arguments' variables**; the constraints it opens are on the arguments of
the value, and the record it writes is on the constraint's own variable. -/
theorem stepImitate_names {Γ Δ : XSystem S α} (h : Δ ∈ stepImitate Γ) :
    ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [stepImitate, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ] at h ⊢
  obtain ⟨Γ₁, it, Γ₂⟩ := s
  cases it with
  | ded X t =>
    cases t with
    | var y => exact absurd h (by simp [imitateAt])
    | app f hf args =>
      rw [imitateAt_ded_app, imitateOne] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue =>
        rw [List.mem_singleton] at h
        subst h
        intro p hp
        -- the names of the system, and of the constraint's value and variable
        have hX : (⟨_, X⟩ : Sigma α) ∈
            xVars (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂) :=
          mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
            (Or.inl (mem_allVars_ded.mpr (Or.inr rfl)))))
        have hargs : ∀ i, ∀ q ∈ (args i).varFinset,
            q ∈ xVars (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂) := by
          intro i q hq
          refine mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
            (Or.inl (mem_allVars_ded.mpr (Or.inl ?_)))))
          rw [Term.varFinset_app, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ i, hq⟩
        -- the minted names
        have hYs : ∀ q ∈ (Term.app f hf fun i => Term.var
            (freshFam (xVarsFinset (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂))
              (fun i => S.argSort f i) i)).varFinset, Minted q := by
          intro q hq
          rw [Term.varFinset_app, Finset.mem_biUnion] at hq
          obtain ⟨i, -, hqi⟩ := hq
          rw [Term.varFinset_var, Finset.mem_singleton] at hqi
          exact hqi ▸ freshFam_minted _ _ i
        -- the system substituted into
        have hsub : ∀ q ∈ xVars (Γ₁ ++ (List.ofFn fun i => XItem.ded
            (freshFam (xVarsFinset (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂))
              (fun i => S.argSort f i) i)
              (args i)) ++ XItem.solSo X (Term.app f hf fun i => Term.var
            (freshFam (xVarsFinset (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂))
              (fun i => S.argSort f i) i))
              :: Γ₂), OldOrMinted (Γ₁ ++ XItem.ded X (Term.app f hf args) :: Γ₂) q := by
          intro q hq
          rw [mem_xVars_append, mem_xVars_append, mem_xVars_cons] at hq
          rcases hq with (hq | hq) | hq | hq
          · exact .of_mem (mem_xVars_append.mpr (Or.inl hq))
          · obtain ⟨it, hit, hqit⟩ := exists_allVars_of_mem_xVars hq
            obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
            rcases mem_allVars_ded.mp hqit with hq' | rfl
            · exact .of_mem (hargs i q hq')
            · exact .of_minted (freshFam_minted _ _ i)
          · rcases mem_allVars_solSo.mp hq with hq' | rfl
            · exact .of_minted (hYs q hq')
            · exact .of_mem hX
          · exact .of_mem (mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr (Or.inr hq))))
        rcases mem_xVars_xSubstSo hp with hp | ⟨q, hq, hpq⟩
        · exact hsub p hp
        · obtain ⟨υ, z⟩ := q
          rcases varFinset_oneSubst_cases X _ z hpq with rfl | hpM
          · exact hsub _ hq
          · exact .of_minted (hYs p hpM)
  | _ => exact absurd h (by simp [imitateAt])

end Imitate

section Project

variable [DecidableEq (Sigma α)] [Kinds S] [DecidablePred (Kinds.Pub (S := S))]
  [DecidableEq S.Op] [DecidableEq S.Srt]

/-- **`Project` mints nothing**: the recipe it resolves the constraint to is an environment rule's,
and the unifier's variables are the two values'. -/
theorem stepProject_names {Γ Δ : XSystem S α} (h : Δ ∈ stepProject Γ) :
    ∀ p ∈ xVars Δ, p ∈ xVars Γ := by
  rw [stepProject, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ] at h hitR ⊢
  obtain ⟨Γ₁, itX, Γ₂⟩ := s
  cases itX with
  | @ded τX X tX =>
    cases itR with
    | @know τR M t =>
      by_cases hτ : τR = τX
      case neg => rw [projectAt_ded_know_of_ne _ _ _ _ _ _ _ hτ] at h; exact absurd h (by simp)
      case pos =>
        subst hτ
        rw [projectAt_ded_know] at h
        split at h
        case isFalse => exact absurd h (by simp)
        case isTrue =>
          cases hu : unify [(⟨_, t, tX⟩ : Rule S α)] [] with
          | fail => rw [projectOne_fail hu] at h; exact absurd h (by simp)
          | success σ =>
            rw [projectOne_success hu] at h
            split at h
            case isFalse => exact absurd h (by simp)
            case isTrue =>
              rw [List.mem_singleton] at h
              subst h
              intro p hp
              have hX : (⟨_, X⟩ : Sigma α) ∈ xVars (Γ₁ ++ XItem.ded X tX :: Γ₂) :=
                mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
                  (Or.inl (mem_allVars_ded.mpr (Or.inr rfl)))))
              have htX : ∀ q ∈ tX.varFinset,
                  q ∈ xVars (Γ₁ ++ XItem.ded X tX :: Γ₂) := fun q hq =>
                mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
                  (Or.inl (mem_allVars_ded.mpr (Or.inl hq)))))
              have hMt : ∀ q, q ∈ M.varFinset ∨ q ∈ t.varFinset →
                  q ∈ xVars (Γ₁ ++ XItem.ded X tX :: Γ₂) := fun q hq =>
                mem_xVars_of_mem_allVars hitR (mem_allVars_know.mpr hq)
              have hsub : ∀ q ∈ xVars (xSubstSo (oneSubst X M)
                  (Γ₁ ++ XItem.solSo X M :: Γ₂)),
                  q ∈ xVars (Γ₁ ++ XItem.ded X tX :: Γ₂) := by
                intro q hq
                have hin : ∀ r ∈ xVars (Γ₁ ++ XItem.solSo X M :: Γ₂),
                    r ∈ xVars (Γ₁ ++ XItem.ded X tX :: Γ₂) := by
                  intro r hr
                  rw [mem_xVars_append, mem_xVars_cons] at hr
                  rcases hr with hr | hr | hr
                  · exact mem_xVars_append.mpr (Or.inl hr)
                  · rcases mem_allVars_solSo.mp hr with hr | rfl
                    exacts [hMt r (Or.inl hr), hX]
                  · exact mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr (Or.inr hr)))
                rcases mem_xVars_xSubstSo hq with hq | ⟨r, hr, hqr⟩
                · exact hin q hq
                · obtain ⟨υ, z⟩ := r
                  rcases varFinset_oneSubst_cases X M z hqr with rfl | hqM
                  exacts [hin _ hr, hMt q (Or.inl hqM)]
              rcases mem_xVars_unifResult hu hp with hp | hp
              · exact hsub p hp
              · rw [eqnVars_cons, eqnVars_nil, Finset.union_empty, Finset.mem_union] at hp
                rcases hp with hp | hp
                exacts [hMt p (Or.inr hp), htX p hp]
    | _ => exact absurd h (by simp [projectAt])
  | _ => exact absurd h (by simp [projectAt])

end Project

section Discard

variable [DecidableEq (Sigma α)] [Kinds S] [DecidablePred (Kinds.Pub (S := S))]
  [DecidableEq S.Op] [DecidableEq S.Srt]

/-- **`Discard` mints nothing**: the recipe it finds is deduced from the system's own facts, whose
recipes are the system's. -/
theorem stepDiscard_names {Γ Δ : XSystem S α} (h : Δ ∈ stepDiscard Γ) :
    ∀ p ∈ xVars Δ, p ∈ xVars Γ := by
  rw [stepDiscard, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  obtain ⟨Γ₁, itX, Γ₂⟩ := s
  cases itX with
  | know M t =>
    rw [discardAt_know, List.mem_filterMap] at h
    obtain ⟨N, hN, hΔ⟩ := h
    split at hΔ
    case isFalse => exact absurd hΔ (by simp)
    case isTrue =>
      rw [Option.some.injEq] at hΔ
      subst hΔ
      intro p hp
      -- the recipes of the facts are the system's
      have hfacts : ∀ q ∈ {G : XFact S α | G ∈ factList (Γ₁ ++ Γ₂)},
          ↑(q.2.1).varFinset ⊆ xVars (Γ₁ ++ XItem.know M t :: Γ₂) := by
        rintro ⟨υ, N', u⟩ hq r hr
        have hin : ∀ r ∈ xVars (Γ₁ ++ Γ₂),
            r ∈ xVars (Γ₁ ++ XItem.know M t :: Γ₂) := by
          intro r hr
          rw [mem_xVars_append] at hr
          rw [mem_xVars_append, mem_xVars_cons]
          exact hr.imp id (Or.inr ·)
        rcases Procedure.mem_xFactsSyn_iff.mp (mem_factList hq) with hk | ⟨X, rfl, hd⟩
        · exact hin r (mem_xVars_of_mem_allVars hk (mem_allVars_know.mpr (Or.inl hr)))
        · have hr' : r = ⟨υ, X⟩ := by simpa using hr
          exact hin r (mem_xVars_of_mem_allVars hd (mem_allVars_ded.mpr (Or.inr hr')))
      have hNvars := varFinset_subset_of_xDed hfacts (deduce_sound hN)
      dsimp only
      rw [mem_xVars_append, mem_xVars_cons] at hp
      rcases hp with hp | hp | hp
      · exact mem_xVars_append.mpr (Or.inl hp)
      · rcases mem_allVars_eqn.mp hp with hp | hp | hp
        · exact hNvars (Finset.mem_coe.mpr hp)
        · exact mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr
            (Or.inl (mem_allVars_know.mpr (Or.inl hp)))))
        · simp at hp
      · exact mem_xVars_append.mpr (Or.inr (mem_xVars_cons.mpr (Or.inr hp)))
  | _ => exact absurd h (by simp [discardAt])

end Discard

section Narrowing

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
  [Fresh S α]

/-- **`Narrowing` mints the copy of the rule it matches**: the redex is a node of the system, the
replacement puts the copy's right-hand side in its place, the normalisation conditions are on the
redex's arguments, and the unifier's variables are the redex's and the copy's left-hand side's. -/
theorem narrowOne_names {Γ : XSystem S α} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {Δ : XSystem S α}
    (hrvars : ρ.target.varFinset ⊆ l.varFinset) (hl : ∀ p ∈ l.varFinset, Minted p)
    (hst : ⟨S.resSort ρ.head, redex ρ⟩ ∈ xSt Γ)
    (h : Δ ∈ narrowOne Γ ρ l) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  cases hu : unify [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [narrowOne_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue =>
      rw [List.mem_singleton] at h
      subst h
      intro p hp
      -- the redex is a node of the system, so its variables are the system's
      have hredex : ∀ q ∈ (redex ρ).varFinset, q ∈ xVars Γ := by
        intro q hq
        obtain ⟨r, hr, hsub⟩ := Set.mem_iUnion₂.mp hst
        obtain ⟨it, hit, hrit⟩ := List.mem_flatMap.mp hr
        exact mem_xVars_of_mem_allVars hit (Or.inl (Or.inl
          (vars_subset_valVars_of_mem_measVals hrit
            (Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hsub hq)))))
      rcases mem_xVars_unifResult hu hp with hp | hp
      · rw [mem_xVars_append] at hp
        rcases hp with hp | hp
        · obtain ⟨it, hit, hpit⟩ := exists_allVars_of_mem_xVars hp
          change it ∈ Γ.map (narrowItem ρ) at hit
          obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
          rcases allVars_narrows_cases (narrows_narrowItem ρ jt) hpit with hp' | hp'
          · exact .of_mem (mem_xVars_of_mem_allVars hjt hp')
          · exact .of_minted (hl p (hrvars hp'))
        · obtain ⟨it, hit, hpit⟩ := exists_allVars_of_mem_xVars hp
          exact .of_mem (hredex p (allVars_mem_xNorms hit hpit))
      · rw [eqnVars_cons, eqnVars_nil, Finset.union_empty, Finset.mem_union] at hp
        rcases hp with hp | hp
        exacts [.of_mem (hredex p hp), .of_minted (hl p hp)]

theorem stepNarrow_names {R₀ : RuleList S α} {Γ Δ : XSystem S α}
    (h : Δ ∈ stepNarrow R₀ Γ) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [stepNarrow, List.mem_flatMap] at h
  obtain ⟨p, -, h⟩ := h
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
        exact narrowOne_names (varFinset_subst_mono htests.2 _)
          (fun _ hr => ruleRen_minted Γ l₀ hr) hst h
    · rw [narrowAt_of_ne Γ rfl args hsort] at h
      exact absurd h (by simp)

end Narrowing

/-! ## The two `Context` rules

Their blocks read three kinds of names: the matched environment rules' recipes and values, which
are the system's; the copy of the rule's left-hand side, whose variables the decomposition's holes
carry, minted; and the `Ys`, minted against the system. The offered recipes of `Context-1` add only
closed constants. -/

section Context

section Recipes

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- **A variable of a hole's recipe** is one of a chosen environment rule's recipe, or the hole's
own minted name. -/
theorem mem_varFinset_rcpOf {cs : List (HoleRule S α)} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {τ : S.Srt} {m : Hole S α τ} {p : Sigma α} (hp : p ∈ (rcpOf cs Ys τ m).varFinset) :
    (∃ c ∈ cs, p ∈ c.2.1.varFinset) ∨ p = ⟨τ, Ys ⟨τ, m⟩⟩ := by
  cases hl : lookupHole cs ⟨τ, m⟩ with
  | some v =>
    rw [rcpOf_of_lookup hl] at hp
    exact Or.inl ⟨⟨⟨τ, m⟩, v⟩, lookupHole_mem hl, hp⟩
  | none =>
    have he : rcpOf cs Ys τ m = Term.var (Ys ⟨τ, m⟩) := by simp only [rcpOf, hl]
    rw [he, Term.varFinset_var, Finset.mem_singleton] at hp
    exact Or.inr hp

/-- **And the same for the offered recipes**, whose other images are closed. -/
theorem mem_varFinset_rcpOf' {cs : List (HoleRule S α)} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {zs : List (Sigma (Hole S α))} {τ : S.Srt} {m : Hole S α τ} {p : Sigma α}
    (hp : p ∈ (rcpOf' cs Ys zs τ m).varFinset) :
    (∃ c ∈ cs, p ∈ c.2.1.varFinset) ∨ p = ⟨τ, Ys ⟨τ, m⟩⟩ := by
  by_cases hz : (⟨τ, m⟩ : Sigma (Hole S α)) ∈ zs
  · have he : rcpOf' cs Ys zs τ m = cstTerm S α τ := by simp [rcpOf', hz]
    rw [he, varFinset_cstTerm] at hp
    exact absurd hp (by simp)
  · have he : rcpOf' cs Ys zs τ m = rcpOf cs Ys τ m := by simp [rcpOf', hz]
    rw [he] at hp
    exact mem_varFinset_rcpOf hp

/-- **A variable of a hole's value** is one of a chosen environment rule's value, or the hole's
own term's. -/
theorem mem_varFinset_tvOf {cs : List (HoleRule S α)} {τ : S.Srt} {m : Hole S α τ}
    {p : Sigma α} (hp : p ∈ (tvOf cs τ m).varFinset) :
    (∃ c ∈ cs, p ∈ c.2.2.varFinset) ∨ p ∈ m.varFinset := by
  cases hl : lookupHole cs ⟨τ, m⟩ with
  | some v =>
    rw [tvOf_of_lookup hl] at hp
    exact Or.inl ⟨⟨⟨τ, m⟩, v⟩, lookupHole_mem hl, hp⟩
  | none =>
    have he : tvOf cs τ m = m := by simp only [tvOf, hl]
    rw [he] at hp
    exact Or.inr hp

end Recipes

section Blocks

variable [DecidableEq (Sigma α)] [Fresh S α]

/-- **A context read through recipes of either kind** mentions the system's recipe variables and
the minted names. -/
theorem ctxSubst_names {Γ : XSystem S α} {cs : List (HoleRule S α)}
    {Ys : (q : Sigma (Hole S α)) → α q.1} (hcs : ∀ c ∈ cs, XItem.know c.2.1 c.2.2 ∈ Γ)
    (hYs : ∀ q : Sigma (Hole S α), Minted (⟨q.1, Ys q⟩ : Sigma α))
    {rcp : Subst S (Hole S α) α}
    (hrcp : ∀ {τ : S.Srt} {m : Hole S α τ} {q : Sigma α}, q ∈ (rcp τ m).varFinset →
      (∃ c ∈ cs, q ∈ c.2.1.varFinset) ∨ q = ⟨τ, Ys ⟨τ, m⟩⟩)
    {υ : S.Srt} {D : Term S (Hole S α) υ} {p : Sigma α} (hp : p ∈ (D.subst rcp).varFinset) :
    OldOrMinted Γ p := by
  obtain ⟨q, -, hpq⟩ := exists_holeIn_of_mem_varFinset D hp
  obtain ⟨τ, m⟩ := q
  rcases hrcp hpq with ⟨c, hc, hpc⟩ | rfl
  · exact .of_mem (mem_xVars_of_mem_allVars (hcs c hc) (mem_allVars_know.mpr (Or.inl hpc)))
  · exact .of_minted (hYs ⟨τ, m⟩)

variable [Kinds S]

/-- **The constraints and normalisation conditions of a block** are on minted names and on the
holes' terms, whose variables are the copied left-hand side's. -/
theorem constraints_norms_names {Γ : XSystem S α} {τ₀ : S.Srt} {L : Term S α τ₀}
    {d : Decomp L} {Ys : (q : Sigma (Hole S α)) → α q.1}
    (hL : ∀ p ∈ L.varFinset, Minted p)
    (hYs : ∀ q : Sigma (Hole S α), Minted (⟨q.1, Ys q⟩ : Sigma α)) {it : XItem S α}
    (hit : it ∈ d.constraints Ys ∨ it ∈ d.norms) {p : Sigma α}
    (hp : p ∈ XItem.allVars it) : OldOrMinted Γ p := by
  have hpars : ∀ q ∈ d.pars, ∀ r ∈ (q.2).varFinset, Minted r := fun q hq r hr =>
    hL r (Finset.mem_coe.mp (d.varFinset_subset_of_mem_pars hq (Finset.mem_coe.mpr hr)))
  rcases hit with hc | hc
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    rcases mem_allVars_ded.mp hp with hp' | rfl
    · exact .of_minted (hpars q (by simp [Decomp.pars, hq]) p hp')
    · exact .of_minted (hYs q)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    exact .of_minted (hpars q (by simp [Decomp.pars, hq]) p (mem_allVars_norm.mp hp))

variable [DecidableEq S.Srt] [DecidableEq S.Op]

/-- **A `Context-2` block mentions only the system's names and minted ones.** -/
theorem block₂_names {Γ : XSystem S α} {τ₀ : S.Srt} {L : Term S α τ₀} {d : Decomp L}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {cs : List (HoleRule S α)}
    {ctx' : Term S (Hole S α) τ₀} (hL : ∀ p ∈ L.varFinset, Minted p)
    (hYs : ∀ q : Sigma (Hole S α), Minted (⟨q.1, Ys q⟩ : Sigma α))
    (hcs : ∀ c ∈ cs, XItem.know c.2.1 c.2.2 ∈ Γ) {p : Sigma α}
    (hp : p ∈ xVars (d.block₂ Ys (rcpOf cs Ys) ctx')) : OldOrMinted Γ p := by
  obtain ⟨it, hit, hpit⟩ := exists_allVars_of_mem_xVars hp
  simp only [Decomp.block₂, List.append_assoc, List.mem_append] at hit
  rcases hit with hc | hc | hc
  · exact constraints_norms_names hL hYs (Or.inl hc) hpit
  · exact constraints_norms_names hL hYs (Or.inr hc) hpit
  · rw [List.mem_singleton] at hc
    subst hc
    rcases mem_allVars_eqn.mp hpit with hp' | hp' | hp'
    · exact ctxSubst_names hcs hYs (fun hq => mem_varFinset_rcpOf hq) hp'
    · exact ctxSubst_names hcs hYs (fun hq => mem_varFinset_rcpOf hq) hp'
    · simp only [Decomp.binders, List.mem_map] at hp'
      obtain ⟨q, -, rfl⟩ := hp'
      exact .of_minted (hYs q)

/-- **And so does a `Context-1` block**, given that the right-hand side it publishes is minted. -/
theorem block₁_names {Γ : XSystem S α} {τ₀ : S.Srt} {L : Term S α τ₀} {d : Decomp L}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {cs : List (HoleRule S α)} {r : Term S α τ₀}
    (hL : ∀ p ∈ L.varFinset, Minted p)
    (hYs : ∀ q : Sigma (Hole S α), Minted (⟨q.1, Ys q⟩ : Sigma α))
    (hcs : ∀ c ∈ cs, XItem.know c.2.1 c.2.2 ∈ Γ) (hr : ∀ p ∈ r.varFinset, Minted p)
    {p : Sigma α}
    (hp : p ∈ xVars (d.block₁ Ys (rcpOf cs Ys) (rcpOf' cs Ys d.zs) r)) :
    OldOrMinted Γ p := by
  obtain ⟨it, hit, hpit⟩ := exists_allVars_of_mem_xVars hp
  simp only [Decomp.block₁, List.append_assoc, List.mem_append] at hit
  rcases hit with hc | hc | hc
  · exact constraints_norms_names hL hYs (Or.inl hc) hpit
  · exact constraints_norms_names hL hYs (Or.inr hc) hpit
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases mem_allVars_know.mp hpit with hp' | hp'
      · exact ctxSubst_names hcs hYs (fun hq => mem_varFinset_rcpOf' hq) hp'
      · exact .of_minted (hr p hp')
    · rcases mem_allVars_eqn.mp hpit with hp' | hp' | hp'
      · exact ctxSubst_names hcs hYs (fun hq => mem_varFinset_rcpOf hq) hp'
      · exact ctxSubst_names hcs hYs (fun hq => mem_varFinset_rcpOf' hq) hp'
      · simp only [Decomp.binders, List.mem_map] at hp'
        obtain ⟨q, -, rfl⟩ := hp'
        exact .of_minted (hYs q)

end Blocks

section Match

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α]

/-- **The matching problem's variables** are the chosen environment rules' values' and the holes'
terms'. -/
theorem ctxMatch_names {Γ : XSystem S α} {τ₀ : S.Srt} {L : Term S α τ₀} {d : Decomp L}
    {cs : List (HoleRule S α)} (hL : ∀ p ∈ L.varFinset, Minted p)
    (hcs : ∀ c ∈ cs, XItem.know c.2.1 c.2.2 ∈ Γ) {p : Sigma α}
    (hp : p ∈ eqnVars (ctxMatch cs d.ls)) : OldOrMinted Γ p := by
  obtain ⟨q, hq, hp⟩ := mem_eqnVars_ctxMatch hp
  have hqL : ∀ r ∈ (q.2).varFinset, Minted r := fun r hr =>
    hL r (Finset.mem_coe.mp (d.varFinset_subset_of_mem_pars (by simp [Decomp.pars, hq])
      (Finset.mem_coe.mpr hr)))
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases mem_varFinset_tvOf hp with ⟨c, hc, hpc⟩ | hp
    · exact .of_mem (mem_xVars_of_mem_allVars (hcs c hc) (mem_allVars_know.mpr (Or.inr hpc)))
    · exact .of_minted (hqL p hp)
  · exact .of_minted (hqL p hp)

end Match

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α]

/-- **`Context-2` mints the copy of the rule and the `Ys`.** -/
theorem stepContext₂_names {R₀ : RuleList S α} {Γ Δ : XSystem S α}
    (h : Δ ∈ stepContext₂ R₀ Γ) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [stepContext₂, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨q, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨ctx', -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  have hknow : ∀ c' ∈ cs, XItem.know c'.2.1 c'.2.2 ∈ c.1 ++ c.2 :=
    hΓ ▸ mem_choiceList_know (mem_choiceList_of_mem_choiceListU hcs)
  rw [hΓ]
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₂At_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₂At_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue =>
      rw [List.mem_singleton] at h
      subst h
      intro p hp
      have hL : ∀ r ∈ (q.2.1.subst (ruleRen Γ q.2.1)).varFinset, Minted r :=
        fun r hr => ruleRen_minted Γ q.2.1 hr
      have hYs : ∀ q' : Sigma (Hole S α),
          Minted (⟨q'.1, ctxYs (c.1 ++ c.2) σ d q'⟩ : Sigma α) :=
        fun q' => freshKeyList_minted _ _ q'
      rcases mem_xVars_unifResult hu hp with hp | hp
      · rw [mem_xVars_append, mem_xVars_append] at hp
        rcases hp with (hp | hp) | hp
        · exact .of_mem (mem_xVars_append.mpr (Or.inl hp))
        · exact block₂_names hL hYs hknow hp
        · exact .of_mem (mem_xVars_append.mpr (Or.inr hp))
      · exact ctxMatch_names hL hknow hp

/-- **And so does `Context-1`**, the right-hand side it publishes being a subterm of a hole's term
or closed. -/
theorem stepContext₁_names {R₀ : RuleList S α} {Γ Δ : XSystem S α}
    (h : Δ ∈ stepContext₁ R₀ Γ) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [stepContext₁, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨q, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  have hknow : ∀ c' ∈ cs, XItem.know c'.2.1 c'.2.2 ∈ c.1 ++ c.2 :=
    hΓ ▸ mem_choiceList_know hcs
  rw [hΓ]
  cases hu : unify (ctxMatch cs d.ls) [] with
  | fail => rw [context₁At_fail hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [context₁At_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hok =>
      rw [List.mem_singleton] at h
      subst h
      intro p hp
      have hL : ∀ r ∈ (q.2.1.subst (ruleRen Γ q.2.1)).varFinset, Minted r :=
        fun r hr => ruleRen_minted Γ q.2.1 hr
      have hYs : ∀ q' : Sigma (Hole S α),
          Minted (⟨q'.1, ctxYs (c.1 ++ c.2) σ d q'⟩ : Sigma α) :=
        fun q' => freshKeyList_minted _ _ q'
      -- the published right-hand side: a subterm of a hole's term
      have hr : ∀ s ∈ (q.2.2.subst (ruleRen Γ q.2.1)).varFinset, Minted s := by
        intro s hs
        obtain ⟨q', hq', hsub, -⟩ := hok.2.1
        exact hL s (Finset.mem_coe.mp (d.varFinset_subset_of_mem_pars
          (by simp [Decomp.pars, hq']) (Finset.mem_coe.mpr
            (Term.varFinset_subset_of_mem_subterms (Term.mem_subtermsFinset.mp hsub) hs))))
      rcases mem_xVars_unifResult hu hp with hp | hp
      · rw [mem_xVars_append, mem_xVars_append] at hp
        rcases hp with (hp | hp) | hp
        · exact .of_mem (mem_xVars_append.mpr (Or.inl hp))
        · exact block₁_names hL hYs hknow hr hp
        · exact .of_mem (mem_xVars_append.mpr (Or.inr hp))
      · exact ctxMatch_names hL hknow hp

end Context

/-! ## Along the runs the search enumerates

The two run enumerators and the phase assemble the lemmas above, and a set the supply avoids is
then avoided by every system reached — which, once the set holds the reserved names, is `XResvd`
at every one of them and `XPhaseResvd` at every enumerated phase. -/

section Avoid

variable [DecidableEq (Sigma α)]

/-- **A system clear of a set**: none of its names is in it. -/
def XAvoids (F : Set (Sigma α)) (Γ : XSystem S α) : Prop := ∀ p ∈ xVars Γ, p ∉ F

/-- **A system clear of a set holding the reserved names carries §4.1's reservation.** -/
theorem xResvd_of_xAvoids {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hsub : xResvdSet R Z ⊆ F) {Γ : XSystem S α} (h : XAvoids F Γ) :
    XResvd R Z Γ :=
  ⟨fun q hq => h _ hq (hsub (Or.inl ⟨q, rfl⟩)),
    fun rule hrule p hp hpΓ => h p hpΓ (hsub (Or.inr ⟨rule, hrule, hp⟩))⟩

variable [Fresh S α]

/-- **A step's target stays clear of a set the supply avoids.** -/
theorem xAvoids_of_names {F : Set (Sigma α)} (hF : FreshAvoids F) {Γ Δ : XSystem S α}
    (hΓ : XAvoids F Γ) (h : ∀ p ∈ xVars Δ, OldOrMinted Γ p) : XAvoids F Δ :=
  fun p hp => (h p hp).not_mem hF hΓ

end Avoid

section Runs

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
  [Kinds S] [DecidablePred (Kinds.Pub (S := S))]

section PreRun

variable [Fresh S α]

theorem preSteps_names {Γ Δ : XSystem S α} (h : Δ ∈ preSteps Γ) :
    ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [preSteps, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact fun p hp => .of_mem (stepCoalesce_names h p hp)
  · exact stepImitate_names h
  · exact fun p hp => .of_mem (stepProject_names h p hp)

theorem preReach_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) :
    ∀ {n : Nat} {Γ Λ : XSystem S α}, Λ ∈ preReach n Γ → XAvoids F Γ → XAvoids F Λ
  | 0, Γ, Λ, h, hΓ => by
    rw [preReach, List.mem_singleton] at h
    exact h ▸ hΓ
  | n + 1, Γ, Λ, h, hΓ => by
    rw [preReach, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨Δ, hΔ, hΛ⟩
    · exact hΓ
    · exact preReach_avoids hF hΛ (xAvoids_of_names hF hΓ (preSteps_names hΔ))

end PreRun

section DiscardRun

theorem discardReach_avoids {F : Set (Sigma α)} :
    ∀ {n : Nat} {Γ Λ : XSystem S α}, Λ ∈ discardReach n Γ → XAvoids F Γ → XAvoids F Λ
  | 0, Γ, Λ, h, hΓ => by
    rw [discardReach, List.mem_singleton] at h
    exact h ▸ hΓ
  | n + 1, Γ, Λ, h, hΓ => by
    rw [discardReach, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨Δ, hΔ, hΛ⟩
    · exact hΓ
    · exact discardReach_avoids hΛ fun p hp => hΓ p (stepDiscard_names hΔ p hp)

/-- **And so is a `Discard` run.** -/
theorem discardReach_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hsub : xResvdSet R Z ⊆ F) :
    ∀ {n : Nat} {Δ Λ : XSystem S α}, Λ ∈ discardReach n Δ → XAvoids F Δ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Λ
  | 0, Δ, Λ, h, _ => by
    rw [discardReach, List.mem_singleton] at h
    exact h ▸ Relation.ReflTransGen.refl
  | n + 1, Δ, Λ, h, hΔ => by
    rw [discardReach, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨Δ', hΔ', hΛ⟩
    · exact Relation.ReflTransGen.refl
    · have hΔ'' : XAvoids F Δ' := fun p hp => hΔ p (stepDiscard_names hΔ' p hp)
      exact Relation.ReflTransGen.head
        ⟨stepDiscard_discardStep hΔ', xResvd_of_xAvoids hsub hΔ''⟩
        (discardReach_resvdRun hsub hΛ hΔ'')

end DiscardRun

variable [Fresh S α]

theorem mainSteps_names {R₀ : RuleList S α} {Γ Δ : XSystem S α}
    (h : Δ ∈ mainSteps R₀ Γ) : ∀ p ∈ xVars Δ, OldOrMinted Γ p := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact fun p hp => .of_mem (stepConstrain_names h p hp)
  · exact stepNarrow_names h
  · exact stepRelate_names h
  · exact stepContext₁_names h
  · exact stepContext₂_names h

theorem phaseReach_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) {depth : Nat}
    {R₀ : RuleList S α} {Δ Λ : XSystem S α} (h : Λ ∈ phaseReach depth R₀ Δ)
    (hΔ : XAvoids F Δ) : XAvoids F Λ := by
  rw [phaseReach] at h
  split at h
  · rw [List.mem_flatMap] at h
    obtain ⟨Θ, hΘ, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨Λ₁, hΛ₁, h⟩ := h
    split at h
    · exact discardReach_avoids h
        (preReach_avoids hF hΛ₁ (xAvoids_of_names hF hΔ (mainSteps_names hΘ)))
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- **So every system the search reaches is clear of a set the supply avoids**, as soon as the
system it starts from is. -/
theorem stdReach_avoids {F : Set (Sigma α)} (hF : FreshAvoids F) {depth : Nat}
    {R₀ : RuleList S α} : ∀ {n : Nat} {Γ Λ : XSystem S α},
    Λ ∈ stdReach depth R₀ n Γ → XAvoids F Γ → XAvoids F Λ
  | 0, _, _, h, hΓ => discardReach_avoids h hΓ
  | n + 1, Γ, Λ, h, hΓ => by
    rw [stdReach, List.mem_flatMap] at h
    obtain ⟨Δ, hΔ, h⟩ := h
    have hΔ' := stdReach_avoids hF hΔ hΓ
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact hΔ'
    · exact phaseReach_avoids hF h hΔ'

/-- **A pre-resolution run the search enumerates is reserved at every system**, in the form
`XPhaseResvd` carries it. -/
theorem preReach_resvdRun {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F) :
    ∀ {n : Nat} {Θ Λ : XSystem S α}, Λ ∈ preReach n Θ → XAvoids F Θ →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Λ
  | 0, Θ, Λ, h, _ => by
    rw [preReach, List.mem_singleton] at h
    exact h ▸ Relation.ReflTransGen.refl
  | n + 1, Θ, Λ, h, hΘ => by
    rw [preReach, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨Δ, hΔ, hΛ⟩
    · exact Relation.ReflTransGen.refl
    · have hΔ' := xAvoids_of_names hF hΘ (preSteps_names hΔ)
      exact Relation.ReflTransGen.head ⟨preSteps_sound hΔ, xResvd_of_xAvoids hsub hΔ'⟩
        (preReach_resvdRun hF hsub hΛ hΔ')

/-- **A phase the search enumerates carries §4.1's reservations** at its target and along its two
runs, which is the convention every measure lemma of §4.5 spends: the reserved names are in a set
the supply avoids, and the system the phase starts from is clear of it. -/
theorem xPhaseResvd_of_enum {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
    {F : Set (Sigma α)} (hF : FreshAvoids F) (hsub : xResvdSet R Z ⊆ F) {n m : Nat}
    {R₀ : RuleList S α} {Γ Θ Λ₁ Λ : XSystem S α} (hΓ : XAvoids F Γ)
    (hΘ : Θ ∈ mainSteps R₀ Γ) (hΛ₁ : Λ₁ ∈ preReach n Θ)
    (hΛ : Λ ∈ discardReach m Λ₁) : XPhaseResvd R Z Θ Λ₁ Λ where
  start := xResvd_of_xAvoids hsub (xAvoids_of_names hF hΓ (mainSteps_names hΘ))
  pre := preReach_resvdRun hF hsub hΛ₁ (xAvoids_of_names hF hΓ (mainSteps_names hΘ))
  disc := discardReach_resvdRun hsub hΛ
    (preReach_avoids hF hΛ₁ (xAvoids_of_names hF hΓ (mainSteps_names hΘ)))

end Runs

end Compute
