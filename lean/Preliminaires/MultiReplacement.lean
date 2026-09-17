import Preliminaires.JointFree

/-!
# Proposition 2.5: simultaneous replacements modulo `E`

The thesis' general replacement `ρ = {S₁ ↦_E S₁', …, Sₙ ↦_E Sₙ'}` applies several
elementary replacements at once, under a side condition ensuring that at most one of them
can apply to a given term. Proposition 2.5 says that if all their head symbols are free,
then `=_E` survives the replacement, "par la même démonstration" as (1) ⇒ (2) of
Theorem-definition 2.2.

As the review noted, that proof needs a single generating set avoiding *all* the head
symbols at once, which freeness of each symbol separately does not provide;
`freeSynAny_of_forall_freeSem` supplies it.

The non-ambiguity side condition is taken semantically (no two of the replacements match
the same term), which is what the thesis' syntactic condition is for.
-/

namespace Preliminaires

open Relation

variable {S : Signature} {α : S.Srt → Type} {E : Rules S α}

/-- A replacement modulo `E`: elementary replacements, no two matching the same term. -/
structure Repl (E : Rules S α) where
  /-- The elementary replacements. -/
  elems : Set (ElemRepl S α)
  /-- At most one of them applies to any given term. -/
  unambiguous : ∀ ρ₁ ∈ elems, ∀ ρ₂ ∈ elems, ∀ (τ : S.Srt) (t : Term S α τ),
    ρ₁.Matches E t → ρ₂.Matches E t → ρ₁ = ρ₂

/-- The head symbols used by a replacement. -/
def Repl.Heads (P : Repl E) : S.Op → Prop := fun g => ∃ ρ ∈ P.elems, ρ.head = g

/-- Applying a replacement modulo `E`, outermost first. -/
inductive MultiReplaces (E : Rules S α) (P : Repl E) :
    ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Prop
  | /-- A variable is untouched. -/
    var {τ : S.Srt} (x : α τ) : MultiReplaces E P (.var x) (.var x)
  | /-- A term matched by one of the replacements is replaced. -/
    hit {τ : S.Srt} {t : Term S α τ} (ρ : ElemRepl S α) (hρ : ρ ∈ P.elems)
      (hτ : S.resSort ρ.head = τ) (hm : ρ.Matches E t) :
      MultiReplaces E P t (hτ ▸ ρ.target)
  | /-- Otherwise, descend into the arguments. -/
    miss {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
      {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} :
      (∀ ρ ∈ P.elems, ¬ ρ.Matches E (.app f hf ts)) →
      (∀ i, MultiReplaces E P (ts i) (us i)) →
      MultiReplaces E P (.app f hf ts) (.app f hf us)

namespace MultiReplaces

variable {P : Repl E}

theorem var_inv {τ : S.Srt} {x : α τ} {u : Term S α τ}
    (h : MultiReplaces E P (.var x) u) : u = .var x := by
  cases h with
  | var => rfl
  | hit ρ hρ hτ hm => exact absurd hm ElemRepl.not_matches_var

theorem app_inv {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {u : Term S α τ}
    (h : MultiReplaces E P (.app f hf ts) u) :
    (∃ ρ ∈ P.elems, ∃ hτ : S.resSort ρ.head = τ,
        ρ.Matches E (.app f hf ts) ∧ u = hτ ▸ ρ.target) ∨
      ((∀ ρ ∈ P.elems, ¬ ρ.Matches E (.app f hf ts)) ∧
        ∃ us, u = .app f hf us ∧ ∀ i, MultiReplaces E P (ts i) (us i)) := by
  cases h with
  | hit ρ hρ hτ hm => exact Or.inl ⟨ρ, hρ, hτ, hm, rfl⟩
  | miss hnm hall => exact Or.inr ⟨hnm, _, rfl, hall⟩

/-- **Non-ambiguity**: the result of applying a replacement is unique. -/
theorem unique {τ : S.Srt} {t u v : Term S α τ} (h₁ : MultiReplaces E P t u)
    (h₂ : MultiReplaces E P t v) : u = v := by
  induction t with
  | var x => rw [h₁.var_inv, h₂.var_inv]
  | app f hf ts ih =>
    rcases h₁.app_inv with ⟨ρ₁, hρ₁, hτ₁, hm₁, rfl⟩ | ⟨hnm, us₁, rfl, hall₁⟩ <;>
      rcases h₂.app_inv with ⟨ρ₂, hρ₂, hτ₂, hm₂, rfl⟩ | ⟨hnm', us₂, rfl, hall₂⟩
    · have : ρ₁ = ρ₂ := P.unambiguous ρ₁ hρ₁ ρ₂ hρ₂ _ _ hm₁ hm₂
      subst this
      rfl
    · exact absurd hm₁ (hnm' ρ₁ hρ₁)
    · exact absurd hm₂ (hnm ρ₂ hρ₂)
    · exact congrArg _ (funext fun i => ih i (hall₁ i) (hall₂ i))

/-- Every term has a replacement. -/
theorem total (P : Repl E) {τ : S.Srt} (t : Term S α τ) :
    ∃ u, MultiReplaces E P t u := by
  classical
  induction t with
  | var x => exact ⟨_, .var x⟩
  | app f hf ts ih =>
    by_cases hm : ∃ ρ ∈ P.elems, ρ.Matches E (.app f hf ts)
    · obtain ⟨ρ, hρ, hmatch⟩ := hm
      exact ⟨_, .hit ρ hρ hmatch.choose hmatch⟩
    · exact ⟨_, .miss (fun ρ hρ hc => hm ⟨ρ, hρ, hc⟩) fun i => (ih i).choose_spec⟩

/-- A replacement passes through a term containing none of its head symbols. -/
theorem subst_of_not_occurs {τ : S.Srt} {l : Term S α τ}
    (hl : ¬ OccursAny P.Heads l) {σ σ' : Subst S α α}
    (hσ : ∀ υ (x : α υ), MultiReplaces E P (σ υ x) (σ' υ x)) :
    MultiReplaces E P (l.subst σ) (l.subst σ') := by
  induction l with
  | var x => exact hσ _ x
  | app f hf ts ih =>
    refine MultiReplaces.miss (fun ρ hρ hm => ?_)
      fun i => ih i fun hc => hl (occursAny_app_iff.mpr (Or.inr ⟨i, hc⟩))
    -- a match would mean the head symbol of `ρ` occurs in `l`
    obtain ⟨hτ, ws, hws, _⟩ := hm
    injection hws with _ h2 _
    exact hl (occursAny_app_iff.mpr (Or.inl ⟨ρ, hρ, h2.symm⟩))

end MultiReplaces

/-- One rewrite step survives a replacement whose head symbols avoid the rules. -/
theorem conv_of_step_multiReplaces {E₀ : Rules S α} {P : Repl E}
    (hsound : ∀ p ∈ E₀, Conv E p.lhs p.rhs)
    (hfree : ∀ p ∈ E₀, ¬ OccursAny P.Heads p.lhs ∧ ¬ OccursAny P.Heads p.rhs)
    {τ : S.Srt} {a b : Term S α τ} (hab : Step E₀ a b) :
    ∀ u v : Term S α τ, MultiReplaces E P a u → MultiReplaces E P b v → Conv E u v := by
  induction hab with
  | @rule υ l r σ hlr =>
    intro u v hu hv
    obtain ⟨hl, hr⟩ := hfree ⟨υ, l, r⟩ hlr
    have hσ : ∀ ν (x : α ν),
        MultiReplaces E P (σ ν x) ((MultiReplaces.total P (σ ν x)).choose) :=
      fun ν x => (MultiReplaces.total P (σ ν x)).choose_spec
    have hu' := MultiReplaces.subst_of_not_occurs hl hσ
    have hv' := MultiReplaces.subst_of_not_occurs hr hσ
    rw [hu.unique hu', hv.unique hv']
    exact conv_subst (hsound _ hlr) _
  | @congr υ f hf ts us i hstep hj ih =>
    intro u v hu hv
    have hconv : ∀ j, Conv E (ts j) (us j) := by
      intro j
      by_cases hji : j = i
      · subst hji; exact conv_of_step_sound hsound hstep
      · rw [hj j hji]; exact Relation.EqvGen.refl _
    rcases hu.app_inv with ⟨ρ₁, hρ₁, hτ₁, hm₁, rfl⟩ | ⟨hnm, us₁, rfl, hall₁⟩
    · -- the left-hand side is matched, hence so is the right-hand side, by the same rule
      rcases hv.app_inv with ⟨ρ₂, hρ₂, hτ₂, hm₂, rfl⟩ | ⟨hnm', _, _, _⟩
      · have : ρ₁ = ρ₂ := by
          refine P.unambiguous ρ₁ hρ₁ ρ₂ hρ₂ _ (.app f hf us) ?_ hm₂
          exact ElemRepl.matches_congr hconv hm₁
        subst this
        exact Relation.EqvGen.refl _
      · exact absurd (ElemRepl.matches_congr hconv hm₁) (hnm' ρ₁ hρ₁)
    · rcases hv.app_inv with ⟨ρ₂, hρ₂, hτ₂, hm₂, rfl⟩ | ⟨_, us₂, rfl, hall₂⟩
      · exact absurd
          (ElemRepl.matches_congr (fun j => Relation.EqvGen.symm _ _ (hconv j)) hm₂)
          (hnm ρ₂ hρ₂)
      · refine conv_congr fun j => ?_
        by_cases hji : j = i
        · subst hji; exact ih _ _ (hall₁ j) (hall₂ j)
        · have hjj : ts j = us j := hj j hji
          have h2 : MultiReplaces E P (ts j) (us₂ j) := by rw [hjj]; exact hall₂ j
          rw [MultiReplaces.unique (hall₁ j) h2]
          exact Relation.EqvGen.refl _

section Main

variable [DecidableEq (Sigma α)] [∀ τ, Infinite (α τ)]

omit [DecidableEq (Sigma α)] in
/-- **Proposition 2.5.** A replacement modulo `E` all of whose head symbols are free
preserves `E`-equality. -/
theorem conv_multiReplaces {P : Repl E} (hfree : ∀ g, P.Heads g → FreeSem E g)
    {τ : S.Srt} {s t u v : Term S α τ} (hst : Conv E s t)
    (hsu : MultiReplaces E P s u) (htv : MultiReplaces E P t v) : Conv E u v := by
  classical
  obtain ⟨E₀, hsound, hfree₀, hgen⟩ :=
    freeSynAny_of_forall_freeSem (P := P.Heads) hfree
  suffices H : ∀ (υ : S.Srt) (a b : Term S α υ), Conv E₀ a b → ∀ u v : Term S α υ,
      MultiReplaces E P a u → MultiReplaces E P b v → Conv E u v from
    H τ s t (hgen τ s t hst) u v hsu htv
  intro υ a b hab
  induction hab with
  | rel x y hxy => exact conv_of_step_multiReplaces hsound hfree₀ hxy
  | refl x =>
    intro u v hu hv
    rw [MultiReplaces.unique hu hv]
    exact Relation.EqvGen.refl _
  | symm x y _ ih =>
    intro u v hu hv
    exact Relation.EqvGen.symm _ _ (ih v u hv hu)
  | trans x y z _ _ ih1 ih2 =>
    intro u v hu hv
    obtain ⟨w, hw⟩ := MultiReplaces.total P y
    exact Relation.EqvGen.trans _ _ _ (ih1 u w hu hw) (ih2 w v hw hv)

end Main

end Preliminaires
