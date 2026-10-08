import Preliminaires.RuleRenaming
import Procedure.Context

/-!
# §4.1's renaming convention, discharged

`Preliminaires/RuleRenaming.lean` builds the set of **fresh rules issued from `R`**, which is what
§4.1.2's `Narrowing` and `Context` rules read, and shows it rewrites exactly as `R` does. What is
left is the "fresh" half of the convention: that such a rule may be taken with its variables
outside `var(Σ)`.

That is this file. A system mentions finitely many variables (`xVars_finite`, already in
`Procedure/Extended.lean`), so with infinitely many variables of each sort a finite set of them can
be renamed off any finite set — *together with the substitution that undoes the renaming*
(`exists_fresh_ren`). The renaming and its undoing are built in one induction, which is why
injectivity never has to be stated: what the rules need of a fresh variant is not that its
variables be distinct but that the old instance be recovered through it, and the induction carries
exactly that, the variable chosen at each step avoiding the images already used.

With it, §4.1's convention becomes a theorem about `renClosure R` instead of a hypothesis about
every system a derivation reaches — see `xRulesFresh_renClosure` in `Procedure/Progress.lean`.
-/

namespace Procedure

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {R : Rules S α}

/-! ## A substitution with one variable overridden -/

section Upd

variable [DecidableEq (Sigma α)]

/-- `σ` with its value at one variable replaced. `oneSubst` carries the sort transport, so nothing
here has to. -/
noncomputable def substUpd (σ : Subst S α α) {τ₀ : S.Srt} (y₀ : α τ₀) (M : Term S α τ₀) :
    Subst S α α := fun τ y =>
  if (⟨τ, y⟩ : Sigma α) = (⟨τ₀, y₀⟩ : Sigma α) then oneSubst y₀ M τ y else σ τ y

@[simp] theorem substUpd_self (σ : Subst S α α) {τ₀ : S.Srt} (y₀ : α τ₀) (M : Term S α τ₀) :
    substUpd σ y₀ M τ₀ y₀ = M := by
  simp [substUpd]

theorem substUpd_of_ne (σ : Subst S α α) {τ₀ : S.Srt} (y₀ : α τ₀) (M : Term S α τ₀) {τ : S.Srt}
    (y : α τ) (h : (⟨τ, y⟩ : Sigma α) ≠ (⟨τ₀, y₀⟩ : Sigma α)) : substUpd σ y₀ M τ y = σ τ y := by
  simp [substUpd, h]

/-- Overriding a renaming by a variable leaves a renaming. -/
theorem isRen_substUpd {ρ : Subst S α α} (h : IsRen ρ) {τ₀ : S.Srt} (y₀ c : α τ₀) :
    IsRen (substUpd ρ y₀ (Term.var c)) := by
  intro τ x
  by_cases hx : (⟨τ, x⟩ : Sigma α) = (⟨τ₀, y₀⟩ : Sigma α)
  · obtain ⟨rfl, hx2⟩ := Sigma.ext_iff.mp hx
    cases eq_of_heq hx2
    exact ⟨c, by simp⟩
  · obtain ⟨y, hy⟩ := h τ x
    exact ⟨y, by rw [substUpd_of_ne ρ y₀ (Term.var c) x hx, hy]⟩

end Upd

/-! ## A fresh renaming, with the substitution that undoes it -/

section Ren

variable [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]

/-- **A finite set of variables renamed off a finite set, and undone.** Every variable of `D` goes
to one outside `V`, and `σ` recovers `σ₀` through the renaming. -/
theorem exists_fresh_ren {V : Set (Sigma α)} (hV : V.Finite) (σ₀ : Subst S α α)
    (D : Finset (Sigma α)) :
    ∃ ρ σ : Subst S α α, IsRen ρ ∧ (∀ z ∈ D, ∀ p ∈ (ρ z.1 z.2).varFinset, p ∉ V) ∧
      (∀ z ∈ D, (ρ z.1 z.2).subst σ = σ₀ z.1 z.2) ∧
      ∀ (υ : S.Srt) (x y : α υ), (⟨υ, x⟩ : Sigma α) ∈ D → (⟨υ, y⟩ : Sigma α) ∈ D →
        ρ υ x = ρ υ y → x = y := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨Term.idSubst, Term.idSubst, isRen_idSubst, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ρ, σ, hren, hfr, hinv, hinj⟩ := ih
    obtain ⟨c, hc⟩ := exists_fresh_sigma
      (hV.union (Set.Finite.biUnion s.finite_toSet
        fun z _ => (ρ z.1 z.2).varFinset.finite_toSet)) a.1
    have hcV : (⟨a.1, c⟩ : Sigma α) ∉ V := fun h => hc (Or.inl h)
    have hcs : ∀ z ∈ s, (⟨a.1, c⟩ : Sigma α) ∉ (ρ z.1 z.2).varFinset := fun z hz h =>
      hc (Or.inr (Set.mem_biUnion hz h))
    -- `z ∈ s` is distinct from `a`, so neither override disturbs the earlier variables
    have hne : ∀ z ∈ s, (⟨z.1, z.2⟩ : Sigma α) ≠ (⟨a.1, a.2⟩ : Sigma α) := by
      intro z hz hc'
      have hzz : z = a := hc'
      exact ha (hzz ▸ hz)
    refine ⟨substUpd ρ a.2 (Term.var c), substUpd σ c (σ₀ a.1 a.2),
      isRen_substUpd hren a.2 c, ?_, ?_, ?_⟩
    · intro z hz p hp
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [substUpd_self] at hp
        simp only [Term.varFinset_var, Finset.mem_singleton] at hp
        exact hp ▸ hcV
      · rw [substUpd_of_ne ρ a.2 (Term.var c) z.2 (hne z hz')] at hp
        exact hfr z hz' p hp
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [substUpd_self, Term.subst_var, substUpd_self]
      · rw [substUpd_of_ne ρ a.2 (Term.var c) z.2 (hne z hz'),
          Term.subst_congr (θ := σ) fun p hp =>
            substUpd_of_ne σ c (σ₀ a.1 a.2) p.2 (fun hc' => hcs z hz' (hc' ▸ hp))]
        exact hinv z hz'
    · -- and the renaming is injective on the set: each variable's image is new
      intro υ x y hx hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rcases Finset.mem_insert.mp hy with hya | hy'
        · have hyx : y = x := by simpa using hya
          exact hyx.symm
        · rw [substUpd_self, substUpd_of_ne ρ x (Term.var c) y (fun hc' => ha (hc' ▸ hy'))] at hxy
          exact absurd (hxy ▸ (by simp : (⟨υ, c⟩ : Sigma α) ∈ (Term.var c).varFinset))
            (hcs ⟨υ, y⟩ hy')
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · rw [substUpd_self, substUpd_of_ne ρ y (Term.var c) x (fun hc' => ha (hc' ▸ hx'))] at hxy
          exact absurd (hxy.symm ▸ (by simp : (⟨υ, c⟩ : Sigma α) ∈ (Term.var c).varFinset))
            (hcs ⟨υ, x⟩ hx')
        · rw [substUpd_of_ne ρ a.2 (Term.var c) x (hne ⟨υ, x⟩ hx'),
            substUpd_of_ne ρ a.2 (Term.var c) y (hne ⟨υ, y⟩ hy')] at hxy
          exact hinj υ x y hx' hy' hxy

end Ren

/-! ## And the right-hand side's variables, from the subterm property -/

/-- §4.1.2 reads `var(r) ⊆ var(l)` off convergence; for a subterm-convergent system it is read off
the subterm property instead, a right-hand side being a proper subterm of the left or closed. -/
theorem rhsVars_of_subtermProperty [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]
    (hsub : SubtermProperty R) :
    ∀ p ∈ R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset := by
  intro q hq
  rcases hsub q hq with hps | ⟨hg, -⟩
  · exact fun p hp => varFinset_subset_of_isProperSubterm hps hp
  · rw [varFinset_eq_empty_of_isGround hg]
    simp

/-! ## §4.1's renaming convention -/

section Convention

variable [DecidableEq (Sigma α)] [Finite ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **§4.1's renaming convention**, read at the system reached: a rewrite rule of `R` may be taken
with its variables fresh for the system. -/
def XRulesFresh (R : Rules S α) (Γ : XSystem S α ι) : Prop :=
  ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α), (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
    ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
      l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
      ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α))

/-- **And it is a theorem of the fresh rules issued from `R`.** §4.1.2's `Narrowing` and `Context`
rules do not read a rule of `R`: each asks for a "règle fraîche issue de `R`", a renaming `lρ → rρ`
of a rule of `R` whose variables are fresh for the system. So the set the rules read is
`renClosure R`, and over *that* set the convention needs no hypothesis — the closure is closed
under renaming (`mem_renClosure_subst`), and a finite set of variables can be renamed off the
finitely many a system mentions, together with the substitution that recovers the old instance
(`exists_fresh_ren`).

Read against `R` itself the convention is not merely unproved but **false** as soon as `R` is
finite and has a rule with a variable: a derivation plants a renamed copy of that rule's variables
into the system it reaches, and from then on no rule of `R` is fresh for it. Finiteness is
therefore not a weakening of this hypothesis but incompatible with it — which is why the thesis
puts the renaming in the *rules* and asks finiteness only of §4.5 and §4.6.

The only condition left on `R` is `var(r) ⊆ var(l)`, which §4.1.2 reads off convergence; it comes
free from the subterm property below. -/
theorem xRulesFresh_renClosure
    (hrhs : ∀ p ∈ R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset)
    (Γ : XSystem S α ι) : XRulesFresh (renClosure R) Γ := by
  intro υ l₀ r₀ σ₀ hmem
  obtain ⟨ρ, σ, hren, hfresh, hinv, -⟩ := exists_fresh_ren (xVars_finite Γ) σ₀ l₀.varFinset
  have hmem' : (⟨υ, l₀.subst ρ, r₀.subst ρ⟩ : Rule S α) ∈ renClosure R :=
    mem_renClosure_subst hmem hren
  refine ⟨l₀.subst ρ, r₀.subst ρ, σ, hmem', ?_, ?_,
    rhsVars_renClosure hrhs ⟨υ, l₀.subst ρ, r₀.subst ρ⟩ hmem'⟩
  · rw [← Term.subst_comp]
    exact Term.subst_congr fun p hp => hinv p hp
  · intro p hp
    rw [Term.varFinset_subst] at hp
    obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp hp
    exact hfresh z hz p hpz

/-- The same for a subterm-convergent system, where `var(r) ⊆ var(l)` is read off the rules. -/
theorem xRulesFresh_renClosure_of_subtermProperty (hsub : SubtermProperty R)
    (Γ : XSystem S α ι) : XRulesFresh (renClosure R) Γ :=
  xRulesFresh_renClosure (rhsVars_of_subtermProperty hsub) Γ


/-- **And of the closure the thesis means.** `renClosureInj` is the one whose copies identify none
of a rule's variables, and the renaming `exists_fresh_ren` builds is of that kind: it mints one
fresh variable per variable of the left-hand side, each against the images already chosen, so the
images are pairwise distinct. The convention therefore holds over the injective closure too — which
is what makes an *enumerator*'s completeness statable, a step at a collapsed copy being an instance
of the step at an injective one rather than a renaming of it. -/
theorem xRulesFresh_renClosureInj
    (hrhs : ∀ p ∈ R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset)
    (Γ : XSystem S α ι) : XRulesFresh (renClosureInj R) Γ := by
  intro υ l₀ r₀ σ₀ hmem
  obtain ⟨ρ, σ, hren, hfresh, hinv, hinj⟩ := exists_fresh_ren (xVars_finite Γ) σ₀ l₀.varFinset
  have hmem' : (⟨υ, l₀.subst ρ, r₀.subst ρ⟩ : Rule S α) ∈ renClosureInj R :=
    mem_renClosureInj_subst hmem hren hinj
  refine ⟨l₀.subst ρ, r₀.subst ρ, σ, hmem', ?_, ?_,
    rhsVars_renClosureInj hrhs ⟨υ, l₀.subst ρ, r₀.subst ρ⟩ hmem'⟩
  · rw [← Term.subst_comp]
    exact Term.subst_congr fun p hp => hinv p hp
  · intro p hp
    rw [Term.varFinset_subst] at hp
    obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp hp
    exact hfresh z hz p hpz

/-- The same for a subterm-convergent system. -/
theorem xRulesFresh_renClosureInj_of_subtermProperty (hsub : SubtermProperty R)
    (Γ : XSystem S α ι) : XRulesFresh (renClosureInj R) Γ :=
  xRulesFresh_renClosureInj (rhsVars_of_subtermProperty hsub) Γ

end Convention

/-! ## Resolved over the closure

The one clause of `XResolved` that reads the rewrite system is the normalisation of the values the
system records, and the two closures rewrite alike. So a system resolved over the closure the rules
are drawn from is resolved over the rules themselves — which is what lets the search's test be run
on `R` while the derivation is read over `renClosureInj R`.
-/

section Resolved

variable [DecidableEq (Sigma α)]

/-- **Resolved over the closure is resolved over the rules.** -/
theorem XResolved.of_renClosureInj {E : Rules S α} {Γ : XSystem S α ι}
    (h : XResolved E (renClosureInj R) Γ) : XResolved E R Γ :=
  ⟨h.pre, h.noEq, h.neq, fun ht i => normal_renClosureInj_iff.mp (h.norm ht i)⟩

end Resolved

end Procedure
