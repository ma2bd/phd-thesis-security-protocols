import Procedure.Equations

/-!
# The three kinds of variable (§4.1's conventions)

The thesis has three kinds of unknown: **first-order variables**, which the values of a system
mention and which an assignment `λ` maps to values; **second-order variables**, which the recipes
mention and which `θ` and `λ` map to recipes; and **parameters** `w₁, w₂, …`, which are not
variables at all but *constants* naming the messages the frame has published. This encoding has one
kind, `Sigma α`, and pays for it in side conditions: that a parameter is not touched by the
assignment (`RcOk`), that the bound variables of an equation are neither parameters nor variables of
the frame's values (`FrameFresh`), and, in the rules, that the fresh variables they choose are of
the right kind.

A **marking** buys all of that at once. It is a function `Sigma α → VKind` — a partition, so the
disjointness the thesis gets from its typing discipline is here a matter of definition, nothing to
prove — together with the statements that a system and an assignment *respect* it:

* `XMarked mk Γ` — the values of `Γ` mention only first-order variables, its recipes only
  second-order variables and parameters, its `pub` items bind parameters, its constraints
  second-order variables, and its equations bind second-order variables;
* `RcMarked mk rc` — the recipes touch second-order variables only (so the parameters keep
  themselves, which is `RcOk` for every marked system);
* `LvMarked mk lv` — the assignment sends a first-order variable to a value over first-order
  variables.

The payoff is the two theorems at the end: `rcOk_of_marked` and `frameFresh_of_marked`. The second
matters now that `Context-1` and `Context-2` put equations with bound variables into a system —
before them, `xBinders` was empty along every derivation and `frameFresh_nil` sufficed.

What this file does *not* do is show that the rules preserve `XMarked`; that is one of §4.3's
invariants, and lives in `Procedure/MarkInv.lean` with the fresh-variable bookkeeping it needs.
-/

namespace Procedure

open Preliminaires Specification

/-- The kind of an unknown: a variable of the values, a variable of the recipes, or a parameter. -/
inductive VKind where
  | /-- A first-order variable: the values mention it, `λ` gives it a value. -/
    fo
  | /-- A second-order variable: the recipes mention it, `θ` and `λ` give it a recipe. -/
    so
  | /-- A parameter: a constant naming a published message. -/
    par
  deriving DecidableEq

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A marking of the unknowns: the thesis' three kinds, as a partition of `Sigma α`. It is data
rather than a class because the rules *extend* it: the fresh variables `Imitate` and the `Context`
rules invent are second-order ones the system had not seen, so the marking a system respects is the
marking of the one before it, extended at what the step chose. -/
abbrev Marking (S : Signature) (α : S.Srt → Type) : Type := Sigma α → VKind

section Marked

variable {mk : Marking S α}

/-- A first-order variable. -/
def IsFo (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.fo

/-- A second-order variable. -/
def IsSo (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.so

/-- A parameter. -/
def IsPar (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.par

theorem not_isSo_of_isPar {p : Sigma α} (h : IsPar mk p) : ¬ IsSo mk p := by
  intro hc
  rw [IsPar] at h
  rw [IsSo] at hc
  rw [h] at hc
  exact absurd hc (by simp)

theorem not_isSo_of_isFo {p : Sigma α} (h : IsFo mk p) : ¬ IsSo mk p := by
  intro hc
  rw [IsFo] at h
  rw [IsSo] at hc
  rw [h] at hc
  exact absurd hc (by simp)

theorem not_isPar_of_isSo {p : Sigma α} (h : IsSo mk p) : ¬ IsPar mk p := fun hc =>
  not_isSo_of_isPar hc h

variable [DecidableEq (Sigma α)]

/-- **A system respects the marking.** This is §4.1's typing discipline, said once. -/
structure XMarked (mk : Marking S α) (Γ : XSystem S α ι) : Prop where
  /-- Its values mention first-order variables only. -/
  vals : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, IsFo mk p
  /-- Its recipes mention second-order variables and parameters only. -/
  recipes : ∀ it ∈ Γ, ∀ p ∈ XItem.recipeVars it, IsSo mk p ∨ IsPar mk p
  /-- What it publishes are parameters. -/
  pars : ∀ p ∈ xPars Γ, IsPar mk p
  /-- What its constraints ask for are second-order variables. -/
  deds : ∀ p ∈ xDed Γ, IsSo mk p
  /-- And what its equations bind are second-order variables. -/
  binders : ∀ Zs ∈ xBinders Γ, ∀ p ∈ Zs, IsSo mk p

/-- **An assignment of recipes respects the marking**: it touches second-order variables only. In
particular it leaves the parameters alone, which is the thesis' reading of `λ|_𝒴`. -/
def RcMarked (mk : Marking S α) (rc : Subst S α α) : Prop :=
  ∀ p : Sigma α, ¬ IsSo mk p → rc p.1 p.2 = .var p.2

/-- **An assignment of values respects the marking**: a first-order variable gets a value over
first-order variables. -/
def LvMarked (mk : Marking S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop :=
  ∀ p : Sigma α, IsFo mk p → ∀ q ∈ Val.vars (lv p.1 p.2), IsFo mk q

/-! ## What the marking buys -/

/-- **The parameters keep themselves** — `RcOk`, for every marked system. -/
theorem rcOk_of_marked {Γ : XSystem S α ι} {rc : Subst S α α} (hΓ : XMarked (ι := ι) mk Γ)
    (hrc : RcMarked mk rc) : RcOk rc Γ :=
  fun p hp => hrc p (not_isSo_of_isPar (hΓ.pars p hp))

/-- Instantiating a value over first-order variables keeps its variables first-order. -/
theorem isubst_isFo {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hlv : LvMarked mk lv) {τ : S.Srt}
    {t : Val S α ι τ} (ht : ∀ p ∈ Val.vars t, IsFo mk p) (i : ι) :
    ∀ p ∈ (Val.isubst lv t i).varFinset, IsFo mk p := by
  intro p hp
  rw [Val.isubst, Term.varFinset_subst] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
  refine hlv q (ht q (Set.mem_iUnion.mpr ⟨i, by simpa using hq⟩)) p ?_
  exact Set.mem_iUnion.mpr ⟨i, by simpa using hpq⟩

/-- **The bound variables of an equation are fresh for the frame** — `FrameFresh`, for every marked
system and marked assignment. They are second-order, so they are not parameters, and the values the
frame publishes mention first-order variables only. -/
theorem frameFresh_of_marked {Γ : XSystem S α ι} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Zs : List (Sigma α)} (hΓ : XMarked (ι := ι) mk Γ) (hlv : LvMarked mk lv)
    (hZs : ∀ p ∈ Zs, IsSo mk p) : FrameFresh Γ lv Zs where
  not_par := fun p hp hpar => not_isPar_of_isSo (hZs p hp) (hΓ.pars p hpar)
  not_val := by
    intro τ w t hmem i p hp hpZs
    refine not_isSo_of_isFo ?_ (hZs p hpZs)
    exact isubst_isFo hlv (hΓ.vals _ hmem) i p hp

end Marked

end Procedure
