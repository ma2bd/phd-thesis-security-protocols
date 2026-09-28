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

* `XMarked Γ` — the values of `Γ` mention only first-order variables, its recipes only second-order
  variables and parameters, its `pub` items bind parameters, its constraints second-order variables,
  and its equations bind second-order variables;
* `RcMarked rc` — the recipes touch second-order variables only (so the parameters keep themselves,
  which is `RcOk` for every marked system);
* `LvMarked lv` — the assignment sends a first-order variable to a value over first-order variables.

The payoff is the two theorems at the end: `rcOk_of_marked` and `frameFresh_of_marked`. The second
matters now that `Context-1` and `Context-2` put equations with bound variables into a system —
before them, `xBinders` was empty along every derivation and `frameFresh_nil` sufficed.

What this file does *not* do is show that the rules preserve `XMarked`; that is one of §4.3's
invariants, and belongs with the others.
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

/-- A marking of the unknowns: the thesis' three kinds, as a partition of `Sigma α`. -/
class VarMark (S : Signature) (α : S.Srt → Type) where
  /-- The kind of each unknown. -/
  kind : Sigma α → VKind

section Marked

variable [VarMark S α]

/-- A first-order variable. -/
def IsFo (p : Sigma α) : Prop := VarMark.kind p = VKind.fo

/-- A second-order variable. -/
def IsSo (p : Sigma α) : Prop := VarMark.kind p = VKind.so

/-- A parameter. -/
def IsPar (p : Sigma α) : Prop := VarMark.kind p = VKind.par

theorem not_isSo_of_isPar {p : Sigma α} (h : IsPar p) : ¬ IsSo p := by
  intro hc
  rw [IsPar] at h
  rw [IsSo] at hc
  rw [h] at hc
  exact absurd hc (by simp)

theorem not_isSo_of_isFo {p : Sigma α} (h : IsFo p) : ¬ IsSo p := by
  intro hc
  rw [IsFo] at h
  rw [IsSo] at hc
  rw [h] at hc
  exact absurd hc (by simp)

theorem not_isPar_of_isSo {p : Sigma α} (h : IsSo p) : ¬ IsPar p := fun hc =>
  not_isSo_of_isPar hc h

variable [DecidableEq (Sigma α)]

/-- **A system respects the marking.** This is §4.1's typing discipline, said once. -/
structure XMarked (Γ : XSystem S α ι) : Prop where
  /-- Its values mention first-order variables only. -/
  vals : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, IsFo p
  /-- Its recipes mention second-order variables and parameters only. -/
  recipes : ∀ it ∈ Γ, ∀ p ∈ XItem.recipeVars it, IsSo p ∨ IsPar p
  /-- What it publishes are parameters. -/
  pars : ∀ p ∈ xPars Γ, IsPar p
  /-- What its constraints ask for are second-order variables. -/
  deds : ∀ p ∈ xDed Γ, IsSo p
  /-- And what its equations bind are second-order variables. -/
  binders : ∀ Zs ∈ xBinders Γ, ∀ p ∈ Zs, IsSo p

/-- **An assignment of recipes respects the marking**: it touches second-order variables only. In
particular it leaves the parameters alone, which is the thesis' reading of `λ|_𝒴`. -/
def RcMarked (rc : Subst S α α) : Prop := ∀ p : Sigma α, ¬ IsSo p → rc p.1 p.2 = .var p.2

/-- **An assignment of values respects the marking**: a first-order variable gets a value over
first-order variables. -/
def LvMarked (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop :=
  ∀ p : Sigma α, IsFo p → ∀ q ∈ Val.vars (lv p.1 p.2), IsFo q

/-! ## What the marking buys -/

/-- **The parameters keep themselves** — `RcOk`, for every marked system. -/
theorem rcOk_of_marked {Γ : XSystem S α ι} {rc : Subst S α α} (hΓ : XMarked (ι := ι) Γ)
    (hrc : RcMarked rc) : RcOk rc Γ :=
  fun p hp => hrc p (not_isSo_of_isPar (hΓ.pars p hp))

/-- Instantiating a value over first-order variables keeps its variables first-order. -/
theorem isubst_isFo {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hlv : LvMarked lv) {τ : S.Srt}
    {t : Val S α ι τ} (ht : ∀ p ∈ Val.vars t, IsFo p) (i : ι) :
    ∀ p ∈ (Val.isubst lv t i).varFinset, IsFo p := by
  intro p hp
  rw [Val.isubst, Term.varFinset_subst] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
  refine hlv q (ht q (Set.mem_iUnion.mpr ⟨i, by simpa using hq⟩)) p ?_
  exact Set.mem_iUnion.mpr ⟨i, by simpa using hpq⟩

/-- **The bound variables of an equation are fresh for the frame** — `FrameFresh`, for every marked
system and marked assignment. They are second-order, so they are not parameters, and the values the
frame publishes mention first-order variables only. -/
theorem frameFresh_of_marked {Γ : XSystem S α ι} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Zs : List (Sigma α)} (hΓ : XMarked (ι := ι) Γ) (hlv : LvMarked lv)
    (hZs : ∀ p ∈ Zs, IsSo p) : FrameFresh Γ lv Zs where
  not_par := fun p hp hpar => not_isPar_of_isSo (hZs p hp) (hΓ.pars p hpar)
  not_val := by
    intro τ w t hmem i p hp hpZs
    refine not_isSo_of_isFo ?_ (hZs p hpZs)
    exact isubst_isFo hlv (hΓ.vals _ hmem) i p hp

end Marked

end Procedure
