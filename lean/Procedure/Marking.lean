import Procedure.Equations

/-!
# The kinds of variable (§4.1's conventions)

The thesis has three kinds of unknown: **first-order variables**, which the values of a system
mention and which an assignment `λ` maps to values; **second-order variables**, which the recipes
mention and which `θ` and `λ` map to recipes; and **parameters** `w₁, w₂, …`, which are not
variables at all but *constants* naming the messages the frame has published. This encoding has one
kind, `Sigma α`, and pays for it in side conditions: that a parameter is not touched by the
assignment (`RcOk`), that the bound variables of an equation are neither parameters nor variables of
the frame's values (`FrameFresh`), and, in the rules, that the fresh variables they choose are of
the right kind.

A **marking** buys all of that at once: a function `Sigma α → VKind` together with the statements
that a system and an assignment *respect* it.

There are four kinds, not three. The thesis' initial system carries constraints `Xᵏ ▷? xᵏ` over
*two* names, a second-order variable and the first-order variable it deduces; `ofItem` writes that
constraint with one name, `XItem.ded x (fun _ => .var x)`, since the second-order variable has no
other work to do. So the encoding uses that one variable on both sides — the values mention it and
the recipes may too, once a rule resolves another variable to it — and a partition into three kinds
cannot say so: `x` would have to be first-order, as a variable of its own constraint's value, and
second-order, as the variable the constraint asks for. `VKind.both` is that fourth case, and the
conditions below read the two *sides* rather than the kinds:

* `IsVal mk p` — `p` may appear in the values: it is first-order, or one of those shared names;
* `IsRcp mk p` — `p` may appear in the recipes: it is second-order, or one of them.

What an equation *binds* is asked to be second-order in the strict sense (`IsSo`), which the rules
give: those variables are invented fresh. That strictness is what `frameFresh_of_marked` needs.

* `XMarked mk Γ` — the values of `Γ` mention only value-side variables, its recipes only recipe-side
  variables and parameters, its `pub` items bind parameters, its constraints recipe-side variables,
  and its equations bind second-order ones;
* `RcMarked mk rc` — the recipes touch recipe-side variables only (so the parameters keep
  themselves, which is `RcOk` for every marked system);
* `LvMarked mk lv` — the assignment sends a value-side variable to a value over value-side
  variables.

The payoff is the two theorems at the end: `rcOk_of_marked` and `frameFresh_of_marked`. The second
matters now that `Context-1` and `Context-2` put equations with bound variables into a system —
before them, `xBinders` was empty along every derivation and `frameFresh_nil` sufficed.

What this file does *not* do is show that the rules preserve `XMarked`; that is one of §4.3's
invariants, and lives in `Procedure/MarkInv.lean` with the fresh-variable bookkeeping it needs, and
with the initial system's marking.
-/

namespace Procedure

open Preliminaires Specification

/-- The kind of an unknown: a variable of the values, a variable of the recipes, a parameter, or a
variable the encoding uses on both sides. -/
inductive VKind where
  | /-- A first-order variable: the values mention it, `λ` gives it a value. -/
    fo
  | /-- A second-order variable: the recipes mention it, `θ` and `λ` give it a recipe. -/
    so
  | /-- A parameter: a constant naming a published message. -/
    par
  | /-- An initial constraint's variable, the thesis' `Xᵏ` and `xᵏ` under one name: the values
    mention it, and so may the recipes. -/
    both
  deriving DecidableEq

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A marking of the unknowns: the kinds above, as a partition of `Sigma α`. It is data rather than
a class because the rules *extend* it: the fresh variables `Imitate` and the `Context` rules invent
are second-order ones the system had not seen, so the marking a system respects is the marking of
the one before it, extended at what the step chose. -/
abbrev Marking (S : Signature) (α : S.Srt → Type) : Type := Sigma α → VKind

section Marked

variable {mk : Marking S α}

/-- A first-order variable. -/
def IsFo (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.fo

/-- A second-order variable. -/
def IsSo (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.so

/-- A parameter. -/
def IsPar (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.par

/-- **A variable the values may mention**: first-order, or one of the shared names. -/
def IsVal (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.fo ∨ mk p = VKind.both

/-- **A variable the recipes may mention**: second-order, or one of the shared names. -/
def IsRcp (mk : Marking S α) (p : Sigma α) : Prop := mk p = VKind.so ∨ mk p = VKind.both

theorem isVal_of_isFo {p : Sigma α} (h : IsFo mk p) : IsVal mk p := Or.inl h

theorem isRcp_of_isSo {p : Sigma α} (h : IsSo mk p) : IsRcp mk p := Or.inl h

theorem not_isSo_of_isPar {p : Sigma α} (h : IsPar mk p) : ¬ IsSo mk p := by
  intro hc
  rw [IsPar] at h
  rw [IsSo] at hc
  rw [h] at hc
  exact absurd hc (by simp)

/-- A parameter is on neither side: the assignment leaves it alone. -/
theorem not_isRcp_of_isPar {p : Sigma α} (h : IsPar mk p) : ¬ IsRcp mk p := by
  intro hc
  rw [IsPar] at h
  rcases hc with hc | hc <;> rw [h] at hc <;> exact absurd hc (by simp)

theorem not_isVal_of_isPar {p : Sigma α} (h : IsPar mk p) : ¬ IsVal mk p := by
  intro hc
  rw [IsPar] at h
  rcases hc with hc | hc <;> rw [h] at hc <;> exact absurd hc (by simp)

/-- And a variable the values may mention is not second-order *in the strict sense* — which is what
the equations bind. -/
theorem not_isSo_of_isVal {p : Sigma α} (h : IsVal mk p) : ¬ IsSo mk p := by
  intro hc
  rw [IsSo] at hc
  rcases h with h | h <;> rw [hc] at h <;> exact absurd h (by simp)

theorem not_isPar_of_isSo {p : Sigma α} (h : IsSo mk p) : ¬ IsPar mk p := fun hc =>
  not_isSo_of_isPar hc h

variable [DecidableEq (Sigma α)]

/-- **A system respects the marking.** This is §4.1's typing discipline, said once. -/
structure XMarked (mk : Marking S α) (Γ : XSystem S α ι) : Prop where
  /-- Its values mention variables of the value side only. -/
  vals : ∀ it ∈ Γ, ∀ p ∈ XItem.valVars it, IsVal mk p
  /-- Its recipes mention variables of the recipe side and parameters only. -/
  recipes : ∀ it ∈ Γ, ∀ p ∈ XItem.recipeVars it, IsRcp mk p ∨ IsPar mk p
  /-- What it publishes are parameters. -/
  pars : ∀ p ∈ xPars Γ, IsPar mk p
  /-- What its constraints ask for are variables of the recipe side. -/
  deds : ∀ p ∈ xDed Γ, IsRcp mk p
  /-- And what its equations bind are second-order variables, in the strict sense: a rule invents
  them, so they are on the recipe side and on no other. -/
  binders : ∀ Zs ∈ xBinders Γ, ∀ p ∈ Zs, IsSo mk p

/-- **An assignment of recipes respects the marking**: it touches variables of the recipe side
only — the second-order ones and the initial constraints', for which a solution is exactly a recipe.
In particular it leaves the parameters alone, which is the thesis' reading of `λ|_𝒴`. -/
def RcMarked (mk : Marking S α) (rc : Subst S α α) : Prop :=
  ∀ p : Sigma α, ¬ IsRcp mk p → rc p.1 p.2 = .var p.2

/-- **An assignment of values respects the marking**: a variable of the value side gets a value over
variables of the value side. -/
def LvMarked (mk : Marking S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop :=
  ∀ p : Sigma α, IsVal mk p → ∀ q ∈ Val.vars (lv p.1 p.2), IsVal mk q

/-! ## What the marking buys -/

/-- **The parameters keep themselves** — `RcOk`, for every marked system. -/
theorem rcOk_of_marked {Γ : XSystem S α ι} {rc : Subst S α α} (hΓ : XMarked (ι := ι) mk Γ)
    (hrc : RcMarked mk rc) : RcOk rc Γ :=
  fun p hp => hrc p (not_isRcp_of_isPar (hΓ.pars p hp))

/-- Instantiating a value over the value side keeps its variables on the value side. -/
theorem isubst_isVal {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hlv : LvMarked mk lv) {τ : S.Srt}
    {t : Val S α ι τ} (ht : ∀ p ∈ Val.vars t, IsVal mk p) (i : ι) :
    ∀ p ∈ (Val.isubst lv t i).varFinset, IsVal mk p := by
  intro p hp
  rw [Val.isubst, Term.varFinset_subst] at hp
  obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
  refine hlv q (ht q (Set.mem_iUnion.mpr ⟨i, by simpa using hq⟩)) p ?_
  exact Set.mem_iUnion.mpr ⟨i, by simpa using hpq⟩

/-- **The bound variables of an equation are fresh for the frame** — `FrameFresh`, for every marked
system and marked assignment. They are second-order in the strict sense, so they are not parameters
and they are not on the value side, while the values the frame publishes are. -/
theorem frameFresh_of_marked {Γ : XSystem S α ι} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {Zs : List (Sigma α)} (hΓ : XMarked (ι := ι) mk Γ) (hlv : LvMarked mk lv)
    (hZs : ∀ p ∈ Zs, IsSo mk p) : FrameFresh Γ lv Zs where
  not_par := fun p hp hpar => not_isPar_of_isSo (hZs p hp) (hΓ.pars p hpar)
  not_val := by
    intro τ w t hmem i p hp hpZs
    refine not_isSo_of_isVal ?_ (hZs p hpZs)
    exact isubst_isVal hlv (hΓ.vals _ hmem) i p hp

end Marked

end Procedure
