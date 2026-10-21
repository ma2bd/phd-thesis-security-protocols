import Procedure.Main

/-!
# Ψ, and who reads it

`Ψ` is the system's record of **recipe equations**: the `eqn` items that `Relate`, `Discard` and the
two `Context` rules write. Item 4 of `PLAN-CH4.md`'s simplification plan proposes refactoring the
tool around a writer for them, with two implementations — one accumulating the equations, one
testing each against a reference system as it is produced. A third is worth having and is the
cheapest of all: a **sink** that forgets them.

What makes a sink sound is that the question being decided does not read `Ψ`, and **satisfiability
does not**. Two facts, both already in the development:

* `XItemOk` on an `.eqn` item is `True` — an equation asks *nothing* of an assignment; and
* `xSatisfiable_iff` discharges `def:solutions_sce`(vi) — the `XLinked` conjunct, the one condition
  of a
  *solution* that reads `Ψ` through `XEqv` — by taking the solution to be the assignment's own
  recipes, the equations then relating them by reflexivity.

So this file records the consequence as a theorem: an equation may be dropped from a system, or put
back, without changing whether the system is satisfiable. A sink is sound exactly when
satisfiability is the question, and unsound the moment a *solution* is wanted — which is why `Ψ`
cannot simply be deleted from the procedure.

**Why this is more than a writer.** A log one can only write to does not let the algorithm skip the
work of producing what it writes, and that work is not nothing: `Context-1`'s equation is
`ctx·rcp ⋈ ctx·rcp'`, two substitutions into the decomposition's context, and the `eqn` items it
leaves behind make every later system longer — so every subsumption test and every comparison along
the search carries them. A structure that lets the algorithm *ask whether anyone is listening*, or
that takes what is written as a thunk, lets both costs go when the answer is satisfiability. The
theorems below are what say that dropping them is sound; the measurement of what it saves belongs
with the tool.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **An equation publishes no parameter.** -/
@[simp] theorem xPars_eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
    xPars ([XItem.eqn Zs M N] : XSystem S α ι) = ∅ := by
  simp [xPars, XItem.par]

section Facts

variable {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And offers no environment rule.** -/
@[simp] theorem xFacts_eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
    xFacts rc lv ([XItem.eqn Zs M N] : XSystem S α ι) = ∅ := by
  simp [xFacts, XItem.fact]

/-- **`RcOk` does not see an equation**, reading only the parameters. -/
theorem rcOk_eqn_iff {Γ₁ Γ₂ : XSystem S α ι} (Zs : List (Sigma α)) {τ : S.Srt}
    (M N : Term S α τ) :
    RcOk rc (Γ₁ ++ XItem.eqn Zs M N :: Γ₂) ↔ RcOk rc (Γ₁ ++ Γ₂) := by
  constructor <;> intro h p hp <;> exact h p (by
    simp only [xPars, List.map_append, List.map_cons, XItem.par, Set.mem_ofPred_eq,
      List.mem_append, List.mem_cons] at hp ⊢
    tauto)

end Facts

section Sat

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **An assignment does not see an equation either.** Both directions are already available:
dropping it is `XSatBy.erase_middle`, which asks exactly that the block publish no parameter and
offer no rule, and putting it back is `XSatBy.insert_one`, whose condition on the item is `True`
for an `eqn`. -/
theorem xSatBy_eqn_iff {Γ₁ Γ₂ : XSystem S α ι} (Zs : List (Sigma α)) {τ : S.Srt}
    (M N : Term S α τ) :
    XSatBy E R weak rc lv (Γ₁ ++ XItem.eqn Zs M N :: Γ₂)
      ↔ XSatBy E R weak rc lv (Γ₁ ++ Γ₂) := by
  constructor
  · intro h
    exact XSatBy.erase_middle (Δ := [XItem.eqn Zs M N]) (by simp) (by simp) (by simpa using h)
  · intro h
    exact XSatBy.insert_one trivial h

/-- **Satisfiability is blind to `Ψ`.** An equation may be dropped from a system or put back without
changing whether the system is satisfiable — so a writer that *forgets* the equations is sound when
satisfiability is the question. It is unsound the moment a solution is wanted:
`def:solutions_sce`(vi) reads `Ψ` through `XEqv`, and only `xSatisfiable_iff`'s reflexive choice of
solution makes that conjunct free. -/
theorem xSatisfiable_eqn_iff {Y : Set (Sigma α)} {Γ₁ Γ₂ : XSystem S α ι}
    (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
    XSatisfiable E R Y (Γ₁ ++ XItem.eqn Zs M N :: Γ₂) ↔ XSatisfiable E R Y (Γ₁ ++ Γ₂) := by
  rw [xSatisfiable_iff, xSatisfiable_iff]
  constructor
  · rintro ⟨rc, lv, hrc, hsat⟩
    exact ⟨rc, lv, (rcOk_eqn_iff Zs M N).mp hrc, (xSatBy_eqn_iff Zs M N).mp hsat⟩
  · rintro ⟨rc, lv, hrc, hsat⟩
    exact ⟨rc, lv, (rcOk_eqn_iff Zs M N).mpr hrc, (xSatBy_eqn_iff Zs M N).mpr hsat⟩

end Sat

end Procedure
