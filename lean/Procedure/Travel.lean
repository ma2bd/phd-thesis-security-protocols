import Procedure.Inclusion

/-!
# Definition 4.7's test pair travels along a derivation

`prop:syst_resolus`(2) is stated for a **standard** system: its `Σ'` carries the test as chapter 3
writes it — two constraints of maximal arity and the equality between what they deduce, which is
`sTest` — and its `Σ` carries it in the shape a derivation has left it in. Three shapes are
possible (Definition 4.7, `XStandard`), and the thesis' claim is that the first *travels* into the
third: `Constrain` solves the equality and `Coalesce` merges the two constraints, and no other rule
touches the test.

This file is that claim. What makes it provable is the clause the three shapes carry,
`XTestOnly`: **nothing but the listed items mentions the four names.** Every rule but `Constrain`
and `Coalesce` then leaves the test alone for a reason the clause supplies — a rule firing at the
test's constraint would have to read its value, and that value is a bare variable no other item
mentions — and the two that do touch it are the two the thesis names.

**Where this stands.** The calculus the clause needs is in: how a substitution of the values, and
one of the recipes, move an item's variables (`XItem.allVars_substFo_avoids`,
`XItem.allVars_substSo_avoids`), and the clause read both ways (`xTestOnly_of_items`,
`mem_of_mem_allVars_of_xTestOnly`). What is left is the ten rules, one at a time: eight leave the
test alone, `Constrain` carries form (a) to form (b) and `Coalesce` form (b) to form (c), and at a
**resolved** system only the third shape is left — form (a) carries an equality constraint, which
`XResolved.noEq` forbids, and form (b) two constraints on the same value, which `Coalesce` applies
to.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## An item's variables under the two substitutions

`XItem.allVars` is three sets — the values' variables, the recipes', and the ones the item
introduces — and each of the two substitutions moves exactly one of them. So the calculus is six
equalities, and each is a case analysis on the item.
-/

section AllVars

variable [DecidableEq (Sigma α)]

/-- Substituting the values leaves the recipes alone. -/
@[simp] theorem XItem.recipeVars_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.recipeVars (XItem.substFo μ it) = XItem.recipeVars it := by
  cases it <;> rfl

/-- **A variable of an item whose values have been substituted comes from one of the item's own**,
and `μ` reaches it only where it is a value's — the recipes and the introduced variables being
where a substitution of the values does not go. -/
theorem XItem.mem_allVars_substFo {μ : Subst S α α} {it : XItem S α ι} {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.substFo μ it)) :
    (∃ q ∈ XItem.valVars it, p ∈ (μ q.1 q.2).varFinset) ∨
      p ∈ XItem.recipeVars it ∨ p ∈ XItem.intro it := by
  rcases hp with (hp | hp) | hp
  · rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inl ⟨q, hq, hpq⟩
  · rw [XItem.recipeVars_substFo] at hp
    exact Or.inr (Or.inl hp)
  · rw [XItem.intro_substFo] at hp
    exact Or.inr (Or.inr hp)

/-- **And the same for a substitution of the recipes.** -/
theorem XItem.mem_allVars_substSo {ρ : Subst S α α} {it : XItem S α ι} {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.substSo ρ it)) :
    (∃ q ∈ XItem.recipeVars it, p ∈ (ρ q.1 q.2).varFinset) ∨
      p ∈ XItem.valVars it ∨ p ∈ XItem.intro it := by
  rcases hp with (hp | hp) | hp
  · rw [XItem.valVars_substSo] at hp
    exact Or.inr (Or.inl hp)
  · exact Or.inl (exists_recipeVars_substSo hp)
  · rw [XItem.intro_substSo] at hp
    exact Or.inr (Or.inr hp)

/-- **An item that avoids a set keeps avoiding it under a substitution of the values whose images
avoid it too.** -/
theorem XItem.allVars_substFo_avoids {μ : Subst S α α} {it : XItem S α ι} {V : Set (Sigma α)}
    (hit : ∀ p ∈ XItem.allVars it, p ∉ V)
    (hμ : ∀ q ∈ XItem.valVars it, ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ V) :
    ∀ p ∈ XItem.allVars (XItem.substFo μ it), p ∉ V := by
  intro p hp
  rcases XItem.mem_allVars_substFo hp with ⟨q, hq, hpq⟩ | hp' | hp'
  · exact hμ q hq p hpq
  · exact hit p (Or.inl (Or.inr hp'))
  · exact hit p (Or.inr hp')

/-- **And under a substitution of the recipes.** -/
theorem XItem.allVars_substSo_avoids {ρ : Subst S α α} {it : XItem S α ι} {V : Set (Sigma α)}
    (hit : ∀ p ∈ XItem.allVars it, p ∉ V)
    (hρ : ∀ q ∈ XItem.recipeVars it, ∀ p ∈ (ρ q.1 q.2).varFinset, p ∉ V) :
    ∀ p ∈ XItem.allVars (XItem.substSo ρ it), p ∉ V := by
  intro p hp
  rcases XItem.mem_allVars_substSo hp with ⟨q, hq, hpq⟩ | hp' | hp'
  · exact hρ q hq p hpq
  · exact hit p (Or.inl (Or.inl hp'))
  · exact hit p (Or.inr hp')

end AllVars

/-! ## The clause, read the two ways a rule needs it

`XTestOnly` is a `∀` over the items outside the listed ones, and a rule needs it read both ways: to
*establish* it at a target, item by item, and to *use* it at the source — an item that mentions one
of the four names is one of the listed ones, which is how a rule firing at the test's constraint is
ruled out.
-/

section Names

variable {τ : S.Srt} {X Y x y : α τ}

/-- The four names are named, so membership in them is four equations. -/
theorem mem_xTestVars_iff {p : Sigma α} :
    p ∈ xTestVars X Y x y ↔
      p = ⟨τ, X⟩ ∨ p = ⟨τ, Y⟩ ∨ p = ⟨τ, x⟩ ∨ p = ⟨τ, y⟩ := by
  simp only [xTestVars, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- **The four names do not care which pair is which.** -/
theorem xTestVars_swap : xTestVars Y X y x = xTestVars X Y x y := by
  ext p
  simp only [xTestVars, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end Names

section Clause

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ}

/-- **Establishing the clause**: each item of the system is listed, or avoids the four names. -/
theorem xTestOnly_of_items {Γ : XSystem S α ι} {L : List (XItem S α ι)}
    (h : ∀ it ∈ Γ, it ∈ L ∨ ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y) :
    XTestOnly X Y x y Γ L := by
  intro it hit hL p hp hpit
  exact (h it hit).elim (fun hc => absurd hc hL) fun hc => hc p hpit hp

/-- **Using it**: an item that mentions one of the four names is one of the listed ones. This is
what rules out a rule firing at the test — the rules read a constraint's value, and the only items
whose values mention `x` or `y` are the test's own. -/
theorem mem_of_mem_allVars_of_xTestOnly {Γ : XSystem S α ι} {L : List (XItem S α ι)}
    (h : XTestOnly X Y x y Γ L) {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ xTestVars X Y x y) (hpit : p ∈ XItem.allVars it) : it ∈ L := by
  by_contra hc
  exact h it hit hc p hp hpit

end Clause

/-! ## What the three shapes share

Each of the three shapes lists three items, and what the rules need of them is not *which* items
they are but what **kind**: a constraint, an equality constraint or a record, each with a bare
variable for its value. So the clause the rules read is one predicate — *every item that mentions
one of the four names has one of those shapes* — and each of the three forms gives it by inspecting
its own three items.

What that buys is the eight rules that leave the test alone. Each of them reads a constraint whose
value is an **application**, or an environment rule, or an equation of `Ψ`: none of those has a
test shape, so none of them mentions a name of the test, so the rule's substitution fixes the four
names and its images avoid them.
-/

section Shape

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ : XSystem S α ι}

/-- **The shape of an item the test may own**: a constraint, an equality constraint or a record,
with a bare variable for its value. -/
def XItem.IsTestShape : XItem S α ι → Prop
  | .ded (τ := υ) _ t => ∃ z : α υ, t = fun _ => Term.var z
  | .eq (τ := υ) u v =>
    (∃ z : α υ, u = fun _ => Term.var z) ∧ ∃ z : α υ, v = fun _ => Term.var z
  | .solFo (τ := υ) _ t => ∃ z : α υ, t = fun _ => Term.var z
  | .solSo (τ := υ) _ M => ∃ Z : α υ, M = Term.var Z
  | _ => False

/-- **And the clause the rules read**: an item mentioning one of the four names has that shape. -/
def XTestFresh (X Y x y : α τ) (Γ : XSystem S α ι) : Prop :=
  ∀ it ∈ Γ, (∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars it) ∨ XItem.IsTestShape it

/-- **Form (a) gives it**: the two constraints ask for bare variables and the equality constraint
compares two. -/
theorem XStdA.testFresh (h : XStdA X Y x y Γ) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.ded Y (fun _ : ι => Term.var y),
      XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]
  · refine Or.inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨y, rfl⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩]
  · exact Or.inl (h.2.2.2 it hit hL)

/-- **Form (b) gives it**: the two constraints ask for the same bare variable and the record keeps
it. -/
theorem XStdB.testFresh (h : XStdB X Y x y Γ) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.ded Y (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x)]
  · refine Or.inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨x, rfl⟩]
  · exact Or.inl (h.2.2.2 it hit hL)

/-- **And form (c)**: one constraint, and the two records. -/
theorem XStdC.testFresh (h : XStdC X Y x y Γ) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X)]
  · refine Or.inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨X, rfl⟩]
  · exact Or.inl (h.2.2.2 it hit hL)

/-- **So a standard system gives it.** -/
theorem XStandard.testFresh (h : XStandard X Y x y Γ) : XTestFresh X Y x y Γ := by
  rcases h with h | h | h | h
  · exact h.testFresh
  · exact h.testFresh
  · exact h.testFresh
  · intro it hit
    rcases h.testFresh it hit with hc | hc
    · exact Or.inl fun p hp => hc p (by rwa [xTestVars_swap])
    · exact Or.inr hc

end Shape

/-! ## The items that have no test shape

Five of the nine kinds of item never have one — a parameter, an environment rule, an equation of
`Ψ`, a normalisation condition and a disequality — and a constraint has one only when its value is a
bare variable. So an item of any of those kinds mentions no name of the test, which is what every
rule but `Constrain` and `Coalesce` reads.
-/

section NoShape

@[simp] theorem not_isTestShape_pub {υ : S.Srt} (w : α υ) :
    ¬ XItem.IsTestShape (XItem.pub w : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_know {υ : S.Srt} (M : Term S α υ) (t : Val S α ι υ) :
    ¬ XItem.IsTestShape (XItem.know M t : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_eqn {υ : S.Srt} (Zs : List (Sigma α)) (M N : Term S α υ) :
    ¬ XItem.IsTestShape (XItem.eqn Zs M N : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_norm {υ : S.Srt} (t : Val S α ι υ) :
    ¬ XItem.IsTestShape (XItem.norm t : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_neq {υ : S.Srt} (u v : Val S α ι υ) :
    ¬ XItem.IsTestShape (XItem.neq u v : XItem S α ι) := not_false

/-- **And a constraint whose value is an application has none** — which is what rules out `Imitate`,
`Project` and `Fail` firing at the test. -/
theorem not_isTestShape_ded_app [Nonempty ι] {υ : S.Srt} (Z : α υ) {f : S.Op}
    (hf : S.resSort f = υ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) :
    ¬ XItem.IsTestShape
      (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) := by
  rintro ⟨z, hz⟩
  exact absurd (congrFun hz (Classical.arbitrary ι)) (by simp)

end NoShape

section Avoids

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ : XSystem S α ι}

/-- **An item of the system with no test shape mentions no name of the test.** -/
theorem avoids_of_not_isTestShape (h : XTestFresh X Y x y Γ) {it : XItem S α ι} (hit : it ∈ Γ)
    (hsh : ¬ XItem.IsTestShape it) : ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars it :=
  (h it hit).resolve_right hsh

end Avoids

end Procedure
