import Procedure.Inclusion
import Procedure.TermPrinc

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

**Where this stands.** The calculus the clause needs is in, and with it the first of the ten
rules: `XStandard.imitate`. What the pattern comes to is four facts per rule — the item it fires at
has no test shape, so the name it resolves is none of the four; what it mints is fresh for the
system, so none of them either; hence its substitution fixes them and its images avoid them; and the
three listed items survive, not being the item it fired at. Then one of the six travelling lemmas
closes each shape.

`Project` is in too, and with it the pattern for a rule with **two** substitutions and appended
records: the travelling lemmas compose, the recipes first and the values at the whole target, and
what the unifier needs is that its support and the variables of its images stay inside the two terms
it unified — the constraint's value and the environment rule's, neither of which mentions a name of
the test (`rule_avoids`).

`Coalesce` is in, and it is the rule that does the work. The **dichotomy** says when it touches the
test at all (`XStdFrame.coalesce_cases` — either neither constraint mentions a name of the test, or
the value does and then both are items the shape lists, there being no middle case because a listed
item mentions nothing but the four names); the branch where it does not is proved at the frame
(`XStdFrame.coalesce_away`); and the branch where it does is form (b)'s, form (a)'s two constraints
asking for different variables and a form (c) reading having only one constraint to read. There
(`xStdC_of_coalesce`, `XStdB.coalesce`) the two merged items are identified with the test's own and
what the rule leaves is form (c) at whichever name came first — the two readings finding 145 asks
for. `XStandard.coalesce` puts the seven readings together.

**That branch needs two hypotheses the other rules do not.** That the merged constraint has no
**second copy**, or the target would carry one outside the new list and the clause would fail —
which is well-formedness, read as `XSysWF.not_mem_intro_of_ne_pos`: a well-formed system introduces
a variable at one position only. And that `x ≠ y`, without which form (a)'s two constraints could be
the two the rule reads. Both are things every caller has.

`Relate` is in too, and it is the easiest: the rule substitutes nothing, so the listed items are
where they were, and the three it appends mention only what the environment rule it fires at
mentions and the name it mints, which is fresh for the system and so none of the four.

`Discard` is in too, and it is the one rule that needs a fact about **derivations** rather than
about shapes: the equation it writes carries a recipe the rule *found*, and what keeps that recipe
clear of the test is `XDed.exists_fact_of_mem_varFinset` — a variable of a recipe names a fact the
derivation uses, and that fact's value is part of what is derived. A recipe reaching for the test's
constraint would therefore drag that constraint's value into the value of the rule being retired,
and that rule mentions none of the four names.

So the only rule left is **`Constrain`**, carrying form (a) to form (b), and it waits on
finding 146's correction to the forms — `Fail` having no target and so nothing to prove.

**`Constrain` waits on a correction to the forms** (finding 146): the rule appends a normalisation
condition on the value it keeps, so what it leaves at the test is form (b)'s three items *and*
`norm (var x)`, which mentions `x` and which form (b) does not list — so the clause fails and
form (b) as written is unreachable. The forms have to list it. That costs nothing here, the rules
being proved at the **frame**, which does not look at which items a reading lists; it costs
something in the witness `prop:syst_resolus`(2) builds, which moves `λ` at the test's first-order
variables and must then keep the condition true. The mgu, by the way, is *not* a further source of
readings: §4.1's convention on the unifier (`hμvars`) keeps its images inside the two terms
unified, so it sends both `x` and `y` to one of them — the two readings finding 145 added.

**`Discard` is not as easy as it looks.** It substitutes nothing either, but the equation it writes
carries a recipe `N` the rule *found*, legal at the position of the rule it retires; its variables
are parameters and constraint names of the prefix, which may include the test's own. What rules that
out is that `N` derives the value of the rule being retired, and that value mentions no name of the
test — so a derivation through the test's constraint would put `x` in it. That is an argument about
what `XDed` evaluates to, not bookkeeping, and it is the one place in this file where the clause
needs the semantics rather than the shapes. At a **resolved** system only the third
shape is then possible — form (a) carries an equality constraint, which `XResolved.noEq` forbids,
and form (b) two constraints on the same value, which `Coalesce` applies to.

**And `XStandard` has been widened** (finding 145): working out the `Coalesce` case showed that the
disjunction was not closed under the rules — it admitted two of the four readings of form (c) and
not the two a derivation reaches, because `Constrain` orients its own unifier and `Coalesce` keeps
whichever constraint comes first. It now reads form (b) at both orientations and form (c) at all
four, and the **frame** is what makes that cost nothing: a reading is a choice of three items, and
no rule looks at which choice it is, so each rule is proved once and the seven disjuncts are seven
lines.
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

/-- **The four names do not care which pair is which**: any inversion of the two pairs, together or
apart, is the same set of four. -/
theorem xTestVars_swap : xTestVars Y X y x = xTestVars X Y x y := by
  ext p
  simp only [xTestVars, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem xTestVars_swapSo : xTestVars Y X x y = xTestVars X Y x y := by
  ext p
  simp only [xTestVars, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

theorem xTestVars_swapFo : xTestVars X Y y x = xTestVars X Y x y := by
  ext p
  simp only [xTestVars, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end Names

section Clause

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ}

/-- **Establishing the clause**: each item of the system is listed, spent, or avoids the four
names. -/
theorem xTestOnly_of_items {Γ : XSystem S α ι} {L : List (XItem S α ι)}
    (h : ∀ it ∈ Γ, it ∈ L ∨ XItem.IsTestSpent it ∨
      ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y) :
    XTestOnly X Y x y Γ L := by
  intro it hit hL hsp p hp hpit
  rcases h it hit with hc | hc | hc
  exacts [absurd hc hL, absurd hc hsp, hc p hpit hp]

/-- **Using it**: an item that mentions one of the four names is one of the listed ones, or one
`Constrain` spent. This is what rules out a rule firing at the test — the rules read a constraint's
value, and the only items whose values mention `x` or `y` are the test's own. -/
theorem mem_of_mem_allVars_of_xTestOnly {Γ : XSystem S α ι} {L : List (XItem S α ι)}
    (h : XTestOnly X Y x y Γ L) {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ xTestVars X Y x y) (hpit : p ∈ XItem.allVars it) :
    it ∈ L ∨ XItem.IsTestSpent it := by
  by_contra hc
  exact h it hit (fun hd => hc (Or.inl hd)) (fun hd => hc (Or.inr hd)) p hp hpit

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
names and its images avoid them. It also settles, for free, that the three listed items are not the
item the rule fired at: they have a test shape and it has none (`ne_of_isTestShape`).
-/

section Shape

/-- **The shape of an item the test may own**: a constraint, an equality constraint, a record or a
normalisation condition, with a bare variable for its value.

The normalisation condition is there because `Constrain` leaves one on the variable it keeps
(finding 146), so forms (b) and (c) list it and the frame has to admit it. -/
def XItem.IsTestShape : XItem S α ι → Prop
  | .ded (τ := υ) _ t => ∃ z : α υ, t = fun _ => Term.var z
  | .eq (τ := υ) u v =>
    (∃ z : α υ, u = fun _ => Term.var z) ∧ ∃ z : α υ, v = fun _ => Term.var z
  | .solFo (τ := υ) _ t => ∃ z : α υ, t = fun _ => Term.var z
  | .solSo (τ := υ) _ M => ∃ Z : α υ, M = Term.var Z
  | .norm (τ := υ) t => ∃ z : α υ, t = fun _ => Term.var z
  | _ => False

/-- **An item `Constrain` spends has a test shape**, which is why nothing resting on `XTestFresh`
sees the tolerance finding 147 asks for. -/
theorem XItem.IsTestShape.of_isTestSpent {it : XItem S α ι} (h : XItem.IsTestSpent it) :
    XItem.IsTestShape it := by
  cases it with
  | eq u v =>
    obtain ⟨z, rfl, rfl⟩ := h
    exact ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩
  | norm t => exact h
  | _ => exact h.elim

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ : XSystem S α ι}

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
  · by_cases hsp : XItem.IsTestSpent it
    · exact Or.inr (XItem.IsTestShape.of_isTestSpent hsp)
    · exact Or.inl (h.2.2.2 it hit hL hsp)

/-- **Form (b) gives it**: the two constraints ask for the same bare variable and the record keeps
it. -/
theorem XStdB.testFresh (h : XStdB X Y x y Γ) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.ded Y (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)]
  · refine Or.inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨x, rfl⟩, ⟨x, rfl⟩]
  · by_cases hsp : XItem.IsTestSpent it
    · exact Or.inr (XItem.IsTestShape.of_isTestSpent hsp)
    · exact Or.inl (h.2.2.2.2 it hit hL hsp)

/-- **And form (c)**: one constraint, and the two records. -/
theorem XStdC.testFresh (h : XStdC X Y x y Γ) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)]
  · refine Or.inr ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨X, rfl⟩, ⟨x, rfl⟩]
  · by_cases hsp : XItem.IsTestSpent it
    · exact Or.inr (XItem.IsTestShape.of_isTestSpent hsp)
    · exact Or.inl (h.2.2.2.2 it hit hL hsp)

end Shape

/-! ## The items that have no test shape

Four of the nine kinds of item never have one — a parameter, an environment rule, an equation of
`Ψ` and a disequality — and a constraint, a record or a normalisation condition has one only when
the value or recipe it carries is a bare variable. So an item of any of those four kinds mentions
no name of the test, which is what every rule but `Constrain` and `Coalesce` reads.
-/

section NoShape

/-- **And a substitution of the recipes leaves it alone**, a spent item carrying no recipe. -/
theorem XItem.substSo_eq_self_of_isTestSpent {ρ : Subst S α α} {it : XItem S α ι}
    (h : XItem.IsTestSpent it) : XItem.substSo ρ it = it := by
  cases it with
  | eq u v => rfl
  | norm t => rfl
  | _ => exact h.elim

@[simp] theorem not_isTestShape_pub {υ : S.Srt} (w : α υ) :
    ¬ XItem.IsTestShape (XItem.pub w : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_know {υ : S.Srt} (M : Term S α υ) (t : Val S α ι υ) :
    ¬ XItem.IsTestShape (XItem.know M t : XItem S α ι) := not_false

@[simp] theorem not_isTestShape_eqn {υ : S.Srt} (Zs : List (Sigma α)) (M N : Term S α υ) :
    ¬ XItem.IsTestShape (XItem.eqn Zs M N : XItem S α ι) := not_false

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

/-! ## The clause travels

A rule's target is the source substituted, with items added. So the clause travels for one reason,
read off the calculus above: an item of the target is either new — and then it avoids the four names
because what it is built from does — or the image of an item of the source, and then it is listed if
its original was and avoids the names if its original did, the substitution's images avoiding them
wherever its argument does.

Stating it this way keeps the ten rules apart from the bookkeeping: each rule has to say which items
of its target are new, that it fixes the listed ones, and that its substitution does not reach the
four names. Nothing else.
-/

section Travels

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ Δ : XSystem S α ι}
  {L : List (XItem S α ι)}

/-- **A spent item stays spent, or stops mentioning the four names.** It is about one variable: a
substitution of the values that fixes the four names leaves it as it is when that variable is one
of them, and sends it to an item built from the substitution's image when it is not — and those
images avoid the four names. -/
theorem isTestSpent_or_avoids_substFo {μ : Subst S α α} {it : XItem S α ι}
    (hfixv : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2)
    (hμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y)
    (hsp : XItem.IsTestSpent it) :
    XItem.IsTestSpent (XItem.substFo μ it) ∨
      ∀ p ∈ XItem.allVars (XItem.substFo μ it), p ∉ xTestVars X Y x y := by
  have key : ∀ (υ : S.Srt) (z : α υ),
      (∃ w : α υ, Val.isubst (diag μ) (fun _ : ι => Term.var z) = fun _ => Term.var w) ∨
        ∀ p ∈ Val.vars (Val.isubst (diag μ) (fun _ : ι => Term.var z) : Val S α ι υ),
          p ∉ xTestVars X Y x y := by
    intro υ z
    by_cases hz : (⟨υ, z⟩ : Sigma α) ∈ xTestVars X Y x y
    · refine Or.inl ⟨z, funext fun i => ?_⟩
      rw [isubst_diag_apply, Term.subst_var, hfixv _ hz]
    · refine Or.inr fun p hp hpt => ?_
      obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact hμ ⟨υ, z⟩ hz p (Finset.mem_coe.mp hpi) hpt
  cases it with
  | @eq υ u v =>
    obtain ⟨z, rfl, rfl⟩ := hsp
    rcases key υ z with ⟨w, hw⟩ | hav
    · exact Or.inl ⟨w, hw, hw⟩
    · refine Or.inr fun p hp hpt => ?_
      rcases hp with (hp | hp) | hp
      · rcases hp with hp | hp
        exacts [hav p hp hpt, hav p hp hpt]
      · exact absurd hp (by simp [XItem.substFo, XItem.recipeVars])
      · exact absurd hp (by simp [XItem.substFo, XItem.intro, XItem.bound])
  | @norm υ t =>
    obtain ⟨z, rfl⟩ := hsp
    rcases key υ z with ⟨w, hw⟩ | hav
    · exact Or.inl ⟨w, hw⟩
    · refine Or.inr fun p hp hpt => ?_
      rcases hp with (hp | hp) | hp
      · exact hav p hp hpt
      · exact absurd hp (by simp [XItem.substFo, XItem.recipeVars])
      · exact absurd hp (by simp [XItem.substFo, XItem.intro, XItem.bound])
  | _ => exact hsp.elim

/-- **The clause travels along a substitution of the recipes.** -/
theorem xTestOnly_substSo {ρ : Subst S α α} (h : XTestOnly X Y x y Γ L)
    (hitems : ∀ it ∈ Δ, (∃ jt ∈ Γ, it = XItem.substSo ρ jt) ∨ XItem.IsTestSpent it ∨
      ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y)
    (hfix : ∀ jt ∈ L, XItem.substSo ρ jt = jt)
    (hρ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (ρ q.1 q.2).varFinset, p ∉ xTestVars X Y x y) :
    XTestOnly X Y x y Δ L := by
  refine xTestOnly_of_items fun it hit => ?_
  rcases hitems it hit with ⟨jt, hjt, rfl⟩ | hsp | hav
  · by_cases hjL : jt ∈ L
    · exact Or.inl ((hfix jt hjL).symm ▸ hjL)
    by_cases hjsp : XItem.IsTestSpent jt
    · -- a spent item carries no recipe, so the substitution leaves it as it is
      exact Or.inr (Or.inl (by rw [XItem.substSo_eq_self_of_isTestSpent hjsp]; exact hjsp))
    · refine Or.inr (Or.inr (XItem.allVars_substSo_avoids
        (fun p hp hc => h jt hjt hjL hjsp p hc hp)
        fun q hq p hp => hρ q (fun hc => h jt hjt hjL hjsp q hc (Or.inl (Or.inr hq))) p hp))
  · exact Or.inr (Or.inl hsp)
  · exact Or.inr (Or.inr hav)

/-- **And along a substitution of the values.** -/
theorem xTestOnly_substFo {μ : Subst S α α} (h : XTestOnly X Y x y Γ L)
    (hitems : ∀ it ∈ Δ, (∃ jt ∈ Γ, it = XItem.substFo μ jt) ∨ XItem.IsTestSpent it ∨
      ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y)
    (hfix : ∀ jt ∈ L, XItem.substFo μ jt = jt)
    (hfixv : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2)
    (hμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y) :
    XTestOnly X Y x y Δ L := by
  refine xTestOnly_of_items fun it hit => ?_
  rcases hitems it hit with ⟨jt, hjt, rfl⟩ | hsp | hav
  · by_cases hjL : jt ∈ L
    · exact Or.inl ((hfix jt hjL).symm ▸ hjL)
    by_cases hjsp : XItem.IsTestSpent jt
    · -- a spent item is about one variable: either the substitution fixes it, and the item is
      -- spent still, or it does not, and then the image mentions no name of the test
      exact Or.inr (isTestSpent_or_avoids_substFo hfixv hμ hjsp)
    · refine Or.inr (Or.inr (XItem.allVars_substFo_avoids
        (fun p hp hc => h jt hjt hjL hjsp p hc hp)
        fun q hq p hp => hμ q (fun hc => h jt hjt hjL hjsp q hc (Or.inl (Or.inl hq))) p hp))
  · exact Or.inr (Or.inl hsp)
  · exact Or.inr (Or.inr hav)

end Travels

/-! ## The four names are the system's own

A rule that invents a variable asks it to be fresh for `var(Σ)`, and that is how the four names are
kept out of what a rule mints: each of them is a variable of the system, in each of the three
shapes. (`X` and `Y` as names a constraint or a record introduces, `x` and `y` in a value or as the
name a record resolves.)
-/

section Mem

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ : XSystem S α ι}

/-- A name a constraint introduces is a variable of the system. -/
theorem mem_xVars_of_dedName {υ : S.Srt} {Z : α υ} {t : Val S α ι υ}
    (hit : (XItem.ded Z t : XItem S α ι) ∈ Γ) : (⟨υ, Z⟩ : Sigma α) ∈ xVars Γ :=
  mem_xVars_of_mem_allVars hit (Or.inr rfl)

/-- A name a first-order record resolves is one. -/
theorem mem_xVars_of_solFoName {υ : S.Srt} {z : α υ} {t : Val S α ι υ}
    (hit : (XItem.solFo z t : XItem S α ι) ∈ Γ) : (⟨υ, z⟩ : Sigma α) ∈ xVars Γ :=
  mem_xVars_of_mem_allVars hit (Or.inr rfl)

/-- And a name a second-order record resolves. -/
theorem mem_xVars_of_solSoName {υ : S.Srt} {Z : α υ} {M : Term S α υ}
    (hit : (XItem.solSo Z M : XItem S α ι) ∈ Γ) : (⟨υ, Z⟩ : Sigma α) ∈ xVars Γ :=
  mem_xVars_of_mem_allVars hit (Or.inr rfl)

/-- **Form (a)'s four names are variables of the system.** -/
theorem XStdA.mem_xVars [Nonempty ι] (h : XStdA X Y x y Γ) :
    ∀ p ∈ xTestVars X Y x y, p ∈ xVars Γ := by
  intro p hp
  rcases mem_xTestVars_iff.mp hp with rfl | rfl | rfl | rfl
  · exact mem_xVars_of_dedName h.1
  · exact mem_xVars_of_dedName h.2.1
  · exact mem_xVars_of_ded h.1
  · exact mem_xVars_of_ded h.2.1

/-- **Form (b)'s are.** -/
theorem XStdB.mem_xVars [Nonempty ι] (h : XStdB X Y x y Γ) :
    ∀ p ∈ xTestVars X Y x y, p ∈ xVars Γ := by
  intro p hp
  rcases mem_xTestVars_iff.mp hp with rfl | rfl | rfl | rfl
  · exact mem_xVars_of_dedName h.1
  · exact mem_xVars_of_dedName h.2.1
  · exact mem_xVars_of_ded h.1
  · exact mem_xVars_of_solFoName h.2.2.1

/-- **And form (c)'s.** -/
theorem XStdC.mem_xVars [Nonempty ι] (h : XStdC X Y x y Γ) :
    ∀ p ∈ xTestVars X Y x y, p ∈ xVars Γ := by
  intro p hp
  rcases mem_xTestVars_iff.mp hp with rfl | rfl | rfl | rfl
  · exact mem_xVars_of_dedName h.1
  · exact mem_xVars_of_solSoName h.2.2.1
  · exact mem_xVars_of_ded h.1
  · exact mem_xVars_of_solFoName h.2.1

end Mem

/-! ## The three shapes under a substitution that fixes the four names

The items the three shapes list are `ded`, `eq`, `solFo` and `solSo`, and a substitution of the
recipes touches only the last while one of the values touches only the first three. So a
substitution that **fixes the four names** leaves all six items where they were, which is the whole
of what the eight rules that do not touch the test have to check.
-/

section Fixed

variable {τ : S.Srt} {X x y z : α τ}

@[simp] theorem XItem.substSo_ded (ρ : Subst S α α) {υ : S.Srt} (Z : α υ) (t : Val S α ι υ) :
    XItem.substSo ρ (XItem.ded Z t) = XItem.ded Z t := rfl

@[simp] theorem XItem.substSo_eq (ρ : Subst S α α) {υ : S.Srt} (u v : Val S α ι υ) :
    XItem.substSo ρ (XItem.eq u v) = XItem.eq u v := rfl

@[simp] theorem XItem.substSo_solFo (ρ : Subst S α α) {υ : S.Srt} (w : α υ) (t : Val S α ι υ) :
    XItem.substSo ρ (XItem.solFo w t) = XItem.solFo w t := rfl

@[simp] theorem XItem.substSo_norm (ρ : Subst S α α) {υ : S.Srt} (t : Val S α ι υ) :
    XItem.substSo ρ (XItem.norm t : XItem S α ι) = XItem.norm t := rfl

@[simp] theorem XItem.substFo_solSo (μ : Subst S α α) {υ : S.Srt} (Z : α υ) (M : Term S α υ) :
    XItem.substFo μ (XItem.solSo Z M : XItem S α ι) = XItem.solSo Z M := rfl

/-- A record of the second order is fixed by a substitution of the recipes fixing its own name. -/
theorem XItem.substSo_solSo_var {ρ : Subst S α α} (hfix : ρ τ X = Term.var X) (Z : α τ) :
    XItem.substSo ρ (XItem.solSo Z (Term.var X) : XItem S α ι)
      = XItem.solSo Z (Term.var X) := by
  rw [XItem.substSo, Term.subst_var, hfix]

/-- A bare variable the substitution fixes is a value the substitution fixes. -/
theorem isubst_diag_var_of_fix {μ : Subst S α α} (hfix : μ τ z = Term.var z) :
    Val.isubst (diag μ) (fun _ : ι => Term.var z) = fun _ : ι => Term.var z := by
  funext i
  rw [isubst_diag_apply, Term.subst_var, hfix]

/-- **A constraint or a normalisation condition on a bare variable reads the substitution at that
variable** — which is what `Constrain` needs, the one rule whose substitution does *not* fix the
test's variables. -/
theorem XItem.substFo_ded_apply (μ : Subst S α α) {υ : S.Srt} (Z z : α υ) :
    XItem.substFo μ (XItem.ded Z (fun _ : ι => Term.var z))
      = XItem.ded Z (fun _ : ι => μ υ z) := rfl

theorem XItem.substFo_eq_apply (μ : Subst S α α) {υ : S.Srt} (z w : α υ) :
    XItem.substFo μ (XItem.eq (fun _ : ι => Term.var z) (fun _ : ι => Term.var w))
      = XItem.eq (fun _ : ι => μ υ z) (fun _ : ι => μ υ w) := rfl

theorem XItem.substFo_norm_apply (μ : Subst S α α) {υ : S.Srt} (z : α υ) :
    XItem.substFo μ (XItem.norm (fun _ : ι => Term.var z) : XItem S α ι)
      = XItem.norm (fun _ : ι => μ υ z) := rfl

/-- **A spent item stays spent under a substitution of the values that renames** — which is what
`Constrain` applies when it fires at the test, its mgu sending the two variables to one of them. -/
theorem isTestSpent_substFo_of_var {μ : Subst S α α} {it : XItem S α ι}
    (hvar : ∀ (υ : S.Srt) (q : α υ), ∃ w : α υ, μ υ q = Term.var w)
    (h : XItem.IsTestSpent it) : XItem.IsTestSpent (XItem.substFo μ it) := by
  cases it with
  | @eq υ u v =>
    obtain ⟨z, rfl, rfl⟩ := h
    obtain ⟨w, hw⟩ := hvar υ z
    rw [XItem.substFo_eq_apply, hw]
    exact ⟨w, rfl, rfl⟩
  | @norm υ t =>
    obtain ⟨z, rfl⟩ := h
    obtain ⟨w, hw⟩ := hvar υ z
    rw [XItem.substFo_norm_apply, hw]
    exact ⟨w, rfl⟩
  | _ => exact h.elim

/-- And a constraint, an equality constraint or a first-order record is fixed by a substitution of
the values fixing the variables it asks for. -/
theorem XItem.substFo_ded_var {μ : Subst S α α} (hfix : μ τ z = Term.var z) (Z : α τ) :
    XItem.substFo μ (XItem.ded Z (fun _ : ι => Term.var z))
      = XItem.ded Z fun _ => Term.var z := by
  simp only [XItem.substFo, isubst_diag_var_of_fix hfix]

theorem XItem.substFo_eq_var {μ : Subst S α α} (hx : μ τ x = Term.var x)
    (hy : μ τ y = Term.var y) :
    XItem.substFo μ (XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y))
      = XItem.eq (fun _ => Term.var x) fun _ => Term.var y := by
  simp only [XItem.substFo, isubst_diag_var_of_fix hx, isubst_diag_var_of_fix hy]

theorem XItem.substFo_solFo_var {μ : Subst S α α} (hfix : μ τ z = Term.var z) (w : α τ) :
    XItem.substFo μ (XItem.solFo w (fun _ : ι => Term.var z))
      = XItem.solFo w fun _ => Term.var z := by
  simp only [XItem.substFo, isubst_diag_var_of_fix hfix]

end Fixed

/-! ## The frame a shape carries

The three shapes differ only in **which** three items they list, and the rules do not care: what
every one of them reads is that the three items are the system's, that nothing else mentions the
four names, that each listed item has a test shape, that each mentions *nothing but* the four names,
and that between them they mention all four. That bundle is the frame, and it is what travels.

Stating it this way is what makes the per-rule proofs form-independent — one proof instead of one
per reading — and it is also why finding 145's widening of `XStandard` costs nothing: a reading is
a choice of the three items, and the frame does not look at which choice it is.
-/

section Frame

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ Δ : XSystem S α ι}
  {L : List (XItem S α ι)}

/-- **The frame a shape of the test carries.** -/
structure XStdFrame (X Y x y : α τ) (Γ : XSystem S α ι) (L : List (XItem S α ι)) : Prop where
  /-- The listed items are the system's. -/
  mem : ∀ it ∈ L, it ∈ Γ
  /-- Nothing else mentions the four names. -/
  only : XTestOnly X Y x y Γ L
  /-- Each listed item is one the test may own. -/
  shape : ∀ it ∈ L, XItem.IsTestShape it
  /-- And mentions nothing but the four names. -/
  names : ∀ it ∈ L, ∀ p ∈ XItem.allVars it, p ∈ xTestVars X Y x y
  /-- Between them they mention all four. -/
  covers : ∀ p ∈ xTestVars X Y x y, ∃ it ∈ L, p ∈ XItem.allVars it

/-- **A frame does not notice an inversion of the two pairs**, the four names being the same set. -/
theorem XStdFrame.congr {X' Y' x' y' : α τ}
    (hperm : xTestVars X' Y' x' y' = xTestVars X Y x y) (h : XStdFrame X Y x y Γ L) :
    XStdFrame X' Y' x' y' Γ L where
  mem := h.mem
  only := fun it hit hL hsp p hp => h.only it hit hL hsp p (hperm ▸ hp)
  names := fun it hit p hp => hperm.symm ▸ h.names it hit p hp
  shape := h.shape
  covers := fun p hp => h.covers p (hperm ▸ hp)

/-- **A frame gives the clause the rules read.** -/
theorem XStdFrame.testFresh (h : XStdFrame X Y x y Γ L) : XTestFresh X Y x y Γ := by
  intro it hit
  by_cases hL : it ∈ L
  · exact Or.inr (h.shape it hL)
  by_cases hsp : XItem.IsTestSpent it
  · exact Or.inr (XItem.IsTestShape.of_isTestSpent hsp)
  · exact Or.inl (h.only it hit hL hsp)

/-- **An item of the system that mentions one of the four names has a test shape.** -/
theorem XStdFrame.isTestShape_of_mem_allVars (h : XStdFrame X Y x y Γ L) {it : XItem S α ι}
    (hit : it ∈ Γ) {p : Sigma α} (hp : p ∈ xTestVars X Y x y)
    (hpit : p ∈ XItem.allVars it) : XItem.IsTestShape it :=
  (h.testFresh it hit).resolve_left fun hav => hav p hp hpit

/-- **An item of the system is listed, spent, or mentions no name of the test** — the clause read
as the three-way choice every rule's `xTestOnly_of_items` wants. -/
theorem XStdFrame.cases_item (h : XStdFrame X Y x y Γ L) {it : XItem S α ι} (hit : it ∈ Γ) :
    it ∈ L ∨ XItem.IsTestSpent it ∨ ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y := by
  by_cases hL : it ∈ L
  · exact Or.inl hL
  by_cases hsp : XItem.IsTestSpent it
  · exact Or.inr (Or.inl hsp)
  · exact Or.inr (Or.inr fun p hp hpt => h.only it hit hL hsp p hpt hp)

/-- **And the four names are the system's own.** -/
theorem XStdFrame.mem_xVars (h : XStdFrame X Y x y Γ L) :
    ∀ p ∈ xTestVars X Y x y, p ∈ xVars Γ := by
  intro p hp
  obtain ⟨it, hit, hpit⟩ := h.covers p hp
  exact mem_xVars_of_mem_allVars (h.mem it hit) hpit

/-! ### A substitution that fixes the four names fixes the listed items

The frame is what makes this one line: an item mentioning nothing but the four names has its recipes
and its values among them, so `XItem.substSo_eq_self_of_fix` and `XItem.substFo_eq_self` apply.
-/

/-- **A substitution of the recipes fixing the four names fixes every item a frame lists.** -/
theorem XStdFrame.fix_substSo (h : XStdFrame X Y x y Γ L) {ρ : Subst S α α}
    (hfix : ∀ p ∈ xTestVars X Y x y, ρ p.1 p.2 = Term.var p.2) :
    ∀ it ∈ L, XItem.substSo ρ it = it :=
  fun it hit => XItem.substSo_eq_self_of_fix fun p hp =>
    hfix p (h.names it hit p (Or.inl (Or.inr hp)))

/-- **And one of the values.** -/
theorem XStdFrame.fix_substFo (h : XStdFrame X Y x y Γ L) {μ : Subst S α α}
    (hfix : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2) :
    ∀ it ∈ L, XItem.substFo μ it = it :=
  fun it hit => XItem.substFo_eq_self fun p hp =>
    hfix p (h.names it hit p (Or.inl (Or.inl hp)))

/-! ### And the frame travels -/

/-- **The frame travels along a substitution of the recipes.** -/
theorem XStdFrame.substSo (h : XStdFrame X Y x y Γ L) {ρ : Subst S α α}
    (hfix : ∀ p ∈ xTestVars X Y x y, ρ p.1 p.2 = Term.var p.2)
    (hρ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (ρ q.1 q.2).varFinset, p ∉ xTestVars X Y x y)
    (hitems : ∀ it ∈ Δ, (∃ jt ∈ Γ, it = XItem.substSo ρ jt) ∨ XItem.IsTestSpent it ∨
      ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y)
    (hmem : ∀ it ∈ L, it ∈ Δ) : XStdFrame X Y x y Δ L where
  mem := hmem
  only := xTestOnly_substSo h.only hitems (h.fix_substSo hfix) hρ
  shape := h.shape
  names := h.names
  covers := h.covers

/-- **And along a substitution of the values.** -/
theorem XStdFrame.substFo (h : XStdFrame X Y x y Γ L) {μ : Subst S α α}
    (hfix : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2)
    (hμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y)
    (hitems : ∀ it ∈ Δ, (∃ jt ∈ Γ, it = XItem.substFo μ jt) ∨ XItem.IsTestSpent it ∨
      ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y)
    (hmem : ∀ it ∈ L, it ∈ Δ) : XStdFrame X Y x y Δ L where
  mem := hmem
  only := xTestOnly_substFo h.only hitems (h.fix_substFo hfix) hfix hμ
  shape := h.shape
  names := h.names
  covers := h.covers

end Frame

/-! ## Each shape is a frame

The bridge: each of the three shapes gives the frame at its own three items, and conversely a frame
at those items is the shape. So a rule proved at the frame is proved at every reading of every
shape, which is what finding 145's widening needs.
-/

section Bridge

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {Γ : XSystem S α ι}

/-- A constraint on a bare variable mentions its two names and nothing else. -/
theorem allVars_ded_var {υ : S.Srt} (Z z : α υ) {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.ded Z (fun _ : ι => Term.var z) : XItem S α ι)) :
    p = (⟨υ, Z⟩ : Sigma α) ∨ p = ⟨υ, z⟩ := by
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    exact Or.inr (by simpa using hpi)
  · exact absurd hp (by simp [XItem.recipeVars])
  · exact Or.inl (Option.some.inj hp).symm

/-- An equality constraint between two bare variables mentions those two. -/
theorem allVars_eq_var {υ : S.Srt} (z w : α υ) {p : Sigma α}
    (hp : p ∈ XItem.allVars
      (XItem.eq (fun _ : ι => Term.var z) (fun _ : ι => Term.var w) : XItem S α ι)) :
    p = (⟨υ, z⟩ : Sigma α) ∨ p = ⟨υ, w⟩ := by
  rcases hp with (hp | hp) | hp
  · rcases hp with hp | hp
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact Or.inl (by simpa using hpi)
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact Or.inr (by simpa using hpi)
  · exact absurd hp (by simp [XItem.recipeVars])
  · exact absurd hp (by simp)

/-- A first-order record of a bare variable mentions its two names. -/
theorem allVars_solFo_var {υ : S.Srt} (z w : α υ) {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.solFo z (fun _ : ι => Term.var w) : XItem S α ι)) :
    p = (⟨υ, z⟩ : Sigma α) ∨ p = ⟨υ, w⟩ := by
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    exact Or.inr (by simpa using hpi)
  · exact absurd hp (by simp [XItem.recipeVars])
  · exact Or.inl (Option.some.inj hp).symm

/-- And a second-order record of a bare variable. -/
theorem allVars_solSo_var {υ : S.Srt} (Z W : α υ) {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.solSo Z (Term.var W) : XItem S α ι)) :
    p = (⟨υ, Z⟩ : Sigma α) ∨ p = ⟨υ, W⟩ := by
  rcases hp with (hp | hp) | hp
  · exact absurd hp (by simp [XItem.valVars])
  · exact Or.inr (by simpa [XItem.recipeVars] using hp)
  · exact Or.inl (Option.some.inj hp).symm

/-- A normalisation condition on a bare variable mentions that variable. -/
theorem allVars_norm_var {υ : S.Srt} (z : α υ) {p : Sigma α}
    (hp : p ∈ XItem.allVars (XItem.norm (fun _ : ι => Term.var z) : XItem S α ι)) :
    p = (⟨υ, z⟩ : Sigma α) := by
  rcases hp with (hp | hp) | hp
  · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    simpa using hpi
  · exact absurd hp (by simp [XItem.recipeVars])
  · exact absurd hp (by simp [XItem.intro, XItem.bound])

/-- The name a constraint, a record or a second-order record introduces is one it mentions. -/
theorem mem_allVars_bound {it : XItem S α ι} {p : Sigma α} (hp : XItem.bound it = some p) :
    p ∈ XItem.allVars it := Or.inr (by
  cases it <;> simp_all [XItem.intro, XItem.bound])

/-- And the bare variable a constraint or a record asks for. -/
theorem mem_allVars_val [Nonempty ι] {υ : S.Srt} {it : XItem S α ι} {z : α υ}
    (hz : (⟨υ, z⟩ : Sigma α) ∈ XItem.valVars it) : (⟨υ, z⟩ : Sigma α) ∈ XItem.allVars it :=
  Or.inl (Or.inl hz)

/-- **Form (a) is the frame at its three items.** -/
theorem XStdA.frame [Nonempty ι] (h : XStdA X Y x y Γ) :
    XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.ded Y (fun _ : ι => Term.var y),
      XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)] where
  mem := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1]
  only := h.2.2.2
  shape := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨y, rfl⟩, ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩]
  names := by
    intro it hit p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rw [mem_xTestVars_iff]
    rcases hit with rfl | rfl | rfl
    · rcases allVars_ded_var X x hp with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
    · rcases allVars_ded_var Y y hp with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))]
    · rcases allVars_eq_var x y hp with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl))]
  covers := by
    intro p hp
    rw [mem_xTestVars_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.ded Y (fun _ : ι => Term.var y), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp,
        mem_allVars_val (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩)⟩
    · exact ⟨XItem.ded Y (fun _ : ι => Term.var y), by simp,
        mem_allVars_val (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩)⟩

/-- And conversely. -/
theorem XStdA.of_frame (h : XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
    XItem.ded Y (fun _ : ι => Term.var y),
    XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]) : XStdA X Y x y Γ :=
  ⟨h.mem _ (by simp), h.mem _ (by simp), h.mem _ (by simp), h.only⟩

/-- **Form (b) is the frame at its four items.** -/
theorem XStdB.frame [Nonempty ι] (h : XStdB X Y x y Γ) :
    XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.ded Y (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)] where
  mem := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  only := h.2.2.2.2
  shape := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨x, rfl⟩, ⟨x, rfl⟩]
  names := by
    intro it hit p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rw [mem_xTestVars_iff]
    rcases hit with rfl | rfl | rfl | rfl
    · rcases allVars_ded_var X x hp with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
    · rcases allVars_ded_var Y x hp with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
    · rcases allVars_solFo_var y x hp with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))]
    · exact Or.inr (Or.inr (Or.inl (allVars_norm_var x hp)))
  covers := by
    intro p hp
    rw [mem_xTestVars_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.ded Y (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp,
        mem_allVars_val (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩)⟩
    · exact ⟨XItem.solFo y (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩

/-- And conversely. -/
theorem XStdB.of_frame (h : XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
    XItem.ded Y (fun _ : ι => Term.var x),
    XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)]) :
    XStdB X Y x y Γ :=
  ⟨h.mem _ (by simp), h.mem _ (by simp), h.mem _ (by simp), h.mem _ (by simp), h.only⟩

/-- **Form (c) is the frame at its four items.** -/
theorem XStdC.frame [Nonempty ι] (h : XStdC X Y x y Γ) :
    XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
      XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
      XItem.norm (fun _ : ι => Term.var x)] where
  mem := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
  only := h.2.2.2.2
  shape := by
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl
    exacts [⟨x, rfl⟩, ⟨x, rfl⟩, ⟨X, rfl⟩, ⟨x, rfl⟩]
  names := by
    intro it hit p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rw [mem_xTestVars_iff]
    rcases hit with rfl | rfl | rfl | rfl
    · rcases allVars_ded_var X x hp with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl))]
    · rcases allVars_solFo_var y x hp with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inr rfl)), Or.inr (Or.inr (Or.inl rfl))]
    · rcases allVars_solSo_var Y X hp with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inl rfl]
    · exact Or.inr (Or.inr (Or.inl (allVars_norm_var x hp)))
  covers := by
    intro p hp
    rw [mem_xTestVars_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.solSo Y (Term.var X), by simp, mem_allVars_bound rfl⟩
    · exact ⟨XItem.ded X (fun _ : ι => Term.var x), by simp,
        mem_allVars_val (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩)⟩
    · exact ⟨XItem.solFo y (fun _ : ι => Term.var x), by simp, mem_allVars_bound rfl⟩

/-- And conversely. -/
theorem XStdC.of_frame (h : XStdFrame X Y x y Γ [XItem.ded X (fun _ : ι => Term.var x),
    XItem.solFo y (fun _ : ι => Term.var x), XItem.solSo Y (Term.var X),
    XItem.norm (fun _ : ι => Term.var x)]) :
    XStdC X Y x y Γ :=
  ⟨h.mem _ (by simp), h.mem _ (by simp), h.mem _ (by simp), h.mem _ (by simp), h.only⟩

/-- **A standard system carries a frame**, whichever of its seven readings holds: the frame does
not look at which of the two pairs survives, the four names being the same set either way. -/
theorem XStandard.frame [Nonempty ι] (h : XStandard X Y x y Γ) :
    ∃ L : List (XItem S α ι), XStdFrame X Y x y Γ L := by
  rcases h with h | (h | h) | (h | h | h | h)
  · exact ⟨_, h.frame⟩
  · exact ⟨_, h.frame⟩
  · exact ⟨_, h.frame.congr xTestVars_swapFo⟩
  · exact ⟨_, h.frame⟩
  · exact ⟨_, h.frame.congr xTestVars_swapFo⟩
  · exact ⟨_, h.frame.congr xTestVars_swapSo⟩
  · exact ⟨_, h.frame.congr xTestVars_swap⟩

/-- **So a standard system gives the clause the rules read.** -/
theorem XStandard.testFresh [Nonempty ι] (h : XStandard X Y x y Γ) : XTestFresh X Y x y Γ := by
  obtain ⟨L, hL⟩ := h.frame
  exact hL.testFresh

/-- **And the four names are its own.** -/
theorem XStandard.mem_xVars [Nonempty ι] (h : XStandard X Y x y Γ) :
    ∀ p ∈ xTestVars X Y x y, p ∈ xVars Γ := by
  obtain ⟨L, hL⟩ := h.frame
  exact hL.mem_xVars

end Bridge

/-! ## The one-point substitutions three rules apply

`Coalesce`, `Imitate` and `Project` all substitute the recipes by a **one-point** substitution
`oneSubst Z M`. Such a substitution fixes the four names as soon as `Z` is none of them, and its
images avoid them as soon as `M`'s variables do — which is what the three rules' premises give,
`Z` being the name of the constraint they fire at and `M` what they put in its place.
-/

section OneSubst

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ}

/-- **A variable of a one-point substitution's image is its argument, or a variable of its
value.** -/
theorem varFinset_oneSubst_cases {υ : S.Srt} (Z : α υ) (M : Term S α υ) {υ' : S.Srt} (z : α υ')
    {p : Sigma α} (hp : p ∈ (oneSubst Z M υ' z).varFinset) :
    p = (⟨υ', z⟩ : Sigma α) ∨ p ∈ M.varFinset := by
  by_cases hzZ : (⟨υ', z⟩ : Sigma α) = ⟨υ, Z⟩
  · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hzZ
    obtain rfl : z = Z := eq_of_heq hz
    rw [oneSubst_self] at hp
    exact Or.inr hp
  · rw [oneSubst_of_ne Z M z hzZ, Term.varFinset_var, Finset.mem_singleton] at hp
    exact Or.inl hp

/-- **It fixes the four names** when its argument is none of them. -/
theorem oneSubst_fix_testVars {υ : S.Srt} (Z : α υ) (M : Term S α υ)
    (hZ : (⟨υ, Z⟩ : Sigma α) ∉ xTestVars X Y x y) :
    ∀ p ∈ xTestVars X Y x y, oneSubst Z M p.1 p.2 = Term.var p.2 :=
  fun p hp => oneSubst_of_ne Z M p.2 fun hc => hZ (hc ▸ hp)

/-- **And its images avoid them** when its value's variables do. -/
theorem oneSubst_img_testVars {υ : S.Srt} (Z : α υ) (M : Term S α υ)
    (hM : ∀ p ∈ xTestVars X Y x y, p ∉ (↑M.varFinset : Set (Sigma α))) :
    ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (oneSubst Z M q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
  intro q hq p hp hpt
  rcases varFinset_oneSubst_cases Z M q.2 hp with rfl | hpM
  · exact hq hpt
  · exact hM p hpt hpM

end OneSubst

/-! ## An item the rule does not fire at is an item of its target

Every rule reads its system decomposed at the item it fires at, and inserts its block there. So an
item other than that one survives, wherever the block goes — which is the only list surgery the
travelling proof needs.
-/

section Surgery

/-- **An item other than the one a rule fires at survives the rule's insertion.** -/
theorem mem_insert_of_mem_cons_ne {Γ₁ Γ₂ L : XSystem S α ι} {it jt kt : XItem S α ι}
    (hit : it ∈ Γ₁ ++ jt :: Γ₂) (hne : it ≠ jt) : it ∈ Γ₁ ++ L ++ kt :: Γ₂ := by
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h
    · exact absurd rfl hne
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **A rule that replaces one item by another lets the others through.** -/
theorem mem_cons_of_mem_cons_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt kt : XItem S α ι}
    (hit : it ∈ Γ₁ ++ jt :: Γ₂) (hne : it ≠ jt) : it ∈ Γ₁ ++ kt :: Γ₂ := by
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with rfl | h
    · exact absurd rfl hne
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

/-- **And conversely, an item of its target is one of the source or the one it put there.** -/
theorem mem_cons_or_eq_of_mem_cons {Γ₁ Γ₂ : XSystem S α ι} {it jt kt : XItem S α ι}
    (hit : it ∈ Γ₁ ++ kt :: Γ₂) : it ∈ Γ₁ ++ jt :: Γ₂ ∨ it = kt := by
  rcases List.mem_append.mp hit with h | h
  · exact Or.inl (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))

/-- **And an item of the target other than the inserted ones comes from the source.** -/
theorem mem_cons_of_mem_insert {Γ₁ Γ₂ L : XSystem S α ι} {it jt kt : XItem S α ι}
    (hit : it ∈ Γ₁ ++ L ++ kt :: Γ₂) : it ∈ Γ₁ ++ jt :: Γ₂ ∨ it ∈ L ∨ it = kt := by
  rcases List.mem_append.mp hit with h | h
  · rcases List.mem_append.mp h with h' | h'
    · exact Or.inl (List.mem_append_left _ h')
    · exact Or.inr (Or.inl h')
  · rcases List.mem_cons.mp h with rfl | h'
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h'))

/-- **The same, at a system read decomposed twice** — which is how `Coalesce` reads it. -/
theorem mem_cons_of_mem_cons_ne' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {it a b c : XItem S α ι}
    (hit : it ∈ Γ₁ ++ a :: (Γ₂ ++ b :: Γ₃)) (hne : it ≠ b) :
    it ∈ Γ₁ ++ a :: (Γ₂ ++ c :: Γ₃) := by
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_right _ (List.mem_cons_self ..)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_cons_of_mem_cons_ne h hne))

/-- **And conversely.** -/
theorem mem_cons_or_eq_of_mem_cons' {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {it a b c : XItem S α ι}
    (hit : it ∈ Γ₁ ++ a :: (Γ₂ ++ c :: Γ₃)) :
    it ∈ Γ₁ ++ a :: (Γ₂ ++ b :: Γ₃) ∨ it = c := by
  rcases List.mem_append.mp hit with h | h
  · exact Or.inl (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
    · exact (mem_cons_or_eq_of_mem_cons (jt := b) h).imp
        (fun hc => List.mem_append_right _ (List.mem_cons_of_mem _ hc)) id

/-- **An item other than the two a rule read and the one it wrote is elsewhere in the system** —
which is how well-formedness rules out a second copy of the constraint `Coalesce` merges. -/
theorem mem_of_mem_cons_ne_ne {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {it a c : XItem S α ι}
    (hit : it ∈ Γ₁ ++ a :: (Γ₂ ++ c :: Γ₃)) (hna : it ≠ a) (hnc : it ≠ c) :
    it ∈ (Γ₁ ++ a :: Γ₂) ++ Γ₃ := by
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h
    · exact absurd rfl hna
    · rcases List.mem_append.mp h with h' | h'
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ h'))
      · rcases List.mem_cons.mp h' with rfl | h''
        · exact absurd rfl hnc
        · exact List.mem_append_right _ h''

/-- **And an item other than the one a rule *consumes* survives the consumption** — which is how
`Constrain` reads its system: the equality goes and everything else stays. -/
theorem mem_append_of_mem_cons_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (hit : it ∈ Γ₁ ++ jt :: Γ₂) (hne : it ≠ jt) : it ∈ Γ₁ ++ Γ₂ := by
  rcases List.mem_append.mp hit with h | h
  · exact List.mem_append_left _ h
  · rcases List.mem_cons.mp h with rfl | h
    · exact absurd rfl hne
    · exact List.mem_append_right _ h

end Surgery

/-! ## `Imitate` and `Project` leave the shape as it was

The first two of the eight rules that do not touch the test, and the pattern for the rest. Each
reads a constraint whose value is an **application**; no shape owns such a constraint, so the item
mentions none of the four names, the name it resolves is none of them, and what the rule puts in its
place is built from variables it has just minted — fresh for the system, hence none of them either.
The listed items survive because they are not the item the rule fired at, which `IsTestShape`
settles.

Both are proved **once**, at the frame, and so hold at every reading of every shape.
-/

/-- **Two items of different shapes are different**, which is how an item a rule fires at is told
apart from the ones a shape lists. -/
theorem ne_of_isTestShape {it jt : XItem S α ι} (hit : XItem.IsTestShape it)
    (hjt : ¬ XItem.IsTestShape jt) : it ≠ jt := fun hc => hjt (hc ▸ hit)

section Shared

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ}

/-- **An environment rule mentions no name of the test**, having no test shape — which is what
`Project` reads of the rule it meets the constraint with. -/
theorem rule_avoids {Γ : XSystem S α ι} (hfr : XTestFresh X Y x y Γ) {υ : S.Srt}
    {M : Term S α υ} {t : Val S α ι υ} (hrule : XRule Γ M t) :
    (∀ p ∈ xTestVars X Y x y, p ∉ Val.vars t) ∧
      ∀ p ∈ xTestVars X Y x y, p ∉ (↑M.varFinset : Set (Sigma α)) := by
  have h := avoids_of_not_isTestShape hfr hrule (not_isTestShape_know M t)
  exact ⟨fun p hp hc => h p hp (Or.inl (Or.inl hc)),
    fun p hp hc => h p hp (Or.inl (Or.inr hc))⟩

end Shared

section Rules

variable [DecidableEq (Sigma α)] [Nonempty ι] {τ : S.Srt} {X Y x y : α τ}
  {L : List (XItem S α ι)}

/-- **`Imitate` leaves the frame as it was.** -/
theorem XStdFrame.imitate {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {Z : α υ} {f : S.Op}
    {hf : S.resSort f = υ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : XStdFrame X Y x y
      (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂) L) :
    XStdFrame X Y x y (xSubstSo (oneSubst Z (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo Z (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) L := by
  have hjtsh : ¬ XItem.IsTestShape
      (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) :=
    not_isTestShape_ded_app Z hf ts
  have hmatch : ∀ p ∈ xTestVars X Y x y,
      p ∉ XItem.allVars (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) :=
    avoids_of_not_isTestShape h.testFresh
      (List.mem_append_right _ (List.mem_cons_self ..)) hjtsh
  have hZ : (⟨υ, Z⟩ : Sigma α) ∉ xTestVars X Y x y := fun hc => hmatch _ hc (Or.inr rfl)
  have hXsne : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xTestVars X Y x y :=
    fun i hc => hXs i (h.mem_xVars _ hc)
  have hMvars : ∀ p ∈ xTestVars X Y x y,
      p ∉ (↑(Term.app f hf fun i => Term.var (Xs i)).varFinset : Set (Sigma α)) := by
    intro p hp hpM
    simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion, Term.varFinset_var,
      Finset.mem_singleton] at hpM
    obtain ⟨i, -, rfl⟩ := hpM
    exact hXsne i hp
  have hfix := oneSubst_fix_testVars (X := X) (Y := Y) (x := x) (y := y)
    Z (Term.app f hf fun i => Term.var (Xs i)) hZ
  have himg := oneSubst_img_testVars (X := X) (Y := Y) (x := x) (y := y)
    Z (Term.app f hf fun i => Term.var (Xs i)) hMvars
  have hts : ∀ (i : Fin (S.arity f)) (p : Sigma α), p ∈ Val.vars (ts i) →
      p ∈ XItem.allVars
        (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) := by
    intro i p hp
    obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
    refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, ?_⟩))
    simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by simpa using hpj⟩
  refine h.substSo hfix himg (fun it hit => ?_) fun it hit => ?_
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rcases mem_cons_of_mem_insert
      (jt := XItem.ded Z (fun j => Term.app f hf fun i => ts i j)) hjt with hc | hc | rfl
    · exact Or.inl ⟨jt, hc, rfl⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
      refine Or.inr (Or.inr (XItem.allVars_substSo_avoids (fun p hp hpt => ?_) fun q hq => ?_))
      · rcases hp with (hp | hp) | hp
        · exact hmatch p hpt (hts i p hp)
        · exact absurd hp (by simp [XItem.recipeVars])
        · obtain rfl : p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := (Option.some.inj hp).symm
          exact hXsne i hpt
      · exact absurd hq (by simp [XItem.recipeVars])
    · refine Or.inr (Or.inr (XItem.allVars_substSo_avoids (fun p hp hpt => ?_) fun q hq p hp => ?_))
      · rcases hp with (hp | hp) | hp
        · exact absurd hp (by simp [XItem.valVars])
        · exact hMvars p hpt hp
        · obtain rfl : p = (⟨υ, Z⟩ : Sigma α) := (Option.some.inj hp).symm
          exact hZ hpt
      · exact himg q (fun hc => hMvars q hc hq) p hp
  · rw [← h.fix_substSo hfix it hit]
    exact List.mem_map.mpr ⟨it, mem_insert_of_mem_cons_ne (h.mem it hit)
      (ne_of_isTestShape (h.shape it hit) hjtsh), rfl⟩

/-- **And `Project`**, which substitutes twice and appends the unifier's records. What the unifier
needs is that its support and the variables of its images stay inside the two terms it unified —
the constraint's value and the environment rule's, neither of which mentions a name of the test. -/
theorem XStdFrame.project {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {Z : α υ} {M : Term S α υ}
    {t : Val S α ι υ} {f : S.Op} {hf : S.resSort f = υ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι υ))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι υ))
    (h : XStdFrame X Y x y
      (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂) L) :
    XStdFrame X Y x y
      (xSubstFo μ (xSubstSo (oneSubst Z M) (Γ₁ ++ XItem.solSo Z M :: Γ₂)) ++
        xRecordsFo xs μ) L := by
  have hjtsh : ¬ XItem.IsTestShape
      (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) :=
    not_isTestShape_ded_app Z hf ts
  have hmatch : ∀ p ∈ xTestVars X Y x y,
      p ∉ XItem.allVars (XItem.ded Z (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) :=
    avoids_of_not_isTestShape h.testFresh
      (List.mem_append_right _ (List.mem_cons_self ..)) hjtsh
  have hZ : (⟨υ, Z⟩ : Sigma α) ∉ xTestVars X Y x y := fun hc => hmatch _ hc (Or.inr rfl)
  obtain ⟨htvars, hMvars⟩ := rule_avoids h.testFresh hrule
  have hunion : ∀ p ∈ xTestVars X Y x y, p ∉ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι υ) := by
    intro p hp hc
    exact hc.elim (htvars p hp) fun hc' => hmatch p hp (Or.inl (Or.inl hc'))
  have hfixμ : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hsupp p fun hc => hunion p hp (hxs p hc)
  have himgμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro q hq p hp hpt
    by_cases hqxs : q ∈ xs
    · exact hunion p hpt (hμvars q hqxs p hp)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hq hpt
  have hfixρ := oneSubst_fix_testVars (X := X) (Y := Y) (x := x) (y := y) Z M hZ
  have himgρ := oneSubst_img_testVars (X := X) (Y := Y) (x := x) (y := y) Z M hMvars
  have hsolSo : ∀ p ∈ XItem.allVars (XItem.solSo Z M : XItem S α ι),
      p ∉ xTestVars X Y x y := by
    rintro p ((hp | hp) | hp) hpt
    · exact absurd hp (by simp [XItem.valVars])
    · exact hMvars p hpt hp
    · obtain rfl : p = (⟨υ, Z⟩ : Sigma α) := (Option.some.inj hp).symm
      exact hZ hpt
  have hA : XStdFrame X Y x y (xSubstSo (oneSubst Z M) (Γ₁ ++ XItem.solSo Z M :: Γ₂)) L := by
    refine h.substSo hfixρ himgρ (fun it hit => ?_) fun it hit => ?_
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rcases mem_cons_or_eq_of_mem_cons
        (jt := XItem.ded Z (fun j => Term.app f hf fun i => ts i j)) hjt with hc | rfl
      · exact Or.inl ⟨jt, hc, rfl⟩
      · exact Or.inr (Or.inr (XItem.allVars_substSo_avoids hsolSo
          fun q hq p hp => himgρ q (fun hc => hMvars q hc hq) p hp))
    · rw [← h.fix_substSo hfixρ it hit]
      exact List.mem_map.mpr ⟨it, mem_cons_of_mem_cons_ne (h.mem it hit)
        (ne_of_isTestShape (h.shape it hit) hjtsh), rfl⟩
  refine hA.substFo hfixμ himgμ (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨jt, hjt, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      refine Or.inr (Or.inr ?_)
      rintro p ((hp | hp) | hp) hpt
      · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
        exact hunion p hpt (hμvars q hq p (by simpa using hpi))
      · exact absurd hp (by simp [XItem.recipeVars])
      · obtain rfl : p = (⟨q.1, q.2⟩ : Sigma α) := (Option.some.inj hp).symm
        exact hunion _ hpt (hxs q hq)
  · rw [← hA.fix_substFo hfixμ it hit]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨it, hA.mem it hit, rfl⟩)

/-! ### And so at every reading of every shape

The frame does not look at which reading it came from, so each rule is applied once and the seven
disjuncts of `XStandard` are seven lines.
-/

/-- **`Imitate` leaves a standard system standard.** -/
theorem XStandard.imitate {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {Z : α υ} {f : S.Op}
    {hf : S.resSort f = υ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (h : XStandard X Y x y (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStandard X Y x y (xSubstSo (oneSubst Z (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo Z (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (h.frame.imitate hXs))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (h.frame.imitate hXs))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (h.frame.imitate hXs))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.imitate hXs))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.imitate hXs)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.imitate hXs))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (h.frame.imitate hXs))))))

/-- **And `Project` does.** -/
theorem XStandard.project {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {Z : α υ} {M : Term S α υ}
    {t : Val S α ι υ} {f : S.Op} {hf : S.resSort f = υ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι υ))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι υ))
    (h : XStandard X Y x y (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XStandard X Y x y
      (xSubstFo μ (xSubstSo (oneSubst Z M) (Γ₁ ++ XItem.solSo Z M :: Γ₂)) ++
        xRecordsFo xs μ) := by
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (h.frame.project hrule hsupp hxs hμvars))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (h.frame.project hrule hsupp hxs hμvars))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (h.frame.project hrule hsupp hxs hμvars))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.project hrule hsupp hxs hμvars))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (XStdC.of_frame (h.frame.project hrule hsupp hxs hμvars)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (XStdC.of_frame (h.frame.project hrule hsupp hxs hμvars))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (XStdC.of_frame (h.frame.project hrule hsupp hxs hμvars))))))

/-! ## `Coalesce`: the dichotomy, and the branch that leaves the shape alone

`Coalesce` is one of the two rules that *do* touch the test, and the first thing to settle is when.
The rule reads two constraints on the **same** value, and the clause gives a dichotomy: either
neither of them mentions a name of the test, or the value itself does — and then, the value being
the same, both items mention one and so both are items the shape lists. There is no middle case,
because a listed item mentions nothing but the four names, so its value's variables are among them.

The first branch is the one that leaves the shape where it was, and it is proved at the frame like
the eight rules that never touch the test. The second is `Coalesce` doing its work, and it is
form (b) that it does it at — form (a)'s two constraints ask for different variables and form (c)
has only one.
-/

end Rules

/-- **Two constraints that are the same item are at the same sort.** -/
theorem ded_sort_eq {υ ν : S.Srt} {Z : α υ} {v : Val S α ι υ} {W : α ν} {u : Val S α ι ν}
    (h : (XItem.ded Z v : XItem S α ι) = XItem.ded W u) : υ = ν :=
  congrArg Sigma.fst (Option.some.inj (congrArg XItem.bound h))

/-- **And then they have the same name and the same value**, which is how a constraint of the system
is identified with the one a shape lists. -/
theorem ded_eq_ded {υ : S.Srt} {Z W : α υ} {v u : Val S α ι υ}
    (h : (XItem.ded Z v : XItem S α ι) = XItem.ded W u) : Z = W ∧ v = u := by
  rw [XItem.ded.injEq] at h
  exact ⟨eq_of_heq h.2.1, eq_of_heq h.2.2⟩

/-- Two values that are the same bare variable are the same variable. -/
theorem eq_of_val_var_eq [Nonempty ι] {υ : S.Srt} {z w : α υ}
    (h : (fun _ : ι => Term.var z) = (fun _ : ι => Term.var w)) : z = w := by
  simpa using congrFun h (Classical.arbitrary ι)

/-- **Two equality constraints that are the same item compare values of the same sort.** The
counterpart of `ded_sort_eq` for the item `Constrain` reads — with no bound name to read the sort
off, so it comes from the constructor itself. -/
theorem eq_sort_eq {υ ν : S.Srt} {u v : Val S α ι υ} {u' v' : Val S α ι ν}
    (h : (XItem.eq u v : XItem S α ι) = XItem.eq u' v') : υ = ν := by
  injection h

/-- **And then they compare the same two values.** -/
theorem eq_eq_eq {υ : S.Srt} {u v u' v' : Val S α ι υ}
    (h : (XItem.eq u v : XItem S α ι) = XItem.eq u' v') : u = u' ∧ v = v' := by
  rw [XItem.eq.injEq] at h
  exact ⟨eq_of_heq h.2.1, eq_of_heq h.2.2⟩

/-- A pair at a fixed sort is its variable. -/
theorem eq_of_sigma_eq {υ : S.Srt} {z w : α υ} (h : (⟨υ, z⟩ : Sigma α) = ⟨υ, w⟩) : z = w := by
  simpa using h

/-- **An mgu of an equation between two distinct variables keeps one of the two.** Most generality
is what forces it: the one-point substitution `z ↦ w` unifies the equation, so it factors through
the mgu, and neither an image with a symbol at its root nor one that is a third variable could take
the value the factorisation demands. -/
theorem mgu_var_cases {υ : S.Srt} {z w : α υ} {μ : Subst S α α}
    (hzw : (⟨υ, w⟩ : Sigma α) ≠ ⟨υ, z⟩)
    (hmgu : Mgu μ [(⟨υ, Term.var z, Term.var w⟩ : Rule S α)]) :
    μ υ z = Term.var z ∨ μ υ z = Term.var w := by
  classical
  have hθ : UnifiesAll (oneSubst z (Term.var w)) [(⟨υ, Term.var z, Term.var w⟩ : Rule S α)] := by
    intro e he
    obtain rfl := List.mem_singleton.mp he
    have key : (Term.var z : Term S α υ).subst (oneSubst z (Term.var w))
        = (Term.var w : Term S α υ).subst (oneSubst z (Term.var w)) := by
      rw [Term.subst_var, Term.subst_var, oneSubst_self, oneSubst_of_ne _ _ _ hzw]
    exact key
  have hgen := hmgu.general _ hθ υ z
  rw [oneSubst_self] at hgen
  rcases hq : μ υ z with q | ⟨f, hf, ts⟩
  · rw [hq, Term.subst_var] at hgen
    by_cases hqz : (⟨υ, q⟩ : Sigma α) = ⟨υ, z⟩
    · obtain rfl : q = z := eq_of_sigma_eq hqz
      exact Or.inl rfl
    · rw [oneSubst_of_ne _ _ _ hqz] at hgen
      obtain rfl : q = w := by simpa using hgen.symm
      exact Or.inr rfl
  · rw [hq, Term.subst_app] at hgen
    exact absurd hgen (by simp)

section Coalesce

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {L : List (XItem S α ι)}

/-- **The dichotomy**: the two constraints `Coalesce` reads either both avoid the four names, or
both are items the shape lists. -/
theorem XStdFrame.coalesce_cases [Nonempty ι] {Γ : XSystem S α ι} {υ : S.Srt} {Z₁ Z₂ : α υ}
    {v : Val S α ι υ} (h : XStdFrame X Y x y Γ L)
    (h₁ : (XItem.ded Z₁ v : XItem S α ι) ∈ Γ) (h₂ : (XItem.ded Z₂ v : XItem S α ι) ∈ Γ) :
    ((∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars (XItem.ded Z₁ v : XItem S α ι)) ∧
        ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars (XItem.ded Z₂ v : XItem S α ι)) ∨
      ((XItem.ded Z₁ v : XItem S α ι) ∈ L ∧ (XItem.ded Z₂ v : XItem S α ι) ∈ L) := by
  by_cases hL₁ : (XItem.ded Z₁ v : XItem S α ι) ∈ L
  · -- a listed item mentions nothing but the four names, so its value's variable is one of them
    refine Or.inr ⟨hL₁, ?_⟩
    obtain ⟨z, rfl⟩ := h.shape _ hL₁
    have hz : ∀ W : α υ, (⟨υ, z⟩ : Sigma α) ∈ XItem.allVars
        (XItem.ded W (fun _ : ι => Term.var z) : XItem S α ι) :=
      fun W => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩))
    exact (mem_of_mem_allVars_of_xTestOnly h.only h₂ (h.names _ hL₁ _ (hz Z₁))
      (hz Z₂)).resolve_right (by simp)
  · by_cases hL₂ : (XItem.ded Z₂ v : XItem S α ι) ∈ L
    · refine Or.inr ⟨?_, hL₂⟩
      obtain ⟨z, rfl⟩ := h.shape _ hL₂
      have hz : ∀ W : α υ, (⟨υ, z⟩ : Sigma α) ∈ XItem.allVars
          (XItem.ded W (fun _ : ι => Term.var z) : XItem S α ι) :=
        fun W => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩))
      exact (mem_of_mem_allVars_of_xTestOnly h.only h₁ (h.names _ hL₂ _ (hz Z₂))
        (hz Z₁)).resolve_right (by simp)
    · exact Or.inl ⟨h.only _ h₁ hL₁ (by simp), h.only _ h₂ hL₂ (by simp)⟩

/-- **And the branch that leaves the shape where it was**: neither constraint mentions a name of
the test, so the record the rule writes does not either, and the frame travels. -/
theorem XStdFrame.coalesce_away {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {υ : S.Srt} {Z₁ Z₂ : α υ}
    {v : Val S α ι υ}
    (h₁ : ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars (XItem.ded Z₁ v : XItem S α ι))
    (h₂ : ∀ p ∈ xTestVars X Y x y, p ∉ XItem.allVars (XItem.ded Z₂ v : XItem S α ι))
    (h : XStdFrame X Y x y (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃)) L) :
    XStdFrame X Y x y (xSubstSo (oneSubst Z₂ (Term.var Z₁))
      (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.solSo Z₂ (Term.var Z₁) :: Γ₃))) L := by
  have hZ₁ : (⟨υ, Z₁⟩ : Sigma α) ∉ xTestVars X Y x y := fun hc => h₁ _ hc (Or.inr rfl)
  have hZ₂ : (⟨υ, Z₂⟩ : Sigma α) ∉ xTestVars X Y x y := fun hc => h₂ _ hc (Or.inr rfl)
  have hMvars : ∀ p ∈ xTestVars X Y x y,
      p ∉ (↑(Term.var Z₁ : Term S α υ).varFinset : Set (Sigma α)) := by
    intro p hp hpM
    simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hpM
    exact hZ₁ (hpM ▸ hp)
  have hfix := oneSubst_fix_testVars (X := X) (Y := Y) (x := x) (y := y)
    Z₂ (Term.var Z₁) hZ₂
  have himg := oneSubst_img_testVars (X := X) (Y := Y) (x := x) (y := y)
    Z₂ (Term.var Z₁) hMvars
  refine h.substSo hfix himg (fun it hit => ?_) fun it hit => ?_
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    rcases mem_cons_or_eq_of_mem_cons' (b := XItem.ded Z₂ v) hjt with hc | rfl
    · exact Or.inl ⟨jt, hc, rfl⟩
    · refine Or.inr (Or.inr (XItem.allVars_substSo_avoids (fun p hp hpt => ?_) fun q hq p hp => ?_))
      · rcases hp with (hp | hp) | hp
        · exact absurd hp (by simp [XItem.valVars])
        · exact hMvars p hpt hp
        · obtain rfl : p = (⟨υ, Z₂⟩ : Sigma α) := (Option.some.inj hp).symm
          exact hZ₂ hpt
      · exact himg q (fun hc => hMvars q hc hq) p hp
  · rw [← h.fix_substSo hfix it hit]
    refine List.mem_map.mpr ⟨it, mem_cons_of_mem_cons_ne' (h.mem it hit) fun hc => ?_, rfl⟩
    exact hZ₂ (h.names it hit ⟨υ, Z₂⟩ (by rw [hc]; exact Or.inr rfl))

/-- **What `Coalesce` leaves when it merges the test's two constraints**: form (c) at the name whose
constraint came first in the list. Read at an arbitrary pair `X'`, `Y'`, so that it serves both
orders — which is finding 145's point, and why the disjunction carries both. -/
theorem xStdC_of_coalesce [Nonempty ι] [Kinds S] {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {X' Y' : α τ}
    (hXY : (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, Y'⟩)
    (hwf : XSysWF (Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
      (Γ₂ ++ XItem.ded Y' (fun _ : ι => Term.var x) :: Γ₃)))
    (hsol : (XItem.solFo y (fun _ : ι => Term.var x) : XItem S α ι) ∈
      Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
        (Γ₂ ++ XItem.ded Y' (fun _ : ι => Term.var x) :: Γ₃))
    (hnorm : (XItem.norm (fun _ : ι => Term.var x) : XItem S α ι) ∈
      Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
        (Γ₂ ++ XItem.ded Y' (fun _ : ι => Term.var x) :: Γ₃))
    (honly : XTestOnly X' Y' x y (Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
      (Γ₂ ++ XItem.ded Y' (fun _ : ι => Term.var x) :: Γ₃))
      [XItem.ded X' (fun _ : ι => Term.var x), XItem.ded Y' (fun _ : ι => Term.var x),
        XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)]) :
    XStdC X' Y' x y (xSubstSo (oneSubst Y' (Term.var X'))
      (Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
        (Γ₂ ++ XItem.solSo Y' (Term.var X') :: Γ₃))) := by
  have hρX : oneSubst Y' (Term.var X') τ X' = Term.var X' :=
    oneSubst_of_ne Y' (Term.var X') X' hXY
  -- the record the rule writes is fixed, the surviving name not being the one it resolves
  have hfixSo := XItem.substSo_solSo_var (ι := ι) hρX Y'
  -- and the merged constraint has no second copy
  have hdup : ∀ jt ∈ (Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) :: Γ₂) ++ Γ₃,
      (⟨τ, Y'⟩ : Sigma α) ∉ XItem.intro jt :=
    hwf.not_mem_intro_of_ne_pos
      (Γ₁ := Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) :: Γ₂) (Γ₂ := Γ₃)
      (it := XItem.ded Y' (fun _ : ι => Term.var x)) (by simp) rfl
  refine ⟨List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩,
    List.mem_map.mpr ⟨_, mem_cons_of_mem_cons_ne' hsol (by simp), rfl⟩,
    List.mem_map.mpr ⟨XItem.solSo Y' (Term.var X'),
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..))), hfixSo⟩,
    List.mem_map.mpr ⟨_, mem_cons_of_mem_cons_ne' hnorm (by simp), rfl⟩, ?_⟩
  refine xTestOnly_of_items fun it hit => ?_
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  by_cases hjc : jt = XItem.solSo Y' (Term.var X')
  · subst hjc
    exact Or.inl (by rw [hfixSo]; simp)
  have hjΓ : jt ∈ Γ₁ ++ XItem.ded X' (fun _ : ι => Term.var x) ::
      (Γ₂ ++ XItem.ded Y' (fun _ : ι => Term.var x) :: Γ₃) :=
    (mem_cons_or_eq_of_mem_cons' (b := XItem.ded Y' (fun _ : ι => Term.var x))
      hjt).resolve_right hjc
  by_cases hjL : jt ∈ [XItem.ded X' (fun _ : ι => Term.var x),
      XItem.ded Y' (fun _ : ι => Term.var x), XItem.solFo y (fun _ : ι => Term.var x),
      XItem.norm (fun _ : ι => Term.var x)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hjL
    rcases hjL with rfl | rfl | rfl | rfl
    · exact Or.inl (by simp)
    · -- the merged constraint: well-formedness says this is not a second copy
      exact absurd (rfl : XItem.bound (XItem.ded Y' (fun _ : ι => Term.var x) : XItem S α ι)
        = some ⟨τ, Y'⟩) (hdup _ (mem_of_mem_cons_ne_ne hjt
          (fun hc => hXY (Option.some.inj (congrArg XItem.bound hc)).symm) hjc))
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  by_cases hjsp : XItem.IsTestSpent jt
  · exact Or.inr (Or.inl (by rw [XItem.substSo_eq_self_of_isTestSpent hjsp]; exact hjsp))
  · have havoid : ∀ p ∈ xTestVars X' Y' x y, p ∉ XItem.allVars jt := honly jt hjΓ hjL hjsp
    refine Or.inr (Or.inr (XItem.allVars_substSo_avoids (fun p hp hc => havoid p hc hp)
      fun q hq p hp hc => ?_))
    have hqY : q ≠ (⟨τ, Y'⟩ : Sigma α) := fun hce =>
      havoid q (by rw [hce]; exact mem_xTestVars_iff.mpr (Or.inr (Or.inl rfl)))
        (Or.inl (Or.inr hq))
    rw [oneSubst_of_ne Y' (Term.var X') q.2 hqY, Term.varFinset_var,
      Finset.mem_singleton] at hp
    subst hp
    exact havoid _ hc (Or.inl (Or.inr hq))

/-- **`Coalesce` at form (b) does the rule's work.** The two constraints form (b) leaves ask for the
same variable, so they are the two the rule merges, and what it leaves is form (c) — at `X` if `X`'s
constraint came first in the list and at `Y` if `Y`'s did. Both readings arise, which is finding 145
and why `XStandard` carries them. -/
theorem XStdB.coalesce [Nonempty ι] [Kinds S] {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {υ : S.Srt}
    {Z₁ Z₂ : α υ} {v : Val S α ι υ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃)))
    (hne : (⟨υ, Z₁⟩ : Sigma α) ≠ ⟨υ, Z₂⟩)
    (h : XStdB X Y x y (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃)))
    (hL₁ : (XItem.ded Z₁ v : XItem S α ι) ∈
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var x),
        XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)])
    (hL₂ : (XItem.ded Z₂ v : XItem S α ι) ∈
      [XItem.ded X (fun _ : ι => Term.var x), XItem.ded Y (fun _ : ι => Term.var x),
        XItem.solFo y (fun _ : ι => Term.var x), XItem.norm (fun _ : ι => Term.var x)]) :
    XStdC X Y x y (xSubstSo (oneSubst Z₂ (Term.var Z₁))
        (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.solSo Z₂ (Term.var Z₁) :: Γ₃))) ∨
      XStdC Y X x y (xSubstSo (oneSubst Z₂ (Term.var Z₁))
        (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.solSo Z₂ (Term.var Z₁) :: Γ₃))) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hL₁ hL₂
  have hnsol : ∀ W : α υ, (XItem.ded W v : XItem S α ι)
      ≠ XItem.solFo y (fun _ : ι => Term.var x) := by simp
  have hnnorm : ∀ W : α υ, (XItem.ded W v : XItem S α ι)
      ≠ XItem.norm (fun _ : ι => Term.var x) := by simp
  rcases hL₁ with h1 | h1 | h1 | h1
  · obtain rfl : υ = τ := ded_sort_eq h1
    obtain ⟨rfl, rfl⟩ := ded_eq_ded h1
    rcases hL₂ with h2 | h2 | h2 | h2
    · obtain ⟨rfl, -⟩ := ded_eq_ded h2
      exact absurd rfl hne
    · obtain ⟨rfl, -⟩ := ded_eq_ded h2
      exact Or.inl (xStdC_of_coalesce hne hwf h.2.2.1 h.2.2.2.1 h.2.2.2.2)
    · exact absurd h2 (hnsol _)
    · exact absurd h2 (hnnorm _)
  · obtain rfl : υ = τ := ded_sort_eq h1
    obtain ⟨rfl, rfl⟩ := ded_eq_ded h1
    rcases hL₂ with h2 | h2 | h2 | h2
    · obtain ⟨rfl, -⟩ := ded_eq_ded h2
      refine Or.inr (xStdC_of_coalesce hne hwf h.2.2.1 h.2.2.2.1
        fun it hit hL hsp p hp => ?_)
      refine h.2.2.2.2 it hit (fun hc => hL ?_) hsp p (by rwa [xTestVars_swapSo] at hp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      tauto
    · obtain ⟨rfl, -⟩ := ded_eq_ded h2
      exact absurd rfl hne
    · exact absurd h2 (hnsol _)
    · exact absurd h2 (hnnorm _)
  · exact absurd h1 (hnsol _)
  · exact absurd h1 (hnnorm _)

/-- **`Coalesce` leaves a standard system standard.** The dichotomy picks the branch: at form (a)
the two constraints ask for different variables, so the rule cannot be reading both of them; at
form (c) there is only one constraint to read; and at form (b) it reads exactly the two the form
leaves, and what it leaves is form (c). -/
theorem XStandard.coalesce [Nonempty ι] [Kinds S] {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {υ : S.Srt}
    {Z₁ Z₂ : α υ} {v : Val S α ι υ}
    (hwf : XSysWF (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃)))
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hne : (⟨υ, Z₁⟩ : Sigma α) ≠ ⟨υ, Z₂⟩)
    (h : XStandard X Y x y (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃))) :
    XStandard X Y x y (xSubstSo (oneSubst Z₂ (Term.var Z₁))
      (Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.solSo Z₂ (Term.var Z₁) :: Γ₃))) := by
  have hm₁ : (XItem.ded Z₁ v : XItem S α ι) ∈
      Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hm₂ : (XItem.ded Z₂ v : XItem S α ι) ∈
      Γ₁ ++ XItem.ded Z₁ v :: (Γ₂ ++ XItem.ded Z₂ v :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_self ..)))
  -- the only `ded` items a form (c) reading lists is its one constraint, so the rule reads it twice
  have honeDed : ∀ {X' Y' x' y' : α τ},
      (XItem.ded Z₁ v : XItem S α ι) ∈ [XItem.ded X' (fun _ : ι => Term.var x'),
        XItem.solFo y' (fun _ : ι => Term.var x'), XItem.solSo Y' (Term.var X'),
        XItem.norm (fun _ : ι => Term.var x')] →
      (XItem.ded Z₂ v : XItem S α ι) ∈ [XItem.ded X' (fun _ : ι => Term.var x'),
        XItem.solFo y' (fun _ : ι => Term.var x'), XItem.solSo Y' (Term.var X'),
        XItem.norm (fun _ : ι => Term.var x')] → False := by
    intro X' Y' x' y' hb₁ hb₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb₁ hb₂
    rcases hb₁ with hb₁ | hb₁ | hb₁ | hb₁
    · rcases hb₂ with hb₂ | hb₂ | hb₂ | hb₂
      · obtain rfl : υ = τ := ded_sort_eq hb₁
        obtain ⟨rfl, rfl⟩ := ded_eq_ded hb₁
        obtain ⟨rfl, -⟩ := ded_eq_ded hb₂
        exact hne rfl
      exacts [absurd hb₂ (by simp), absurd hb₂ (by simp), absurd hb₂ (by simp)]
    exacts [absurd hb₁ (by simp), absurd hb₁ (by simp), absurd hb₁ (by simp)]
  rcases h with h | (h | h) | (h | h | h | h)
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inl (XStdA.of_frame (h.frame.coalesce_away ha₁ ha₂))
    · -- form (a): the two constraints ask for different variables
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb₁ hb₂
      refine absurd ?_ hxy
      rcases hb₁ with hb₁ | hb₁ | hb₁
      · obtain rfl : υ = τ := ded_sort_eq hb₁
        obtain ⟨rfl, rfl⟩ := ded_eq_ded hb₁
        rcases hb₂ with hb₂ | hb₂ | hb₂
        · obtain ⟨rfl, -⟩ := ded_eq_ded hb₂
          exact absurd rfl hne
        · obtain ⟨-, hv⟩ := ded_eq_ded hb₂
          rw [eq_of_val_var_eq hv]
        · exact absurd hb₂ (by simp)
      · obtain rfl : υ = τ := ded_sort_eq hb₁
        obtain ⟨rfl, rfl⟩ := ded_eq_ded hb₁
        rcases hb₂ with hb₂ | hb₂ | hb₂
        · obtain ⟨-, hv⟩ := ded_eq_ded hb₂
          rw [eq_of_val_var_eq hv]
        · obtain ⟨rfl, -⟩ := ded_eq_ded hb₂
          exact absurd rfl hne
        · exact absurd hb₂ (by simp)
      · exact absurd hb₁ (by simp)
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (h.frame.coalesce_away ha₁ ha₂))))
    · rcases XStdB.coalesce hwf hne h hb₁ hb₂ with hc | hc
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (h.frame.coalesce_away ha₁ ha₂))))
    · rcases XStdB.coalesce hwf hne h hb₁ hb₂ with hc | hc
      · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.coalesce_away ha₁ ha₂))))
    · exact absurd (honeDed hb₁ hb₂) not_false
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.coalesce_away ha₁ ha₂)))))
    · exact absurd (honeDed hb₁ hb₂) not_false
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (XStdC.of_frame (h.frame.coalesce_away ha₁ ha₂))))))
    · exact absurd (honeDed hb₁ hb₂) not_false
  · rcases h.frame.coalesce_cases hm₁ hm₂ with ⟨ha₁, ha₂⟩ | ⟨hb₁, hb₂⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (XStdC.of_frame (h.frame.coalesce_away ha₁ ha₂))))))
    · exact absurd (honeDed hb₁ hb₂) not_false

end Coalesce

/-! ## `Constrain`: the other rule that touches the test

The rule reads an equality constraint and solves it by unification, and the clause gives the same
dichotomy as `Coalesce`: either the equality mentions no name of the test — and then neither does
the unifier, whose support *and* images stay inside the two values it compares, so the frame
travels as it does for the eight rules that never touch the test — or the equality is an item the
shape lists, and form (a) is the only reading that lists one. There the rule does its work: it
identifies the test's two variables, and what it leaves is form (b), at whichever of the two the
mgu keeps. Both happen, which is finding 145 and why `XStandard` reads form (b) at both
orientations.

`Constrain` is also where finding 146 comes from: the rule appends `u ∈ 𝒩` on the value it keeps,
so the form it leaves carries a fourth item — `norm (var x)` at one orientation and `norm (var y)`
at the other.

One hypothesis below is not the thesis': **the equality the rule solves is the system's only copy
of it** (finding 147). The thesis' systems are sets, so the question does not arise; on lists a
second copy would survive the step as `x =? x`, an item that mentions a name of the test and that
no form lists, and the system the step leaves would not be standard. No rule of the procedure ever
*creates* an equality constraint, so the condition holds all along a derivation from an encoded
initial system — but it is an invariant, and it will have to be carried when the travelling proof
is assembled along `XStdStar`.
-/

section Constrain

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {L : List (XItem S α ι)}

/-- **A value that is a bare variable mentions that variable and nothing else.** -/
theorem val_vars_var [Nonempty ι] {υ : S.Srt} (z : α υ) :
    Val.vars (fun _ : ι => Term.var z) = {(⟨υ, z⟩ : Sigma α)} := by
  ext p
  simp [Val.vars]

/-- **The branch that leaves the shape where it was**: the equality the rule solves mentions no
name of the test, so neither does the unifier — its support and its images staying inside the two
values — nor the normalisation condition the rule appends, nor the records it writes. -/
theorem XStdFrame.constrain_away {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {u v : Val S α ι υ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hL : (XItem.eq u v : XItem S α ι) ∉ L)
    (hsp : ¬ XItem.IsTestSpent (XItem.eq u v : XItem S α ι))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (h : XStdFrame X Y x y (Γ₁ ++ XItem.eq u v :: Γ₂) L) :
    XStdFrame X Y x y (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) L := by
  have havoid := h.only _ (List.mem_append_right _ (List.mem_cons_self ..)) hL hsp
  have hunion : ∀ p ∈ xTestVars X Y x y, p ∉ Val.vars u ∪ Val.vars v :=
    fun p hp hc => havoid p hp (Or.inl (Or.inl hc))
  have hfixμ : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hsupp p fun hc => hunion p hp (hxs p hc)
  have himgμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro q hq p hp hpt
    by_cases hqxs : q ∈ xs
    · exact hunion p hpt (hμvars q hqxs p hp)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hq hpt
  refine h.substFo hfixμ himgμ (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hjt with hd | hd
      · exact Or.inl ⟨jt, mem_cons_of_mem_append hd, rfl⟩
      · obtain rfl : jt = XItem.norm u := by simpa using hd
        refine Or.inr (Or.inr (XItem.allVars_substFo_avoids
          (fun p hp hpt => ?_) fun q hq p hp => ?_))
        · rcases hp with (hp | hp) | hp
          · exact hunion p hpt (Or.inl hp)
          · exact absurd hp (by simp [XItem.recipeVars])
          · exact absurd hp (by simp [XItem.intro, XItem.bound])
        · exact himgμ q (fun hcc => hunion q hcc (Or.inl hq)) p hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      refine Or.inr (Or.inr ?_)
      rintro p ((hp | hp) | hp) hpt
      · obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
        exact hunion p hpt (hμvars q hq p (by simpa using hpj))
      · exact absurd hp (by simp [XItem.recipeVars])
      · obtain rfl : p = (⟨q.1, q.2⟩ : Sigma α) := (Option.some.inj hp).symm
        exact hunion _ hpt (hxs q hq)
  · rw [← h.fix_substFo hfixμ it hit]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨it, List.mem_append_left _ ?_, rfl⟩)
    exact mem_append_of_mem_cons_ne (h.mem it hit) fun hcc => hL (hcc ▸ hit)

/-- **And the branch where the rule fires at an equality it has already solved.** An equation
between a variable and itself has the identity for its only most general unifier, so the step
substitutes nothing and records nothing; all it leaves is the normalisation condition it appends,
which is spent (finding 147). -/
theorem XStdFrame.constrain_spent {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {u v : Val S α ι υ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hsp : XItem.IsTestSpent (XItem.eq u v : XItem S α ι))
    (hid : ∀ (ν : S.Srt) (q : α ν), μ ν q = Term.var q)
    (hxsempty : ∀ p ∈ xs, False)
    (hL : (XItem.eq u v : XItem S α ι) ∉ L)
    (h : XStdFrame X Y x y (Γ₁ ++ XItem.eq u v :: Γ₂) L) :
    XStdFrame X Y x y (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) L := by
  have hfix : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 := fun p _ => hid p.1 p.2
  have himg : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro q hq p hp
    rw [hid, Term.varFinset_var, Finset.mem_singleton] at hp
    subst hp
    exact hq
  have hunorm : XItem.IsTestSpent (XItem.norm u : XItem S α ι) := by
    obtain ⟨z, rfl, -⟩ := hsp
    exact ⟨z, rfl⟩
  refine h.substFo hfix himg (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hjt with hd | hd
      · exact Or.inl ⟨jt, mem_cons_of_mem_append hd, rfl⟩
      · obtain rfl : jt = XItem.norm u := by simpa using hd
        refine Or.inr (Or.inl ?_)
        rw [XItem.substFo_eq_self fun p _ => hid p.1 p.2]
        exact hunorm
    · obtain ⟨q, hq, -⟩ := List.mem_map.mp hc
      exact (hxsempty q hq).elim
  · rw [← h.fix_substFo hfix it hit]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨it, List.mem_append_left _ ?_, rfl⟩)
    exact mem_append_of_mem_cons_ne (h.mem it hit) fun hcc => hL (hcc ▸ hit)

/-- **What `Constrain` leaves when it solves the test's own equality**: form (b), at the variable
`z` the unifier keeps. Read at an arbitrary pair `z`, `w` of the test's two first-order names — the
hypotheses say only that the two are those two and that the unifier sends both to `z` — so that one
application serves both orientations of the mgu, which is finding 145 and why the disjunction
carries both. The fourth item is the normalisation condition the rule appends, read at `z` as
everything else is (finding 146). -/
theorem xStdB_of_constrain [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {z w : α τ}
    (hset : ∀ p : Sigma α, (p = (⟨τ, x⟩ : Sigma α) ∨ p = (⟨τ, y⟩ : Sigma α)) ↔
      (p = (⟨τ, z⟩ : Sigma α) ∨ p = (⟨τ, w⟩ : Sigma α)))
    (hμx : μ τ x = Term.var z) (hμy : μ τ y = Term.var z)
    (hzxs : (⟨τ, z⟩ : Sigma α) ∉ xs) (hwxs : (⟨τ, w⟩ : Sigma α) ∈ xs)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars (fun _ : ι => Term.var x) ∪ Val.vars (fun _ : ι => Term.var y))
    (h : XStdA X Y x y
      (Γ₁ ++ XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y) :: Γ₂)) :
    XStdB X Y z w (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm (fun _ : ι => Term.var x)])
      ++ xRecordsFo xs μ) := by
  -- the four names are the same set either way round
  have hperm : xTestVars X Y z w = xTestVars X Y x y := by
    ext p
    simp only [mem_xTestVars_iff]
    constructor
    · rintro (hp | hp | hp | hp)
      exacts [Or.inl hp, Or.inr (Or.inl hp),
        Or.inr (Or.inr ((hset p).mpr (Or.inl hp))),
        Or.inr (Or.inr ((hset p).mpr (Or.inr hp)))]
    · rintro (hp | hp | hp | hp)
      exacts [Or.inl hp, Or.inr (Or.inl hp),
        Or.inr (Or.inr ((hset p).mp (Or.inl hp))),
        Or.inr (Or.inr ((hset p).mp (Or.inr hp)))]
  -- the unifier sends the eliminated name to the one it keeps
  have hμw : μ τ w = Term.var z := by
    rcases (hset ⟨τ, w⟩).mpr (Or.inr rfl) with hc | hc
    · rw [eq_of_sigma_eq hc]; exact hμx
    · rw [eq_of_sigma_eq hc]; exact hμy
  -- and its support is that one name alone, so the rule writes the one record form (b) lists
  have hxsw : ∀ p ∈ xs, p = (⟨τ, w⟩ : Sigma α) := by
    intro p hp
    have hmem : p = (⟨τ, x⟩ : Sigma α) ∨ p = (⟨τ, y⟩ : Sigma α) := by
      rcases hxs p hp with hc | hc
      · rw [val_vars_var, Set.mem_singleton_iff] at hc
        exact Or.inl hc
      · rw [val_vars_var, Set.mem_singleton_iff] at hc
        exact Or.inr hc
    rcases (hset p).mp hmem with hc | hc
    · exact absurd (hc ▸ hp) hzxs
    · exact hc
  -- so it fixes every variable but the test's two
  have hfixμ : ∀ p : Sigma α, p ≠ (⟨τ, x⟩ : Sigma α) → p ≠ (⟨τ, y⟩ : Sigma α) →
      μ p.1 p.2 = Term.var p.2 := by
    intro p hpx hpy
    refine hsupp p fun hc => ?_
    rcases (hset p).mpr (Or.inr (hxsw p hc)) with hd | hd
    exacts [hpx hd, hpy hd]
  -- and it sends every variable to a variable, so it leaves a spent item spent
  have hvar : ∀ (υ : S.Srt) (q : α υ), ∃ w : α υ, μ υ q = Term.var w := by
    intro υ q
    by_cases hqx : (⟨υ, q⟩ : Sigma α) = ⟨τ, x⟩
    · obtain rfl : υ = τ := congrArg Sigma.fst hqx
      obtain rfl : q = x := by simpa using hqx
      exact ⟨z, hμx⟩
    · by_cases hqy : (⟨υ, q⟩ : Sigma α) = ⟨τ, y⟩
      · obtain rfl : υ = τ := congrArg Sigma.fst hqy
        obtain rfl : q = y := by simpa using hqy
        exact ⟨z, hμy⟩
      · exact ⟨q, hfixμ ⟨υ, q⟩ hqx hqy⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.ded X (fun _ : ι => Term.var x),
        List.mem_append_left _ (mem_append_of_mem_cons_ne h.1 (by simp)), by rw [
          XItem.substFo_ded_apply, hμx]⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.ded Y (fun _ : ι => Term.var y),
        List.mem_append_left _ (mem_append_of_mem_cons_ne h.2.1 (by simp)), by rw [
          XItem.substFo_ded_apply, hμy]⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨⟨τ, w⟩, hwxs, by rw [hμw]⟩)
  · exact List.mem_append_left _ (List.mem_map.mpr
      ⟨XItem.norm (fun _ : ι => Term.var x), List.mem_append_right _ (by simp), by rw [
        XItem.substFo_norm_apply, hμx]⟩)
  · refine xTestOnly_of_items fun it hit => ?_
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      rcases List.mem_append.mp hjt with hd | hd
      · by_cases hjL : jt ∈ [XItem.ded X (fun _ : ι => Term.var x),
            XItem.ded Y (fun _ : ι => Term.var y),
            XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hjL
          rcases hjL with rfl | rfl | rfl
          · exact Or.inl (by rw [XItem.substFo_ded_apply, hμx]; simp)
          · exact Or.inl (by rw [XItem.substFo_ded_apply, hμy]; simp)
          · -- a second copy of the test's equality, which the rule has just spent (finding 147)
            refine Or.inr (Or.inl ?_)
            rw [XItem.substFo_eq_apply, hμx, hμy]
            exact ⟨z, rfl, rfl⟩
        · by_cases hjsp : XItem.IsTestSpent jt
          · exact Or.inr (Or.inl (isTestSpent_substFo_of_var hvar hjsp))
          · have havoid := h.2.2.2 jt (mem_cons_of_mem_append hd) hjL hjsp
            rw [XItem.substFo_eq_self fun p hp => hfixμ p
              (fun hcc => havoid p (mem_xTestVars_iff.mpr (Or.inr (Or.inr (Or.inl hcc))))
                (Or.inl (Or.inl hp)))
              (fun hcc => havoid p (mem_xTestVars_iff.mpr (Or.inr (Or.inr (Or.inr hcc))))
                (Or.inl (Or.inl hp)))]
            exact Or.inr (Or.inr fun p hp hpt => havoid p (by rwa [hperm] at hpt) hp)
      · obtain rfl : jt = XItem.norm (fun _ : ι => Term.var x) := by simpa using hd
        exact Or.inl (by rw [XItem.substFo_norm_apply, hμx]; simp)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain rfl := hxsw p hp
      exact Or.inl (by rw [hμw]; simp)

/-- **And so `Constrain` leaves a standard system standard.** The dichotomy picks the branch, and
in the one where the rule fires at the test the two premises that do the work are the rule's own:
`hmgu`, which says the unifier is *most general* and so keeps one of the two variables rather than
inventing a term, and `hμimg`, which says it puts no variable of its support in its own image and
so rules out the degenerate reading where the mgu fixes a variable the step still records. -/
theorem XStandard.constrain [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt}
    {u v : Val S α ι υ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨υ, u i, v i⟩ : Rule S α)])
    (h : XStandard X Y x y (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XStandard X Y x y (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  -- at every reading that does not list the equality, the eight rules' argument
  have key : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)},
      (XItem.eq u v : XItem S α ι) ∉ L → ¬ XItem.IsTestSpent (XItem.eq u v : XItem S α ι) →
      XStdFrame X' Y' x' y' (Γ₁ ++ XItem.eq u v :: Γ₂) L →
      XStdFrame X' Y' x' y' (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) L :=
    fun hL hsp hfr => hfr.constrain_away hL hsp hsupp hxs hμvars
  by_cases hsp : XItem.IsTestSpent (XItem.eq u v : XItem S α ι)
  · -- the rule fires at an equality it has already solved: its mgu is the identity
    obtain ⟨z, rfl, rfl⟩ := hsp
    have hid : ∀ (ν : S.Srt) (q : α ν), μ ν q = Term.var q := by
      intro ν q
      have hθ : UnifiesAll (Term.idSubst : Subst S α α)
          [(⟨υ, (fun _ : ι => Term.var z) (Classical.arbitrary ι),
            (fun _ : ι => Term.var z) (Classical.arbitrary ι)⟩ : Rule S α)] := by
        intro e he
        obtain rfl := List.mem_singleton.mp he
        exact rfl
      have hgen := (hmgu (Classical.arbitrary ι)).general _ hθ ν q
      rw [Term.subst_id] at hgen
      exact hgen.symm
    have hxsempty : ∀ p ∈ xs, False := fun p hp =>
      hμimg p hp p (by rw [hid]; simp) hp
    have hsp' : XItem.IsTestSpent
        (XItem.eq (fun _ : ι => Term.var z) (fun _ : ι => Term.var z) : XItem S α ι) :=
      ⟨z, rfl, rfl⟩
    have keySpent : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)},
        (XItem.eq (fun _ : ι => Term.var z) (fun _ : ι => Term.var z) : XItem S α ι) ∉ L →
        XStdFrame X' Y' x' y' (Γ₁ ++ XItem.eq (fun _ : ι => Term.var z)
          (fun _ : ι => Term.var z) :: Γ₂) L →
        XStdFrame X' Y' x' y' (xSubstFo μ (Γ₁ ++ Γ₂ ++
          [XItem.norm (fun _ : ι => Term.var z)]) ++ xRecordsFo xs μ) L :=
      fun hL hfr => hfr.constrain_spent hsp' hid hxsempty hL
    rcases h with h | (h | h) | (h | h | h | h)
    · refine Or.inl (XStdA.of_frame (keySpent ?_ h.frame))
      -- form (a)'s equality compares the test's two variables, which are distinct
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (hc | hc | hc)
      · exact absurd hc (by simp)
      · exact absurd hc (by simp)
      · obtain rfl : τ = υ := (eq_sort_eq hc).symm
        obtain ⟨hz₁, hz₂⟩ := eq_eq_eq hc
        have h₁ : z = x := eq_of_val_var_eq hz₁
        have h₂ : z = y := eq_of_val_var_eq hz₂
        exact hxy (by rw [← h₁, ← h₂])
    · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (keySpent (by simp) h.frame))))
    · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (keySpent (by simp) h.frame))))
    · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (keySpent (by simp) h.frame))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (keySpent (by simp) h.frame)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (XStdC.of_frame (keySpent (by simp) h.frame))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (XStdC.of_frame (keySpent (by simp) h.frame))))))
  rcases h with h | (h | h) | (h | h | h | h)
  · by_cases hL : (XItem.eq u v : XItem S α ι) ∈ [XItem.ded X (fun _ : ι => Term.var x),
        XItem.ded Y (fun _ : ι => Term.var y),
        XItem.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y)]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hL | hL | hL
      · exact absurd hL (by simp)
      · exact absurd hL (by simp)
      · obtain rfl : τ = υ := (eq_sort_eq hL).symm
        obtain ⟨rfl, rfl⟩ := eq_eq_eq hL
        -- the unifier identifies the test's two variables
        have hid : μ τ x = μ τ y := by
          have h0 : Val.isubst (diag μ) (fun _ : ι => Term.var x) (Classical.arbitrary ι)
              = Val.isubst (diag μ) (fun _ : ι => Term.var y) (Classical.arbitrary ι) :=
            congrFun hunif _
          simpa [diag] using h0
        rcases mgu_var_cases hxy.symm (hmgu (Classical.arbitrary ι)) with hμx | hμx
        · -- it keeps `x`, and the record it writes is `y ↦ x`
          have hμy : μ τ y = Term.var x := hid ▸ hμx
          have hzxs : (⟨τ, x⟩ : Sigma α) ∉ xs := fun hc =>
            hμimg _ hc ⟨τ, x⟩ (by rw [hμx]; simp) hc
          have hwxs : (⟨τ, y⟩ : Sigma α) ∈ xs := by
            by_contra hc
            rw [hsupp _ hc] at hμy
            exact hxy (by simpa using hμy.symm)
          exact Or.inr (Or.inl (Or.inl (xStdB_of_constrain (fun _ => Iff.rfl) hμx hμy
            hzxs hwxs hsupp hxs h)))
        · -- or it keeps `y`, and the record is `x ↦ y`
          have hμy : μ τ y = Term.var y := hid ▸ hμx
          have hzxs : (⟨τ, y⟩ : Sigma α) ∉ xs := fun hc =>
            hμimg _ hc ⟨τ, y⟩ (by rw [hμy]; simp) hc
          have hwxs : (⟨τ, x⟩ : Sigma α) ∈ xs := by
            by_contra hc
            rw [hsupp _ hc] at hμx
            exact hxy (by simpa using hμx)
          exact Or.inr (Or.inl (Or.inr (xStdB_of_constrain (fun _ => Or.comm) hμx hμy
            hzxs hwxs hsupp hxs h)))
    · exact Or.inl (XStdA.of_frame (key hL hsp h.frame))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (key (by simp) hsp h.frame))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (key (by simp) hsp h.frame))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (key (by simp) hsp h.frame))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key (by simp) hsp h.frame)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key (by simp) hsp h.frame))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (key (by simp) hsp h.frame))))))

end Constrain

section Relate

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {L : List (XItem S α ι)}

/-- **`Relate` leaves the frame as it was.** The rule substitutes nothing: it appends a constraint
on the value of an environment rule, the equation between the fresh name it gives that constraint
and the rule's recipe, and the normalisation condition. So the listed items are where they were, and
the three new ones mention only what the environment rule mentions (`rule_avoids`) and the name the
rule mints, which is fresh for the system and so none of the four. -/
theorem XStdFrame.relate {Γ : XSystem S α ι} {υ : S.Srt} {X₀ : α υ} {M₀ : Term S α υ}
    {t₀ : Val S α ι υ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (h : XStdFrame X Y x y Γ L) :
    XStdFrame X Y x y (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]) L where
  mem := fun it hit => List.mem_append_left _ (h.mem it hit)
  shape := h.shape
  names := h.names
  covers := h.covers
  only := by
    obtain ⟨htvars, hMvars⟩ := rule_avoids h.testFresh hrule
    have hX₀' : (⟨υ, X₀⟩ : Sigma α) ∉ xTestVars X Y x y := fun hc => hX₀ (h.mem_xVars _ hc)
    refine xTestOnly_of_items fun it hit => ?_
    rcases List.mem_append.mp hit with hc | hc
    · exact h.cases_item hc
    · refine Or.inr (Or.inr fun p hp hpt => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · rcases hp with (hp | hp) | hp
        · exact htvars p hpt hp
        · exact absurd hp (by simp [XItem.recipeVars])
        · obtain rfl : p = (⟨υ, X₀⟩ : Sigma α) := (Option.some.inj hp).symm
          exact hX₀' hpt
      · rcases hp with (hp | hp) | hp
        · exact absurd hp (by simp [XItem.valVars])
        · rcases hp with hp | hp
          · simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
            exact hX₀' (hp ▸ hpt)
          · exact hMvars p hpt hp
        · exact absurd hp (by simp [XItem.intro])
      · rcases hp with (hp | hp) | hp
        · exact htvars p hpt hp
        · exact absurd hp (by simp [XItem.recipeVars])
        · exact absurd hp (by simp [XItem.intro, XItem.bound])

/-- **And so `Relate` leaves a standard system standard.** -/
theorem XStandard.relate [Nonempty ι] {Γ : XSystem S α ι} {υ : S.Srt} {X₀ : α υ} {M₀ : Term S α υ}
    {t₀ : Val S α ι υ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (h : XStandard X Y x y Γ) :
    XStandard X Y x y (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]) := by
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (h.frame.relate hrule hX₀))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (h.frame.relate hrule hX₀))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (h.frame.relate hrule hX₀))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.relate hrule hX₀))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (h.frame.relate hrule hX₀)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (XStdC.of_frame (h.frame.relate hrule hX₀))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (XStdC.of_frame (h.frame.relate hrule hX₀))))))

end Relate

/-! ## `Narrowing` leaves the shape as it was

The rule replaces a redex throughout the system and then substitutes the unifier. Neither reaches
the test: the items a shape lists have a **bare variable** for their value, and a variable holds no
redex (`ElemRepl.not_matches_var`), so the replacement leaves them alone; and the unifier's support
and images stay inside the redex and the matched rule's left-hand side, neither of which mentions a
name of the test — the rule's because its variables are fresh for the system, the redex's because it
is an application and the only values mentioning a test name are bare variables.

The rule reaches its target in two moves — the replacement and then the unifier — and only the
second is one of the two substitutions the frame's lemmas cover, so the replacement gets its own
(`XStdFrame.narrows`). What that turns on is one bound: a replacement puts nothing new in a term
beyond the variables of what it substitutes
(`varFinset_synReplaces_subset`, `allVars_narrows_cases`), and `ρ.target`'s variables are the
matched rule's, which are fresh for the system.

One thing worth noting about the corollary: the rule's own premises name none of the four, so a
single application of the frame lemma — read at arbitrary names — serves all seven readings. That is
the frame paying for itself a second time.
-/

section Narrow

/-- **A replacement leaves a bare variable alone**, a variable holding no redex. -/
theorem synReplaces_var_eq {ρ : ElemRepl S α} {υ : S.Srt} {z : α υ} {u : Term S α υ}
    (h : SynReplaces ρ (Term.var z) u) : u = Term.var z := by
  cases h with
  | var _ => rfl
  | hit hσ hm => exact absurd hm ElemRepl.not_matches_var

/-- **So it leaves an item a shape lists alone.** -/
theorem narrows_eq_of_isTestShape {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (hsh : XItem.IsTestShape it) (h : XItem.Narrows ρ it jt) : jt = it := by
  cases h with
  | pub w => rfl
  | ded Z hr =>
    obtain ⟨z, rfl⟩ := hsh
    exact congrArg _ (funext fun i => synReplaces_var_eq (hr i))
  | eq hu hv =>
    obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := hsh
    exact congrArg₂ _ (funext fun i => synReplaces_var_eq (hu i))
      (funext fun i => synReplaces_var_eq (hv i))
  | neq hu hv => exact absurd hsh not_false
  | know M hr => exact absurd hsh not_false
  | eqn Zs M N => exact absurd hsh not_false
  | norm t => rfl
  | solFo z t => rfl
  | solSo Z M => rfl

/-- **A value a shape's item carries is a bare variable**, which is what `measVals` reads of it. -/
theorem exists_var_of_mem_measVals {it : XItem S α ι} (hsh : XItem.IsTestShape it)
    {q : (υ : S.Srt) × Val S α ι υ} (hq : q ∈ XItem.measVals it) :
    ∃ z : α q.1, q.2 = fun _ => Term.var z := by
  cases it with
  | ded Z t =>
    obtain ⟨z, rfl⟩ := hsh
    simp only [XItem.measVals, List.mem_singleton] at hq
    subst hq
    exact ⟨z, rfl⟩
  | eq u v =>
    obtain ⟨⟨z, rfl⟩, ⟨w, rfl⟩⟩ := hsh
    simp only [XItem.measVals, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    exacts [⟨z, rfl⟩, ⟨w, rfl⟩]
  | solFo z t => exact absurd hq (by simp [XItem.measVals])
  | solSo Z M => exact absurd hq (by simp [XItem.measVals])
  | norm t => exact absurd hq (by simp [XItem.measVals])
  | _ => exact absurd hsh not_false

variable [DecidableEq (Sigma α)]

/-- **And the normalisation conditions it appends mention only the redex's variables.** -/
theorem allVars_mem_xNorms {ρ : ElemRepl S α} {it : XItem S α ι}
    (hit : it ∈ xNorms (ι := ι) ρ) {p : Sigma α} (hp : p ∈ XItem.allVars it) :
    p ∈ (Term.app ρ.head rfl ρ.args).varFinset := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hit
  rcases hp with (hp | hp) | hp
  · obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
    simp only [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by simpa using hpj⟩
  · exact absurd hp (by simp [XItem.recipeVars])
  · exact absurd hp (by simp [XItem.intro, XItem.bound])


/-- **So an application that is a term of the system mentions no name of the test.** The items that
mention one have a bare variable for their value, and a variable has no application among its
nodes — which is why `Narrowing`'s redex, and with it its unifier, keeps clear of the test. -/
theorem redex_avoids {Γ : XSystem S α ι} {L : List (XItem S α ι)} {τ : S.Srt} {X Y x y : α τ}
    (h : XStdFrame X Y x y Γ L) {υ : S.Srt} {f : S.Op} {hf : S.resSort f = υ}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {i : ι}
    (hst : (⟨υ, Term.app f hf ws⟩ : STerm S α) ∈ xSt Γ i) :
    ∀ p ∈ xTestVars X Y x y, p ∉ (Term.app f hf ws).varFinset := by
  intro p hp hpr
  obtain ⟨q, hq, hsub⟩ := Set.mem_iUnion₂.mp hst
  obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp hq
  -- the name is a variable of the item's value, so the item is one the shape lists
  have hpv : p ∈ XItem.allVars it :=
    Or.inl (Or.inl (vars_subset_valVars_of_mem_measVals hqit
      (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr
        (Term.varFinset_subset_of_mem_subterms hsub hpr)⟩)))
  -- so the item is one the shape lists, and its value is a bare variable
  obtain ⟨z, hz⟩ := exists_var_of_mem_measVals
    (h.isTestShape_of_mem_allVars hit hp hpv) hqit
  rw [hz] at hsub
  simp only [Term.subterms_var, Set.mem_singleton_iff] at hsub
  obtain ⟨rfl, hc⟩ := Sigma.mk.injEq .. ▸ hsub
  exact absurd (eq_of_heq hc) (by simp)


/-- **A replacement puts nothing new in a term** beyond the variables of what it substitutes. -/
theorem varFinset_synReplaces_subset {ρ : ElemRepl S α} :
    ∀ {υ : S.Srt} {t u : Term S α υ}, SynReplaces ρ t u →
      u.varFinset ⊆ t.varFinset ∪ ρ.target.varFinset := by
  intro υ t u h
  induction h with
  | var z => exact Finset.subset_union_left
  | @hit υ' t' hσ hm =>
    subst hσ
    exact Finset.subset_union_right
  | @miss υ' f hf ts us hnm hall ih =>
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hpi⟩ := hp
    rcases Finset.mem_union.mp (ih i hpi) with hc | hc
    · refine Finset.mem_union_left _ ?_
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hc⟩
    · exact Finset.mem_union_right _ hc

/-- **So the replacement puts nothing new in an item** either. -/
theorem allVars_narrows_cases {ρ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ it jt) {p : Sigma α} (hp : p ∈ XItem.allVars jt) :
    p ∈ XItem.allVars it ∨ p ∈ ρ.target.varFinset := by
  have hval : ∀ {υ : S.Srt} {t t' : Val S α ι υ}, (∀ i, SynReplaces ρ (t i) (t' i)) →
      p ∈ Val.vars t' → p ∈ Val.vars t ∨ p ∈ ρ.target.varFinset := by
    intro υ t t' hr hpt
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpt
    rcases Finset.mem_union.mp (varFinset_synReplaces_subset (hr i)
      (Finset.mem_coe.mp hpi)) with hc | hc
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hc⟩)
    · exact Or.inr hc
  cases h with
  | pub w => exact Or.inl hp
  | ded Z hr =>
    rcases hp with (hp | hp) | hp
    · exact (hval hr hp).imp (fun hc => Or.inl (Or.inl hc)) id
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  | eq hu hv =>
    rcases hp with (hp | hp) | hp
    · rcases hp with hp | hp
      · exact (hval hu hp).imp (fun hc => Or.inl (Or.inl (Or.inl hc))) id
      · exact (hval hv hp).imp (fun hc => Or.inl (Or.inl (Or.inr hc))) id
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  | neq hu hv =>
    rcases hp with (hp | hp) | hp
    · rcases hp with hp | hp
      · exact (hval hu hp).imp (fun hc => Or.inl (Or.inl (Or.inl hc))) id
      · exact (hval hv hp).imp (fun hc => Or.inl (Or.inl (Or.inr hc))) id
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  | know M hr =>
    rcases hp with (hp | hp) | hp
    · exact (hval hr hp).imp (fun hc => Or.inl (Or.inl hc)) id
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)
  | eqn Zs M N => exact Or.inl hp
  | norm t => exact Or.inl hp
  | solFo z t => exact Or.inl hp
  | solSo Z M => exact Or.inl hp


/-- **The frame travels along the replacement.** The listed items are left alone, so they are still
there; and an item of the target is either one of the normalisation conditions the rule appends —
which mention only the redex's variables — or the replacement of an item of the source, which is
listed if its original was and avoids the four names if its original did, a replacement putting
nothing new in an item beyond the matched rule's right-hand side. -/
theorem XStdFrame.narrows {Γ Γ'' : XSystem S α ι} {L : List (XItem S α ι)} {τ : S.Srt}
    {X Y x y : α τ} {ρ : ElemRepl S α} (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (htgt : ∀ p ∈ xTestVars X Y x y, p ∉ ρ.target.varFinset)
    (hargs : ∀ p ∈ xTestVars X Y x y, p ∉ (Term.app ρ.head rfl ρ.args).varFinset)
    (h : XStdFrame X Y x y Γ L) :
    XStdFrame X Y x y (Γ'' ++ xNorms (ι := ι) ρ) L where
  shape := h.shape
  names := h.names
  covers := h.covers
  mem := by
    intro it hit
    obtain ⟨jt, hjt, hr⟩ := exists_mem_of_forall₂_left hnar (h.mem it hit)
    rw [← narrows_eq_of_isTestShape (h.shape it hit) hr]
    exact List.mem_append_left _ hjt
  only := by
    refine xTestOnly_of_items fun it hit => ?_
    rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, hr⟩ := exists_mem_of_forall₂_right hnar hc
      by_cases hjL : jt ∈ L
      · rw [narrows_eq_of_isTestShape (h.shape jt hjL) hr]
        exact Or.inl hjL
      by_cases hjsp : XItem.IsTestSpent jt
      · rw [narrows_eq_of_isTestShape (XItem.IsTestShape.of_isTestSpent hjsp) hr]
        exact Or.inr (Or.inl hjsp)
      · refine Or.inr (Or.inr fun p hp hpt => ?_)
        rcases allVars_narrows_cases hr hp with hcc | hcc
        · exact h.only jt hjt hjL hjsp p hpt hcc
        · exact htgt p hpt hcc
    · exact Or.inr (Or.inr fun p hp hpt => hargs p hpt (allVars_mem_xNorms hc hp))

/-- **So `Narrowing` leaves the frame as it was.** The replacement first, then the unifier — whose
support and images stay inside the redex and the matched rule's left-hand side, neither of which
mentions a name of the test. -/
theorem XStdFrame.narrowing {Γ Γ'' : XSystem S α ι} {L : List (XItem S α ι)} {τ : S.Srt}
    {X Y x y : α τ} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
    {xs : List (Sigma α)} {i₀ : ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hst : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ i₀)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (h : XStdFrame X Y x y Γ L) :
    XStdFrame X Y x y (xSubstFo μ (Γ'' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) L := by
  -- neither the redex nor the matched rule mentions a name of the test
  have hargs := redex_avoids h hst
  have hlavoid : ∀ p ∈ xTestVars X Y x y, p ∉ l.varFinset :=
    fun p hp hc => hlfresh p hc (h.mem_xVars p hp)
  have hunion : ∀ p ∈ xTestVars X Y x y,
      p ∉ ((Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset) := by
    intro p hp hc
    rcases Finset.mem_union.mp hc with hc' | hc'
    exacts [hargs p hp hc', hlavoid p hp hc']
  -- so neither does the unifier
  have hfixμ : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 :=
    fun p hp => hsupp p fun hc => hunion p hp (hxs p hc)
  have himgμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro q hq p hp hpt
    by_cases hqxs : q ∈ xs
    · exact hunion p hpt (hμvars q hqxs p hp)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hq hpt
  have hA : XStdFrame X Y x y (Γ'' ++ xNorms (ι := ι) ρ) L :=
    h.narrows hnar (fun p hp hc => hlavoid p hp (hrvars hc)) hargs
  refine hA.substFo hfixμ himgμ (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨jt, hjt, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      refine Or.inr (Or.inr ?_)
      rintro p ((hp | hp) | hp) hpt
      · obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
        exact hunion p hpt (hμvars q hq p (by simpa using hpj))
      · exact absurd hp (by simp [XItem.recipeVars])
      · obtain rfl : p = (⟨q.1, q.2⟩ : Sigma α) := (Option.some.inj hp).symm
        exact hunion _ hpt (hxs q hq)
  · rw [← hA.fix_substFo hfixμ it hit]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨it, hA.mem it hit, rfl⟩)


/-- **And so `Narrowing` leaves a standard system standard.** -/
theorem XStandard.narrowing [Nonempty ι] {Γ Γ'' : XSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
    {xs : List (Sigma α)} {i₀ : ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ'')
    (hrvars : ρ.target.varFinset ⊆ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hst : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : STerm S α) ∈ xSt Γ i₀)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ.head rfl ρ.args).varFinset ∪ l.varFinset)
    (h : XStandard X Y x y Γ) :
    XStandard X Y x y (xSubstFo μ (Γ'' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) := by
  -- the rule's own premises name none of the four, so one application serves every reading
  have key : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)}, XStdFrame X' Y' x' y' Γ L →
      XStdFrame X' Y' x' y' (xSubstFo μ (Γ'' ++ xNorms (ι := ι) ρ) ++ xRecordsFo xs μ) L :=
    fun hfr => hfr.narrowing hnar hrvars hlfresh hst hsupp hxs hμvars
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (key h.frame))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (key h.frame))))))

end Narrow

/-! ## The two `Context` rules: the insertion

Both read the system cut in two and insert a block at the cut, then substitute the values. The
second move is one of the two the frame's lemmas cover; the first is a pure insertion, and the frame
travels along it for the one reason an insertion can give — the items inserted mention none of the
four names.

That is read off the block itself (`allVars_block₂_avoids`, `allVars_block₁_avoids`): its
constraints are on names the rule mints and on the decomposition's own terms, its normalisation
conditions on the same terms, its equation between two readings of the context, and — at
`Context-1` — the rule it publishes, whose value is either a subterm of one of the matched terms or
ground. The decomposition's terms are fresh for the system (`hqfresh`); the recipes are the system's
own environment rules' at the holes standing for the matched terms (`rcp_avoids`) and freshly minted
names or closed public constants elsewhere (`rcp'_avoids`).

Both rules are in, and as with `Narrowing` their premises name none of the four, so one application
at arbitrary names serves all seven readings.
-/

section Insert

variable [DecidableEq (Sigma α)] {τ : S.Srt} {X Y x y : α τ} {L : List (XItem S α ι)}

/-- **The frame travels along an insertion** whose items mention none of the four names. -/
theorem XStdFrame.insert {Γ₁ Γ₂ B : XSystem S α ι}
    (hB : ∀ it ∈ B, ∀ p ∈ XItem.allVars it, p ∉ xTestVars X Y x y)
    (h : XStdFrame X Y x y (Γ₁ ++ Γ₂) L) : XStdFrame X Y x y (Γ₁ ++ B ++ Γ₂) L where
  shape := h.shape
  names := h.names
  covers := h.covers
  mem := by
    intro it hit
    rcases List.mem_append.mp (h.mem it hit) with hc | hc
    · exact List.mem_append_left _ (List.mem_append_left _ hc)
    · exact List.mem_append_right _ hc
  only := by
    refine xTestOnly_of_items fun it hit => ?_
    rcases List.mem_append.mp hit with hc | hc
    · rcases List.mem_append.mp hc with hc' | hc'
      · exact h.cases_item (List.mem_append_left _ hc')
      · exact Or.inr (Or.inr (hB it hc'))
    · exact h.cases_item (List.mem_append_right _ hc)


/-- **The recipes a `Context` block uses mention none of the four names**: at a hole standing for
one of the `lᵢ` the recipe is an environment rule's, and at the others it is a name the rule has
just minted, fresh for the system. -/
theorem rcp_avoids [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀} {d : Decomp l}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    (hfr : XTestFresh X Y x y (Γ₁ ++ Γ₂))
    (hmemx : ∀ p ∈ xTestVars X Y x y, p ∈ xVars (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂)) :
    ∀ q ∈ d.pars, ∀ p ∈ (rcp q.1 q.2).varFinset,
      p ∉ xTestVars X Y x y := by
  intro q hq p hp hpt
  simp only [Decomp.pars, List.append_assoc, List.mem_append] at hq
  rcases hq with hc | hc
  · exact (rule_avoids hfr (hrules q hc)).2 p hpt hp
  · rw [hfresh q (List.mem_append.mpr hc), Term.varFinset_var, Finset.mem_singleton] at hp
    exact hYnew q (List.mem_append.mpr hc) (hp ▸ hmemx p hpt)

/-- **And so do a `Context-2` block's items.** The constraints are on names the rule mints and on
the decomposition's own terms; the normalisation conditions on the same terms; the equation between
two readings of the context, whose variables come from the recipes. All three are fresh for the
system, and the four names are the system's own. -/
theorem allVars_block₂_avoids [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    (hfr : XTestFresh X Y x y (Γ₁ ++ Γ₂))
    (hmemx : ∀ p ∈ xTestVars X Y x y, p ∈ xVars (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars) :
    ∀ it ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p ∈ XItem.allVars it,
      p ∉ xTestVars X Y x y := by
  have hrcp := rcp_avoids hfr hmemx hrules hfresh hYnew
  have hterm : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xTestVars X Y x y :=
    fun q hq p hp hpt => hqfresh q hq p hp (hmemx p hpt)
  intro it hit p hp hpt
  simp only [Decomp.block₂, List.append_assoc, List.mem_append] at hit
  rcases hit with hc | hc
  · -- a constraint the block opens with
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hqp : q ∈ d.pars := by
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_left _ hq)
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact hterm q hqp p (by simpa using hpi) hpt
    · exact absurd hp (by simp [XItem.recipeVars])
    · obtain rfl : p = (⟨q.1, Ys q⟩ : Sigma α) := (Option.some.inj hp).symm
      exact hYnew q (List.mem_append_left _ hq) (hmemx _ hpt)
  rcases hc with hc' | hc'
  · -- a normalisation condition
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc'
    have hqp : q ∈ d.pars := by
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_left _ hq
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact hterm q hqp p (by simpa using hpi) hpt
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · -- the equation between the two readings of the context
    rw [List.mem_singleton] at hc'
    subst hc'
    rcases hp with (hp | hp) | hp
    · exact absurd hp (by simp [XItem.valVars])
    · rcases hp with hp | hp
      · obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx (Finset.mem_coe.mp hp)
        exact hrcp q (d.mem_pars_of_holeIn hq) p hpq hpt
      · obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset ctx' (Finset.mem_coe.mp hp)
        exact hrcp q (hvars' q hq) p hpq hpt
    · -- the binders the equation introduces are names the rule mints
      simp only [XItem.intro, Decomp.binders, List.mem_map, Set.mem_ofPred_eq] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hYnew q (List.mem_append_right _ hq) (hmemx _ hpt)


/-- **The offered recipes of a `Context-1` block mention none of the four names either**: at the
holes standing for the matched terms and their variables they are the same recipes, and at the rest
they are closed public constants. -/
theorem rcp'_avoids [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    (hfr : XTestFresh X Y x y (Γ₁ ++ Γ₂))
    (hmemx : ∀ p ∈ xTestVars X Y x y, p ∈ xVars (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, rcp' q.1 q.2 = cstTerm S α q.1) :
    ∀ q ∈ d.pars, ∀ p ∈ (rcp' q.1 q.2).varFinset,
      p ∉ xTestVars X Y x y := by
  intro q hq p hp hpt
  by_cases hz : q ∈ d.zs
  · rw [hzpub q hz, varFinset_cstTerm] at hp
    exact absurd hp (by simp)
  · have hq' : q ∈ d.ls ++ d.ys := by
      simp only [Decomp.pars, List.append_assoc, List.mem_append] at hq
      rcases hq with hc | hc | hc
      exacts [List.mem_append_left _ hc, List.mem_append_right _ hc, absurd hc hz]
    rw [hsame q hq'] at hp
    exact rcp_avoids hfr hmemx hrules hfresh hYnew q hq p hp hpt

/-- **And so do a `Context-1` block's items.** Besides what `Context-2`'s block carries, this one
publishes the rule the step derives: its recipe is the offered one and its value is the matched
rule's right-hand side, which is either a subterm of one of the matched terms or ground. -/
theorem allVars_block₁_avoids [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    (hfr : XTestFresh X Y x y (Γ₁ ++ Γ₂))
    (hmemx : ∀ p ∈ xTestVars X Y x y, p ∈ xVars (Γ₁ ++ Γ₂))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, rcp' q.1 q.2 = cstTerm S α q.1)
    (hrvars : ∀ p ∈ r.varFinset, p ∉ xVars (Γ₁ ++ Γ₂)) :
    ∀ it ∈ d.block₁ (ι := ι) Ys rcp rcp' r, ∀ p ∈ XItem.allVars it,
      p ∉ xTestVars X Y x y := by
  have hrcp := rcp_avoids hfr hmemx hrules hfresh hYnew
  have hrcp' := rcp'_avoids hfr hmemx hrules hfresh hYnew hsame hzpub
  have hterm : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xTestVars X Y x y :=
    fun q hq p hp hpt => hqfresh q hq p hp (hmemx p hpt)
  intro it hit p hp hpt
  simp only [Decomp.block₁, List.append_assoc, List.mem_append] at hit
  rcases hit with hc | hc | hc
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hqp : q ∈ d.pars := by
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_left _ hq)
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact hterm q hqp p (by simpa using hpi) hpt
    · exact absurd hp (by simp [XItem.recipeVars])
    · obtain rfl : p = (⟨q.1, Ys q⟩ : Sigma α) := (Option.some.inj hp).symm
      exact hYnew q (List.mem_append_left _ hq) (hmemx _ hpt)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
    have hqp : q ∈ d.pars := by
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_left _ hq
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
      exact hterm q hqp p (by simpa using hpi) hpt
    · exact absurd hp (by simp [XItem.recipeVars])
    · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · -- the rule the step publishes
      rcases hp with (hp | hp) | hp
      · obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
        exact hrvars p (by simpa using hpi) (hmemx p hpt)
      · obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx (Finset.mem_coe.mp hp)
        exact hrcp' q (d.mem_pars_of_holeIn hq) p hpq hpt
      · exact absurd hp (by simp [XItem.intro, XItem.bound])
    · -- the equation between the two readings of the context
      rcases hp with (hp | hp) | hp
      · exact absurd hp (by simp [XItem.valVars])
      · rcases hp with hp | hp
        · obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx (Finset.mem_coe.mp hp)
          exact hrcp q (d.mem_pars_of_holeIn hq) p hpq hpt
        · obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx (Finset.mem_coe.mp hp)
          exact hrcp' q (d.mem_pars_of_holeIn hq) p hpq hpt
      · simp only [XItem.intro, Decomp.binders, List.mem_map, Set.mem_ofPred_eq] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact hYnew q (List.mem_append_right _ hq) (hmemx _ hpt)

/-- **So `Context-2` leaves the frame as it was**: the block first, then the unifier — whose support
and images stay inside the matched terms and the values the environment rules give them, neither of
which mentions a name of the test. -/
theorem XStdFrame.context₂ [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (h : XStdFrame X Y x y (Γ₁ ++ Γ₂) L) :
    XStdFrame X Y x y
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) L := by
  -- the problem the unifier reads mentions none of the four names
  have hprob : ∀ q ∈ d.ls, ∀ p ∈ xTestVars X Y x y,
      p ∉ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)) := by
    intro q hq p hp hc
    rcases hc with hc | hc
    · exact (rule_avoids h.testFresh (hrules q hq)).1 p hp hc
    · refine hqfresh q ?_ p (Finset.mem_coe.mp hc) (h.mem_xVars p hp)
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_left _ hq
  have hfixμ : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine hsupp p fun hc => ?_
    obtain ⟨q, hq, hpq⟩ := hxs p hc
    exact hprob q hq p hp hpq
  have himgμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro w hw p hp hpt
    by_cases hwxs : w ∈ xs
    · obtain ⟨q, hq, hpq⟩ := hμvars w hwxs p hp
      exact hprob q hq p hpt hpq
    · rw [hsupp w hwxs, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hw hpt
  -- the block, then the unifier
  have hA : XStdFrame X Y x y (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) L :=
    h.insert (allVars_block₂_avoids h.testFresh h.mem_xVars hrules hfresh hYnew hqfresh hvars')
  refine hA.substFo hfixμ himgμ (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨jt, hjt, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      refine Or.inr (Or.inr ?_)
      rintro p ((hp | hp) | hp) hpt
      · obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
        obtain ⟨q, hq, hpq⟩ := hμvars w hw p (by simpa using hpj)
        exact hprob q hq p hpt hpq
      · exact absurd hp (by simp [XItem.recipeVars])
      · obtain rfl : p = (⟨w.1, w.2⟩ : Sigma α) := (Option.some.inj hp).symm
        obtain ⟨q, hq, hpq⟩ := hxs w hw
        exact hprob q hq _ hpt hpq
  · rw [← hA.fix_substFo hfixμ it hit]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨it, hA.mem it hit, rfl⟩)


/-- **And `Context-1` the same way**, with the block that publishes the rule it derives. -/
theorem XStdFrame.context₁ [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, rcp' q.1 q.2 = cstTerm S α q.1)
    (hrvars : ∀ p ∈ r.varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (h : XStdFrame X Y x y (Γ₁ ++ Γ₂) L) :
    XStdFrame X Y x y
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) L := by
  have hprob : ∀ q ∈ d.ls, ∀ p ∈ xTestVars X Y x y,
      p ∉ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)) := by
    intro q hq p hp hc
    rcases hc with hc | hc
    · exact (rule_avoids h.testFresh (hrules q hq)).1 p hp hc
    · refine hqfresh q ?_ p (Finset.mem_coe.mp hc) (h.mem_xVars p hp)
      simp only [Decomp.pars, List.append_assoc]
      exact List.mem_append_left _ hq
  have hfixμ : ∀ p ∈ xTestVars X Y x y, μ p.1 p.2 = Term.var p.2 := by
    intro p hp
    refine hsupp p fun hc => ?_
    obtain ⟨q, hq, hpq⟩ := hxs p hc
    exact hprob q hq p hp hpq
  have himgμ : ∀ q : Sigma α, q ∉ xTestVars X Y x y →
      ∀ p ∈ (μ q.1 q.2).varFinset, p ∉ xTestVars X Y x y := by
    intro w hw p hp hpt
    by_cases hwxs : w ∈ xs
    · obtain ⟨q, hq, hpq⟩ := hμvars w hwxs p hp
      exact hprob q hq p hpt hpq
    · rw [hsupp w hwxs, Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hw hpt
  have hA : XStdFrame X Y x y (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) L :=
    h.insert (allVars_block₁_avoids h.testFresh h.mem_xVars hrules hfresh hYnew hqfresh hsame
      hzpub hrvars)
  refine hA.substFo hfixμ himgμ (fun it hit => ?_) fun it hit => ?_
  · rcases List.mem_append.mp hit with hc | hc
    · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
      exact Or.inl ⟨jt, hjt, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      refine Or.inr (Or.inr ?_)
      rintro p ((hp | hp) | hp) hpt
      · obtain ⟨j, hpj⟩ := Set.mem_iUnion.mp hp
        obtain ⟨q, hq, hpq⟩ := hμvars w hw p (by simpa using hpj)
        exact hprob q hq p hpt hpq
      · exact absurd hp (by simp [XItem.recipeVars])
      · obtain rfl : p = (⟨w.1, w.2⟩ : Sigma α) := (Option.some.inj hp).symm
        obtain ⟨q, hq, hpq⟩ := hxs w hw
        exact hprob q hq _ hpt hpq
  · rw [← hA.fix_substFo hfixμ it hit]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨it, hA.mem it hit, rfl⟩)


/-! ### And so at every reading -/

/-- **`Context-2` leaves a standard system standard.** -/
theorem XStandard.context₂ [Kinds S] [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (h : XStandard X Y x y (Γ₁ ++ Γ₂)) :
    XStandard X Y x y
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  have key : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)}, XStdFrame X' Y' x' y' (Γ₁ ++ Γ₂) L →
      XStdFrame X' Y' x' y'
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) L :=
    fun hfr => hfr.context₂ hrules hfresh hYnew hqfresh hvars' hsupp hxs hμvars
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (key h.frame))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (key h.frame))))))

/-- **And `Context-1` does.** -/
theorem XStandard.context₁ [Kinds S] [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ υ : S.Srt, Term S α υ → Val S α ι υ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, rcp' q.1 q.2 = cstTerm S α q.1)
    (hrvars : ∀ p ∈ r.varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (h : XStandard X Y x y (Γ₁ ++ Γ₂)) :
    XStandard X Y x y
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  have key : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)}, XStdFrame X' Y' x' y' (Γ₁ ++ Γ₂) L →
      XStdFrame X' Y' x' y'
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) L :=
    fun hfr => hfr.context₁ hrules hfresh hYnew hqfresh hsame hzpub hrvars hsupp hxs hμvars
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (key h.frame))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (key h.frame))))))

end Insert

/-! ## `Discard`

The rule substitutes nothing — it turns an environment rule into an equation — so it looks like
`Relate`. It is not: the equation carries a recipe `N` the rule **found**, legal at the position of
the rule it retires, so `N`'s variables are parameters and constraint names of the prefix and may
*a priori* include the test's own.

What rules that out is the one semantic fact this file needs
(`XDed.exists_fact_of_mem_varFinset`): a variable of a recipe names a fact the derivation uses, and
that fact's value is part of what is derived. A recipe reaching for the test's constraint would
therefore drag that constraint's value — a bare variable among the four names — into the value of
the rule being retired, and that rule mentions none of them.
-/

section Discard

variable [DecidableEq (Sigma α)] [Kinds S] {τ : S.Srt} {X Y x y : α τ}
  {L : List (XItem S α ι)}

/-- **The recipe `Discard` finds mentions none of the four names.** -/
theorem discard_recipe_avoids [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {M N : Term S α υ}
    {t : Val S α ι υ} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (h : XStdFrame X Y x y (Γ₁ ++ XItem.know M t :: Γ₂) L) :
    ∀ p ∈ xTestVars X Y x y, p ∉ N.varFinset := by
  -- the rule being retired mentions none of the four names
  have hknow : ∀ p ∈ xTestVars X Y x y,
      p ∉ XItem.allVars (XItem.know M t : XItem S α ι) :=
    avoids_of_not_isTestShape h.testFresh
      (List.mem_append_right _ (List.mem_cons_self ..)) (not_isTestShape_know M t)
  intro p hp hpN
  obtain ⟨υ₀, M₀, t₀, hk, hp₀, hsub⟩ := XDed.exists_fact_of_mem_varFinset hded hpN
  rcases mem_xFactsSyn_iff.mp hk with hc | ⟨Z, rfl, hc⟩
  · -- an environment rule whose recipe mentions the name: no shape owns one
    exact not_isTestShape_know M₀ t₀
      (h.isTestShape_of_mem_allVars (mem_cons_of_mem_append hc) hp (Or.inl (Or.inr hp₀)))
  · -- or a constraint of the system, whose value the derivation then drags into what it computes
    have hitΓ : (XItem.ded Z t₀ : XItem S α ι) ∈ Γ₁ ++ XItem.know M t :: Γ₂ :=
      mem_cons_of_mem_append hc
    obtain rfl : p = (⟨υ₀, Z⟩ : Sigma α) := by
      simpa using hp₀
    have hL := (mem_of_mem_allVars_of_xTestOnly h.only hitΓ hp
      (Or.inr rfl)).resolve_right (by simp)
    obtain ⟨z, rfl⟩ := h.shape _ hL
    have hz : (⟨υ₀, z⟩ : Sigma α) ∈ XItem.allVars (XItem.ded Z (fun _ : ι => Term.var z)) :=
      Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩))
    exact hknow _ (h.names _ hL _ hz) (Or.inl (Or.inl (hsub
      (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩))))

/-- **So `Discard` leaves the frame as it was.** -/
theorem XStdFrame.discard [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {M N : Term S α υ}
    {t : Val S α ι υ} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (h : XStdFrame X Y x y (Γ₁ ++ XItem.know M t :: Γ₂) L) :
    XStdFrame X Y x y (Γ₁ ++ XItem.eqn [] N M :: Γ₂) L where
  shape := h.shape
  names := h.names
  covers := h.covers
  mem := fun it hit =>
    mem_cons_of_mem_cons_ne (h.mem it hit)
      (ne_of_isTestShape (h.shape it hit) (not_isTestShape_know M t))
  only := by
    have hknow : ∀ p ∈ xTestVars X Y x y,
        p ∉ XItem.allVars (XItem.know M t : XItem S α ι) :=
      avoids_of_not_isTestShape h.testFresh
        (List.mem_append_right _ (List.mem_cons_self ..)) (not_isTestShape_know M t)
    have hN := discard_recipe_avoids hded h
    refine xTestOnly_of_items fun it hit => ?_
    rcases mem_cons_or_eq_of_mem_cons (jt := XItem.know M t) hit with hc | rfl
    · exact h.cases_item hc
    · refine Or.inr (Or.inr fun p hp hpt => ?_)
      rcases hp with (hp | hp) | hp
      · exact absurd hp (by simp [XItem.valVars])
      · rcases hp with hp | hp
        · exact hN p hpt hp
        · exact hknow p hpt (Or.inl (Or.inr hp))
      · exact absurd hp (by simp [XItem.intro])

/-- **And so `Discard` leaves a standard system standard.** -/
theorem XStandard.discard [Nonempty ι] {Γ₁ Γ₂ : XSystem S α ι} {υ : S.Srt} {M N : Term S α υ}
    {t : Val S α ι υ} (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t)
    (h : XStandard X Y x y (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XStandard X Y x y (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  have key : ∀ {X' Y' x' y' : α τ} {L : List (XItem S α ι)},
      XStdFrame X' Y' x' y' (Γ₁ ++ XItem.know M t :: Γ₂) L →
      XStdFrame X' Y' x' y' (Γ₁ ++ XItem.eqn [] N M :: Γ₂) L :=
    fun hfr => hfr.discard hded
  rcases h with h | (h | h) | (h | h | h | h)
  · exact Or.inl (XStdA.of_frame (key h.frame))
  · exact Or.inr (Or.inl (Or.inl (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inl (Or.inr (XStdB.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (XStdC.of_frame (key h.frame))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (XStdC.of_frame (key h.frame))))))

end Discard


/-! ## The whole derivation

Each of the ten rules has been proved at the frame; what is left is the dispatch. A pre-resolution
step is one of `Coalesce`, `Imitate` and `Project` — `Fail` has no target — and a main rule is one
of the six, and in every case the premises the travelling lemma asks for are the rule's **own**.
Two things come from outside: `Coalesce` needs the system well formed, which is how it knows the
constraint it merges has no second copy, and it and `Constrain` need the test's two variables to be
distinct, which is how the test is chosen.

So a standard derivation from a standard system lands on standard systems, and that is the one link
between the tool's `equivTest?` and `prop:syst_resolus`(2)'s forward half: `xStdA_withTest` gives
form (a) at the input, `XStandard.stdStar` carries it to whatever the search reaches, and form (c)
is what the criterion reads there.

The invariant bundle `XSysOk` is what the derivation-level statement takes for its well-formedness,
because that is what travels (`XSysOk.mainStep`, `.preStar`, `.discardStar`); a system a phase of
the procedure reaches has it (`XPhaseOk.toSysOk`).
-/

section Derivation

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {τ : S.Srt} {X Y x y : α τ}
  {R : Rules S α}

/-- **A pre-resolution step leaves a standard system standard.** -/
theorem XStandard.step {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ)
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hstep : XStep Γ (some Δ))
    (h : XStandard X Y x y Γ) : XStandard X Y x y Δ := by
  cases hstep with
  | coalesce hne => exact h.coalesce hwf hxy hne
  | imitate hf hpub Xs ts hXs hXsnd => exact h.imitate hXs
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact h.project hrule hsupp hxs hμvars

/-- **And so does a main rule**, whichever of the six it is. -/
theorem XStandard.mainStep {Γ Δ : XSystem S α ι}
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hstep : XMainStep R Γ Δ)
    (h : XStandard X Y x y Γ) : XStandard X Y x y Δ := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    obtain ⟨i₀, hst⟩ := ht₀st
    exact h.narrowing hnar hrvars hlfresh hst hsupp hxs hμvars
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact h.constrain hxy hunif hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars hmgu
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    refine h.context₁ hrules hfresh (fun q hq hc => hYnew q hq (Or.inl (Or.inl hc)))
      hqfresh hsame (fun q hq => (hzpub q hq).2) ?_ hsupp hxs hμvars
    -- the right-hand side's variables are fresh for the system: it is a strict subterm of one of
    -- the `lᵢ`, whose variables the rule asks to be fresh, or it is closed
    rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hempty, -⟩
    · exact fun p hp => hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
        (Term.varFinset_subset_of_mem_subterms hsub hp)
    · intro p hp
      rw [hempty] at hp
      exact absurd hp (Finset.notMem_empty p)
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
      hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact h.context₂ hrules hfresh (fun q hq hc => hYnew q hq (Or.inl (Or.inl hc)))
      hqfresh hvars' hsupp hxs hμvars
  | relate X₀ hrule hX₀ => exact h.relate hrule hX₀
  | discard hded hN hprec => exact h.discard hded

/-- **A run of pre-resolution rules.** -/
theorem XStandard.preStar {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ)
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hrun : XPreStar Γ Δ)
    (h : XStandard X Y x y Γ) : XStandard X Y x y Δ := by
  induction hrun with
  | refl => exact h
  | @tail Δ Θ hr hstep ih => exact ih.step (xSysWF_of_preStar hwf hr) hxy hstep

/-- **And a run of `Discard` steps**, which asks for nothing: the rule reads an environment rule
and a recipe, and no shape of the test owns either. -/
theorem XStandard.discardStar {Γ Δ : XSystem S α ι} (hrun : XDiscardStar Γ Δ)
    (h : XStandard X Y x y Γ) : XStandard X Y x y Δ := by
  induction hrun with
  | refl => exact h
  | tail _ hstep ih =>
    cases hstep with
    | mk hded hN hprec => exact ih.discard hded

/-- **Definition 4.7 travels along a standard derivation** (the travelling proof, assembled). Each
phase is a main rule on a pre-resolved system, then the pre-resolution rules to saturation, then
`Discard`; the shape survives all three, so a derivation from a system in one of the three forms
lands on a system in one of them. -/
theorem XStandard.stdStar {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hder : XStdStar R Γ Λ)
    (h : XStandard X Y x y Γ) : XStandard X Y x y Λ := by
  induction hder with
  | start hdisc => exact h.discardStar hdisc
  | @phase Δ Θ Λ₁ Λ hd hpre hstep hrun hres hdisc ih =>
    exact ((ih.mainStep hxy hstep).preStar ((hok.stdStar hd).mainStep hstep).wf hxy
      hrun).discardStar hdisc

end Derivation

/-! ## And what the derivation leaves

The criterion reads **form (c)** at its resolved system, and that is not an extra hypothesis: of the
three forms only form (c) survives resolution. Form (a) keeps the equality constraint, which a
resolved system has none of (Definition 4.4's `noEq`), and form (b) keeps two constraints asking for
the *same* variable, which a *pre*-resolved one does not — its constraints cover disjoint sets of
variables. What is left is the four readings of form (c), and that is where finding 145's widening
is finally paid for.
-/

/-- **Two distinct items of a list sit at two distinct positions**, which is how a condition stated
at a decomposition is read at two members. -/
theorem exists_split_of_mem_ne {β : Type} {l : List β} {a b : β} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) :
    (∃ l₁ l₂ l₃, l = l₁ ++ a :: (l₂ ++ b :: l₃)) ∨
      ∃ l₁ l₂ l₃, l = l₁ ++ b :: (l₂ ++ a :: l₃) := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons c t ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · obtain ⟨l₂, l₃, rfl⟩ :=
        List.append_of_mem ((List.mem_cons.mp hb).resolve_left fun hc => hne hc.symm)
      exact Or.inl ⟨[], l₂, l₃, rfl⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha'
        exact Or.inr ⟨[], l₂, l₃, rfl⟩
      · rcases ih ha' hb' with ⟨l₁, l₂, l₃, rfl⟩ | ⟨l₁, l₂, l₃, rfl⟩
        exacts [Or.inl ⟨c :: l₁, l₂, l₃, rfl⟩, Or.inr ⟨c :: l₁, l₂, l₃, rfl⟩]

section Resolved

variable [DecidableEq (Sigma α)] [Nonempty ι] {τ : S.Srt} {X Y x y : α τ} {E R : Rules S α}

/-- **A resolved standard system is in form (c)**, at one of its four readings. -/
theorem XStandard.xStdC_of_resolved {Γ : XSystem S α ι}
    (hXY : (⟨τ, X⟩ : Sigma α) ≠ ⟨τ, Y⟩) (hres : XResolved E R Γ) (h : XStandard X Y x y Γ) :
    XStdC X Y x y Γ ∨ XStdC X Y y x Γ ∨ XStdC Y X x y Γ ∨ XStdC Y X y x Γ := by
  -- form (b) at either orientation: its two constraints ask for one variable, and a pre-resolved
  -- system's constraints cover disjoint sets
  have hnb : ∀ {X' Y' x' y' : α τ}, (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, Y'⟩ →
      XStdB X' Y' x' y' Γ → False := by
    intro X' Y' x' y' hne hbf
    have hitne : (XItem.ded X' (fun _ : ι => Term.var x') : XItem S α ι)
        ≠ XItem.ded Y' (fun _ : ι => Term.var x') :=
      fun hc => hne (Option.some.inj (congrArg XItem.bound hc))
    have hcov : ∀ W : α τ, (⟨τ, x'⟩ : Sigma α) ∈ XItem.covered
        (XItem.ded W (fun _ : ι => Term.var x') : XItem S α ι) :=
      fun W => Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
    rcases exists_split_of_mem_ne hbf.1 hbf.2.1 hitne with
      ⟨Γ₁, Γ₂, Γ₃, hd⟩ | ⟨Γ₁, Γ₂, Γ₃, hd⟩
    · exact Set.disjoint_left.mp (hres.pre.disj Γ₁ Γ₂ Γ₃ _ _ hd) (hcov X') (hcov Y')
    · exact Set.disjoint_left.mp (hres.pre.disj Γ₁ Γ₂ Γ₃ _ _ hd) (hcov Y') (hcov X')
  rcases h with h | (h | h) | h
  · exact absurd (hres.noEq _ h.2.2.1) (not_not_intro trivial)
  · exact (hnb hXY h).elim
  · exact (hnb hXY h).elim
  · exact h

end Resolved

/-! ## The S-equivalence question, read at the system the derivation reaches

The chapter's statement, assembled. Chapter 3's reduction appends `sTest x y`; the encoding carries
that over as Definition 4.7's form (a); the shape travels along the derivation; and at a resolved
system only form (c) survives. So the hypothesis `prop:syst_resolus`(2) makes about `Σ` — resolved
**and standard** — is not an extra assumption on what the procedure produces: it is what the
procedure produces, from the question as chapter 3 poses it.
-/

section Capstone

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {W : ∀ υ : S.Srt, α υ → α υ}
  {E R : Rules S α}

/-- **The encoding of a well-formed system has the invariant bundle** `XSysOk`, which is what a
derivation carries (`XSysOk.stdStar`) and what the travelling proof reads its well-formedness off.
The four components are §4.3's stratification invariant, Proposition 4.19's stratification, §4.1's
separation of the kinds of variable, and Lemma 4.15's condition on what is not pre-resolved. -/
theorem xSysOk_ofCSystemW {Γ : CSystem S α ι} (hW : WFresh W Γ) (hwf : SysWF Γ) :
    XSysOk (ofCSystemW W Γ) :=
  ⟨xSysWF_ofCSystemW hW hwf, xStrat_ofCSystemW hW hwf, sep_ofCSystemW hW hwf,
    xNpsOk_ofCSystemW Γ⟩

/-- **And so the criterion's hypothesis on `Σ` is what the search's output is.** -/
theorem xStdC_of_stdStar_ofCSystemW {Γ₀ : CSystem S α ι} {τ : S.Srt} {x y : α τ}
    {Λ : XSystem S α ι}
    (hW : WFresh W (Γ₀ ++ sTest x y)) (hwf : SysWF (Γ₀ ++ sTest x y))
    (hWx : (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hWy : (⟨τ, W τ y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hx : (⟨τ, x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hy : (⟨τ, y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hder : XStdStar R (ofCSystemW W (Γ₀ ++ sTest x y)) Λ) (hres : XResolved E R Λ) :
    XStdC (W τ x) (W τ y) x y Λ ∨ XStdC (W τ x) (W τ y) y x Λ ∨
      XStdC (W τ y) (W τ x) x y Λ ∨ XStdC (W τ y) (W τ x) y x Λ := by
  have hXY : (⟨τ, W τ x⟩ : Sigma α) ≠ ⟨τ, W τ y⟩ := by
    intro hc
    refine hxy ?_
    have h : W τ x = W τ y := by simpa using hc
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (hW.inj τ x y h)⟩
  exact (XStandard.stdStar (xSysOk_ofCSystemW hW hwf) hxy hder
    (Or.inl (xStdA_ofCSystemW hWx hWy hx hy))).xStdC_of_resolved hXY hres

end Capstone

/-! ## Definition 4.7's arity condition travels (finding 157)

`XStdArity` is the clause of Definition 4.7 the three forms leave out: a constraint the test owns
has **maximal** arity. It is what the forward half spends on the witness' recipe, which has to be
legal *at* the surviving constraint and not merely at the system
(`xRecipe_at_of_dedLevel_eq`). The base case is `xStdArity_ofCSystemW`; this section is the travel.

Two numbers carry it, and §4.3's measure work computes both rule by rule: `nPars`, the number of
parameters the system publishes, and `dedLevel`, the number published before a given constraint. No
rule of the procedure publishes a parameter or takes one away (`xPars_eq_of_step`), so the first is
constant; and every rule either substitutes uniformly, replaces an item by one with the same two
selectors, or inserts items that publish nothing, so the second is constant at every constraint
that survives. The arity condition is the equality of the two, so it travels.
-/

section Arity

/-- **Two systems whose items publish alike publish as many**, which is what a `Narrowing` step
needs: the replacement it applies changes the values and leaves every item's selector where it
was. -/
theorem nPars_congr_par : ∀ {Γ Δ : XSystem S α ι},
    List.Forall₂ (fun it jt => XItem.par jt = XItem.par it) Γ Δ → nPars Δ = nPars Γ
  | [], [], _ => rfl
  | it :: rest, jt :: rest', h => by
    obtain ⟨hh, ht⟩ := List.forall₂_cons.mp h
    have hrec := nPars_congr_par ht
    rw [nPars, nPars, List.filter_cons, List.filter_cons, hh]
    split
    · rw [List.length_cons, List.length_cons, ← nPars, ← nPars, hrec]
    · rw [← nPars, ← nPars, hrec]

variable [DecidableEq (Sigma α)]

/-! ### And the levels, at every constraint that survives

The second number is `dedLevel`, and what has to be said is that no surviving constraint moves.
§4.3 says it for the main rules already (`xLevelsOk_block`, `xLevelsOk_relate`,
`xLevelsOk_discard`, `xLevelsOk_constrain`, `xLevelsOk_narrowing`); the three pre-resolution rules
are what this adds, and all three are the same move — a constraint becomes a **record**, which
publishes nothing and introduces nothing, so `dedLevel?_insert` reads both systems against the one
with neither item in it.
-/

/-- **Replacing an item by one that publishes nothing either moves no parameter**, and moves no
constraint but the two items' own. Both readings go through the system with neither item in it. -/
theorem parLevel_replace {it it' : XItem S α ι} (hpar : XItem.par it = none)
    (hpar' : XItem.par it' = none) (Γ₁ Γ₂ : XSystem S α ι) (q : Sigma α) :
    parLevel (Γ₁ ++ it' :: Γ₂) q = parLevel (Γ₁ ++ it :: Γ₂) q := by
  rw [parLevel, parLevel, parLevel?_insert hpar' Γ₁ Γ₂ q, parLevel?_insert hpar Γ₁ Γ₂ q]

theorem dedLevel_replace {it it' : XItem S α ι} {p : Sigma α} (hpar : XItem.par it = none)
    (hpar' : XItem.par it' = none) (hded : XItem.dedVar it ≠ some p)
    (hded' : XItem.dedVar it' ≠ some p) (Γ₁ Γ₂ : XSystem S α ι) :
    dedLevel (Γ₁ ++ it' :: Γ₂) p = dedLevel (Γ₁ ++ it :: Γ₂) p := by
  rw [dedLevel, dedLevel, dedLevel?_insert hpar' hded' Γ₁ Γ₂,
    dedLevel?_insert hpar hded Γ₁ Γ₂]

/-- **The arity condition travels on two facts**: the number of parameters is the same, and every
constraint the new system still has sat where it sits now. The second is read only at the names the
test owns, and only where they still have a constraint — which is what `XStdArity` says. -/
theorem xStdArity_of_transfer {Γ Δ : XSystem S α ι} {τ : S.Srt} {X Y : α τ}
    (hpars : nPars Δ = nPars Γ)
    (hback : ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xDed Δ → p ∈ xDed Γ)
    (hlev : ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xDed Δ →
      dedLevel Δ p = dedLevel Γ p)
    (h : XStdArity X Y Γ) : XStdArity X Y Δ := fun p hp hpΔ => by
  rw [hpars, hlev p hp hpΔ]
  exact h p hp (hback p hp hpΔ)

/-- **A name the system already mentions is a constraint of the new system only if it was one of
the old** — read at a rule that inserts a block whose constraints are fresh, substitutes the values
and appends the records. That covers `Constrain`, the two `Context` rules and `Narrowing`. -/
theorem mem_xDed_of_insert_substFo {Γ₁ Γ₂ Δ : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {p : Sigma α} (hp : p ∈ xVars (Γ₁ ++ Γ₂))
    (hfr : ∀ jt ∈ Δ, ∀ q : Sigma α, XItem.dedVar jt = some q → q ∉ xVars (Γ₁ ++ Γ₂))
    (hpΔ : p ∈ xDed (xSubstFo μ (Γ₁ ++ Δ ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)) :
    p ∈ xDed (Γ₁ ++ Γ₂) := by
  have hrec : p ∉ xDed (xRecordsFo (ι := ι) xs μ) := by
    intro hc
    obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
    exact (dedVar_ne_of_mem_records p jt hjt).2 hdv
  rw [xDed_append, xDed_substFo, xDed_append, xDed_append] at hpΔ
  rw [xDed_append]
  rcases hpΔ with ((hc | hc) | hc) | hc
  · exact Or.inl hc
  · obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
    exact absurd hp (hfr jt hjt p hdv)
  · exact Or.inr hc
  · exact absurd hc hrec

/-- **A standard system mentions the two names the arity clause is read at**, they being two of the
test's four. -/
theorem XStandard.mem_xVars_pair [Nonempty ι] {Γ : XSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    (h : XStandard X Y x y Γ) :
    ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xVars Γ := by
  intro p hp
  refine h.mem_xVars p ?_
  rcases hp with rfl | hp
  · exact Or.inl rfl
  · rw [Set.mem_singleton_iff] at hp
    exact hp ▸ Or.inr (Or.inl rfl)

/-- **`Relate`'s own constraint is fresh**, so a name the system already mentions is a constraint
of the system the step leaves only if it was one before. -/
theorem mem_xDed_of_relate {Γ : XSystem S α ι} {υ : S.Srt} {X₀ : α υ} {M₀ : Term S α υ}
    {t₀ : Val S α ι υ} {p : Sigma α} (hp : p ∈ xVars Γ)
    (hX₀ : (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hpΔ : p ∈ xDed (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])) :
    p ∈ xDed Γ := by
  rw [xDed_append] at hpΔ
  refine hpΔ.resolve_right fun hc => ?_
  obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
  have hpX₀ : p = (⟨υ, X₀⟩ : Sigma α) := by
    rcases List.mem_cons.mp hjt with rfl | hjt
    · simpa [XItem.dedVar] using hdv.symm
    · rcases List.mem_cons.mp hjt with rfl | hjt
      · exact absurd hdv (by simp [XItem.dedVar])
      · rcases List.mem_cons.mp hjt with rfl | hjt
        · exact absurd hdv (by simp [XItem.dedVar])
        · exact absurd hjt (by simp)
  exact absurd (hpX₀ ▸ hp) hX₀

variable [Kinds S]


/-- **No pre-resolution rule changes the number of parameters**: `Coalesce` turns a constraint into
a record, `Imitate` and `Project` turn one into a record and a block of constraints, and none of the
three is a `pub`. -/
theorem nPars_of_step {Γ Δ : XSystem S α ι} (hstep : XStep Γ (some Δ)) :
    nPars Δ = nPars Γ := by
  cases hstep with
  | coalesce hne => exact nPars_coalesce
  | imitate hf hpub Xs ts hXs hXsnd => exact nPars_imitate
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact nPars_project

/-- **Nor does a main rule change the number of parameters.** `Narrowing` applies a replacement and
appends normalisation conditions, `Constrain` drops an equation and appends one, the two `Context`
rules insert a block of constraints, records and environment rules, `Relate` appends a constraint,
an equation and a normalisation condition, and `Discard` replaces a rule by an equation — and none
of the items any of them inserts is a `pub`. -/
theorem nPars_of_mainStep {R : Rules S α} {Γ Δ : XSystem S α ι} (hstep : XMainStep R Γ Δ) :
    nPars Δ = nPars Γ := by
  have hnorms : ∀ {ρ : ElemRepl S α}, nPars (xNorms (ι := ι) ρ) = 0 :=
    nPars_eq_zero_of_par_none fun jt hjt => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
      rfl
  have hrecs : ∀ {xs : List (Sigma α)} {μ : Subst S α α},
      nPars (xRecordsFo (ι := ι) xs μ) = 0 :=
    nPars_eq_zero_of_par_none par_eq_none_of_mem_records
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    rw [nPars_append, hrecs, nPars_substFo, nPars_append, hnorms,
      nPars_congr_par (hnar.imp fun _ _ h => XItem.par_narrows h)]
    omega
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    rw [nPars_append, hrecs, nPars_substFo, nPars_append, nPars_append, nPars_append,
      nPars_cons_of_par_none (it := XItem.eq (ι := ι) _ _) rfl]
    simp [nPars, XItem.par]
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact nPars_block (par_eq_none_of_mem_block₁ d)
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
      hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact nPars_block (par_eq_none_of_mem_block₂ d)
  | relate X₀ hrule hX₀ =>
    rw [nPars_append]
    simp [nPars, XItem.par]
  | discard hded hN hprec => exact nPars_discard


/-- **And so it travels along a pre-resolution rule.** All three rules turn a constraint into a
record: `Coalesce` into `Y* ↦ X*`, `Imitate` and `Project` into the recipe they guessed, the latter
two inserting a block as well. So a name the test owns either keeps its constraint where it stood —
and `dedLevel_replace` says the position did not move, a record and a block publishing nothing — or
loses it, and then there is nothing to check: a well-formed system binds a variable once, so the
name is gone from `xDed` (`mem_xDed_coalesce`, `mem_xDed_imitate`, `mem_xDed_project`). The fresh
constraints `Imitate`'s block adds cannot be the test's names, those being names the system already
mentions, which is what `hvars` is for. -/
theorem XStdArity.step {Γ Δ : XSystem S α ι} {τ : S.Srt} {X Y : α τ} (hwf : XSysWF Γ)
    (hvars : ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xVars Γ)
    (hstep : XStep Γ (some Δ)) (h : XStdArity X Y Γ) : XStdArity X Y Δ := by
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ υ X₁ X₂ t hne =>
    refine xStdArity_of_transfer nPars_coalesce
      (fun p _ hpΔ => (mem_xDed_coalesce hwf hpΔ).1) (fun p _ hpΔ => ?_) h
    obtain ⟨-, hpX₂⟩ := mem_xDed_coalesce hwf hpΔ
    rw [dedLevel_substSo,
      show Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ by simp,
      show Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ by simp]
    exact dedLevel_replace rfl rfl (fun hc => hpX₂ (by simpa [XItem.dedVar] using hc.symm))
      (by simp [XItem.dedVar]) _ _
  | @imitate Γ₁ Γ₂ υ Z f hf hpub Xs ts hXs hXsnd =>
    have hblock : ∀ p : Sigma α,
        p ∈ xVars (Γ₁ ++ XItem.ded Z (fun j => Term.app f hf fun i => ts i j) :: Γ₂) →
        ∀ jt ∈ (List.ofFn fun i => XItem.ded (Xs i) (ts i) : XSystem S α ι),
          XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
      intro p hp jt hjt
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
      refine ⟨rfl, fun hc => hXs i ?_⟩
      rw [XItem.dedVar, Option.some.injEq] at hc
      rw [← hc] at hp
      exact hp
    refine xStdArity_of_transfer nPars_imitate (fun p hp hpΔ => ?_) (fun p hp hpΔ => ?_) h
    · rcases mem_xDed_imitate hwf hpΔ with ⟨hc, -⟩ | ⟨i, rfl⟩
      · exact hc
      · exact absurd (hvars _ hp) (hXs i)
    · rcases mem_xDed_imitate hwf hpΔ with ⟨hpΓ, hpZ⟩ | ⟨i, rfl⟩
      · rw [dedLevel_substSo,
          show Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo Z (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂
            = Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              (XItem.solSo Z (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂) by simp,
          dedLevel, dedLevel?_insert_block (hblock p (hvars p hp)) Γ₁ _, ← dedLevel]
        exact dedLevel_replace rfl rfl (fun hc => hpZ (by simpa [XItem.dedVar] using hc.symm))
          (by simp [XItem.dedVar]) _ _
      · exact absurd (hvars _ hp) (hXs i)
  | @project Γ₁ Γ₂ υ Z t₀ M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
      hxsfresh hμimg hμvars hmgu =>
    refine xStdArity_of_transfer nPars_project
      (fun p _ hpΔ => (mem_xDed_project hwf hpΔ).1) (fun p _ hpΔ => ?_) h
    obtain ⟨hpΓ, hpZ⟩ := mem_xDed_project hwf hpΔ
    have hmid : p ∈ xDed (Γ₁ ++ Γ₂) := by
      rw [xDed_append] at hpΓ ⊢
      refine hpΓ.imp (fun hc => hc) fun hc => ?_
      simp only [xDed, Set.mem_ofPred_eq, List.map_cons, List.mem_cons, XItem.dedVar,
        Option.some.injEq] at hc
      exact hc.resolve_left fun hc' => hpZ hc'
    rw [dedLevel, dedLevel?_append_of_mem _ _ _ (by
        rw [xDed_substFo, xDed_substSo,
          xDed_eq_of_dedVar_none (it := XItem.solSo (ι := ι) Z M) rfl Γ₁ Γ₂]
        exact hmid), ← dedLevel, dedLevel_substFo, dedLevel_substSo]
    exact dedLevel_replace rfl rfl (fun hc => hpZ (by simpa [XItem.dedVar] using hc.symm))
      (by simp [XItem.dedVar]) _ _

/-- **And along a main rule.** Four of the six insert a block whose constraints are fresh and
substitute, which is `mem_xDed_of_insert_substFo` for the constraints and §4.3's own level lemmas
for the positions (`xLevelsOk_constrain`, `dedLevel_context₁`, `dedLevel_context₂`,
`xLevelsOk_narrowing`); `Relate` appends a fresh constraint at the end and `Discard` replaces a rule
by an equation, neither of which any old constraint notices. -/
theorem XStdArity.mainStep {R : Rules S α} {Γ Δ : XSystem S α ι} {τ : S.Srt} {X Y : α τ}
    (hvars : ∀ p ∈ ({(⟨τ, X⟩ : Sigma α), ⟨τ, Y⟩} : Set (Sigma α)), p ∈ xVars Γ)
    (hstep : XMainStep R Γ Δ) (h : XStdArity X Y Γ) : XStdArity X Y Δ := by
  have hpars : nPars Δ = nPars Γ := nPars_of_mainStep hstep
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact xStdArity_of_transfer hpars (fun p _ hpΔ => mem_xDed_narrowing hnar hpΔ)
      (fun p _ hpΔ => (xLevelsOk_narrowing hnar).2 p (mem_xDed_narrowing hnar hpΔ) hpΔ) h
  | @constrain Γ₁ Γ₂ υ u v μ xs hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    have heq : xDed (Γ₁ ++ XItem.eq u v :: Γ₂) = xDed (Γ₁ ++ Γ₂) :=
      xDed_eq_of_dedVar_none (it := XItem.eq (ι := ι) u v) rfl Γ₁ Γ₂
    exact xStdArity_of_transfer hpars (fun p _ hpΔ => heq ▸ mem_xDed_constrain hpΔ)
      (fun p _ hpΔ => xLevelsOk_constrain.2 p (heq ▸ mem_xDed_constrain hpΔ) hpΔ) h
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    refine xStdArity_of_transfer hpars
      (fun p hp hpΔ => mem_xDed_of_insert_substFo (hvars p hp) (fun jt hjt q hc => ?_) hpΔ)
      (fun p hp _ => dedLevel_context₁ d
        (fun q hq hcv => hYnew q hq (Or.inl (Or.inl hcv))) (hvars p hp)) h
    obtain ⟨q', hq', rfl⟩ := dedVar_of_mem_block₁ d jt hjt q hc
    exact fun hcv => hYnew q' (List.mem_append_left _ hq') (Or.inl (Or.inl hcv))
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs
      hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    refine xStdArity_of_transfer hpars
      (fun p hp hpΔ => mem_xDed_of_insert_substFo (hvars p hp) (fun jt hjt q hc => ?_) hpΔ)
      (fun p hp _ => dedLevel_context₂ d
        (fun q hq hcv => hYnew q hq (Or.inl (Or.inl hcv))) (hvars p hp)) h
    obtain ⟨q', hq', rfl⟩ := dedVar_of_mem_block₂ d jt hjt q hc
    exact fun hcv => hYnew q' (List.mem_append_left _ hq') (Or.inl (Or.inl hcv))
  | relate X₀ hrule hX₀ =>
    exact xStdArity_of_transfer hpars
      (fun p hp hpΔ => mem_xDed_of_relate (hvars p hp) hX₀ hpΔ)
      (fun p hp hpΔ => xLevelsOk_relate.2 p (mem_xDed_of_relate (hvars p hp) hX₀ hpΔ) hpΔ) h
  | discard hded hN hprec =>
    have heq := xDed_of_discardStep (XDiscardStep.mk hded hN hprec)
    exact xStdArity_of_transfer hpars (fun p _ hpΔ => heq ▸ hpΔ)
      (fun p _ hpΔ => xLevelsOk_discard.2 p (heq ▸ hpΔ) hpΔ) h

/-- **And a run of `Discard` steps**, which asks nothing of the test at all: the rule replaces a
rule of `Φ` by an equation, and no constraint is a rule of `Φ`. -/
theorem XStdArity.discardStar {Γ Δ : XSystem S α ι} {τ : S.Srt} {X Y : α τ}
    (hrun : XDiscardStar Γ Δ) (h : XStdArity X Y Γ) : XStdArity X Y Δ := by
  induction hrun with
  | refl => exact h
  | @tail Δ Θ hr hstep ih =>
    cases hstep with
    | mk hded hN hprec =>
      have heq := xDed_of_discardStep (XDiscardStep.mk hded hN hprec)
      exact xStdArity_of_transfer nPars_discard (fun p _ hpΔ => heq ▸ hpΔ)
        (fun p _ hpΔ => xLevelsOk_discard.2 p (heq ▸ hpΔ) hpΔ) ih

/-! ### And so along a whole standard derivation

The two run-level statements carry the standardness with them, because that is where the arity
clause gets the one thing it needs of the test's names at each stage: that the system **mentions**
them (`XStandard.mem_xVars`). Nothing else about the shape is read.
-/

/-- **A run of pre-resolution rules.** -/
theorem XStdArity.preStar [Nonempty ι] {Γ Δ : XSystem S α ι} {τ : S.Srt} {X Y x y : α τ}
    (hwf : XSysWF Γ) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hrun : XPreStar Γ Δ)
    (hstd : XStandard X Y x y Γ) (h : XStdArity X Y Γ) : XStdArity X Y Δ := by
  induction hrun with
  | refl => exact h
  | @tail Δ Θ hr hstep ih =>
    exact ih.step (xSysWF_of_preStar hwf hr) (hstd.preStar hwf hxy hr).mem_xVars_pair hstep

/-- **Definition 4.7's arity clause travels along a standard derivation.** With
`xStdArity_ofCSystemW` for the base case, the test's constraints are of maximal arity at every
system the search reaches — which is what `xRecipe_at_of_dedLevel_eq` spends to make the witness'
recipe legal *at* the surviving constraint and not merely at the system (finding 157). -/
theorem XStdArity.stdStar [Nonempty ι] {Γ Λ : XSystem S α ι} {R : Rules S α} {τ : S.Srt}
    {X Y x y : α τ} (hok : XSysOk Γ) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hder : XStdStar R Γ Λ) (hstd : XStandard X Y x y Γ) (h : XStdArity X Y Γ) :
    XStdArity X Y Λ := by
  induction hder with
  | start hdisc => exact h.discardStar hdisc
  | @phase Δ Θ Λ₁ Λ hd hpre hstep hrun hres hdisc ih =>
    have hstdΔ : XStandard X Y x y Δ := hstd.stdStar hok hxy hd
    exact ((ih.mainStep hstdΔ.mem_xVars_pair hstep).preStar
      ((hok.stdStar hd).mainStep hstep).wf hxy hrun
      (hstdΔ.mainStep hxy hstep)).discardStar hdisc

/-- **And the arity clause holds at everything the derivation reaches**, from the question chapter
3 poses: `xStdArity_ofCSystemW` is the base case and `XStdArity.stdStar` the travel. This is
Definition 4.7's `ar(X*) = ar(Y*) = k₀` discharged rather than assumed, and with
`xRecipe_at_of_dedLevel_eq` it is what makes the witness' recipe legal *at* the test's surviving
constraint (finding 157). -/
theorem xStdArity_of_stdStar_ofCSystemW [Nonempty ι] {W : ∀ υ : S.Srt, α υ → α υ}
    {R : Rules S α} {Γ₀ : CSystem S α ι} {τ : S.Srt} {x y : α τ} {Λ : XSystem S α ι}
    (hW : WFresh W (Γ₀ ++ sTest x y)) (hwf : SysWF (Γ₀ ++ sTest x y))
    (hWx : (⟨τ, W τ x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hWy : (⟨τ, W τ y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hx : (⟨τ, x⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hy : (⟨τ, y⟩ : Sigma α) ∉ xVars (ofCSystemW W Γ₀))
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hder : XStdStar R (ofCSystemW W (Γ₀ ++ sTest x y)) Λ) :
    XStdArity (W τ x) (W τ y) Λ := by
  have hXY : (⟨τ, W τ x⟩ : Sigma α) ≠ ⟨τ, W τ y⟩ := by
    intro hc
    refine hxy ?_
    have h : W τ x = W τ y := by simpa using hc
    rw [Sigma.mk.injEq]
    exact ⟨rfl, heq_of_eq (hW.inj τ x y h)⟩
  exact XStdArity.stdStar (xSysOk_ofCSystemW hW hwf) hxy hder
    (Or.inl (xStdA_ofCSystemW hWx hWy hx hy)) (xStdArity_ofCSystemW hWx hWy hXY)

end Arity

end Procedure
