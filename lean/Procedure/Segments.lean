import Procedure.Covering
import Procedure.Deduc
import Procedure.Twin

/-!
# The system as three segments

A reading of §4.1's systems in which the algorithm's **position in it** is part of the
state. A system is carried as three lists rather than one,

```
seen | fresh | todo
```

the thesis' `Σ` being their concatenation: `seen` is what the procedure has worked
over, `fresh`
is what is new since it last passed, and `todo` is what it has not reached. The two frontiers
replace the two devices §4.1 and §4.5 use to say the same things by hand — a creation order on `Φ`,
and a cut index into the frame — and they are **data** rather than side conditions, so a rule
restricted to a segment cannot be applied outside it: there is nothing to check.

**What the reading is for.** Three things the chapter states extensionally become structural.

* *Saturation for the pre-resolution rules* is `fresh = []` (`Saturated`), so a **phase** runs until
  the middle segment is empty, and need not be imposed on derivations from outside.
* *"The rule most recently added"*, which clause (3) needed a creation order on `Φ` to name, is the
  item at a frontier.
* *The arity of a constraint* is read in `seen` alone (`dedLevel_flatten_of_mem_seen`), so fixing a
  constraint's arity and then moving the frontier cannot disturb it.

**What `seen` claims, and what it does not.** Not that its items are finished: a main rule can
substitute into them (`Narrowing`) or insert before them (`Context-1`). Only that *every rule
instance reading `seen` alone has been considered already*. So the frontier is sound for the weaker
and sufficient reason that a **new instance of a rule must read something new** — the discipline of
semi-naive evaluation rather than of a permanent prefix. What makes that discipline available here
is that the rules' side conditions cannot turn from false to true on their own. Across the ten
rules there are **22 negative premises mentioning the system**, and twenty of them are freshness:
`∉ xVars`, `∉ xIntro`, `∉ xSolved`, constraining the *choice of name* for what the rule introduces
and so immaterial up to renaming (and `xIntro`, `xSolved` only grow, so those turn true to false,
never back). The two that are genuine facts about the system are

* `Fail`'s "no environment rule meets this constraint", which `lem:inv_deduc_local` protects: no
  fact is ever lost, `Discard`'s replay being by a `⪰`-smaller recipe, still legal at the position
  by its own `XRecipeOpen` premise; and
* `Narrowing`'s "the redex is a subterm of no normalised term", which `xNormVals_mono` protects:
  `𝒩` only grows.

`Discard` has **no** negative premise at all — `XDed`, `XRecipeOpen` and `XPrec` are all positive.

**So the procedure rewinds rather than resets.** When a main rule does change an item behind the
frontier, the frontier moves back to it (`rewind`), and `Invariant.lean`'s `eq_of_synReplaces` — a
syntactic replacement that finds nothing changes nothing — bounds how far: a `Narrowing` whose redex
occurs in no item of `seen` moves the frontier not at all, and `XItem.Narrows` is a `List.Forall₂`,
so positions survive it pointwise.

**Why a triplet and not a separator item.** A separator inside the list would have to be kept
unique, kept in order, and excluded from every quantification over items — three invariants to carry
and to preserve through every rule. Three fields carry none: the segmentation is a property of the
type.

**What is here.** The type, the flattening, and the facts that make the bookkeeping sound: moving a
frontier either way does not change the system (`flatten_push`, `flatten_retire`, `flatten_rewind`),
and the readings §4.1 needs are local to the prefix. The rules restricted to segments, and the
theorem that a run's phases are the chapter's phases, are not here yet; `PLAN-CH4.md`'s item 3
records what they are to be.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **A system together with the procedure's position in it**: what the procedure has worked
over, what is
new since it last passed, and what it has not reached. -/
structure XSeg (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- Worked over: every rule instance reading these alone has been considered. -/
  seen : XSystem S α ι
  /-- New since the procedure last passed — what a rule instance must read at least one of. -/
  fresh : XSystem S α ι
  /-- Not reached yet. -/
  todo : XSystem S α ι

namespace XSeg

/-- The system the three segments carry: the thesis' `Σ`. -/
def flatten (s : XSeg S α ι) : XSystem S α ι := s.seen ++ s.fresh ++ s.todo

/-- **The procedure at its start**: nothing seen, nothing in hand, everything to come. -/
def ofSystem (Γ : XSystem S α ι) : XSeg S α ι := ⟨[], [], Γ⟩

/-- **And at its end**: everything seen. -/
def allSeen (Γ : XSystem S α ι) : XSeg S α ι := ⟨Γ, [], []⟩

@[simp] theorem flatten_ofSystem (Γ : XSystem S α ι) : (ofSystem Γ).flatten = Γ := by
  simp [flatten, ofSystem]

@[simp] theorem flatten_allSeen (Γ : XSystem S α ι) : (allSeen Γ).flatten = Γ := by
  simp [flatten, allSeen]

/-- **A phase has run its course** when the middle segment is empty: nothing is new, so by the
newness discipline no pre-resolution rule has an instance left to consider. This is the chapter's
"saturated for the pre-resolution rules", read off the state rather than quantified over the
rules. -/
def Saturated (s : XSeg S α ι) : Prop := s.fresh = []

instance (s : XSeg S α ι) : Decidable (Saturated s) :=
  match h : s.fresh with
  | [] => isTrue h
  | _ :: _ => isFalse (by simp [Saturated, h])

@[simp] theorem saturated_ofSystem (Γ : XSystem S α ι) : Saturated (ofSystem Γ) := rfl

@[simp] theorem saturated_allSeen (Γ : XSystem S α ι) : Saturated (allSeen Γ) := rfl

/-! ## Moving the frontiers does not change the system

The three moves of the procedure. `push` takes the next unreached item into the working segment;
`retire` puts a worked item behind the frontier; `rewind` brings the frontier back to a position a
main rule has disturbed. All three leave `flatten` alone, which is what makes the segmentation
bookkeeping rather than content: the algorithm's position moves, the system does not.
-/

/-- Take the next unreached item in hand. -/
def push : XSeg S α ι → Option (XSeg S α ι)
  | ⟨_, _, []⟩ => none
  | ⟨A, B, it :: C⟩ => some ⟨A, B ++ [it], C⟩

/-- Put the first new item behind the frontier: every instance reading it and `seen` has been
considered. -/
def retire : XSeg S α ι → Option (XSeg S α ι)
  | ⟨_, [], _⟩ => none
  | ⟨A, it :: B, C⟩ => some ⟨A ++ [it], B, C⟩

/-- **Bring the frontier back to position `k`**, making everything from there on new again. This is
what a main rule costs when it changes an item the procedure had already worked over: not a reset, a
rewind to the first item it touched. -/
def rewind (k : ℕ) (s : XSeg S α ι) : XSeg S α ι :=
  ⟨s.seen.take k, s.seen.drop k ++ s.fresh, s.todo⟩

theorem flatten_push {s t : XSeg S α ι} (h : push s = some t) : t.flatten = s.flatten := by
  obtain ⟨A, B, C⟩ := s
  cases C with
  | nil => simp [push] at h
  | cons it C =>
    simp only [push, Option.some.injEq] at h
    subst h
    simp [flatten]

theorem flatten_retire {s t : XSeg S α ι} (h : retire s = some t) : t.flatten = s.flatten := by
  obtain ⟨A, B, C⟩ := s
  cases B with
  | nil => simp [retire] at h
  | cons it B =>
    simp only [retire, Option.some.injEq] at h
    subst h
    simp [flatten]

@[simp] theorem flatten_rewind (k : ℕ) (s : XSeg S α ι) : (rewind k s).flatten = s.flatten := by
  simp only [flatten, rewind, ← List.append_assoc, List.take_append_drop]

/-- **`push` is available exactly while something is unreached.** -/
theorem push_isSome_iff {s : XSeg S α ι} : (push s).isSome ↔ s.todo ≠ [] := by
  obtain ⟨A, B, C⟩ := s
  cases C <;> simp [push]

/-- **And `retire` exactly while the phase has not run its course.** -/
theorem retire_isSome_iff {s : XSeg S α ι} : (retire s).isSome ↔ ¬ Saturated s := by
  obtain ⟨A, B, C⟩ := s
  cases B <;> simp [retire, Saturated]

/-- **A rewind that reaches no further than the frontier is no rewind**: the main rule that changed
nothing behind it leaves the procedure where it was. -/
@[simp] theorem rewind_length_seen (s : XSeg S α ι) : rewind s.seen.length s = s := by
  obtain ⟨A, B, C⟩ := s
  simp [rewind]

/-- **And one to the start puts the whole system back in hand.** -/
@[simp] theorem rewind_zero (s : XSeg S α ι) :
    rewind 0 s = ⟨[], s.seen ++ s.fresh, s.todo⟩ := by
  simp [rewind]

/-- **A rewound state is saturated only if it did not move and was saturated**: rewinding is exactly
what reopens a phase. -/
theorem saturated_rewind_iff {k : ℕ} {s : XSeg S α ι} :
    Saturated (rewind k s) ↔ s.seen.length ≤ k ∧ Saturated s := by
  simp [Saturated, rewind, List.drop_eq_nil_iff]

/-! ## The recipe a step records does not disturb what the procedure has seen

Each of `Coalesce`, `Imitate` and `Project` resolves one constraint and records a recipe for its
variable, leaving behind the second-order substitution `oneSubst X M`. If the constraint is the one
the procedure has in hand, `X` is a variable `fresh` introduces, and a well-formed system
mentions it
nowhere earlier — so **that** substitution is the identity on `seen`, which is carried across
untouched.

**Which is not the whole of a pre-resolution step, for `Project`.** `Coalesce` and `Imitate` do
nothing else: their result is `xSubstSo (oneSubst X M)` of a system they have otherwise only
rearranged, so neither ever moves the frontier. `Project` also applies its **first-order** unifier
`μ` to the whole system and appends `xRecordsFo xs μ` at the end. A first-order substitution acts on
*values*, and `μ`'s support is confined only to the variables of the two values it unifies — the
constraint's and the rule's — not to anything about position. So a `Project` can change an item
behind the frontier, and measurably does: with `norm g(y)` behind the frontier and `f(y)` in hand,
the step that meets `f(y)` with a ground rule `w ▷ f(n)` leaves `norm g(n)`.

`Project` therefore rewinds, and is bounded the same way `Narrowing` is, by
`xSubstFo_eq_self_of_fix`: a unifier that moves nothing among `seen`'s value variables fixes `seen`.
`substFoFresh` below is that reading of the step, with the records going to `todo` because they are
appended past everything.

What is taken as a hypothesis here is the freshness itself, `X ∉ xVars seen`, which is the honest
statement of what the segmentation needs. Deriving it from `XSysWF` of the flattened system is the
next obligation: `xVars` is `xValVars ∪ recipeVars ∪ xIntro`, and the three disjuncts want,
respectively, that a well-formed system mentions no introduced variable in a value, that
`not_mem_varFinset_of_xRecipeOpen` covers a recipe standing in `seen`, and that each variable is
introduced once (`XSysWF.intro_ne`). `Twin.lean`'s `not_mem_xVars_of_mem_xSolved_xExtras` is the
same argument for a variable the richer twin *solves*, and it takes the first of the three as a
separate hypothesis rather than deriving it — so that one is an input, not a consequence.
-/

section Substitution

/-- **The segmentation after a step that records a recipe**: the substitution acts on what the
procedure
has in hand and on what is ahead of it, and `seen` is carried across unchanged. -/
def substSoFresh (θ : Subst S α α) (s : XSeg S α ι) : XSeg S α ι :=
  ⟨s.seen, xSubstSo θ s.fresh, xSubstSo θ s.todo⟩

@[simp] theorem seen_substSoFresh (θ : Subst S α α) (s : XSeg S α ι) :
    (substSoFresh θ s).seen = s.seen := rfl

/-- **Recording a recipe neither ends a phase nor reopens one.** -/
@[simp] theorem saturated_substSoFresh_iff {θ : Subst S α α} {s : XSeg S α ι} :
    Saturated (substSoFresh θ s) ↔ Saturated s := by
  simp [Saturated, substSoFresh, xSubstSo]

/-! ### And the unifier, when it moves nothing the procedure has seen -/

/-- **The segmentation after a step that also unifies**: the first-order substitution acts on what
is in hand and on what is ahead, and the records go to `todo`, since `XStep.project` appends them
past everything. `seen` is carried across — on the hypothesis that the unifier moves nothing it
has, which for `Project` is a real condition and not bookkeeping. -/
def substFoFresh (μ : Subst S α α) (recs : XSystem S α ι) (s : XSeg S α ι) : XSeg S α ι :=
  ⟨s.seen, xSubstFo μ s.fresh, xSubstFo μ s.todo ++ recs⟩

@[simp] theorem seen_substFoFresh (μ : Subst S α α) (recs : XSystem S α ι) (s : XSeg S α ι) :
    (substFoFresh μ recs s).seen = s.seen := rfl

/-- **Unifying neither ends a phase nor reopens one**, the records landing past the frontier. -/
@[simp] theorem saturated_substFoFresh_iff {μ : Subst S α α} {recs : XSystem S α ι}
    {s : XSeg S α ι} : Saturated (substFoFresh μ recs s) ↔ Saturated s := by
  simp [Saturated, substFoFresh, xSubstFo]

section Fix

variable [DecidableEq (Sigma α)]

/-- **The variable a constraint ahead of the frontier introduces is mentioned nowhere behind
it** — which is the freshness `flatten_substSoFresh_oneSubst` wants, for the variable a
pre-resolution step resolves.

`xVars` is `xValVars ∪ recipeVars ∪ xIntro`, and two of the three disjuncts come from
well-formedness. For `xIntro` it is `not_mem_xIntro_of_intro`: what an item introduces is introduced
neither before nor after it. For `recipeVars` it is `exists_intro_of_mem_recipeVars`, which sends a
variable of a recipe of `Γ₁` back to an item of `Γ₁` that introduces it — `XSysWF.append_inv`
supplying the well-formedness of the prefix — so that disjunct collapses into the first.

The third, `xValVars`, is a **hypothesis**: `XSysWF` constrains an item's `ruleVars` and its
recipes, not the variables of a constraint's own value, so that a second-order variable never
occurs in a value is the separation of §4.1's three kinds of variable and not a consequence of
stratification. `Twin.lean`'s `not_mem_xVars_of_mem_xSolved_xExtras` takes the same condition as its
own separate hypothesis `hsep`, for the same reason. -/
theorem not_mem_xVars_of_ded_later [Kinds S] {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X t :: Γ₂))
    (hval : (⟨τ, X⟩ : Sigma α) ∉ xValVars Γ₁) :
    (⟨τ, X⟩ : Sigma α) ∉ xVars Γ₁ := by
  have hintro : (⟨τ, X⟩ : Sigma α) ∉ xIntro Γ₁ :=
    (not_mem_xIntro_of_intro hwf (by simp [XItem.intro, XItem.bound])).1
  rintro ((hp | hp) | hp)
  · exact hval hp
  · obtain ⟨jt, hjt, hp'⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨it, hit, hpi, -⟩ :=
      exists_intro_of_mem_recipeVars (XSysWF.append_inv hwf) hjt hp'
    exact hintro (mem_xIntro_of_mem hit hpi)
  · exact hintro hp

/-- **A substitution that fixes `seen`'s variables leaves the segmentation in place**: the
flattened system is the substituted one, and the frontier has not moved. -/
theorem flatten_substSoFresh {θ : Subst S α α} {s : XSeg S α ι}
    (h : ∀ p ∈ xVars s.seen, θ p.1 p.2 = Term.var p.2) :
    (substSoFresh θ s).flatten = xSubstSo θ s.flatten := by
  have hs : List.map (XItem.substSo θ) s.seen = s.seen := xSubstSo_eq_self_of_fix h
  simp only [flatten, substSoFresh, xSubstSo, List.map_append, hs]

/-- **And so does the substitution a pre-resolution step records**, as soon as the variable it
resolves is one the procedure has not seen — which is the case when the constraint resolved is
the one in
hand, since that constraint is what introduces the variable. -/
theorem flatten_substSoFresh_oneSubst {τ : S.Srt} {X : α τ} {N : Term S α τ} {s : XSeg S α ι}
    (h : (⟨τ, X⟩ : Sigma α) ∉ xVars s.seen) :
    (substSoFresh (oneSubst X N) s).flatten = xSubstSo (oneSubst X N) s.flatten :=
  flatten_substSoFresh fun p hp =>
    oneSubst_of_ne X N p.2 fun hc => h (by rw [← hc]; exact hp)

/-- **A unifier that moves nothing among `seen`'s values leaves the segmentation in place**, the
flattened system being the substituted one with the records appended — which is the shape
`XStep.project`'s result has. -/
theorem flatten_substFoFresh {μ : Subst S α α} {recs : XSystem S α ι} {s : XSeg S α ι}
    (hfix : ∀ p ∈ xValVars s.seen, μ p.1 p.2 = Term.var p.2) :
    (substFoFresh μ recs s).flatten = xSubstFo μ s.flatten ++ recs := by
  have hs : List.map (XItem.substFo μ) s.seen = s.seen := xSubstFo_eq_self_of_fix hfix
  simp only [flatten, substFoFresh, xSubstFo, List.map_append, hs, List.append_assoc]

/-- **A pre-resolution step on the constraint in hand leaves `seen` alone.** The principal item is
the head of `fresh`, so the variable the step resolves is one the middle segment introduces, and
`not_mem_xVars_of_ded_later` makes the recipe the step records the identity behind the frontier: the
procedure's position is where it was, and `saturated_substSoFresh_iff` says the phase is where
it was
too. For `Coalesce` and `Imitate` this is the whole step, so those two never move the frontier;
`Project` records a recipe too but also unifies, for which see `substFoFresh`. -/
theorem flatten_substSoFresh_head [Kinds S] {s : XSeg S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {B : XSystem S α ι} {N : Term S α τ}
    (hhead : s.fresh = XItem.ded X t :: B) (hwf : XSysWF s.flatten)
    (hval : (⟨τ, X⟩ : Sigma α) ∉ xValVars s.seen) :
    (substSoFresh (oneSubst X N) s).flatten = xSubstSo (oneSubst X N) s.flatten := by
  have hf : s.seen ++ XItem.ded X t :: (B ++ s.todo) = s.flatten := by
    simp only [flatten, hhead, List.append_assoc, List.cons_append]
  exact flatten_substSoFresh_oneSubst
    (not_mem_xVars_of_ded_later (Γ₂ := B ++ s.todo) (hf ▸ hwf) hval)

end Fix

end Substitution

/-! ## The readings §4.1 needs are local to the prefix

What makes the frontier meaningful: a constraint's arity is the number of parameters published
before it, so once the constraint is behind the frontier its arity is fixed by `seen` alone and no
later move can disturb it. This is the property clause (3) and §4.5's cut were reaching for by hand.
-/

@[simp] theorem nPars_flatten (s : XSeg S α ι) :
    nPars s.flatten = nPars s.seen + nPars s.fresh + nPars s.todo := by
  simp [flatten, Nat.add_assoc]

section Levels

variable [DecidableEq (Sigma α)]

/-- **A constraint behind the frontier has the arity `seen` gives it**, whatever comes
later. -/
theorem dedLevel_flatten_of_mem_seen (s : XSeg S α ι) (p : Sigma α) (h : p ∈ xDed s.seen) :
    dedLevel s.flatten p = dedLevel s.seen p := by
  rw [flatten, List.append_assoc]
  exact dedLevel_append_of_mem s.seen _ p h

/-- **And a new one has the arity the prefix up to it gives**, likewise. -/
theorem dedLevel_flatten_of_mem_fresh (s : XSeg S α ι) (p : Sigma α) (h : p ∈ xDed s.fresh) :
    dedLevel s.flatten p = dedLevel (s.seen ++ s.fresh) p := by
  have hmem : p ∈ xDed (s.seen ++ s.fresh) := by
    simp only [xDed, List.map_append, List.mem_append, Set.mem_ofPred_eq] at h ⊢
    exact Or.inr h
  rw [flatten]
  exact dedLevel_append_of_mem (s.seen ++ s.fresh) s.todo p hmem

/-! ### A recipe legal at the frontier stays legal

What is scoped to the **prefix** is the *legality* of a recipe: `XRecipeOpen Γ₁ M` and
`xCovered Γ₁`, which is definitional rather than a theorem — `XRecipeOpen Γ M` is
`RecipeIn (xPars Γ ∪ xDed Γ) M`, a predicate on `Γ` alone. That is the chapter's arity discipline: a
constraint of arity `k` can only be met by a recipe over the first `k` parameters.

**It does not follow that the rules read only the prefix, and they do not.** `Project`'s `hrule` is
`XRule (Γ₁ ++ ded X _ :: Γ₂) M t` — the environment rule may stand *after* the constraint, the arity
discipline bounding the recipe and not the rule's position. `Fail`'s `hnorule` quantifies over the
whole system for the same reason, and so do `Discard`'s `hded` and the two `Context` rules'
`hrules`. Counted over the ten rules, the premises that mention a suffix are: 1 for `Imitate`, 4 for
`Project`, 1 for `Fail`, 3 for `Constrain`, 8 each for the two `Context` rules and 2 for `Discard` —
most of them freshness or well-formedness of the result, but the `XRule` and `XDed` ones are a
genuine search over the whole system.

So the procedure localises three of the four things a rule reads and not the fourth:

| what a rule reads | scope |
|---|---|
| its principal item | the head of `fresh` — localised by the state |
| a recipe's legality | the prefix — localised, and definitionally so |
| **which environment rules exist** | the **whole** system — *not* localisable |
| freshness of the names it invents | the whole system, but immaterial up to renaming |

`Compute.segPreSteps` is built accordingly: its `Project` branch searches the whole flattened system
for the rule, keeping only the position of the *principal* item fixed. And it is why a `Context-1`
step, which inserts a rule at a position of its choosing, can make an earlier constraint resolvable
again.

What is proved below is the part that does hold: what the prefix established stays established as
the frontier advances.
-/

section Recipes

variable [Kinds S]

theorem xRecipeOpen_flatten_of_seen {s : XSeg S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipeOpen s.seen M) : XRecipeOpen s.flatten M := by
  refine RecipeIn.mono (fun p hp => ?_) h
  rcases hp with hp | hp
  · exact Or.inl (by rw [flatten, xPars_append, xPars_append]; exact Or.inl (Or.inl hp))
  · exact Or.inr (by rw [flatten, xDed_append, xDed_append]; exact Or.inl (Or.inl hp))

/-- **And one legal in hand likewise.** -/
theorem xRecipeOpen_flatten_of_fresh {s : XSeg S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipeOpen (s.seen ++ s.fresh) M) : XRecipeOpen s.flatten M := by
  refine RecipeIn.mono (fun p hp => ?_) h
  rcases hp with hp | hp
  · exact Or.inl (by rw [flatten, xPars_append]; exact Or.inl hp)
  · exact Or.inr (by rw [flatten, xDed_append]; exact Or.inl hp)

end Recipes

end Levels

end XSeg

/-! ## A main rule can move the frontier, and how far

`Narrowing` is the rule that reaches everywhere: it replaces a redex `t₀ = f(args)` throughout the
system, so an item the procedure had already worked over can change and the frontier has to come
back to
it (`rewind`). How far back is **not** "to the start": `Invariant.lean`'s `eq_of_synReplaces` says a
syntactic replacement that finds nothing changes nothing, and `XItem.Narrows` is a `List.Forall₂`,
so it preserves length and position. The frontier therefore moves back only to the first item whose
values actually contain the redex — and not at all when none does.

What is proved here is that last clause, which is the one the procedure needs to avoid rewinding
gratuitously: a `Narrowing` whose redex occurs nowhere behind the frontier leaves everything behind
it pointwise alone.
-/

section Narrowing

variable {ρ : ElemRepl S α}

/-- **The subterms a `Narrowing` can reach inside an item.** Five of the nine kinds of item a
narrowing leaves alone, by `XItem.Narrows`' own constructors — `pub`, `eqn`, `norm`, `solFo`,
`solSo` — so their values are not collected here even when they have one: `norm` carries a value
and `Narrows` does not touch it. The four that are reached are the constraints, the two kinds of
equation between values, and the environment rules. -/
def XItem.narrowSubterms : XItem S α ι → Set ((τ : S.Srt) × Term S α τ)
  | .ded _ t => ⋃ i, (t i).subterms
  | .eq u v => (⋃ i, (u i).subterms) ∪ ⋃ i, (v i).subterms
  | .neq u v => (⋃ i, (u i).subterms) ∪ ⋃ i, (v i).subterms
  | .know _ t => ⋃ i, (t i).subterms
  | _ => ∅

/-- **A narrowing that finds nothing in an item changes nothing in it**: `eq_of_synReplaces` lifted
from a term to an item. -/
theorem XItem.Narrows.eq_of_free {it it' : XItem S α ι} (h : XItem.Narrows ρ it it')
    (hfree : (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
      ∉ it.narrowSubterms) : it' = it := by
  cases h with
  | pub w => rfl
  | @ded τ X t t' h =>
    simp only [XItem.narrowSubterms, Set.mem_iUnion, not_exists] at hfree
    exact congrArg _ (funext fun i => eq_of_synReplaces (h i) (hfree i))
  | @eq τ u u' v v' hu hv =>
    simp only [XItem.narrowSubterms, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hfree
    obtain ⟨h1, h2⟩ := hfree
    have hu' : u' = u := funext fun i => eq_of_synReplaces (hu i) (h1 i)
    have hv' : v' = v := funext fun i => eq_of_synReplaces (hv i) (h2 i)
    rw [hu', hv']
  | @neq τ u u' v v' hu hv =>
    simp only [XItem.narrowSubterms, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hfree
    obtain ⟨h1, h2⟩ := hfree
    have hu' : u' = u := funext fun i => eq_of_synReplaces (hu i) (h1 i)
    have hv' : v' = v := funext fun i => eq_of_synReplaces (hv i) (h2 i)
    rw [hu', hv']
  | @know τ M t t' h =>
    simp only [XItem.narrowSubterms, Set.mem_iUnion, not_exists] at hfree
    exact congrArg _ (funext fun i => eq_of_synReplaces (h i) (hfree i))
  | eqn Zs M N => rfl
  | norm t => rfl
  | solFo x t => rfl
  | solSo X M => rfl

/-- **And so it leaves a whole redex-free stretch of the system alone.** -/
theorem forall₂_narrows_eq_of_free : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' →
    (∀ it ∈ Γ, (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
      ∉ it.narrowSubterms) → Γ' = Γ
  | _, _, .nil, _ => rfl
  | _, _, .cons hhd htl, hfree => by
    rw [forall₂_narrows_eq_of_free htl fun it hit => hfree it (List.mem_cons_of_mem _ hit),
      hhd.eq_of_free (hfree _ (List.mem_cons_self ..))]

namespace XSeg

/-- **A `Narrowing` whose redex the procedure has not seen does not move the frontier.** The new
system
agrees with the old on its first `seen.length` items, so the segmentation carries over by position
and `rewind` is not needed — which is the clause that keeps a main rule from throwing the whole run
away. -/
theorem seen_eq_of_narrows_free {s : XSeg S α ι} {Γ' : XSystem S α ι}
    (h : List.Forall₂ (XItem.Narrows ρ) s.flatten Γ')
    (hfree : ∀ it ∈ s.seen,
      (⟨S.resSort ρ.head, Term.app ρ.head rfl ρ.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ it.narrowSubterms) :
    Γ'.take s.seen.length = s.seen := by
  have htake : s.flatten.take s.seen.length = s.seen := by
    rw [flatten, List.append_assoc]; exact List.take_left ..
  have hts := List.forall₂_take s.seen.length h
  rw [htake] at hts
  exact forall₂_narrows_eq_of_free hts hfree

end XSeg

end Narrowing

/-! ## The procedure with a constraint in hand

The state every one-position rule starts from. The constraint at the head of `fresh` is the
principal item, and `flatten_inHand` puts it where the chapter's rules expect theirs: after the
prefix they read their side conditions in, before everything else. So each one-position rule is the
chapter's rule at that one split, and the *which-item* search is gone from all four.
-/

/-- **The procedure with a constraint in hand**: the state every one-position rule starts from, the
constraint at the head of `fresh` being the principal item none of them searches for. -/
def inHand (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) : XSeg S α ι :=
  ⟨A, XItem.ded X t :: F, T⟩

@[simp] theorem seen_inHand (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    (inHand A F T X t).seen = A := rfl

/-- **The system it carries**, with the constraint in hand where the chapter's rules expect their
principal item: after the prefix, before everything else. -/
@[simp] theorem flatten_inHand (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    (inHand A F T X t).flatten = A ++ XItem.ded X t :: (F ++ T) := by
  simp [inHand, XSeg.flatten]


/-! ## `Coalesce`, one-directional

`XStep.coalesce` is stated at **two** positions: it finds `ded X₁ t` and, somewhere after it,
`ded X₂ t`, keeps the first — the one of smaller arity — and resolves the second to it. Its
enumerator `Compute.stepCoalesce` accordingly carries two `splits` loops, and §3a of
`PLAN-CH4.md` measured what that costs.

Segmented, the rule has one position. The constraint resolved is the one the procedure has **in
hand**,
the head of `fresh`; the partner is a constraint **behind the frontier**, which is the only place a
constraint on the same term can already stand, since the procedure has worked over everything
there. So
the step is one-directional: the principal item is not searched for at all, and only the partner is.
What the step records is a recipe for the variable the constraint in hand introduces, so by
`flatten_substSoFresh_oneSubst` it leaves `seen` untouched.

`xStep_coalesceSeg` is the statement that this is no new rule: the one-directional step on a
segmentation is, after flattening, exactly a step of `XStep.coalesce`.
-/

section Coalesce

variable [DecidableEq (Sigma α)]

/-- **The procedure in hand of a constraint whose partner it has already seen.** -/
def coalesceFrom (A B F T : XSystem S α ι) {τ : S.Srt} (X₁ X₂ : α τ) (t : Val S α ι τ) :
    XSeg S α ι :=
  inHand (A ++ XItem.ded X₁ t :: B) F T X₂ t

/-- **And after the step**: `seen` untouched, the constraint in hand replaced by the record of the
recipe that resolves it, and the recipe substituted through what is still ahead. -/
def coalesceTo (A B F T : XSystem S α ι) {τ : S.Srt} (X₁ X₂ : α τ) (t : Val S α ι τ) :
    XSeg S α ι :=
  ⟨A ++ XItem.ded X₁ t :: B,
    xSubstSo (oneSubst X₂ (Term.var X₁)) (XItem.solSo X₂ (Term.var X₁) :: F),
    xSubstSo (oneSubst X₂ (Term.var X₁)) T⟩

/-- **The step does not move the frontier.** -/
@[simp] theorem seen_coalesceTo (A B F T : XSystem S α ι) {τ : S.Srt} (X₁ X₂ : α τ)
    (t : Val S α ι τ) :
    (coalesceTo A B F T X₁ X₂ t).seen = (coalesceFrom A B F T X₁ X₂ t).seen := rfl

section Sound

variable [Kinds S]

/-- **The one-directional step is a `Coalesce` step.** The only hypotheses are the rule's own — the
two constraints are distinct — and the freshness that `not_mem_xVars_of_ded_later` supplies for a
well-formed system: the variable the constraint in hand introduces is mentioned nowhere behind the
frontier, which is what makes the recorded recipe the identity on `seen`. -/
theorem xStep_coalesceSeg (A B F T : XSystem S α ι) {τ : S.Srt} (X₁ X₂ : α τ) (t : Val S α ι τ)
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hfree : (⟨τ, X₂⟩ : Sigma α) ∉ xVars (A ++ XItem.ded X₁ t :: B)) :
    XStep (coalesceFrom A B F T X₁ X₂ t).flatten
      (some (coalesceTo A B F T X₁ X₂ t).flatten) := by
  have hseen : xSubstSo (oneSubst X₂ (Term.var X₁)) (A ++ XItem.ded X₁ t :: B)
      = A ++ XItem.ded X₁ t :: B :=
    xSubstSo_eq_self_of_fix fun p hp =>
      oneSubst_of_ne X₂ (Term.var X₁) p.2 fun hc => hfree (by rw [← hc]; exact hp)
  have hfrom : (coalesceFrom A B F T X₁ X₂ t).flatten
      = A ++ XItem.ded X₁ t :: (B ++ XItem.ded X₂ t :: (F ++ T)) := by
    simp [coalesceFrom]
  have hto : (coalesceTo A B F T X₁ X₂ t).flatten
      = xSubstSo (oneSubst X₂ (Term.var X₁))
          (A ++ XItem.ded X₁ t :: (B ++ XItem.solSo X₂ (Term.var X₁) :: (F ++ T))) := by
    simp only [coalesceTo, XSeg.flatten]
    conv_lhs => rw [← hseen]
    simp [xSubstSo]
  rw [hfrom, hto]
  exact XStep.coalesce hne

end Sound

end Coalesce

/-! ## `Imitate`, with one position

`XStep.imitate` has one position already — it acts on a single constraint. What the segmentation
adds is that the position is not searched for: it is the head of `fresh`. And it says where the
arguments the attacker must now build should go. The rule inserts them *at* the principal item's
position, so in the segmentation they land at the head of what is **in hand**, not in `todo`: they
are what the procedure works on next. The chapter's depth-first order is thereby read off the state
rather than imposed on derivations from outside.

`Imitate` records a recipe and does nothing else, so by `flatten_substSoFresh_oneSubst` it never
moves the frontier.
-/

section Imitate

variable [DecidableEq (Sigma α)]

/-- **The procedure after an `Imitate`**: `seen` untouched, the arguments the attacker must now
build at
the head of what is in hand, then the record of the recipe that resolves the constraint. -/
def imitateTo (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) {f : S.Op} (hf : S.resSort f = τ)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) : XSeg S α ι :=
  ⟨A,
    xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      ((List.ofFn fun i => XItem.ded (Xs i) (ts i))
        ++ XItem.solSo X (.app f hf fun i => .var (Xs i)) :: F),
    xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i))) T⟩

/-- **The step does not move the frontier.** -/
@[simp] theorem seen_imitateTo (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) {f : S.Op}
    (hf : S.resSort f = τ) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) :
    (imitateTo A F T X hf Xs ts).seen = A := rfl

section Sound

variable [Kinds S]

/-- **The one-position step is an `Imitate` step.** Its hypotheses are the rule's own — the head is
public, the variables invented are fresh and distinct — plus the freshness that makes the recorded
recipe the identity on `seen`, which `not_mem_xVars_of_ded_later` supplies for a well-formed
system. -/
theorem xStep_imitateSeg (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) {f : S.Op}
    (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (A ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: (F ++ T)))
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (hfree : (⟨τ, X⟩ : Sigma α) ∉ xVars A) :
    XStep (inHand A F T X (fun j => .app f hf fun i => ts i j)).flatten
      (some (imitateTo A F T X hf Xs ts).flatten) := by
  have hseen : xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i))) A = A :=
    xSubstSo_eq_self_of_fix fun p hp =>
      oneSubst_of_ne X _ p.2 fun hc => hfree (by rw [← hc]; exact hp)
  have hto : (imitateTo A F T X hf Xs ts).flatten
      = xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
          (A ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i))
            ++ XItem.solSo X (.app f hf fun i => .var (Xs i)) :: (F ++ T)) := by
    simp only [imitateTo, XSeg.flatten]
    conv_lhs => rw [← hseen]
    simp [xSubstSo]
  rw [flatten_inHand, hto]
  exact XStep.imitate hf hpub Xs ts hXs hXsnd

end Sound

end Imitate

/-! ## `Project`, with one position

The rule that does all three things: it records a recipe for the constraint in hand, applies a
first-order unifier `μ` to the whole system, and appends `μ`'s records past everything. In the
segmentation the recipe and the unifier act on what is in hand and ahead, and the records go to
`todo` — which is where appending past everything puts them.

`Project` is the one pre-resolution rule that can move the frontier, because `μ` acts on values and
its support is confined only to the variables of the two values it unifies (§3h of `PLAN-CH4.md`).
So `flatten_projectTo` asks for two things, not one: that the recipe recorded is fresh for `seen`,
and that the unifier moves nothing among `seen`'s values. Under both, the segmentation is a reading
of the step and the frontier stays put.

The rule's own thirteen premises are not restated. `xStep_projectSeg` transports instead: whoever
has a `Project` step at the one split the procedure allows gets a step to the segmented state.
That is
all soundness needs, and it keeps the one-position form from drifting out of step with the rule.
-/

section Project

variable [DecidableEq (Sigma α)]

/-- **The procedure after a `Project`**: the recipe recorded where the constraint stood, the unifier
applied to what is in hand and to what is ahead, and the unifier's records appended past
everything — so, in the segmentation, into `todo`. -/
def projectTo (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (M : Term S α τ)
    (μ : Subst S α α) (recs : XSystem S α ι) : XSeg S α ι :=
  ⟨A,
    xSubstFo μ (xSubstSo (oneSubst X M) (XItem.solSo X M :: F)),
    xSubstFo μ (xSubstSo (oneSubst X M) T) ++ recs⟩

/-- **The step does not move the frontier**, under the hypotheses of `flatten_projectTo`. -/
@[simp] theorem seen_projectTo (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (M : Term S α τ)
    (μ : Subst S α α) (recs : XSystem S α ι) : (projectTo A F T X M μ recs).seen = A := rfl

/-- **The segmented state flattens to the rule's own result.** Two hypotheses, one per substitution
the rule makes: the recipe recorded is fresh for `seen`, and the unifier moves nothing among
`seen`'s values. The first `not_mem_xVars_of_ded_later` supplies for a well-formed system; the
second is a genuine condition on the step, and the reason `Project` is the rule that rewinds. -/
theorem flatten_projectTo (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (M : Term S α τ)
    (μ : Subst S α α) (recs : XSystem S α ι) (hso : (⟨τ, X⟩ : Sigma α) ∉ xVars A)
    (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2) :
    (projectTo A F T X M μ recs).flatten
      = xSubstFo μ (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: (F ++ T))) ++ recs := by
  have hsso : xSubstSo (oneSubst X M) A = A :=
    xSubstSo_eq_self_of_fix fun p hp =>
      oneSubst_of_ne X M p.2 fun hc => hso (by rw [← hc]; exact hp)
  have hsfo : xSubstFo μ A = A := xSubstFo_eq_self_of_fix hfo
  have hA : xSubstFo μ (xSubstSo (oneSubst X M) A) = A := by rw [hsso, hsfo]
  simp only [projectTo, XSeg.flatten]
  conv_lhs => rw [← hA]
  simp [xSubstSo, xSubstFo]

section Sound

variable [Kinds S]

/-- **A `Project` step at the one split the procedure allows is a step to the segmented state.** The
rule's premises travel in `hstep` rather than being restated, so this cannot fall out of step with
`XStep.project`. -/
theorem xStep_projectSeg (A F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (t : Val S α ι τ)
    (M : Term S α τ) (μ : Subst S α α) (recs : XSystem S α ι)
    (hso : (⟨τ, X⟩ : Sigma α) ∉ xVars A)
    (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2)
    (hstep : XStep (inHand A F T X t).flatten
      (some (xSubstFo μ (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: (F ++ T))) ++ recs))) :
    XStep (inHand A F T X t).flatten (some (projectTo A F T X M μ recs).flatten) := by
  rw [flatten_projectTo A F T X M μ recs hso hfo]
  exact hstep

end Sound

end Project

/-! ## The procedure

The algorithm, as a relation on segmentations. Six moves: three that change only the procedure's
position, and three that change the system — each at the one position the procedure allows, the
constraint in hand.

What the relation is **not** is a restatement of `tab:proc_rules1`. The three rules carry their own
premises, but `project` carries them as a single `XStep` hypothesis rather than as thirteen restated
ones, so the one-position form cannot drift out of step with the rule it restricts. And the
*which-item* choice is absent from all three by construction: there is no split to quantify over,
because the state says where the procedure is.

`XInHandStep.sound` is what makes this usable: every move either leaves the system alone — the three
bookkeeping ones — or is a step of `tab:proc_rules1` on the flattening. So `XInHandStar.toPreStar`
says a run of the procedure **is** a run of the pre-resolution rules, and everything §4.3 and §4.4
prove about such a run applies to a run without being reproved. Completeness is the converse and is
not here; §3f of `PLAN-CH4.md` fixes its statement, which is semantic.
-/

section InHand

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **One move of the procedure.** `push`, `retire` and `rewind` move the frontiers and leave
the system
alone; `coalesce`, `imitate` and `project` act on the constraint in hand; `fail` is the verdict that
the system has no solution. -/
inductive XInHandStep : XSeg S α ι → Option (XSeg S α ι) → Prop
  | /-- Take the next unreached item in hand. -/
    push {s t : XSeg S α ι} (h : XSeg.push s = some t) : XInHandStep s (some t)
  | /-- Put the item in hand behind the frontier, every instance reading it having been
    considered. -/
    retire {s t : XSeg S α ι} (h : XSeg.retire s = some t) : XInHandStep s (some t)
  | /-- Bring the frontier back, after a rule has changed something behind it. -/
    rewind (k : ℕ) (s : XSeg S α ι) : XInHandStep s (some (XSeg.rewind k s))
  | /-- **`Coalesce`**, one-directional: the constraint in hand is resolved to a partner behind the
    frontier. -/
    coalesce {A B F T : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
      (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
      (hfree : (⟨τ, X₂⟩ : Sigma α) ∉ xVars (A ++ XItem.ded X₁ t :: B)) :
      XInHandStep (coalesceFrom A B F T X₁ X₂ t) (some (coalesceTo A B F T X₁ X₂ t))
  | /-- **`Imitate`**: the attacker applies a public symbol, and the arguments it must now build go
    to the head of what is in hand. -/
    imitate {A F T : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} (hf : S.resSort f = τ)
      (hpub : Kinds.Pub f) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
        xVars (A ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: (F ++ T)))
      (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
      (hfree : (⟨τ, X⟩ : Sigma α) ∉ xVars A) :
      XInHandStep (inHand A F T X (fun j => .app f hf fun i => ts i j))
        (some (imitateTo A F T X hf Xs ts))
  | /-- **`Project`**: an environment rule meets the constraint in hand. The rule's own premises
    travel in `h`; `hso` and `hfo` are what the segmentation adds, one per substitution the rule
    makes. -/
    project {A F T : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {M : Term S α τ}
      {μ : Subst S α α} {recs : XSystem S α ι} (hso : (⟨τ, X⟩ : Sigma α) ∉ xVars A)
      (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2)
      (h : XStep (inHand A F T X t).flatten
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: (F ++ T))) ++ recs))) :
      XInHandStep (inHand A F T X t) (some (projectTo A F T X M μ recs))
  | /-- **A rule applied to the item in hand, the result taken wholly as new.** The three
    constructors above are the *optimised* forms: each keeps the frontier where it is, and each
    carries the freshness or the unifier condition that lets it. This one carries none, and
    re-segments the result from scratch — which is what the rules phase does anyway, nothing being
    claimed of `seen` there (`PLAN-CH4.md`, §3q). It is what makes the procedure's completeness
    *inherited*: whatever derivation the chapter's progress argument builds, the
    procedure follows it,
    standing at the split the step needs by `XInHandStar.toSplit'`. The restriction to **one
    position** is carried by `Compute.segPreSteps` and by the three `xStep_*Seg` lemmas, not by
    this constructor. -/
    atHand {A F T : XSystem S α ι} {it : XItem S α ι} {Δ : XSystem S α ι}
      (h : XStep (A ++ it :: (F ++ T)) (some Δ)) :
      XInHandStep ⟨A, it :: F, T⟩ (some ⟨[], Δ, []⟩)
  | /-- **`Fail`**: the system has no solution, and the procedure stops. -/
    fail {s : XSeg S α ι} (h : XStep s.flatten none) : XInHandStep s none

/-- **Every move is sound**: the three bookkeeping moves leave the system alone, and the three rules
are steps of `tab:proc_rules1` on the flattening. -/
theorem XInHandStep.sound {s t : XSeg S α ι} (h : XInHandStep s (some t)) :
    t.flatten = s.flatten ∨ XStep s.flatten (some t.flatten) := by
  cases h with
  | push h => exact Or.inl (XSeg.flatten_push h)
  | retire h => exact Or.inl (XSeg.flatten_retire h)
  | rewind k s => exact Or.inl (XSeg.flatten_rewind k s)
  | coalesce hne hfree => exact Or.inr (xStep_coalesceSeg _ _ _ _ _ _ _ hne hfree)
  | imitate hf hpub Xs ts hXs hXsnd hfree =>
      exact Or.inr (xStep_imitateSeg _ _ _ _ hf hpub Xs ts hXs hXsnd hfree)
  | project hso hfo hst => exact Or.inr (xStep_projectSeg _ _ _ _ _ _ _ _ hso hfo hst)
  | @atHand A F T it Δ h =>
    refine Or.inr ?_
    have hfl : (⟨A, it :: F, T⟩ : XSeg S α ι).flatten = A ++ it :: (F ++ T) := by
      simp [XSeg.flatten]
    have hfl' : (⟨[], Δ, []⟩ : XSeg S α ι).flatten = Δ := by simp [XSeg.flatten]
    rw [hfl, hfl']
    exact h

/-- **And a `fail` is the rule's own `Fail`.** -/
theorem XInHandStep.sound_none {s : XSeg S α ι} (h : XInHandStep s none) :
    XStep s.flatten none := by
  cases h with
  | fail h => exact h

/-- **A run of the procedure.** -/
inductive XInHandStar : XSeg S α ι → XSeg S α ι → Prop
  | /-- The empty run. -/
    refl (s : XSeg S α ι) : XInHandStar s s
  | /-- One move more, at the run's end. -/
    tail {s u v : XSeg S α ι} (h : XInHandStar s u) (hstep : XInHandStep u (some v)) :
      XInHandStar s v

/-- Runs compose. -/
theorem XInHandStar.trans {s u v : XSeg S α ι} (h : XInHandStar s u) (h' : XInHandStar u v) :
    XInHandStar s v := by
  induction h' with
  | refl => exact h
  | tail _ hstep ih => exact ih.tail hstep

/-- **The procedure can take everything unreached into hand.** -/
theorem XInHandStar.pushAll : ∀ (A B C : XSystem S α ι),
    XInHandStar (⟨A, B, C⟩ : XSeg S α ι) ⟨A, B ++ C, []⟩
  | A, B, [] => by simpa using XInHandStar.refl (⟨A, B, []⟩ : XSeg S α ι)
  | A, B, it :: C => by
    have h := (XInHandStar.refl (⟨A, B, it :: C⟩ : XSeg S α ι)).tail (XInHandStep.push rfl)
    simpa using h.trans (XInHandStar.pushAll A (B ++ [it]) C)

/-- **And it can put any prefix of what it holds behind the frontier.** `retire` carries no guard
in `XInHandStep` — the guard belongs to the drain (`XInHandRun`) — so during the rules the frontier
moves freely. -/
theorem XInHandStar.retireN : ∀ (k : ℕ) (A B C : XSystem S α ι),
    XInHandStar (⟨A, B, C⟩ : XSeg S α ι) ⟨A ++ B.take k, B.drop k, C⟩
  | 0, A, B, C => by simpa using XInHandStar.refl (⟨A, B, C⟩ : XSeg S α ι)
  | _ + 1, A, [], C => by simpa using XInHandStar.refl (⟨A, [], C⟩ : XSeg S α ι)
  | k + 1, A, b :: B, C => by
    have h := (XInHandStar.refl (⟨A, b :: B, C⟩ : XSeg S α ι)).tail (XInHandStep.retire rfl)
    simpa [List.append_assoc] using h.trans (XInHandStar.retireN k (A ++ [b]) B C)

/-- **So the procedure can put any item of the system in hand.** This is what says the
restriction to
one position costs nothing in what the procedure can reach: the frontier is free during the
rules, so
for any split of the system the procedure has a run that stands exactly there, with the item
after the
split at the head of what it holds.

It is also what settles in which sense the procedure is *complete*. The question is not whether the
procedure reaches the same systems as an unrestricted search — nothing needs that — but
`prop:completude`: that for every solution of the initial system the procedure reaches a resolved
system preserving it. Since the chapter's own progress argument produces, at each stage, a step at
*some* position, and the procedure can stand at any position, the procedure can follow such a
derivation step for step. What the one-position restriction removes is the redundant paths to a
system already reachable, not the systems. -/
theorem XInHandStar.toSplit (Γ : XSystem S α ι) (k : ℕ) :
    XInHandStar (XSeg.ofSystem Γ) ⟨Γ.take k, Γ.drop k, []⟩ := by
  have h₁ : XInHandStar (XSeg.ofSystem Γ) ⟨[], Γ, []⟩ := by
    simpa [XSeg.ofSystem] using XInHandStar.pushAll ([] : XSystem S α ι) [] Γ
  simpa using h₁.trans (XInHandStar.retireN k [] Γ [])

/-- **And from any state, not only from the start.** A `rewind 0` returns everything to the fresh
part, from where `pushAll` and `retireN` reach any split of the system the state carries. So the
frontier is free at every point of a run, which is what the simulation below needs. -/
theorem XInHandStar.toSplit' (s : XSeg S α ι) (k : ℕ) :
    XInHandStar s ⟨s.flatten.take k, s.flatten.drop k, []⟩ := by
  have h₀ : XInHandStar s (XSeg.rewind 0 s) :=
    (XInHandStar.refl s).tail (XInHandStep.rewind 0 s)
  have h₁ : XInHandStar (XSeg.rewind 0 s) ⟨[], s.flatten, []⟩ := by
    have := XInHandStar.pushAll ([] : XSystem S α ι) (s.seen ++ s.fresh) s.todo
    simpa [XSeg.rewind, XSeg.flatten] using this
  have h₂ := XInHandStar.retireN k ([] : XSystem S α ι) s.flatten []
  exact (h₀.trans h₁).trans (by simpa using h₂)

/-- **Every rule needs an item**: all four act on a deduction constraint. -/
theorem xStep_source_ne_nil {Γ : XSystem S α ι} {r : Option (XSystem S α ι)} (h : XStep Γ r) :
    Γ ≠ [] := by
  cases h <;> simp

/-- **So no rule fires at the empty system.** -/
theorem not_xStep_nil {r : Option (XSystem S α ι)} : ¬ XStep ([] : XSystem S α ι) r :=
  fun h => xStep_source_ne_nil h rfl

/-- **The procedure follows any run of the pre-resolution rules.** This is the direction
completeness needs, and it is where the freedom of the frontier is spent: at each step the procedure
stands at the split the step wants — `toSplit'` — and takes it. Nothing about *which* systems an
unrestricted search would reach enters into it. `prop:completude` asks for a resolved system
preserving a given solution, so whatever derivation the chapter's own progress argument builds, the
procedure follows it step for step, and the solution is preserved because the systems are the same
ones. -/
theorem exists_inHandStar_of_preStar : ∀ {Γ Δ : XSystem S α ι}, XPreStar Γ Δ →
    ∀ {s : XSeg S α ι}, s.flatten = Γ →
    ∃ t : XSeg S α ι, XInHandStar s t ∧ t.flatten = Δ := by
  intro Γ Δ h
  induction h with
  | refl => exact fun {s} hs => ⟨s, .refl _, hs⟩
  | @tail Δ₀ Θ hrun hstep ih =>
    intro s hs
    obtain ⟨t, hmv, hfl⟩ := ih hs
    -- stand at the very start of the system the run has reached
    have hpos : XInHandStar t ⟨[], Δ₀, []⟩ := by
      have := XInHandStar.toSplit' t 0
      simpa [hfl] using this
    cases Δ₀ with
    | nil => exact absurd hstep not_xStep_nil
    | cons it F =>
      refine ⟨⟨[], Θ, []⟩, (hmv.trans hpos).tail (XInHandStep.atHand (A := []) (F := F)
        (T := []) ?_), by simp [XSeg.flatten]⟩
      simpa using hstep

/-- **The same from the start of a run**, which is the form `prop:completude` wants. -/
theorem exists_inHandStar_of_preStar_ofSystem {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    ∃ t : XSeg S α ι, XInHandStar (XSeg.ofSystem Γ) t ∧ t.flatten = Δ :=
  exists_inHandStar_of_preStar h (by simp)

/-- **A run of the procedure is a run of the pre-resolution rules.** So everything §4.3 and §4.4
prove
about such a run — the invariants, the measure, the termination — applies to a run, without being
reproved for it. This is the whole point of keeping the procedure's moves sound into `XStep`
rather than
giving the segmented rules a semantics of their own. -/
theorem XInHandStar.toPreStar {s t : XSeg S α ι} (h : XInHandStar s t) :
    XPreStar s.flatten t.flatten := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih =>
    rcases hstep.sound with heq | hst
    · rw [heq]; exact ih
    · exact ih.tail hst

/-! ### A whole derivation

`XInHandStar` carries the pre-resolution rules and the bookkeeping. A standard derivation also takes
**main** rules — one per phase, and `Discard` runs besides — and the procedure applies those at the
frontier reset that ends a phase, which `e01f7aa`'s lemmas are what make safe. `XInHandDeriv` is the
procedure with those moves, and `exists_inHandDeriv_of_stdStar` is the statement completeness wants:
the procedure follows **any** standard derivation, so `prop:completude` transfers to it unchanged —
for every solution of the initial system, the derivation the chapter's progress argument builds is
one the procedure can take, and it ends at the same resolved system.
-/

/-- **A derivation of the procedure**: runs of moves, with a main rule applied at a frontier reset
between them. -/
inductive XInHandDeriv (R : Rules S α) : XSeg S α ι → XSeg S α ι → Prop
  | /-- A run of moves. -/
    pre {s t : XSeg S α ι} (h : XInHandStar s t) : XInHandDeriv R s t
  | /-- A main rule, at the frontier reset that ends a phase. -/
    main {s t : XSeg S α ι} {Δ : XSystem S α ι} (h : XInHandDeriv R s t)
      (hmain : XMainStep R t.flatten Δ) : XInHandDeriv R s ⟨[], Δ, []⟩
  | /-- And more moves after it. -/
    run {s t u : XSeg S α ι} (h : XInHandDeriv R s t) (h' : XInHandStar t u) : XInHandDeriv R s u

/-- **Such a derivation is a derivation of the chapter's own relation.** -/
theorem XInHandDeriv.toTransStar {s t : XSeg S α ι} (h : XInHandDeriv R s t) :
    XTransStar R s.flatten t.flatten := by
  induction h with
  | pre h => exact h.toPreStar.toTransStar
  | main _ hmain ih => exact ih.tail (.main (by simpa [XSeg.flatten] using hmain))
  | run _ h' ih => exact ih.trans h'.toPreStar.toTransStar

/-- Derivations compose. -/
theorem XInHandDeriv.trans {s t v : XSeg S α ι} (h : XInHandDeriv R s t) (h' : XInHandDeriv R t v) :
    XInHandDeriv R s v := by
  induction h' with
  | pre h' => exact h.run h'
  | main _ hmain ih => exact ih.main hmain
  | run _ h' ih => exact ih.run h'

/-- **A `Discard` step is a main rule**, which is how the procedure takes one. -/
theorem xMainStep_of_discardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    XMainStep R Γ Δ := by
  cases h with
  | mk hded hN hprec => exact .discard hded hN hprec

/-- **And so the procedure follows a `Discard` run.** -/
theorem XInHandDeriv.ofDiscardStar : ∀ {Γ Λ : XSystem S α ι}, XDiscardStar Γ Λ →
    ∀ {s : XSeg S α ι}, s.flatten = Γ → ∃ t : XSeg S α ι, XInHandDeriv R s t ∧ t.flatten = Λ := by
  intro Γ Λ h
  induction h with
  | refl => exact fun {s} hs => ⟨s, .pre (.refl _), hs⟩
  | @tail Δ Θ hrun hstep ih =>
    intro s hs
    obtain ⟨t, hd, hfl⟩ := ih hs
    refine ⟨⟨[], Θ, []⟩, hd.main ?_, by simp [XSeg.flatten]⟩
    rw [hfl]
    exact xMainStep_of_discardStep hstep

/-- **The procedure follows any standard derivation.** So `prop:completude` transfers without being
re-proved: the resolved system the chapter's completeness produces for a given solution is one the
procedure reaches, and it preserves that solution because it *is* the same system. -/
theorem exists_inHandDeriv_of_stdStar : ∀ {Γ Λ : XSystem S α ι}, XStdStar R Γ Λ →
    ∃ t : XSeg S α ι, XInHandDeriv R (XSeg.ofSystem Γ) t ∧ t.flatten = Λ := by
  intro Γ Λ h
  induction h with
  | start hdisc => exact XInHandDeriv.ofDiscardStar hdisc (by simp)
  | @phase Δ Θ Λ₁ Λ hrun hpre hstep hpar hres hdisc ih =>
    obtain ⟨t, hd, hfl⟩ := ih
    -- the main rule, at the reset
    have hmain : XInHandDeriv R (XSeg.ofSystem Γ) ⟨[], Θ, []⟩ := by
      refine hd.main ?_
      rw [hfl]
      exact hstep
    -- then the phase's pre-resolution run
    obtain ⟨u, hmv, hu⟩ :=
      exists_inHandStar_of_preStar hpar (s := (⟨[], Θ, []⟩ : XSeg S α ι)) (by simp [XSeg.flatten])
    -- then its closing `Discard` run
    obtain ⟨v, hdv, hv⟩ := XInHandDeriv.ofDiscardStar hdisc (s := u) hu
    exact ⟨v, (hmain.run hmv).trans hdv, hv⟩

end InHand

/-! ## A step that unifies and inserts, and the third source of rewind

`Project`, `Context-1` and `Context-2` all have the same shape: the result is
`xSubstFo μ (Γ₁ ++ … ++ Γ₂) ++ records`, with a first-order unifier applied to the whole system,
possibly a block inserted at the step's own position, and the unifier's records appended past
everything. `flatten_unifyInsert` is the one fact the segmentation needs of all three.

For a `Context` rule the position is the step's **own datum** — it chooses where to insert — so
whether the frontier moves is settled by that choice and nothing has to be searched for. Inserting
at or beyond the frontier leaves it alone; inserting before it is the third source of rewind, and
then the rewind target is the insertion point itself, exactly.

That completes the account: **the frontier moves only when a rule changes something behind it**, in
exactly three ways — `Narrowing`'s redex lies behind it (`XSeg.seen_eq_of_narrows_free`),
`Project`'s unifier moves a value behind it (`flatten_projectTo`'s `hfo`), or a `Context` rule
inserts behind it (`flatten_contextSeg`'s `Γ₁ = A ++ P`). No bookkeeping move ever does, and
`Coalesce`, `Imitate`, `Relate` and `Discard` never do.
-/

section UnifyInsert

variable [DecidableEq (Sigma α)]

/-- **The segmentation of a step that unifies.** All three rules that carry a first-order unifier
produce `xSubstFo μ (A ++ R) ++ records` with `A` the frontier's prefix. When `μ` moves nothing
among `seen`'s values, that is the flattening of the segmentation which keeps the frontier, puts
what the step made of the rest in hand, and sends the records to `todo`. -/
theorem flatten_unifyInsert (A R recs : XSystem S α ι) (μ : Subst S α α)
    (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2) :
    (⟨A, xSubstFo μ R, recs⟩ : XSeg S α ι).flatten = xSubstFo μ (A ++ R) ++ recs := by
  have hs : List.map (XItem.substFo μ) A = A := xSubstFo_eq_self_of_fix hfo
  simp only [XSeg.flatten, xSubstFo, List.map_append, hs, List.append_assoc]

/-- **A `Context` rule inserting at or beyond the frontier does not move it.** The rule goes from
`Γ₁ ++ Γ₂` to `xSubstFo μ (Γ₁ ++ block ++ Γ₂) ++ records`. "At or beyond the frontier" is
`Γ₁ = A ++ P` with `A` the frontier's prefix, so the inserted block and everything from the
insertion point onwards is what the procedure now has in hand, and what stood after the
insertion point
stays ahead of it. -/
theorem flatten_contextSeg (A P block Q recs : XSystem S α ι) (μ : Subst S α α)
    (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2) :
    (⟨A, xSubstFo μ (P ++ block), xSubstFo μ Q ++ recs⟩ : XSeg S α ι).flatten
      = xSubstFo μ (A ++ P ++ block ++ Q) ++ recs := by
  have hs : List.map (XItem.substFo μ) A = A := xSubstFo_eq_self_of_fix hfo
  simp only [XSeg.flatten, xSubstFo, List.map_append, hs, List.append_assoc]

/-- **And one inserting *before* the frontier moves it to the insertion point, exactly.** The
procedure
rewinds to where the block went and no further: everything the step left in front of that point is
untouched by the insertion, and by `hfo` untouched by the unifier too. -/
theorem rewind_contextSeg (A P block Q recs : XSystem S α ι) (μ : Subst S α α)
    (hfo : ∀ p ∈ xValVars A, μ p.1 p.2 = Term.var p.2) :
    (XSeg.rewind A.length
        (⟨A ++ xSubstFo μ (P ++ block), xSubstFo μ Q, recs⟩ : XSeg S α ι)).flatten
      = xSubstFo μ (A ++ P ++ block ++ Q) ++ recs := by
  rw [XSeg.flatten_rewind]
  have hs : List.map (XItem.substFo μ) A = A := xSubstFo_eq_self_of_fix hfo
  simp only [XSeg.flatten, xSubstFo, List.map_append, hs, List.append_assoc]

end UnifyInsert

/-! ## The phase, as the procedure's own state

The chapter imposes saturation on a derivation **from outside**: a standard derivation is one in
which the pre-resolution rules are run to saturation before a main rule fires, and "saturated" is a
quantification over the rules. Here a phase ends when the middle segment empties, which is a
property of the state (`Saturated`, decidable), and what it leaves is pre-resolved because **every
retire checked that it was**.

That check is the algorithm's one real obligation. An item goes behind the frontier only once what
is there is still pre-resolved with it added — `XPreResolved` being structural, by
`xNps_eq_empty_iff`, and decidable, by `Compute.preResolvedTest`, so the guard is implementable as
written. And the check is **local**: `Coalesce` searching only behind the frontier loses nothing,
since the rule keeps the earlier of two constraints on one term, so a partner still unreached will
find this one behind the frontier when the procedure gets to it; and `Project` searching the
whole system
for its environment rule means a rule standing *after* the constraint is found too (§3i of
`PLAN-CH4.md` measured this, having first got it wrong).

The other obligation is that a rule move must not move the frontier. When one would — a `Narrowing`
whose redex lies behind it, a `Project` whose unifier moves a value behind it, a `Context` rule
inserting its block behind it — the procedure rewinds first, and `XSeg.seen_eq_of_narrows_free` and
`flatten_projectTo`'s `hfo` are what say when it need not.
-/

/-- **Taking the next item in hand does not move the frontier.** -/
theorem XSeg.seen_push {s t : XSeg S α ι} (h : XSeg.push s = some t) : t.seen = s.seen := by
  obtain ⟨A, B, C⟩ := s
  cases C with
  | nil => simp [XSeg.push] at h
  | cons it C =>
    simp only [XSeg.push, Option.some.injEq] at h
    subst h
    rfl

section Phase

variable [DecidableEq (Sigma α)]

/-- **The empty system is pre-resolved**, both conditions being vacuous. -/
theorem xPreResolved_nil : XPreResolved ([] : XSystem S α ι) :=
  ⟨fun _ hit => absurd hit (by simp), fun _ _ _ _ _ hdec => absurd hdec (by simp)⟩

section Run

variable [Kinds S]

/-- **A run of the procedure with its retire guarded.** Three ways to move: take the next item
in hand;
put the item in hand behind the frontier, having checked that what is there stays pre-resolved; or
apply a rule that does not move the frontier. `rewind` is not among them — a run of this relation is
*within* a phase, and a rewind is what ends one. -/
inductive XInHandRun : XSeg S α ι → XSeg S α ι → Prop
  | /-- The empty run. -/
    refl (s : XSeg S α ι) : XInHandRun s s
  | /-- Take the next unreached item in hand. -/
    push {s u v : XSeg S α ι} (h : XSeg.push s = some u) (hrun : XInHandRun u v) : XInHandRun s v
  | /-- Put the item in hand behind the frontier — **the guard**. -/
    retire {s u v : XSeg S α ι} (h : XSeg.retire s = some u) (hok : XPreResolved u.seen)
      (hrun : XInHandRun u v) : XInHandRun s v
  | /-- Apply a rule that leaves the frontier where it is. -/
    rule {s u v : XSeg S α ι} (hstep : XInHandStep s (some u)) (hseen : u.seen = s.seen)
      (hrun : XInHandRun u v) : XInHandRun s v
  | /-- Apply a rule that changes something behind the frontier, and bring the frontier back to a
    position where the invariant still holds. `rewind` carries a guard for the same reason `retire`
    does, and §3g, §3h and `rewind_contextSeg` of `PLAN-CH4.md` are what say where the target is:
    the first item the step disturbed, and no further. -/
    ruleRewind {s u v : XSeg S α ι} (k : ℕ) (hstep : XInHandStep s (some u))
      (hok : XPreResolved (XSeg.rewind k u).seen) (hrun : XInHandRun (XSeg.rewind k u) v) :
      XInHandRun s v

/-- **The invariant travels**: what is behind the frontier stays pre-resolved. The three rules keep
it because they do not move the frontier, `push` because it does not either, and `retire` because
the guard is exactly this. -/
theorem XInHandRun.seenResolved : ∀ {s t : XSeg S α ι}, XInHandRun s t →
    XPreResolved s.seen → XPreResolved t.seen := by
  intro s t h
  induction h with
  | refl => exact id
  | push h _ ih => exact fun hinv => ih (by rw [XSeg.seen_push h]; exact hinv)
  | retire _ hok _ ih => exact fun _ => ih hok
  | rule _ hseen _ ih => exact fun hinv => ih (by rw [hseen]; exact hinv)
  | ruleRewind _ _ hok _ ih => exact fun _ => ih hok

/-- **A guarded run that runs out has reached a pre-resolved system.** Nothing in hand and nothing
unreached means the system *is* what lies behind the frontier, and the invariant says that is
pre-resolved. So `def:syst_particuliers` is **reached** rather than checked, and the chapter's
"saturated for the pre-resolution rules" is the procedure's `Saturated` together with an exhausted
`todo`. -/
theorem XInHandRun.preResolved {Γ : XSystem S α ι} {t : XSeg S α ι}
    (h : XInHandRun (XSeg.ofSystem Γ) t) (hsat : XSeg.Saturated t) (htodo : t.todo = []) :
    XPreResolved t.flatten := by
  have hres := h.seenResolved xPreResolved_nil
  rwa [XSeg.flatten, hsat, htodo, List.append_nil, List.append_nil]

end Run

end Phase

/-! ## What the retire guard actually asks

`XInHandRun`'s guard is `XPreResolved u.seen` — what is behind the frontier stays pre-resolved once
this item joins it. Spelling out what that costs matters, because the guard is the algorithm's one
obligation and it has to be implementable.

`XPreResolved` is **structural**: every deduction constraint's value is a variable (`XItem.VarRhs`),
and distinct items cover disjoint sets of first-order variables (`XItem.covered`, which is
`Val.vars t` for a constraint and `∅` for every other kind). So appending an item keeps the property
exactly when the item's own right-hand side is a variable and its covered variables are new. Both
are **free for every kind of item but a constraint** — `covered` is empty and `VarRhs` is `True` —
so the guard is a real condition only when a constraint is retired, and then it is precisely:

* its value is a variable — which is what no `Imitate`, `Project` or `Fail` applying gives, those
  three being the rules for a constraint whose value is an application; and
* no constraint behind the frontier covers that variable — which is what no `Coalesce` applying
  gives, two constraints on one term being what `Coalesce` fires on.

Both are local to the item and the prefix, and both are decidable. That is the whole guard.
-/

section Guard

variable [DecidableEq (Sigma α)]

/-- **The guard, in structural form.** Appending an item to a pre-resolved system keeps it
pre-resolved exactly when the item's right-hand side is a variable and its covered variables are
disjoint from every earlier item's. -/
theorem xPreResolved_append {Γ : XSystem S α ι} (hpre : XPreResolved Γ) {it : XItem S α ι}
    (hvr : XItem.VarRhs it)
    (hdisj : ∀ jt ∈ Γ, Disjoint (XItem.covered jt) (XItem.covered it)) :
    XPreResolved (Γ ++ [it]) := by
  refine ⟨fun jt hjt => ?_, fun Γ₁ Γ₂ Γ₃ jt jt' hdec => ?_⟩
  · rcases List.mem_append.mp hjt with hjt | hjt
    · exact hpre.varRhs jt hjt
    · rw [List.mem_singleton.mp hjt]; exact hvr
  · rcases List.eq_nil_or_concat Γ₃ with rfl | ⟨Γ₃', c, rfl⟩
    · -- the second of the two items is the one just appended
      rw [show Γ₁ ++ jt :: (Γ₂ ++ jt' :: []) = (Γ₁ ++ jt :: Γ₂) ++ [jt'] by simp] at hdec
      obtain ⟨hΓ, hlast⟩ := List.append_inj' hdec.symm rfl
      have hjt' : jt' = it := by simpa using hlast
      have hjtmem : jt ∈ Γ := by rw [← hΓ]; simp
      rw [hjt']
      exact hdisj jt hjtmem
    · -- both items were already there
      simp only [List.concat_eq_append] at hdec
      rw [show Γ₁ ++ jt :: (Γ₂ ++ jt' :: (Γ₃' ++ [c]))
          = (Γ₁ ++ jt :: (Γ₂ ++ jt' :: Γ₃')) ++ [c] by simp] at hdec
      obtain ⟨hΓ, -⟩ := List.append_inj' hdec.symm rfl
      exact hpre.disj Γ₁ Γ₂ Γ₃' jt jt' hΓ.symm

/-- **Retiring anything but a constraint is free**: no other kind of item covers a variable or has a
right-hand side, so the guard is discharged by the shape of the item alone. -/
theorem xPreResolved_append_of_covered_empty {Γ : XSystem S α ι} (hpre : XPreResolved Γ)
    {it : XItem S α ι} (hcov : XItem.covered it = ∅) (hvr : XItem.VarRhs it) :
    XPreResolved (Γ ++ [it]) :=
  xPreResolved_append hpre hvr fun _ _ => by rw [hcov]; exact disjoint_bot_right

/-- **And retiring a constraint asks exactly the two local things**: its value is a variable, and
no item behind the frontier covers that variable. The first is what no `Imitate`, `Project` or
`Fail` applying gives; the second is what no `Coalesce` applying gives. -/
theorem xPreResolved_append_ded {Γ : XSystem S α ι} (hpre : XPreResolved Γ) {τ : S.Srt}
    (X x : α τ) (hdisj : ∀ jt ∈ Γ, (⟨τ, x⟩ : Sigma α) ∉ XItem.covered jt) :
    XPreResolved (Γ ++ [XItem.ded X (fun _ : ι => Term.var x)]) := by
  refine xPreResolved_append hpre ⟨x, rfl⟩ fun jt hjt =>
    Set.disjoint_right.mpr fun p hp => ?_
  obtain ⟨i, hp'⟩ := Set.mem_iUnion.mp hp
  simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp'
  subst hp'
  exact hdisj jt hjt

end Guard

/-! ## `lem:preres_sat`'s `Coalesce` half, localised

§3l reduced the retire guard to two conditions on the constraint in hand, and said which rule not
applying gives each. This proves the second: if a constraint **behind the frontier** covers the
variable the constraint in hand asks for, then the two ask for the same term and `Coalesce` applies
to them — with the partner behind the frontier, which is exactly where the one-position rule looks.

So the guard's second condition and "no `Coalesce` applies" are the same thing, and the
procedure has
nothing extra to check. The ingredients are all local: `seen` being pre-resolved makes the partner's
value a *variable* (so covering that variable means carrying it), and well-formedness makes the two
constraints' second-order variables distinct, which is `Coalesce`'s own premise.
-/

section CoalesceHalf

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The partner `Coalesce` needs, identified.** A constraint behind the frontier that covers the
variable the constraint in hand asks for is a constraint on the **same** term, standing at a
splittable position, and carrying a different second-order variable — `seen` being pre-resolved
makes its value a variable, so covering that variable means carrying it, and
`not_mem_xIntro_of_intro` makes the two variables distinct. -/
theorem exists_partner_of_covered {s : XSeg S α ι} {τ : S.Srt} {X x : α τ}
    {F : XSystem S α ι} (hhead : s.fresh = XItem.ded X (fun _ => Term.var x) :: F)
    (hpre : XPreResolved s.seen) (hwf : XSysWF s.flatten)
    {jt : XItem S α ι} (hjt : jt ∈ s.seen) (hcov : (⟨τ, x⟩ : Sigma α) ∈ XItem.covered jt) :
    ∃ (X' : α τ) (A B : XSystem S α ι),
      s.seen = A ++ XItem.ded X' (fun _ : ι => Term.var x) :: B ∧
        (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ := by
  have hflat : s.seen ++ XItem.ded X (fun _ : ι => Term.var x) :: (F ++ s.todo) = s.flatten := by
    simp only [XSeg.flatten, hhead, List.append_assoc, List.cons_append]
  obtain ⟨X', rfl⟩ : ∃ X' : α τ, jt = XItem.ded X' (fun _ : ι => Term.var x) := by
    cases jt with
    | @ded υ Y t =>
      obtain ⟨y, rfl⟩ := hpre.varRhs _ hjt
      obtain ⟨i, hp⟩ := Set.mem_iUnion.mp hcov
      simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton, Sigma.mk.injEq] at hp
      obtain ⟨rfl, hxy⟩ := hp
      exact ⟨Y, by rw [eq_of_heq hxy]⟩
    | _ => simp [XItem.covered] at hcov
  obtain ⟨A, B, hseen⟩ := List.append_of_mem hjt
  have hXintro : (⟨τ, X⟩ : Sigma α) ∉ xIntro s.seen :=
    (not_mem_xIntro_of_intro (hflat ▸ hwf) (by simp [XItem.intro, XItem.bound])).1
  refine ⟨X', A, B, hseen, fun hc => hXintro (hc ▸ mem_xIntro_of_mem hjt ?_)⟩
  simp [XItem.intro, XItem.bound]

/-- **And so it gives a `Coalesce` step of the chapter's relation**, which asks nothing but that the
two constraints be distinct. No freshness is needed for this — only for the *segmented* reading of
the step, which is `exists_coalesce_of_covered`. -/
theorem exists_xStep_coalesce_of_covered {s : XSeg S α ι} {τ : S.Srt} {X x : α τ}
    {F : XSystem S α ι} (hhead : s.fresh = XItem.ded X (fun _ => Term.var x) :: F)
    (hpre : XPreResolved s.seen) (hwf : XSysWF s.flatten)
    {jt : XItem S α ι} (hjt : jt ∈ s.seen) (hcov : (⟨τ, x⟩ : Sigma α) ∈ XItem.covered jt) :
    ∃ Δ, XStep s.flatten (some Δ) := by
  obtain ⟨X', A, B, hseen, hne⟩ := exists_partner_of_covered hhead hpre hwf hjt hcov
  have hflat : s.flatten
      = A ++ XItem.ded X' (fun _ : ι => Term.var x)
          :: (B ++ XItem.ded X (fun _ : ι => Term.var x) :: (F ++ s.todo)) := by
    rw [XSeg.flatten, hhead, hseen]
    simp [List.append_assoc]
  rw [hflat]
  exact ⟨_, XStep.coalesce hne⟩

/-- **A constraint behind the frontier covering what the constraint in hand asks for gives a
`Coalesce`.** The partner is found in `seen`, which is where `coalesceFrom` puts it, so this is a
move of the procedure and not only of the chapter's relation. -/
theorem exists_coalesce_of_covered {s : XSeg S α ι} {τ : S.Srt} {X x : α τ}
    {F : XSystem S α ι} (hhead : s.fresh = XItem.ded X (fun _ => Term.var x) :: F)
    (hpre : XPreResolved s.seen) (hwf : XSysWF s.flatten)
    (hval : (⟨τ, X⟩ : Sigma α) ∉ xValVars s.seen)
    {jt : XItem S α ι} (hjt : jt ∈ s.seen) (hcov : (⟨τ, x⟩ : Sigma α) ∈ XItem.covered jt) :
    ∃ (X' : α τ) (A B : XSystem S α ι),
      s = coalesceFrom A B F s.todo X' X (fun _ => Term.var x) ∧
        XInHandStep s (some (coalesceTo A B F s.todo X' X (fun _ => Term.var x))) ∧
        XStep s.flatten
          (some (coalesceTo A B F s.todo X' X (fun _ : ι => Term.var x)).flatten) := by
  -- the flattened system, cut at the constraint in hand
  have hflat : s.seen ++ XItem.ded X (fun _ : ι => Term.var x) :: (F ++ s.todo) = s.flatten := by
    simp only [XSeg.flatten, hhead, List.append_assoc, List.cons_append]
  -- the partner is a constraint, and on the same term
  obtain ⟨X', rfl⟩ : ∃ X' : α τ, jt = XItem.ded X' (fun _ : ι => Term.var x) := by
    cases jt with
    | @ded υ Y t =>
      obtain ⟨y, rfl⟩ := hpre.varRhs _ hjt
      obtain ⟨i, hp⟩ := Set.mem_iUnion.mp hcov
      simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton, Sigma.mk.injEq] at hp
      obtain ⟨rfl, hxy⟩ := hp
      exact ⟨Y, by rw [eq_of_heq hxy]⟩
    | _ => simp [XItem.covered] at hcov
  -- and it stands behind the frontier, so the system splits there
  obtain ⟨A, B, hseen⟩ := List.append_of_mem hjt
  -- the two constraints are distinct, `X` being introduced by the one in hand
  have hXintro : (⟨τ, X⟩ : Sigma α) ∉ xIntro s.seen :=
    (not_mem_xIntro_of_intro (hflat ▸ hwf) (by simp [XItem.intro, XItem.bound])).1
  have hne : (⟨τ, X'⟩ : Sigma α) ≠ ⟨τ, X⟩ := by
    intro hc
    refine hXintro (hc ▸ mem_xIntro_of_mem hjt ?_)
    simp [XItem.intro, XItem.bound]
  -- and the recipe the step records is fresh for what the procedure has seen
  have hfree : (⟨τ, X⟩ : Sigma α) ∉ xVars s.seen :=
    XSeg.not_mem_xVars_of_ded_later (hflat ▸ hwf) hval
  have hs : s = coalesceFrom A B F s.todo X' X (fun _ : ι => Term.var x) := by
    obtain ⟨A₀, F₀, T₀⟩ := s
    simp_all [coalesceFrom, inHand]
  have hfree' : (⟨τ, X⟩ : Sigma α) ∉ xVars (A ++ XItem.ded X' (fun _ : ι => Term.var x) :: B) := by
    rw [← hseen]; exact hfree
  refine ⟨X', A, B, hs, ?_, ?_⟩
  · rw [hs]; exact XInHandStep.coalesce hne hfree'
  · rw [hs]; exact xStep_coalesceSeg A B F s.todo X' X _ hne hfree'

end CoalesceHalf

/-! ## Why the procedure stops

A run of the procedure is a run of the pre-resolution rules (`XInHandStar.toPreStar`), so the
chapter's
termination applies to the *rule* moves. It says nothing about the bookkeeping ones: `push`,
`retire` and `rewind` leave the system alone, so the chapter's measure does not move, and a run
that only pushed and rewound would never stop.

The procedure therefore carries its own measure, and it is the obvious one: the chapter's priority
measure on the system, then how much is unreached, then how much is in hand, read
lexicographically. A rule move spends the first — a one-position rule is a priority step, so
`prioMeas_lt_of_xPrioStep` applies — and `push` and `retire`, which leave the system alone, spend
the second and the third.

`rewind` does not spend anything: it puts items back in hand, so the third component **grows**. That
is correct rather than a gap. A rewind is never a move in its own right — it is forced by a rule
step that changed something behind the frontier, and that step has already spent the first
component, which dominates. So the accounting works exactly when `rewind` is bundled with the rule
move that caused it, which is also how `XInHandRun` is stated: its `rule` constructor requires the
frontier not to move, and a rewinding step is a different constructor.
-/

section Terminates

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- **The procedure's measure**: the system's priority measure, what is unreached, what is in
hand. -/
noncomputable def XSeg.meas (s : XSeg S α ι) : (ℕ × ℕ × ℕ) × ℕ × ℕ :=
  (prioMeas s.flatten, s.todo.length, s.fresh.length)

/-- The order it is read in: lexicographic throughout. -/
abbrev XSegLt : (ℕ × ℕ × ℕ) × ℕ × ℕ → (ℕ × ℕ × ℕ) × ℕ × ℕ → Prop :=
  Prod.Lex (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) (Prod.Lex (· < ·) (· < ·))

/-- **Taking the next item in hand spends the unreached segment.** -/
theorem XSeg.meas_lt_of_push {s t : XSeg S α ι} (h : XSeg.push s = some t) :
    XSegLt t.meas s.meas := by
  have hlen : t.todo.length < s.todo.length := by
    obtain ⟨A, B, C⟩ := s
    cases C with
    | nil => simp [XSeg.push] at h
    | cons it C =>
      simp only [XSeg.push, Option.some.injEq] at h
      subst h
      simp
  rw [XSeg.meas, XSeg.meas, XSeg.flatten_push h]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ hlen)

/-- **And putting one behind the frontier spends what is in hand**, the unreached segment being
untouched. -/
theorem XSeg.meas_lt_of_retire {s t : XSeg S α ι} (h : XSeg.retire s = some t) :
    XSegLt t.meas s.meas := by
  obtain ⟨htodo, hlen⟩ : t.todo = s.todo ∧ t.fresh.length < s.fresh.length := by
    obtain ⟨A, B, C⟩ := s
    cases B with
    | nil => simp [XSeg.retire] at h
    | cons it B =>
      simp only [XSeg.retire, Option.some.injEq] at h
      subst h
      exact ⟨rfl, by simp⟩
  rw [XSeg.meas, XSeg.meas, XSeg.flatten_retire h, htodo]
  exact Prod.Lex.right _ (Prod.Lex.right _ hlen)

/-- **A rule move spends the chapter's own measure**, which dominates the other two — so it pays
for whatever rewind it forces. -/
theorem XSeg.meas_lt_of_prioStep [Kinds S] [Nonempty ι] {s t : XSeg S α ι}
    (h : XPrioStep s.flatten t.flatten) : XSegLt t.meas s.meas :=
  Prod.Lex.left _ _ (prioMeas_lt_of_xPrioStep h)

end Terminates

/-! ## `lem:preres_sat`'s other half, localised, and the guard discharged

The remaining obligation from §3l: a constraint whose value is **not** a variable is acted on. This
turns out to be already proved. `Procedure/Resolved.lean`'s `xVarRhs_of_not_xStep` says a system to
which no rule applies has a variable on the right of every constraint, and — this is what makes it
usable here — its proof only ever builds steps whose principal item is the constraint in question:
`Imitate` at that position if the head is public, else `Project` with some environment rule, else
`Fail`. So the one-position restriction loses nothing, and the localised form is a contraposition.

With both halves in hand the guard discharges. `xPreResolved_append_of_no_step` is the statement the
procedure uses: with what is behind the frontier pre-resolved, no rule applying to the constraint in
hand, and nothing behind the frontier covering what it asks for, the constraint may be retired. The
third hypothesis is what `exists_coalesce_of_covered` converts from "no `Coalesce` applies", so all
three are the procedure's own checks.
-/

section OtherHalf

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)]

/-- **A constraint whose value is not a variable admits a step at its own position** — `Imitate` if
its head is public, else `Project` with some environment rule, else `Fail`, which is the `none`
case the existential covers. -/
theorem exists_xStep_at_of_not_varRhs {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (hnv : ¬ XItem.VarRhs (XItem.ded X t)) :
    ∃ r, XStep (Γ₁ ++ XItem.ded X t :: Γ₂) r := by
  by_contra hc
  simp only [not_exists] at hc
  exact hnv (xVarRhs_of_not_xStep hc _ (List.mem_append_right _ (List.mem_cons_self ..)))

/-- **So nothing applying to the constraint in hand makes its value a variable.** -/
theorem varRhs_of_no_xStep_at {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    (h : ∀ r, ¬ XStep (Γ₁ ++ XItem.ded X t :: Γ₂) r) : XItem.VarRhs (XItem.ded X t) :=
  xVarRhs_of_not_xStep h _ (List.mem_append_right _ (List.mem_cons_self ..))

/-- **When no rule applies, the item in hand may be retired, guard and all.** Both halves of the
guard come from the one hypothesis. The constraint's value is a variable, because otherwise
`Imitate`, `Project` or `Fail` would apply at its position; and nothing behind the frontier covers
that variable, because otherwise `Coalesce` would. So a run that has run its rules to exhaustion
can retire whatever is in hand — which is the second phase of a complete run, and the phase in
which no `rewind` can be forced, no rule applying. -/
theorem exists_retire_of_no_xStep {s : XSeg S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ}
    {F : XSystem S α ι} (hhead : s.fresh = XItem.ded X t :: F) (hpre : XPreResolved s.seen)
    (hwf : XSysWF s.flatten) (h : ∀ r, ¬ XStep s.flatten r) :
    ∃ u, XSeg.retire s = some u ∧ XPreResolved u.seen := by
  have hflat : s.seen ++ XItem.ded X t :: (F ++ s.todo) = s.flatten := by
    simp only [XSeg.flatten, hhead, List.append_assoc, List.cons_append]
  -- the value is a variable, or one of the three rules for an application would fire
  obtain ⟨x, rfl⟩ : XItem.VarRhs (XItem.ded X t : XItem S α ι) :=
    varRhs_of_no_xStep_at (Γ₁ := s.seen) (Γ₂ := F ++ s.todo) (by rw [hflat]; exact h)
  -- and nothing behind the frontier covers it, or `Coalesce` would
  have hcov : ∀ jt ∈ s.seen, (⟨τ, x⟩ : Sigma α) ∉ XItem.covered jt := by
    intro jt hjt hc
    obtain ⟨Δ, hst⟩ := exists_xStep_coalesce_of_covered hhead hpre hwf hjt hc
    exact h _ hst
  obtain ⟨A₀, F₀, T₀⟩ := s
  subst hhead
  exact ⟨_, rfl, xPreResolved_append_ded hpre X x hcov⟩

/-- **The guard, discharged by the procedure's own checks.** What is behind the frontier is
pre-resolved,
no rule applies to the constraint in hand, and nothing behind the frontier covers what it asks for —
the last being what no `Coalesce` applying gives, by `exists_coalesce_of_covered`. Then the
constraint may be retired, and `XInHandRun`'s guard is met. -/
theorem xPreResolved_append_of_no_xStep {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} (hpre : XPreResolved Γ₁)
    (h : ∀ r, ¬ XStep (Γ₁ ++ XItem.ded X t :: Γ₂) r)
    (hcov : ∀ jt ∈ Γ₁, ∀ p ∈ XItem.covered (XItem.ded X t : XItem S α ι),
      p ∉ XItem.covered jt) :
    XPreResolved (Γ₁ ++ [XItem.ded X t]) :=
  xPreResolved_append hpre (varRhs_of_no_xStep_at h)
    fun jt hjt => Set.disjoint_right.mpr fun p hp => hcov jt hjt p hp

/-- **A run with no rule left to apply runs to the end.** It pushes while anything is unreached
and retires whatever is in hand, every guard discharged by the one hypothesis, and it stops because
`2·|todo| + |fresh|` falls at each move — a `push` trading two for one, a `retire` spending one.
So the procedure reaches a state with nothing in hand and nothing unreached, which by
`XInHandRun.preResolved` carries a pre-resolved system.

This is the **second phase** of a complete run, and the phase where no `rewind` can be
forced: no
rule applies, so nothing changes the system. The first phase — applying rules while any applies — is
what `XSeg.meas`' leading component pays for. -/
theorem exists_inHandRun_drain :
    ∀ (n : ℕ) (s : XSeg S α ι), 2 * s.todo.length + s.fresh.length ≤ n →
      XPreResolved s.seen → XSysWF s.flatten → (∀ r, ¬ XStep s.flatten r) →
      ∃ t, XInHandRun s t ∧ XSeg.Saturated t ∧ t.todo = []
  | 0, s, hn, _, _, _ =>
    ⟨s, .refl s, List.eq_nil_of_length_eq_zero (by omega),
      List.eq_nil_of_length_eq_zero (by omega)⟩
  | n + 1, s, hn, hpre, hwf, h => by
    obtain ⟨A, F, T⟩ := s
    cases F with
    | nil =>
      cases T with
      | nil => exact ⟨_, .refl _, rfl, rfl⟩
      | cons jt C =>
        have heq : (⟨A, [jt], C⟩ : XSeg S α ι).flatten
            = (⟨A, [], jt :: C⟩ : XSeg S α ι).flatten := by simp [XSeg.flatten]
        obtain ⟨t, hrun, hsat, htodo⟩ :=
          exists_inHandRun_drain n ⟨A, [jt], C⟩ (by simp at hn ⊢; omega)
            hpre (by rw [heq]; exact hwf) (fun r => by rw [heq]; exact h r)
        exact ⟨t, .push rfl hrun, hsat, htodo⟩
    | cons it F =>
      have hok : XPreResolved (A ++ [it]) := by
        cases it with
        | @ded υ X t =>
          obtain ⟨u, hu, hok⟩ :=
            exists_retire_of_no_xStep (s := (⟨A, XItem.ded X t :: F, T⟩ : XSeg S α ι)) rfl hpre
              hwf h
          simp only [XSeg.retire, Option.some.injEq] at hu
          subst hu
          exact hok
        | _ => exact xPreResolved_append_of_covered_empty hpre rfl trivial
      have heq : (⟨A ++ [it], F, T⟩ : XSeg S α ι).flatten
          = (⟨A, it :: F, T⟩ : XSeg S α ι).flatten := by simp [XSeg.flatten]
      obtain ⟨t, hrun, hsat, htodo⟩ :=
        exists_inHandRun_drain n ⟨A ++ [it], F, T⟩ (by simp at hn ⊢; omega) hok
          (by rw [heq]; exact hwf) (fun r => by rw [heq]; exact h r)
      exact ⟨t, .retire rfl hok hrun, hsat, htodo⟩

/-- **And what it reaches is pre-resolved.** The drain's end state has nothing in hand and nothing
unreached, so the system it carries *is* what lies behind the frontier, which the invariant keeps
pre-resolved. -/
theorem exists_preResolved_of_drain (Γ : XSystem S α ι) (hwf : XSysWF Γ)
    (h : ∀ r, ¬ XStep Γ r) :
    ∃ t, XInHandRun (XSeg.ofSystem Γ) t ∧ XSeg.Saturated t ∧ t.todo = []
      ∧ XPreResolved t.flatten := by
  obtain ⟨t, hrun, hsat, htodo⟩ :=
    exists_inHandRun_drain (2 * Γ.length) (XSeg.ofSystem Γ) (by simp [XSeg.ofSystem])
      xPreResolved_nil (by simpa using hwf) (fun r => by simpa using h r)
  exact ⟨t, hrun, hsat, htodo, hrun.preResolved hsat htodo⟩

/-! ### The complete run: advance freely, then drain

The tension that option 3 seemed to run into dissolves once the **invariant is asked for only at the
end**. It was never needed during the rules.

A mid-phase `Project` can break `XPreResolved seen`, and no local guard prevents it: its unifier
reaches behind the frontier through the *rule's* value as well as the constraint's, so a system
whose constraint in hand is **ground** can still have a `Project` that unifies a variable a retired
constraint covers. A guard phrased about the constraint in hand sees nothing to object to.

So do not maintain the invariant while the rules run. The frontier advances by `XInHandStep.retire`,
which carries **no** guard, and `XInHandStar` — the ungated run — is the rule phase; it is sound
into
`XPreStar` by `XInHandStar.toPreStar` and it terminates by `XSeg.meas`. Pre-resolvedness is then
established by the **drain**: when no rule applies, reset the frontier to the start and retire
everything, which `exists_inHandRun_drain` proves succeeds and `XInHandRun.preResolved` reads
off. The
drain is exactly the phase where nothing can break the invariant, no rule applying.

So the procedure **never rewinds**, and not because rewinding was ruled out by careful
scheduling: the
frontier simply never has to come back, because nothing depends on what lies behind it until the
rules are exhausted. The cost is one extra pass over the system at the end.
-/

/-- **A complete run.** The rule phase is any `XInHandStar` run — the frontier advancing freely,
guards and invariants not yet in question — and when it reaches a system no rule applies to, the
drain takes over from a frontier reset to the start. What comes out is a run of the chapter's
pre-resolution rules from the system the procedure started at, together with a pre-resolved
system the
procedure has reached: soundness from `XInHandStar.toPreStar`, pre-resolvedness from the drain. -/
theorem exists_complete_run {Γ : XSystem S α ι} {s : XSeg S α ι}
    (hrun : XInHandStar (XSeg.ofSystem Γ) s) (hwf : XSysWF s.flatten)
    (h : ∀ r, ¬ XStep s.flatten r) :
    XPreStar Γ s.flatten ∧ ∃ t, XInHandRun (XSeg.ofSystem s.flatten) t ∧ XSeg.Saturated t
      ∧ t.todo = [] ∧ XPreResolved t.flatten := by
  refine ⟨?_, exists_preResolved_of_drain s.flatten hwf h⟩
  simpa using hrun.toPreStar

end OtherHalf

/-! ## A rewind-free run: every rule is safe at the start

The three sources of rewind — `Narrowing`'s redex, `Project`'s unifier, a `Context` rule's
insertion — all ask the same kind of question: does the step reach *behind the frontier*? With
nothing behind the frontier the answer is no, trivially, in all three cases. There is no item for a
redex to occur in, no value for a unifier to move, and no position to insert before.

That is what lets the procedure be **rewind-free**. A phase advances the frontier only; a phase
boundary
puts it back at the start, and the main rule that ends the phase is applied there, where it cannot
force a rewind. `Narrowing` in particular is safe nowhere else: at the end of a phase `seen` is the
whole system, so *any* redex occurs behind the frontier. Scheduling it at a frontier reset is not an
optimisation but the only place it fits — and for it there is nothing to prove at all, since
`XSeg.seen_eq_of_narrows_free`'s hypothesis quantifies over the items of `seen` and there are
none.

What the reset costs is nothing in the accounting: a main rule spends `XSeg.meas`' leading
component, which dominates the two the reset gives back.
-/

section AtStart

/-- **A `Context` rule at the start of a run leaves the segmentation in place**, every insertion
point being at or beyond a frontier that is at the start. No hypothesis survives: this is
`flatten_contextSeg` with its condition vacuous. -/
theorem flatten_contextSeg_nil (P block Q recs : XSystem S α ι) (μ : Subst S α α) :
    (⟨[], xSubstFo μ (P ++ block), xSubstFo μ Q ++ recs⟩ : XSeg S α ι).flatten
      = xSubstFo μ ([] ++ P ++ block ++ Q) ++ recs := by
  simp only [XSeg.flatten, xSubstFo, List.nil_append, List.map_append, List.append_assoc]

section Fo

variable [DecidableEq (Sigma α)]

@[simp] theorem xValVars_nil : xValVars ([] : XSystem S α ι) = ∅ := by simp [xValVars]

/-- **A `Project` at the start of a run leaves the segmentation in place**: there is no value
behind the frontier for its unifier to move, so `flatten_projectTo`'s second hypothesis — the one
that makes `Project` the pre-resolution rule which can rewind — is discharged by `seen` being
empty. -/
theorem flatten_projectTo_nil (F T : XSystem S α ι) {τ : S.Srt} (X : α τ) (M : Term S α τ)
    (μ : Subst S α α) (recs : XSystem S α ι)
    (hso : (⟨τ, X⟩ : Sigma α) ∉ xVars ([] : XSystem S α ι)) :
    (projectTo [] F T X M μ recs).flatten
      = xSubstFo μ (xSubstSo (oneSubst X M) ([] ++ XItem.solSo X M :: (F ++ T))) ++ recs :=
  flatten_projectTo [] F T X M μ recs hso (by simp)

end Fo

end AtStart

/-! ## `Discard`, folded into a `Context-1` variant

The last piece of the original sketch. Read off `Procedure/Decomp.lean`'s two blocks, the three
rules line up:

```
block₂ = constraints ++ norms ++ [eqn Zs (ctx·rcp) (ctx'·rcp)]
block₁ = constraints ++ norms ++ [know (ctx·rcp') r, eqn Zs (ctx·rcp) (ctx·rcp')]
```

So **`Context-1` is `Context-2` plus the rule it derives**, and `Discard` is the converse move: it
takes a rule away and leaves the equation that makes it redundant. A `Context-1` step whose derived
rule is *already* derivable therefore adds something the very next `Discard` takes away again —
which is exactly what clause (3) of §4.4's standard derivations is there to say.

Fuse the two steps and clause (3) has nothing left to say. `Decomp.block₁'` is the fused block: the
same constraints, norms and equation, plus the equation recording that the derived rule's value is
already reachable by a recipe `N` no larger than the one `Context-1` would have given it — and
**not** the rule. `xDiscardStep_block₁` is the check that this is no new rule either: the fused
block is what a `Discard` makes of `block₁`, so a step to it is `Context-1` followed by `Discard`,
in one move.

What this does **not** do is remove `Discard`. A rule can become redundant long after it was added —
`Narrowing` substitutes, and an initial frame can be redundant to begin with — and `Discard` is
still the rule for that. What it removes is the *interleaving obligation*: `Context-1` no longer
adds a rule it knows to be redundant, so no derivation has to be ordered so that a `Discard`
follows.
-/

section Fuse

variable [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt} {l : Term S α τ₀}

/-- **The block the fused step inserts**: `Context-2`'s constraints, normalisation conditions and
equation, plus the equation recording that the rule `Context-1` would have added is already
reachable by the recipe `N` — and not the rule. -/
def Decomp.block₁' (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (N : Term S α τ₀) : XSystem S α ι :=
  d.constraints (ι := ι) Ys ++ d.norms ++
    [XItem.eqn [] N (d.ctx.subst rcp'),
      XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]

/-- **`block₁` cut at the rule it derives.** -/
theorem append_block₁_eq (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) (A B : XSystem S α ι) :
    A ++ d.block₁ Ys rcp rcp' r ++ B
      = (A ++ d.constraints (ι := ι) Ys ++ d.norms)
          ++ XItem.know (d.ctx.subst rcp') (fun _ => r)
            :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B := by
  simp [Decomp.block₁, List.append_assoc]

/-- **And `block₁'` cut at the equation that replaces it.** -/
theorem append_block₁'_eq (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (N : Term S α τ₀) (A B : XSystem S α ι) :
    A ++ d.block₁' Ys rcp rcp' N ++ B
      = (A ++ d.constraints (ι := ι) Ys ++ d.norms)
          ++ XItem.eqn [] N (d.ctx.subst rcp')
            :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B := by
  simp [Decomp.block₁', List.append_assoc]

/-- **The fused block is what a `Discard` makes of `Context-1`'s.** So a step to `block₁'` is
`Context-1` followed by the `Discard` of the rule it just added, in one move — and clause (3) of
§4.4's standard derivations, which exists to force that `Discard` to follow, has nothing left to
say. The three premises are `Discard`'s own, read at the position the rule occupies inside the
block. -/
theorem xDiscardStep_block₁ (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) (N : Term S α τ₀)
    (A B : XSystem S α ι)
    (hded : XDed (xFactsSyn ((A ++ d.constraints (ι := ι) Ys ++ d.norms)
        ++ XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B))
      N (fun _ => r))
    (hN : XRecipeOpen (A ++ d.constraints (ι := ι) Ys ++ d.norms) N)
    (hprec : XPrec ((A ++ d.constraints (ι := ι) Ys ++ d.norms)
        ++ XItem.know (d.ctx.subst rcp') (fun _ => r)
          :: XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') :: B)
      N (d.ctx.subst rcp')) :
    XDiscardStep (A ++ d.block₁ Ys rcp rcp' r ++ B) (A ++ d.block₁' Ys rcp rcp' N ++ B) := by
  rw [append_block₁_eq, append_block₁'_eq]
  exact XDiscardStep.mk hded hN hprec

end Fuse

end Procedure
