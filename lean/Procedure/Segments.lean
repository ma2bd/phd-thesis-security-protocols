import Procedure.Covering

/-!
# The system as three segments

A reading of §4.1's systems in which the algorithm's **position in its own scan** is part of the
state. A system is carried as three lists rather than one,

```
done | work | todo
```

the thesis' `Σ` being their concatenation: `done` is what the scan has brought to pre-resolved form,
`work` is what it is working on, and `todo` is what it has not reached. The two frontiers replace
the two devices §4.1 and §4.5 use to say the same things by hand — a creation order on `Φ`, and a
cut index into the frame — and they are **data** rather than side conditions, so a rule restricted
to a segment cannot be applied outside it: there is nothing to check.

**What the reading is for.** Three things the chapter states extensionally become structural.

* *Saturation for the pre-resolution rules* is `work = []` (`Saturated`), so a **phase** is "scan
  until the middle segment empties" and need not be imposed on derivations from outside.
* *"The rule most recently added"*, which clause (3) needed a creation order on `Φ` to name, is the
  item at a frontier.
* *The arity of a constraint* is read in `done` alone (`dedLevel_flatten_of_mem_done`), so fixing a
  constraint's arity and then moving the frontier cannot disturb it.

**Why a triplet and not a separator item.** A separator inside the list would have to be kept
unique, kept in order, and excluded from every quantification over items — three invariants to carry
and to preserve through every rule. Three fields carry none: the segmentation is a property of the
type.

**What is here.** The type, the flattening, and the facts that make the bookkeeping sound: moving a
frontier does not change the system (`flatten_push`, `flatten_retire`), and the readings §4.1 needs
are local to the prefix. The rules restricted to segments, and the theorem that a scan's phases are
the chapter's phases, are not here yet; `PLAN-CH4.md`'s item 3 records what they are to be.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **A system together with the scan's position in it**: what has been brought to pre-resolved
form, what is being worked on, and what has not been reached. -/
structure XSeg (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- Brought to pre-resolved form. -/
  done : XSystem S α ι
  /-- Being worked on by the pre-resolution rules. -/
  work : XSystem S α ι
  /-- Not reached yet. -/
  todo : XSystem S α ι

namespace XSeg

/-- The system the three segments carry: the thesis' `Σ`. -/
def flatten (s : XSeg S α ι) : XSystem S α ι := s.done ++ s.work ++ s.todo

/-- **The scan at its start**: nothing done, nothing in hand, everything to come. -/
def ofSystem (Γ : XSystem S α ι) : XSeg S α ι := ⟨[], [], Γ⟩

/-- **And at its end**: everything done. -/
def allDone (Γ : XSystem S α ι) : XSeg S α ι := ⟨Γ, [], []⟩

@[simp] theorem flatten_ofSystem (Γ : XSystem S α ι) : (ofSystem Γ).flatten = Γ := by
  simp [flatten, ofSystem]

@[simp] theorem flatten_allDone (Γ : XSystem S α ι) : (allDone Γ).flatten = Γ := by
  simp [flatten, allDone]

/-- **A phase has run its course** when the middle segment is empty: nothing is in hand, so no
pre-resolution rule has anything to act on. This is the chapter's "saturated for the pre-resolution
rules", read off the state instead of quantified over the rules. -/
def Saturated (s : XSeg S α ι) : Prop := s.work = []

instance (s : XSeg S α ι) : Decidable (Saturated s) :=
  match h : s.work with
  | [] => isTrue h
  | _ :: _ => isFalse (by simp [Saturated, h])

@[simp] theorem saturated_ofSystem (Γ : XSystem S α ι) : Saturated (ofSystem Γ) := rfl

@[simp] theorem saturated_allDone (Γ : XSystem S α ι) : Saturated (allDone Γ) := rfl

/-! ## Moving the frontiers does not change the system

The two moves of the scan. `push` takes the next unreached item into the working segment; `retire`
puts a worked item behind the frontier. Both leave `flatten` alone, which is what makes the
segmentation bookkeeping rather than content: the algorithm's position moves, the system does not.
-/

/-- Take the next unreached item in hand. -/
def push : XSeg S α ι → Option (XSeg S α ι)
  | ⟨_, _, []⟩ => none
  | ⟨A, B, it :: C⟩ => some ⟨A, B ++ [it], C⟩

/-- Put the first worked item behind the frontier. -/
def retire : XSeg S α ι → Option (XSeg S α ι)
  | ⟨_, [], _⟩ => none
  | ⟨A, it :: B, C⟩ => some ⟨A ++ [it], B, C⟩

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

/-- **`push` is available exactly while something is unreached.** -/
theorem push_isSome_iff {s : XSeg S α ι} : (push s).isSome ↔ s.todo ≠ [] := by
  obtain ⟨A, B, C⟩ := s
  cases C <;> simp [push]

/-- **And `retire` exactly while the phase has not run its course.** -/
theorem retire_isSome_iff {s : XSeg S α ι} : (retire s).isSome ↔ ¬ Saturated s := by
  obtain ⟨A, B, C⟩ := s
  cases B <;> simp [retire, Saturated]

/-! ## The readings §4.1 needs are local to the prefix

What makes the frontier meaningful: a constraint's arity is the number of parameters published
before it, so once the constraint is behind the frontier its arity is fixed by `done` alone and no
later move can disturb it. This is the property clause (3) and §4.5's cut were reaching for by hand.
-/

@[simp] theorem nPars_flatten (s : XSeg S α ι) :
    nPars s.flatten = nPars s.done + nPars s.work + nPars s.todo := by
  simp [flatten, Nat.add_assoc]

section Levels

variable [DecidableEq (Sigma α)]

/-- **A constraint behind the frontier has the arity `done` gives it**, whatever is scanned
later. -/
theorem dedLevel_flatten_of_mem_done (s : XSeg S α ι) (p : Sigma α) (h : p ∈ xDed s.done) :
    dedLevel s.flatten p = dedLevel s.done p := by
  rw [flatten, List.append_assoc]
  exact dedLevel_append_of_mem s.done _ p h

/-- **And one in hand has the arity the prefix up to it gives**, likewise. -/
theorem dedLevel_flatten_of_mem_work (s : XSeg S α ι) (p : Sigma α) (h : p ∈ xDed s.work) :
    dedLevel s.flatten p = dedLevel (s.done ++ s.work) p := by
  have hmem : p ∈ xDed (s.done ++ s.work) := by
    simp only [xDed, List.map_append, List.mem_append, Set.mem_ofPred_eq] at h ⊢
    exact Or.inr h
  rw [flatten]
  exact dedLevel_append_of_mem (s.done ++ s.work) s.todo p hmem

/-! ### A recipe legal at the frontier stays legal

The rules' side conditions are scoped to the **prefix** and never to the suffix: across the ten
rules there are eleven conditions of the form `XRecipeOpen Γ₁ _`, `xCovered Γ₁` or `XRule Γ₁ _ _`
and **not one** mentioning `Γ₂`. That is definitional rather than a theorem — `XRecipeOpen Γ M` is
`RecipeIn (xPars Γ ∪ xDed Γ) M`, a predicate on `Γ` alone — and it is the chapter's arity discipline
doing the work: a constraint of arity `k` can only be met by a recipe over the first `k` parameters,
so by a rule standing before it. `Fail` can therefore conclude from the prefix alone.

What is left to prove is the consequence the scan needs: what the prefix established stays
established as the frontier advances.
-/

section Recipes

variable [Kinds S]

theorem xRecipeOpen_flatten_of_done {s : XSeg S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipeOpen s.done M) : XRecipeOpen s.flatten M := by
  refine RecipeIn.mono (fun p hp => ?_) h
  rcases hp with hp | hp
  · exact Or.inl (by rw [flatten, xPars_append, xPars_append]; exact Or.inl (Or.inl hp))
  · exact Or.inr (by rw [flatten, xDed_append, xDed_append]; exact Or.inl (Or.inl hp))

/-- **And one legal in hand likewise.** -/
theorem xRecipeOpen_flatten_of_work {s : XSeg S α ι} {τ : S.Srt} {M : Term S α τ}
    (h : XRecipeOpen (s.done ++ s.work) M) : XRecipeOpen s.flatten M := by
  refine RecipeIn.mono (fun p hp => ?_) h
  rcases hp with hp | hp
  · exact Or.inl (by rw [flatten, xPars_append]; exact Or.inl hp)
  · exact Or.inr (by rw [flatten, xDed_append]; exact Or.inl hp)

end Recipes

end Levels

end XSeg

end Procedure
