import Compute.Search
import Procedure.Segments

/-!
# The pre-resolution enumerator, restricted to the item in hand

`Compute.preSteps` enumerates every instance of `Coalesce`, `Imitate` and `Project` at **every
position** of the system: each of the three is `(splits Γ).flatMap fun s => …`, and `stepCoalesce`
has two such loops. That is where the search's redundancy lives. For `n` pairwise independent
constraints, each met by exactly one environment rule, `preSat` returns `n!` systems that
`showSystem` cannot tell apart — one per order in which the `n` constraints could have been
resolved — because nothing in the relation prefers one order.

`segPreSteps` is the same enumerator with the **principal item fixed**: it is the head of `fresh`,
the one item the procedure has in hand. One of `stepCoalesce`'s two position loops survives, as the
search for the partner behind the frontier; `stepImitate`'s and `stepProject`'s position loops do
not; and `stepProject`'s search over environment rules does, because choosing which rule meets a
constraint is branching the problem really has.

Nothing is lost by the restriction in the sense that matters here: `segPreSteps_subset` says the
restricted enumerator only ever offers what the full one offers, so `segPreSteps_sound` is immediate
and no new soundness argument is needed. What is gained is measured in `Tool/Pins.lean`.

Completeness is inherited rather than re-proved (`exists_inHandDeriv_of_stdStar`): `retire` is
unguarded during the rules, so the procedure can follow any standard derivation. What this
enumerator does **not** yet do is drive the executable — `decide-constraints` still searches with
`preSteps` — and it hands every rule `B ++ s.todo`, which is the review's finding that the second
frontier does no work here (`PLAN-CH4.md`, "Item 3, reviewed"). Both are to change with the
rule-keyed segments agreed there.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Inhabited ι] [DecidableEq S.Srt]
  [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))] [Fresh S α]

/-- **The pre-resolution steps whose principal item is the one the procedure has in hand**: the
head of
`fresh`. The partner of a `Coalesce` is looked for behind the frontier, and the environment rule of
a `Project` anywhere in the system; the principal item is not looked for at all. -/
def segPreSteps (s : XSeg S α ι) : List (XSystem S α ι) :=
  match s.fresh with
  | [] => []
  | it :: B =>
    (splits s.seen).flatMap
        (fun p => (coalesceAt? p.1 p.2.1 p.2.2 it (B ++ s.todo)).toList)
      ++ imitateAt (xVarsFinset s.flatten) s.seen it (B ++ s.todo)
      ++ s.flatten.flatMap (fun itR => projectAt s.flatten s.seen it itR (B ++ s.todo))

/-- **A saturated state has nothing to offer**: the middle segment is empty, so there is no item in
hand to be a principal item. This is the chapter's saturation, as a computation. -/
@[simp] theorem segPreSteps_of_saturated {s : XSeg S α ι} (h : XSeg.Saturated s) :
    segPreSteps s = [] := by
  rw [segPreSteps]
  split
  · rfl
  · next it B heq => rw [XSeg.Saturated, heq] at h; exact absurd h (by simp)

/-- **The restricted enumerator offers only what the full one offers.** Each of its three parts is
the body of the corresponding full enumerator at one split — the split that cuts the system at the
item in hand — so `mem_splits_of_eq` is all that is needed. -/
theorem segPreSteps_subset {s : XSeg S α ι} {Δ : XSystem S α ι} (h : Δ ∈ segPreSteps s) :
    Δ ∈ preSteps s.flatten := by
  obtain ⟨A, F, C⟩ := s
  cases F with
  | nil => rw [segPreSteps] at h; exact absurd h (by simp)
  | cons it B =>
    have hΓ : (⟨A, it :: B, C⟩ : XSeg S α ι).flatten = A ++ it :: (B ++ C) := by
      simp [XSeg.flatten]
    rw [segPreSteps] at h
    simp only [List.mem_append] at h
    rw [preSteps, List.mem_append, List.mem_append]
    rcases h with (h | h) | h
    · refine Or.inl (Or.inl ?_)
      rw [List.mem_flatMap] at h
      obtain ⟨p, hp, h⟩ := h
      have hA : A = p.1 ++ p.2.1 :: p.2.2 := eq_of_mem_splits hp
      rw [stepCoalesce, List.mem_flatMap]
      refine ⟨(p.1, p.2.1, p.2.2 ++ it :: (B ++ C)), ?_, ?_⟩
      · rw [hΓ, hA]
        simpa using mem_splits_of_eq p.1 p.2.1 (p.2.2 ++ it :: (B ++ C))
      · exact List.mem_flatMap.mpr ⟨(p.2.2, it, B ++ C), mem_splits_of_eq .., h⟩
    · refine Or.inl (Or.inr ?_)
      rw [stepImitate, List.mem_flatMap]
      exact ⟨(A, it, B ++ C), by rw [hΓ]; exact mem_splits_of_eq .., h⟩
    · refine Or.inr ?_
      rw [stepProject, List.mem_flatMap]
      exact ⟨(A, it, B ++ C), by rw [hΓ]; exact mem_splits_of_eq .., h⟩

/-- **And so every step it offers is a step of `tab:proc_rules1`.** -/
theorem segPreSteps_sound [Subsingleton ι] {s : XSeg S α ι} {Δ : XSystem S α ι}
    (h : Δ ∈ segPreSteps s) : XStep s.flatten (some Δ) :=
  preSteps_sound (segPreSteps_subset h)

end Compute
