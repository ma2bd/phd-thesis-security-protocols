import Compute.Deduce
import Compute.Lists
import Procedure.Decomp

/-!
# Enumerating the decompositions of a rule

The two `Context` rules read a **decomposition** of a rewrite rule's left-hand side (Definition
4.5): a public context `D` with `l = D[l₁,…,lₙ,y₁,…,y_p,z₁,…,z_q]`, the `lᵢ` non-variable terms, the
`yᵢ` variables of them and the `z_j` variables of none. An enumerator has to produce them, and two
things make that easier than the definition looks.

First, **the holes hold the terms they stand for**, so a decomposition is determined by its context:
cut `l` at an antichain of positions, with everything above the cut public. That is a plain
recursion — cut here, or descend through a public symbol — and `ctxList` is it.

Second, **the split into the three groups is a function of the context**, not a further choice: a
hole is an `lᵢ` when it holds an application, a `yᵢ` when it holds a variable of one of those, and a
`z_j` otherwise. So the enumerator builds each `Decomp` outright, proofs and all; the only thing it
still chooses is the context.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α β : S.Srt → Type}

/-! ## The holes of a context -/

/-- **A hole is a variable of the context**, the two recursions being the same one. -/
theorem holeIn_iff_mem_varFinset [DecidableEq (Sigma β)] {q : Sigma β} :
    ∀ {τ : S.Srt} {D : Term S β τ}, HoleIn q D ↔ q ∈ D.varFinset
  | _, .var x => by simp [HoleIn]
  | _, .app f hf Ds => by
    rw [holeIn_app, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, Finset.mem_univ i, holeIn_iff_mem_varFinset.mp hi⟩,
      fun ⟨i, _, hi⟩ => ⟨i, holeIn_iff_mem_varFinset.mpr hi⟩⟩

/-- The holes of a context, listed once each. -/
def holeList [DecidableEq (Sigma β)] {τ : S.Srt} (D : Term S β τ) : List (Sigma β) :=
  (Term.varList D).dedup

theorem mem_holeList [DecidableEq (Sigma β)] {τ : S.Srt} {D : Term S β τ} {q : Sigma β} :
    q ∈ holeList D ↔ HoleIn q D := by
  rw [holeList, List.mem_dedup, Term.mem_varList, holeIn_iff_mem_varFinset]

theorem nodup_holeList [DecidableEq (Sigma β)] {τ : S.Srt} (D : Term S β τ) :
    (holeList D).Nodup := by
  rw [holeList]
  exact List.nodup_dedup _

/-! ## The three groups, and the decomposition itself

A hole is an `lᵢ` when it holds an application, a `yᵢ` when it holds a variable of one of those, and
a `z_j` otherwise — so the split is a *function* of the context, and the five conditions of
Definition 4.5 come out of the three filters' own predicates.
-/

/-- A hole holding an application holds no variable. -/
theorem ne_var_of_isApp_hole {q : Sigma (Hole S α)} (h : isApp q.2 = true) (y : α q.1) :
    q.2 ≠ Term.var y := by
  obtain ⟨υ, m⟩ := q
  cases m with
  | var x => simp at h
  | app f hf ts => simp

/-- And a hole that holds no application holds a variable. -/
theorem exists_var_of_not_isApp {q : Sigma (Hole S α)} (h : isApp q.2 = false) :
    ∃ y : α q.1, q.2 = Term.var y := by
  obtain ⟨υ, m⟩ := q
  cases m with
  | var x => exact ⟨x, rfl⟩
  | app f hf ts => simp at h

section Groups

variable [DecidableEq (Sigma α)]

/-- **Whether a hole holds a variable of a term**: `HoleVarIn`, decided. -/
def holeVarIn (q : Sigma (Hole S α)) {υ : S.Srt} (t : Term S α υ) : Bool :=
  match q.2 with
  | .var y => decide ((⟨q.1, y⟩ : Sigma α) ∈ t.varFinset)
  | .app .. => false

theorem holeVarIn_iff {q : Sigma (Hole S α)} {υ : S.Srt} {t : Term S α υ} :
    holeVarIn q t = true ↔ HoleVarIn q t := by
  obtain ⟨υ', m⟩ := q
  cases m with
  | var y =>
    simp only [holeVarIn, HoleVarIn, decide_eq_true_eq]
    refine ⟨fun h => ⟨y, rfl, h⟩, ?_⟩
    rintro ⟨y', hy', h⟩
    obtain rfl : y = y' := by injection hy'
    exact h
  | app f hf ts => simp [holeVarIn, HoleVarIn]

variable [DecidableEq S.Srt] [DecidableEq S.Op]

/-- The holes that hold an application: the thesis' `l₁,…,lₙ`. -/
def lsOf {τ : S.Srt} (D : Term S (Hole S α) τ) : List (Sigma (Hole S α)) :=
  (holeList D).filter fun q => isApp q.2

/-- Those that hold a variable of one of those: the `y₁,…,y_p`. -/
def ysOf {τ : S.Srt} (D : Term S (Hole S α) τ) : List (Sigma (Hole S α)) :=
  (holeList D).filter fun q => !isApp q.2 && (lsOf D).any fun p => holeVarIn q p.2

/-- And the rest: the `z₁,…,z_q`. -/
def zsOf {τ : S.Srt} (D : Term S (Hole S α) τ) : List (Sigma (Hole S α)) :=
  (holeList D).filter fun q => !isApp q.2 && !((lsOf D).any fun p => holeVarIn q p.2)

theorem mem_lsOf {τ : S.Srt} {D : Term S (Hole S α) τ} {q : Sigma (Hole S α)} :
    q ∈ lsOf D ↔ HoleIn q D ∧ isApp q.2 = true := by
  rw [lsOf, List.mem_filter, mem_holeList]

theorem mem_ysOf {τ : S.Srt} {D : Term S (Hole S α) τ} {q : Sigma (Hole S α)} :
    q ∈ ysOf D ↔ HoleIn q D ∧ isApp q.2 = false ∧ ∃ p ∈ lsOf D, HoleVarIn q p.2 := by
  rw [ysOf, List.mem_filter, mem_holeList, Bool.and_eq_true, Bool.not_eq_true',
    List.any_eq_true]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, holeVarIn_iff.mp h⟩,
    fun ⟨p, hp, h⟩ => ⟨p, hp, holeVarIn_iff.mpr h⟩⟩

theorem mem_zsOf {τ : S.Srt} {D : Term S (Hole S α) τ} {q : Sigma (Hole S α)} :
    q ∈ zsOf D ↔ HoleIn q D ∧ isApp q.2 = false ∧ ∀ p ∈ lsOf D, ¬ HoleVarIn q p.2 := by
  rw [zsOf, List.mem_filter, mem_holeList, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true', List.any_eq_false]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h p hp hc => by simpa [holeVarIn_iff.mpr hc] using h p hp,
    fun h p hp => by simpa using fun hc => h p hp (holeVarIn_iff.mp hc)⟩

end Groups

/-! ## The public cuts -/

section Cuts

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))]

/-- **Every way of cutting a term into a public context over holes.** -/
def ctxList : ∀ {τ : S.Srt}, Term S α τ → List (Term S (Hole S α) τ)
  | _, .var x => [Term.var (Term.var x)]
  | _, .app f hf args =>
    Term.var (Term.app f hf args) ::
      (if Kinds.Pub f then
        (piList fun i => ctxList (args i)).map fun Ds => Term.app f hf Ds
      else [])

/-- **Each one is public.** -/
theorem pubTerm_of_mem_ctxList : ∀ {τ : S.Srt} {t : Term S α τ} {D : Term S (Hole S α) τ},
    D ∈ ctxList t → PubTerm D
  | _, .var x, D, h => by
    rw [ctxList, List.mem_singleton] at h
    subst h
    exact fun g hg => absurd hg Occurs.var_inv
  | _, .app f hf args, D, h => by
    rw [ctxList, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun g hg => absurd hg Occurs.var_inv
    · split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        obtain ⟨Ds, hDs, rfl⟩ := List.mem_map.mp h
        intro g hg
        rcases hg.app_inv with rfl | ⟨i, hi⟩
        · exact hpub
        · exact pubTerm_of_mem_ctxList ((mem_piList _ Ds).mp hDs i) g hi

/-- **And reading every hole as its term gives the term back.** -/
theorem inst_of_mem_ctxList : ∀ {τ : S.Srt} {t : Term S α τ} {D : Term S (Hole S α) τ},
    D ∈ ctxList t → D.subst (fun _ m => m) = t
  | _, .var x, D, h => by
    rw [ctxList, List.mem_singleton] at h
    subst h
    rfl
  | _, .app f hf args, D, h => by
    rw [ctxList, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · split at h
      case isFalse => exact absurd h (by simp)
      case isTrue hpub =>
        obtain ⟨Ds, hDs, rfl⟩ := List.mem_map.mp h
        rw [Term.subst_app]
        exact congrArg _ (funext fun i => inst_of_mem_ctxList ((mem_piList _ Ds).mp hDs i))

end Cuts

section Assemble

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))]

/-- **The decompositions of a term**, proofs and all: the context is the only choice left. -/
def decompList {τ₀ : S.Srt} (l : Term S α τ₀) : List (Decomp l) :=
  (ctxList l).attach.map fun D =>
    { ctx := D.1
      pubCtx := pubTerm_of_mem_ctxList D.2
      inst := inst_of_mem_ctxList D.2
      ls := lsOf D.1
      ys := ysOf D.1
      zs := zsOf D.1
      mem_pars := fun q => by
        rw [List.append_assoc, List.mem_append, List.mem_append, mem_lsOf, mem_ysOf, mem_zsOf]
        refine ⟨fun h => ?_, ?_⟩
        · by_cases happ : isApp q.2 = true
          · exact Or.inl ⟨h, happ⟩
          · rw [Bool.not_eq_true] at happ
            by_cases hy : ∃ p ∈ lsOf D.1, HoleVarIn q p.2
            · exact Or.inr (Or.inl ⟨h, happ, hy⟩)
            · exact Or.inr (Or.inr ⟨h, happ, by
                intro p hp hc
                exact hy ⟨p, hp, hc⟩⟩)
        · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      nodup := by
        refine List.Nodup.append (List.Nodup.append ?_ ?_ ?_) ?_ ?_
        · exact List.Nodup.filter _ (nodup_holeList D.1)
        · exact List.Nodup.filter _ (nodup_holeList D.1)
        · intro q hq hq'
          rw [mem_lsOf] at hq
          rw [mem_ysOf] at hq'
          rw [hq.2] at hq'
          exact absurd hq'.2.1 (by simp)
        · exact List.Nodup.filter _ (nodup_holeList D.1)
        · intro q hq hq'
          rw [List.mem_append] at hq
          rw [mem_zsOf] at hq'
          rcases hq with hq | hq
          · rw [mem_lsOf] at hq
            rw [hq.2] at hq'
            exact absurd hq'.2.1 (by simp)
          · rw [mem_ysOf] at hq
            obtain ⟨p, hp, hc⟩ := hq.2.2
            exact hq'.2.2 p hp hc
      lsApp := fun q hq y => ne_var_of_isApp_hole (mem_lsOf.mp hq).2 y
      ysVar := fun q hq => by
        obtain ⟨-, -, p, hp, h⟩ := mem_ysOf.mp hq
        exact ⟨p, hp, h⟩
      zsVar := fun q hq => by
        obtain ⟨-, happ, hno⟩ := mem_zsOf.mp hq
        exact ⟨exists_var_of_not_isApp happ, hno⟩ }

end Assemble

end Compute
