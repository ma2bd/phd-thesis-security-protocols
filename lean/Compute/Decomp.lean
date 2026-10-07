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

/-! ### The three groups rename with the context

A renaming of the variables renames the holes, and the three groups of a decomposition follow it in
place: which group a hole goes to is decided by its own shape and by whether it occurs in one of the
`lᵢ`, and a renaming touches neither. This is what carries a decomposition the *enumeration* makes
to one of a renamed rule copy, and back — the readings `Decomp.ren` gives of the groups are exactly
these.
-/

section GroupsRen

variable [DecidableEq (Sigma α)] [DecidableEq S.Srt] [DecidableEq S.Op]
  {g : ∀ τ : S.Srt, Hole S α τ → Hole S α τ}

/-- The holes of a renamed context are the renamings of its holes, in place. -/
theorem holeList_ren (hginj : ∀ (τ : S.Srt) (m m' : Hole S α τ), g τ m = g τ m' → m = m')
    {τ : S.Srt} (D : Term S (Hole S α) τ) :
    holeList (D.subst fun υ m => Term.var (g υ m))
      = (holeList D).map fun q => (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) := by
  rw [holeList, holeList, Term.varList_ren]
  refine List.dedup_map_of_injective (fun q q' h => ?_) _
  obtain ⟨τ₁, m⟩ := q
  obtain ⟨τ₂, m'⟩ := q'
  simp only [Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact congrArg (fun m => (⟨τ₁, m⟩ : Sigma (Hole S α))) (hginj _ m m' (eq_of_heq h))

/-- And so is the group of those that hold an application. -/
theorem lsOf_ren (hginj : ∀ (τ : S.Srt) (m m' : Hole S α τ), g τ m = g τ m' → m = m')
    (happ : ∀ (τ : S.Srt) (m : Hole S α τ), isApp (g τ m) = isApp m)
    {τ : S.Srt} (D : Term S (Hole S α) τ) :
    lsOf (D.subst fun υ m => Term.var (g υ m))
      = (lsOf D).map fun q => (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) := by
  rw [lsOf, lsOf, holeList_ren hginj, List.filter_map]
  exact congrArg _ (List.filter_congr fun q _ => by simp only [Function.comp_apply, happ])

/-- And the group of those that hold a variable of one of them. -/
theorem ysOf_ren (hginj : ∀ (τ : S.Srt) (m m' : Hole S α τ), g τ m = g τ m' → m = m')
    (happ : ∀ (τ : S.Srt) (m : Hole S α τ), isApp (g τ m) = isApp m)
    (hvar : ∀ q p : Sigma (Hole S α),
      holeVarIn (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) (g p.1 p.2) = holeVarIn q p.2)
    {τ : S.Srt} (D : Term S (Hole S α) τ) :
    ysOf (D.subst fun υ m => Term.var (g υ m))
      = (ysOf D).map fun q => (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) := by
  rw [ysOf, ysOf, holeList_ren hginj, lsOf_ren hginj happ, List.filter_map]
  exact congrArg _ (List.filter_congr fun q _ => by
    simp only [Function.comp_def, happ, List.any_map, hvar])

/-- And the rest. -/
theorem zsOf_ren (hginj : ∀ (τ : S.Srt) (m m' : Hole S α τ), g τ m = g τ m' → m = m')
    (happ : ∀ (τ : S.Srt) (m : Hole S α τ), isApp (g τ m) = isApp m)
    (hvar : ∀ q p : Sigma (Hole S α),
      holeVarIn (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) (g p.1 p.2) = holeVarIn q p.2)
    {τ : S.Srt} (D : Term S (Hole S α) τ) :
    zsOf (D.subst fun υ m => Term.var (g υ m))
      = (zsOf D).map fun q => (⟨q.1, g q.1 q.2⟩ : Sigma (Hole S α)) := by
  rw [zsOf, zsOf, holeList_ren hginj, lsOf_ren hginj happ, List.filter_map]
  exact congrArg _ (List.filter_congr fun q _ => by
    simp only [Function.comp_def, happ, List.any_map, hvar])

end GroupsRen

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

/-- **And every public cut is in the list**, which is what the `Context` rules' completeness reads
of it: the rule guesses a public context whose holes stand for terms, and the recursion that builds
the list — cut here, or descend through a public symbol — makes every one of them. -/
theorem mem_ctxList_of_pub : ∀ {τ : S.Srt} (D : Term S (Hole S α) τ), PubTerm D →
    D ∈ ctxList (D.subst fun _ m => m)
  | _, .var m, _ => by
    cases m with
    | var x => rw [Term.subst_var]; exact List.mem_singleton_self _
    | app f hf args => rw [Term.subst_var, ctxList]; exact List.mem_cons_self ..
  | _, .app f hf Ds, hpub => by
    rw [Term.subst_app, ctxList]
    refine List.mem_cons_of_mem _ ?_
    split
    case isFalse hc => exact absurd (hpub f (Occurs.head hf Ds)) hc
    case isTrue =>
      exact List.mem_map.mpr ⟨Ds, (mem_piList _ Ds).mpr fun i =>
        mem_ctxList_of_pub (Ds i) fun g hg => hpub g (Occurs.arg Ds i hg), rfl⟩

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

/-- **And every decomposition that lists its holes as the enumeration does is in the list.** The
structure's own fields pin the *partition* — a hole goes to `ls` when its term is not a variable, to
`ys` when it is one of the `lᵢ`'s variables and to `zs` otherwise — so what the three hypotheses
add is only the **order** within each group, which the rule leaves free and the enumeration fixes
(finding 140's cousin: the thesis' `l₁,…,lₙ` is a set here as `supp(σ)` was). Everything else is
proof irrelevance. -/
theorem mem_decompList {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (hls : d.ls = lsOf d.ctx) (hys : d.ys = ysOf d.ctx) (hzs : d.zs = zsOf d.ctx) :
    d ∈ decompList l := by
  have hmem : d.ctx ∈ ctxList l := by
    have h := mem_ctxList_of_pub d.ctx d.pubCtx
    rw [d.inst] at h
    exact h
  refine List.mem_map.mpr ⟨⟨d.ctx, hmem⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨ctx, pubCtx, inst, ls, ys, zs, mem_pars, nodup, lsApp, ysVar, zsVar⟩ := d
  dsimp only at hls hys hzs
  subst hls
  subst hys
  subst hzs
  rfl

end Assemble

end Compute
