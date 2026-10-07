import Procedure.Resolved

/-!
# The constants §4.1.1's construction chooses exist

`Procedure.Resolved` proves Proposition 4.5(1) — a resolved system is satisfiable — given the data
`FreshConsts`: one free public constant per variable, a constraint's second-order variable sharing
the constant of the variable it deduces, and the replacement undoing the substitution. This file
builds that data, which is the "constante publique fraîche `c_x`" of the thesis' proof.

Three pieces are needed. The *symbols and variables a system mentions* are finite, which asks the
components of a value to be finitely many (`Fintype ι` — chapter 4's systems are single ones). The
*pairing* is read off the system by a lookup, `xRhsOf`, which is possible without any dependent
cast because it works on `Sigma α`. And the second- and first-order variables have to be disjoint,
as §4.1 assumes: `XKindsOk`, which chapter 3's way of writing a constraint (`X ▷? x` with `X = x`)
also satisfies.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a system mentions, as finite sets -/

section Finsets

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- The variables of a value. -/
def Val.varsFinset {τ : S.Srt} (t : Val S α ι τ) : Finset (Sigma α) :=
  Finset.univ.biUnion fun i => (t i).varFinset

theorem Val.mem_varsFinset {τ : S.Srt} {t : Val S α ι τ} {p : Sigma α} (h : p ∈ Val.vars t) :
    p ∈ Val.varsFinset t := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simpa using hi⟩

/-- The variables an item mentions. -/
def XItem.varsFinset : XItem S α ι → Finset (Sigma α)
  | .pub (τ := τ) w => {⟨τ, w⟩}
  | .ded (τ := τ) X t => insert ⟨τ, X⟩ (Val.varsFinset t)
  | .eq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .neq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .know M t => M.varFinset ∪ Val.varsFinset t
  | .eqn _ M N => M.varFinset ∪ N.varFinset
  | .norm t => Val.varsFinset t
  | .solFo (τ := τ) x t => insert ⟨τ, x⟩ (Val.varsFinset t)
  | .solSo (τ := τ) X M => insert ⟨τ, X⟩ M.varFinset

/-- The variables a system mentions. -/
def xVarFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.varsFinset it ∪ acc) ∅

theorem mem_xVarFinset {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ XItem.varsFinset it) : p ∈ xVarFinset Γ := by
  induction Γ with
  | nil => exact absurd hit (by simp)
  | cons it₀ rest ih =>
    rw [xVarFinset, List.foldr_cons]
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ (ih hit')

/-- **And a variable the system mentions comes from one of its items.** -/
theorem exists_mem_of_mem_xVarFinset {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xVarFinset Γ) : ∃ it ∈ Γ, p ∈ XItem.varsFinset it := by
  induction Γ with
  | nil => exact absurd hp (by simp [xVarFinset])
  | cons it₀ rest ih =>
    rw [xVarFinset, List.foldr_cons, Finset.mem_union] at hp
    rcases hp with hc | hc
    · exact ⟨it₀, List.mem_cons_self .., hc⟩
    · obtain ⟨it, hit, hpit⟩ := ih hc
      exact ⟨it, List.mem_cons_of_mem _ hit, hpit⟩

/-- **A parameter is a variable the system mentions.** -/
theorem mem_xVarFinset_of_mem_xPars {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xPars Γ) :
    p ∈ xVarFinset Γ := by
  obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
  cases it with
  | pub w =>
    rw [XItem.par, Option.some.injEq] at hpar
    subst hpar
    exact mem_xVarFinset hit (Finset.mem_singleton_self _)
  | _ => exact absurd hpar (by simp [XItem.par])

/-- **And so is a constraint's variable.** -/
theorem mem_xVarFinset_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDed Γ) :
    p ∈ xVarFinset Γ := by
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  cases it with
  | ded X w =>
    rw [XItem.dedVar, Option.some.injEq] at hdv
    subst hdv
    exact mem_xVarFinset hit (Finset.mem_insert_self _ _)
  | _ => exact absurd hdv (by simp [XItem.dedVar])

/-- A variable `σ` resolves on the second-order side is one the system mentions. -/
theorem mem_xVarFinset_of_mem_xSolvedSo {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xSolvedSo Γ) : p ∈ xVarFinset Γ := by
  obtain ⟨it, hit, hsv⟩ := List.mem_map.mp hp
  cases it with
  | solSo X M =>
    rw [XItem.solvedSo, Option.some.injEq] at hsv
    subst hsv
    exact mem_xVarFinset hit (Finset.mem_insert_self _ _)
  | _ => exact absurd hsv (by simp [XItem.solvedSo])

/-- And so is one a recipe mentions. -/
theorem mem_xVarFinset_of_mem_recipeVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {p : Sigma α} (hp : p ∈ XItem.recipeVars it) : p ∈ xVarFinset Γ := by
  refine mem_xVarFinset hit ?_
  cases it with
  | know M t => exact Finset.mem_union_left _ (Finset.mem_coe.mp hp)
  | eqn Zs M N =>
    rcases hp with h | h
    exacts [Finset.mem_union_left _ (Finset.mem_coe.mp h),
      Finset.mem_union_right _ (Finset.mem_coe.mp h)]
  | solSo X M => exact Finset.mem_insert_of_mem (Finset.mem_coe.mp hp)
  | _ => exact absurd hp (by simp [XItem.recipeVars])

/-- **So the second-order side of the variables is inside them**, which is where
`prop:syst_resolus`(2)'s inverse is built (finding 137). -/
theorem mem_xVarFinset_of_mem_xSoVars {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xSoVars Γ) : p ∈ xVarFinset Γ := by
  rcases hp.1 with h | h | ⟨it, hit, h⟩
  · exact mem_xVarFinset_of_mem_xDed h
  · exact mem_xVarFinset_of_mem_xSolvedSo h
  · exact mem_xVarFinset_of_mem_recipeVars hit h

/-- A variable the values mention is one the system mentions. -/
theorem mem_xVarFinset_of_valVars {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xValVars Γ) :
    p ∈ xVarFinset Γ := by
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  refine mem_xVarFinset hit ?_
  cases it with
  | pub w => exact absurd hp' (by simp [XItem.valVars])
  | ded X t => exact Finset.mem_insert_of_mem (Val.mem_varsFinset hp')
  | eq u v =>
    rcases hp' with h | h
    exacts [Finset.mem_union_left _ (Val.mem_varsFinset h),
      Finset.mem_union_right _ (Val.mem_varsFinset h)]
  | neq u v =>
    rcases hp' with h | h
    exacts [Finset.mem_union_left _ (Val.mem_varsFinset h),
      Finset.mem_union_right _ (Val.mem_varsFinset h)]
  | know M t => exact Finset.mem_union_right _ (Val.mem_varsFinset hp')
  | eqn Zs M N => exact absurd hp' (by simp [XItem.valVars])
  | norm t => exact Val.mem_varsFinset hp'
  | solFo x t => exact Finset.mem_insert_of_mem (Val.mem_varsFinset hp')
  | solSo X M => exact absurd hp' (by simp [XItem.valVars])

/-- **The variables of a value, back from the finite set.** -/
theorem Val.mem_vars_of_mem_varsFinset {τ : S.Srt} {t : Val S α ι τ} {p : Sigma α}
    (h : p ∈ Val.varsFinset t) : p ∈ Val.vars t := by
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- **And the converse of the three inclusions above**: `var(Σ)` as a finite set and `var(Σ)` as a
set have the same members. Each item's `varsFinset` is covered by one of `xVars`' three parts —
the values, the recipes, and what the item introduces. -/
theorem mem_xVars_of_mem_xVarFinset {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xVarFinset Γ) : p ∈ xVars Γ := by
  obtain ⟨it, hit, hp'⟩ := exists_mem_of_mem_xVarFinset hp
  have hval : p ∈ XItem.valVars it → p ∈ xVars Γ := fun h =>
    Or.inl (Or.inl (Set.mem_biUnion hit h))
  have hrcp : p ∈ XItem.recipeVars it → p ∈ xVars Γ := fun h =>
    Or.inl (Or.inr (Set.mem_biUnion hit h))
  have hint : p ∈ XItem.intro it → p ∈ xVars Γ := fun h =>
    mem_xVars_of_mem_xIntro (Set.mem_biUnion hit h)
  cases it with
  | pub w =>
    simp only [XItem.varsFinset, Finset.mem_singleton] at hp'
    subst hp'
    exact hint (by simp [XItem.intro, XItem.bound])
  | ded X t =>
    simp only [XItem.varsFinset, Finset.mem_insert] at hp'
    rcases hp' with rfl | h
    · exact hint (by simp [XItem.intro, XItem.bound])
    · exact hval (Val.mem_vars_of_mem_varsFinset h)
  | eq u v =>
    simp only [XItem.varsFinset, Finset.mem_union] at hp'
    rcases hp' with h | h
    exacts [hval (Or.inl (Val.mem_vars_of_mem_varsFinset h)),
      hval (Or.inr (Val.mem_vars_of_mem_varsFinset h))]
  | neq u v =>
    simp only [XItem.varsFinset, Finset.mem_union] at hp'
    rcases hp' with h | h
    exacts [hval (Or.inl (Val.mem_vars_of_mem_varsFinset h)),
      hval (Or.inr (Val.mem_vars_of_mem_varsFinset h))]
  | know M t =>
    simp only [XItem.varsFinset, Finset.mem_union] at hp'
    rcases hp' with h | h
    exacts [hrcp h, hval (Val.mem_vars_of_mem_varsFinset h)]
  | eqn Zs M N =>
    simp only [XItem.varsFinset, Finset.mem_union] at hp'
    rcases hp' with h | h
    exacts [hrcp (Or.inl h), hrcp (Or.inr h)]
  | norm t =>
    simp only [XItem.varsFinset] at hp'
    exact hval (Val.mem_vars_of_mem_varsFinset hp')
  | solFo x t =>
    simp only [XItem.varsFinset, Finset.mem_insert] at hp'
    rcases hp' with rfl | h
    · exact hint (by simp [XItem.intro, XItem.bound])
    · exact hval (Val.mem_vars_of_mem_varsFinset h)
  | solSo X M =>
    simp only [XItem.varsFinset, Finset.mem_insert] at hp'
    rcases hp' with rfl | h
    · exact hint (by simp [XItem.intro, XItem.bound])
    · exact hrcp h

end Finsets

/-! ## The symbols a system mentions -/

section Symbols

variable [DecidableEq S.Op] [Fintype ι]

/-- The symbols of a value. -/
def Val.opsFinset {τ : S.Srt} (t : Val S α ι τ) : Finset S.Op :=
  Finset.univ.biUnion fun i => opFinset (t i)

theorem Val.mem_opsFinset {τ : S.Srt} {t : Val S α ι τ} {f : S.Op} (i : ι)
    (h : Occurs f (t i)) : f ∈ Val.opsFinset t :=
  Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, mem_opFinset.mpr h⟩

/-- The symbols an item mentions. -/
def XItem.opsFinset : XItem S α ι → Finset S.Op
  | .pub _ => ∅
  | .ded _ t => Val.opsFinset t
  | .eq u v => Val.opsFinset u ∪ Val.opsFinset v
  | .neq u v => Val.opsFinset u ∪ Val.opsFinset v
  | .know M t => opFinset M ∪ Val.opsFinset t
  | .eqn _ M N => opFinset M ∪ opFinset N
  | .norm t => Val.opsFinset t
  | .solFo _ t => Val.opsFinset t
  | .solSo _ M => opFinset M

/-- The symbols a system mentions. -/
def xOpFinset (Γ : XSystem S α ι) : Finset S.Op :=
  Γ.foldr (fun it acc => XItem.opsFinset it ∪ acc) ∅

theorem mem_xOpFinset {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {f : S.Op}
    (hf : f ∈ XItem.opsFinset it) : f ∈ xOpFinset Γ := by
  induction Γ with
  | nil => exact absurd hit (by simp)
  | cons it₀ rest ih =>
    rw [xOpFinset, List.foldr_cons]
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact Finset.mem_union_left _ hf
    · exact Finset.mem_union_right _ (ih hit')

/-- A symbol occurring in the system is one the system mentions. -/
theorem mem_xOpFinset_of_occursOp {Γ : XSystem S α ι} {f : S.Op} (h : xOccursOp f Γ) :
    f ∈ xOpFinset Γ := by
  obtain ⟨it, hit, hocc⟩ := h
  refine mem_xOpFinset hit ?_
  cases it with
  | pub w => exact absurd hocc (by simp [XItem.OccursOp])
  | ded X t =>
    obtain ⟨i, hi⟩ := hocc
    exact Val.mem_opsFinset i hi
  | eq u v =>
    rcases hocc with ⟨i, hi⟩ | ⟨i, hi⟩
    exacts [Finset.mem_union_left _ (Val.mem_opsFinset i hi),
      Finset.mem_union_right _ (Val.mem_opsFinset i hi)]
  | neq u v =>
    rcases hocc with ⟨i, hi⟩ | ⟨i, hi⟩
    exacts [Finset.mem_union_left _ (Val.mem_opsFinset i hi),
      Finset.mem_union_right _ (Val.mem_opsFinset i hi)]
  | know M t =>
    rcases hocc with h | ⟨i, hi⟩
    exacts [Finset.mem_union_left _ (mem_opFinset.mpr h),
      Finset.mem_union_right _ (Val.mem_opsFinset i hi)]
  | eqn Zs M N =>
    rcases hocc with h | h
    exacts [Finset.mem_union_left _ (mem_opFinset.mpr h),
      Finset.mem_union_right _ (mem_opFinset.mpr h)]
  | norm t =>
    obtain ⟨i, hi⟩ := hocc
    exact Val.mem_opsFinset i hi
  | solFo x t =>
    obtain ⟨i, hi⟩ := hocc
    exact Val.mem_opsFinset i hi
  | solSo X M => exact mem_opFinset.mpr hocc

end Symbols


/-- The variables an item's values mention, as a finite set. -/
def XItem.valVarsFinset [DecidableEq (Sigma α)] [Fintype ι] : XItem S α ι → Finset (Sigma α)
  | .pub _ => ∅
  | .ded _ t => Val.varsFinset t
  | .eq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .neq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .know _ t => Val.varsFinset t
  | .eqn _ _ _ => ∅
  | .norm t => Val.varsFinset t
  | .solFo _ t => Val.varsFinset t
  | .solSo _ _ => ∅

/-- The variables the values of a system mention, as a finite set. -/
def xValVarsFinset [DecidableEq (Sigma α)] [Fintype ι] (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.valVarsFinset it ∪ acc) ∅

section ValVarsFinset

variable [DecidableEq (Sigma α)] [Fintype ι]

theorem XItem.mem_valVarsFinset_iff {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.valVarsFinset it ↔ p ∈ XItem.valVars it := by
  cases it with
  | eqn Zs M N => simp [XItem.valVarsFinset, XItem.valVars]
  | solSo X M => simp [XItem.valVarsFinset, XItem.valVars]
  | eq u v =>
    simp only [XItem.valVarsFinset, XItem.valVars, Finset.mem_union, Set.mem_union]
    constructor
    · rintro (h | h)
      exacts [Or.inl (by simpa [Val.varsFinset, Val.vars] using h),
        Or.inr (by simpa [Val.varsFinset, Val.vars] using h)]
    · rintro (h | h)
      exacts [Or.inl (Val.mem_varsFinset h), Or.inr (Val.mem_varsFinset h)]
  | neq u v =>
    simp only [XItem.valVarsFinset, XItem.valVars, Finset.mem_union, Set.mem_union]
    constructor
    · rintro (h | h)
      exacts [Or.inl (by simpa [Val.varsFinset, Val.vars] using h),
        Or.inr (by simpa [Val.varsFinset, Val.vars] using h)]
    · rintro (h | h)
      exacts [Or.inl (Val.mem_varsFinset h), Or.inr (Val.mem_varsFinset h)]
  | pub w => simp [XItem.valVarsFinset, XItem.valVars]
  | _ =>
    simp only [XItem.valVarsFinset, XItem.valVars]
    exact ⟨fun h => by simpa [Val.varsFinset, Val.vars] using h, Val.mem_varsFinset⟩

theorem mem_xValVarsFinset_iff {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xValVarsFinset Γ ↔ p ∈ xValVars Γ := by
  induction Γ with
  | nil => simp [xValVarsFinset, xValVars]
  | cons it rest ih =>
    rw [xValVarsFinset, List.foldr_cons, Finset.mem_union, xValVars]
    simp only [Set.mem_iUnion, List.mem_cons, exists_prop]
    rw [XItem.mem_valVarsFinset_iff]
    constructor
    · rintro (h | h)
      · exact ⟨it, Or.inl rfl, h⟩
      · obtain ⟨it', hit', hp⟩ := Set.mem_iUnion₂.mp (by
          rw [xValVars] at ih
          exact ih.mp h)
        exact ⟨it', Or.inr hit', hp⟩
    · rintro ⟨it', hit' | hit', hp⟩
      · exact Or.inl (hit' ▸ hp)
      · refine Or.inr (ih.mpr ?_)
        rw [xValVars]
        exact Set.mem_iUnion₂.mpr ⟨it', hit', hp⟩

theorem mem_xVarFinset_of_mem_xValVarsFinset {Γ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xValVarsFinset Γ) : p ∈ xVarFinset Γ :=
  mem_xVarFinset_of_valVars (mem_xValVarsFinset_iff.mp hp)

end ValVarsFinset

/-! ## The pairing a constraint imposes -/

section Pairing

variable [Nonempty ι]

/-- The pair a constraint imposes: its second-order variable and the variable it deduces. Both
live in `Sigma α`, so the lookup below needs no cast. -/
noncomputable def XItem.rhsPair : XItem S α ι → Option (Sigma α × Sigma α)
  | .ded (τ := τ) X t =>
      match t (Classical.arbitrary ι) with
      | .var x => some (⟨τ, X⟩, ⟨τ, x⟩)
      | _ => none
  | _ => none

@[simp] theorem XItem.rhsPair_ded {τ : S.Srt} (X x : α τ) :
    XItem.rhsPair (XItem.ded X (fun _ => Term.var x) : XItem S α ι) = some (⟨τ, X⟩, ⟨τ, x⟩) := rfl

/-- The first component of the pair is the variable the item binds. -/
theorem XItem.bound_of_rhsPair {it : XItem S α ι} {q r : Sigma α} (h : it.rhsPair = some (q, r)) :
    XItem.bound it = some q := by
  cases it with
  | ded X t =>
    rw [XItem.rhsPair] at h
    cases ht : t (Classical.arbitrary ι) with
    | var x =>
      rw [ht] at h
      rw [XItem.bound]
      simpa using congrArg Prod.fst (Option.some.inj h)
    | app f hf ts =>
      rw [ht] at h
      exact absurd h (by simp)
  | _ => exact absurd h (by simp [XItem.rhsPair])

/-- And it is the second-order variable of a constraint. -/
theorem XItem.dedVar_of_rhsPair {it : XItem S α ι} {q r : Sigma α} (h : it.rhsPair = some (q, r)) :
    XItem.dedVar it = some q := by
  cases it with
  | ded X t =>
    rw [XItem.rhsPair] at h
    cases ht : t (Classical.arbitrary ι) with
    | var x =>
      rw [ht] at h
      rw [XItem.dedVar]
      simpa using congrArg Prod.fst (Option.some.inj h)
    | app f hf ts =>
      rw [ht] at h
      exact absurd h (by simp)
  | _ => exact absurd h (by simp [XItem.rhsPair])

/-- Both components have the same sort. -/
theorem XItem.sort_of_rhsPair {it : XItem S α ι} {q r : Sigma α} (h : it.rhsPair = some (q, r)) :
    q.1 = r.1 := by
  cases it with
  | ded X t =>
    rw [XItem.rhsPair] at h
    cases ht : t (Classical.arbitrary ι) with
    | var x =>
      rw [ht] at h
      have h1 := Option.some.inj h
      simp only [Prod.mk.injEq] at h1
      rw [← h1.1, ← h1.2]
    | app f hf ts =>
      rw [ht] at h
      exact absurd h (by simp)
  | _ => exact absurd h (by simp [XItem.rhsPair])

variable [DecidableEq (Sigma α)]

/-- The variable a constraint on `p` deduces, or `p` itself when the system has no constraint on
it. -/
noncomputable def xRhsOf (p : Sigma α) : XSystem S α ι → Sigma α
  | [] => p
  | it :: rest =>
      match it.rhsPair with
      | some (q, r) => if q = p then r else xRhsOf p rest
      | none => xRhsOf p rest

theorem xRhsOf_cons_of_ne {p : Sigma α} {it : XItem S α ι} {rest : XSystem S α ι}
    (h : ∀ q r, it.rhsPair = some (q, r) → q ≠ p) : xRhsOf p (it :: rest) = xRhsOf p rest := by
  cases hpair : it.rhsPair with
  | none => simp only [xRhsOf, hpair]
  | some qr =>
    obtain ⟨q, r⟩ := qr
    simp only [xRhsOf, hpair]
    exact ite_eq_right (h q r hpair)

theorem xRhsOf_cons_ded {τ : S.Srt} (X x : α τ) (rest : XSystem S α ι) :
    xRhsOf ⟨τ, X⟩ (XItem.ded X (fun _ => Term.var x) :: rest) = ⟨τ, x⟩ := by
  simp [xRhsOf]

/-- The sort is preserved. -/
theorem xRhsOf_fst : ∀ {Γ : XSystem S α ι} {p : Sigma α}, (xRhsOf p Γ).1 = p.1
  | [], _ => rfl
  | it :: rest, p => by
    cases hpair : it.rhsPair with
    | none =>
      simp only [xRhsOf, hpair]
      exact xRhsOf_fst
    | some qr =>
      obtain ⟨q, r⟩ := qr
      simp only [xRhsOf, hpair]
      by_cases hq : q = p
      · rw [ite_eq_left hq, ← hq]
        exact (XItem.sort_of_rhsPair hpair).symm
      · rw [ite_eq_right hq]
        exact xRhsOf_fst

/-- Without a constraint on `p`, the lookup returns `p`. -/
theorem xRhsOf_eq_self : ∀ {Γ : XSystem S α ι} {p : Sigma α}, p ∉ xDed Γ → xRhsOf p Γ = p
  | [], _, _ => rfl
  | it :: rest, p, hp => by
    refine (xRhsOf_cons_of_ne fun q r hpair hqp => ?_).trans (xRhsOf_eq_self fun hmem => ?_)
    · exact hp (List.mem_map.mpr ⟨it, List.mem_cons_self .., by
        rw [XItem.dedVar_of_rhsPair hpair, hqp]⟩)
    · obtain ⟨it', hit', hb⟩ := List.mem_map.mp hmem
      exact hp (List.mem_map.mpr ⟨it', List.mem_cons_of_mem _ hit', hb⟩)

/-- If no earlier item binds `p`, the lookup passes them by. -/
theorem xRhsOf_append_of_forall {Γ₁ : XSystem S α ι} {p : Sigma α}
    (h : ∀ it ∈ Γ₁, XItem.bound it ≠ some p) (Γ₂ : XSystem S α ι) :
    xRhsOf p (Γ₁ ++ Γ₂) = xRhsOf p Γ₂ := by
  induction Γ₁ with
  | nil => rfl
  | cons it₀ rest ih =>
    have h0 : ∀ q r, it₀.rhsPair = some (q, r) → q ≠ p := fun q r hpair hqp =>
      h it₀ (List.mem_cons_self ..) (by rw [XItem.bound_of_rhsPair hpair, hqp])
    rw [List.cons_append, xRhsOf_cons_of_ne h0]
    exact ih fun it hit => h it (List.mem_cons_of_mem _ hit)

/-- On a constraint of a well-formed system, the lookup finds the variable it deduces. -/
theorem xRhsOf_of_mem [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ) {τ : S.Srt} {X x : α τ}
    (hit : XItem.ded X (fun _ => Term.var x) ∈ Γ) : xRhsOf ⟨τ, X⟩ Γ = ⟨τ, x⟩ := by
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  rw [xRhsOf_append_of_forall (fun it' hit' hb => ?_) _, xRhsOf_cons_ded]
  obtain ⟨Θ, Θ', rfl⟩ := List.append_of_mem hit'
  exact hwf.bound_ne (Γ₁ := Θ) (Γ₂ := Θ') (Γ₃ := Γ₂)
    (by rw [List.append_assoc, List.cons_append]) hb rfl

/-- **A constraint's lookup lands among the values' variables**, being the variable the constraint
asks for. -/
theorem mem_xValVars_xRhsOf [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hpre : XPreResolved Γ) {p : Sigma α} (hp : p ∈ xDed Γ) : xRhsOf p Γ ∈ xValVars Γ := by
  classical
  obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
  cases it with
  | @ded υ X t =>
    rw [XItem.dedVar, Option.some.injEq] at hdv
    obtain ⟨y, rfl⟩ := hpre.varRhs _ hit
    subst hdv
    rw [xRhsOf_of_mem hwf hit]
    exact Set.mem_iUnion₂.mpr ⟨_, hit, Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩⟩
  | _ => exact absurd hdv (by simp [XItem.dedVar])

/-- **The lookup is injective off the values' variables**, which is what makes `prop:syst_resolus`
(2)'s second-order inverse exist (finding 137). Two constraints with the same lookup are the same
constraint (`eq_of_ded_of_preResolved`); a constraint and a non-constraint cannot share one, a
constraint's lookup being a value's variable and a non-constraint's being itself. -/
theorem xRhsOf_inj_of_not_valVars [Kinds S] {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hpre : XPreResolved Γ) {p q : Sigma α} (hp : p ∉ xValVars Γ) (hq : q ∉ xValVars Γ)
    (h : xRhsOf p Γ = xRhsOf q Γ) : p = q := by
  classical
  by_cases hpd : p ∈ xDed Γ
  · by_cases hqd : q ∈ xDed Γ
    · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hpd
      obtain ⟨jt, hjt, hdv'⟩ := List.mem_map.mp hqd
      cases it with
      | @ded υ X t =>
        rw [XItem.dedVar, Option.some.injEq] at hdv
        obtain ⟨x, rfl⟩ := hpre.varRhs _ hit
        subst hdv
        cases jt with
        | @ded υ' Y t' =>
          rw [XItem.dedVar, Option.some.injEq] at hdv'
          obtain ⟨y, rfl⟩ := hpre.varRhs _ hjt
          subst hdv'
          rw [xRhsOf_of_mem hwf hit, xRhsOf_of_mem hwf hjt, Sigma.mk.injEq] at h
          obtain ⟨rfl, hxy⟩ := h
          cases eq_of_heq hxy
          rw [Sigma.mk.injEq]
          exact ⟨rfl, heq_of_eq (eq_of_ded_of_preResolved hpre hit hjt)⟩
        | _ => exact absurd hdv' (by simp [XItem.dedVar])
      | _ => exact absurd hdv (by simp [XItem.dedVar])
    · rw [xRhsOf_eq_self hqd] at h
      exact absurd (h ▸ mem_xValVars_xRhsOf hwf hpre hpd) hq
  · by_cases hqd : q ∈ xDed Γ
    · rw [xRhsOf_eq_self hpd] at h
      exact absurd (h.symm ▸ mem_xValVars_xRhsOf hwf hpre hqd) hp
    · rw [xRhsOf_eq_self hpd, xRhsOf_eq_self hqd] at h
      exact h

end Pairing

/-! ## The replacement that undoes the substitution -/

section Back

/-- The replacement sending each constant back to the variable it stands for, given a partial
inverse at each sort. Taking the inverse sort by sort is what keeps the definition free of
casts. -/
def backOf (inv : ∀ τ : S.Srt, S.Op → Option (α τ)) :
    ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f => (inv (S.resSort f) f).map Term.var

theorem replaced_backOf {inv : ∀ τ : S.Srt, S.Op → Option (α τ)} {f : S.Op}
    (h : Replaced (backOf (α := α) inv) f) : (inv (S.resSort f) f).isSome := by
  rw [Replaced, backOf] at h
  cases hinv : inv (S.resSort f) f with
  | none =>
    rw [hinv] at h
    simp at h
  | some y => simp

/-- Replacing back the constant of a variable returns the variable. -/
theorem replaceConsts_backOf {inv : ∀ τ : S.Srt, S.Op → Option (α τ)} {f : S.Op}
    (h0 : S.arity f = 0) {x : α (S.resSort f)} (hinv : inv (S.resSort f) f = some x) :
    replaceConsts (backOf inv) (constTerm h0 rfl : Term S α (S.resSort f)) = .var x := by
  rw [constTerm, replaceConsts_app_some (g := backOf inv) (u := Term.var x) ?_ rfl]
  rw [backOf, hinv, Option.map_some]

/-- The same at any sort the symbol has: the symbol being a variable here, its sort may be
substituted. -/
theorem replaceConsts_backOf' {inv : ∀ τ : S.Srt, S.Op → Option (α τ)} {f : S.Op}
    (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) {x : α τ}
    (hinv : inv τ f = some x) :
    replaceConsts (backOf inv) (constTerm h0 hτ : Term S α τ) = .var x := by
  subst hτ
  exact replaceConsts_backOf h0 hinv

/-- The partial inverse of a family of constants, taken at each sort among a given set of
variables. The set is a parameter because §4.1.1's construction *pairs* the constant of a
constraint's second-order variable with the constant of the variable it deduces
(`FreshConsts.paired`): one constant then has two preimages of different kinds, and a replacement
can invert only one side. `prop:syst_resolus`(1) inverts the first-order one and
`prop:syst_resolus`(2) the second (finding 137). -/
noncomputable def invIn (V : Finset (Sigma α)) (c : ∀ τ : S.Srt, α τ → S.Op)
    (τ : S.Srt) (f : S.Op) : Option (α τ) :=
  @dite _ (∃ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ V ∧ c τ y = f)
    (Classical.propDecidable _) (fun h => some h.choose) fun _ => none

theorem invIn_some (V : Finset (Sigma α)) (c : ∀ τ : S.Srt, α τ → S.Op) {τ : S.Srt}
    {f : S.Op} (h : (invIn V c τ f).isSome) :
    ∃ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ V ∧ c τ y = f := by
  by_cases hex : ∃ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ V ∧ c τ y = f
  · exact hex
  · rw [invIn, dite_eq_right hex] at h
    simp at h

theorem invIn_eq (V : Finset (Sigma α)) (c : ∀ τ : S.Srt, α τ → S.Op) {τ : S.Srt}
    {x : α τ} (hx : (⟨τ, x⟩ : Sigma α) ∈ V)
    (hinj : ∀ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ V → c τ y = c τ x → y = x) :
    invIn V c τ (c τ x) = some x := by
  have hex : ∃ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ V ∧ c τ y = c τ x := ⟨x, hx, rfl⟩
  rw [invIn, dite_eq_left hex]
  exact congrArg some (hinj _ hex.choose_spec.1 hex.choose_spec.2)

variable [DecidableEq (Sigma α)]

/-- The inverse `prop:syst_resolus`(1) takes: at the variables the values of the system mention. -/
noncomputable def invOf [Fintype ι] (Γ : XSystem S α ι) (c : ∀ τ : S.Srt, α τ → S.Op) :
    ∀ τ : S.Srt, S.Op → Option (α τ) := invIn (xValVarsFinset Γ) c

theorem invOf_some [Fintype ι] (Γ : XSystem S α ι) (c : ∀ τ : S.Srt, α τ → S.Op) {τ : S.Srt}
    {f : S.Op} (h : (invOf Γ c τ f).isSome) :
    ∃ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ xValVarsFinset Γ ∧ c τ y = f := invIn_some _ c h

theorem invOf_eq [Fintype ι] (Γ : XSystem S α ι) (c : ∀ τ : S.Srt, α τ → S.Op) {τ : S.Srt}
    {x : α τ} (hx : (⟨τ, x⟩ : Sigma α) ∈ xValVarsFinset Γ)
    (hinj : ∀ y : α τ, (⟨τ, y⟩ : Sigma α) ∈ xValVarsFinset Γ → c τ y = c τ x → y = x) :
    invOf Γ c τ (c τ x) = some x := invIn_eq _ c hx hinj

end Back

/-! ## The data exists -/

section Existence

variable [DecidableEq (Sigma α)] [Nonempty ι] {Γ : XSystem S α ι}

/-- The lookup either returns its argument or a variable of the system. -/
theorem xRhsOf_eq_or_mem : ∀ {Γ : XSystem S α ι} {p : Sigma α},
    xRhsOf p Γ = p ∨ ∃ it ∈ Γ, ∃ q, it.rhsPair = some (q, xRhsOf p Γ)
  | [], _ => Or.inl rfl
  | it :: rest, p => by
    cases hpair : it.rhsPair with
    | none =>
      simp only [xRhsOf, hpair]
      rcases xRhsOf_eq_or_mem (Γ := rest) (p := p) with h | ⟨it', hit', q, hq⟩
      exacts [Or.inl h, Or.inr ⟨it', List.mem_cons_of_mem _ hit', q, hq⟩]
    | some qr =>
      obtain ⟨q, r⟩ := qr
      simp only [xRhsOf, hpair]
      by_cases hq : q = p
      · rw [ite_eq_left hq]
        exact Or.inr ⟨it, List.mem_cons_self .., q, by rw [hpair]⟩
      · rw [ite_eq_right hq]
        rcases xRhsOf_eq_or_mem (Γ := rest) (p := p) with h | ⟨it', hit', q', hq'⟩
        exacts [Or.inl h, Or.inr ⟨it', List.mem_cons_of_mem _ hit', q', hq'⟩]

section OfFintype

variable [Fintype ι]

/-- The right-hand side a constraint pairs with is a variable the item mentions. -/
theorem XItem.mem_varsFinset_of_rhsPair {it : XItem S α ι} {q r : Sigma α}
    (h : it.rhsPair = some (q, r)) : r ∈ XItem.varsFinset it := by
  cases it with
  | ded X t =>
    rw [XItem.rhsPair] at h
    cases ht : t (Classical.arbitrary ι) with
    | var y =>
      rw [ht] at h
      have h1 := Option.some.inj h
      simp only [Prod.mk.injEq] at h1
      rw [← h1.2, XItem.varsFinset]
      refine Finset.mem_insert_of_mem (Val.mem_varsFinset ?_)
      exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by rw [ht]; simp⟩
    | app f hf ts =>
      rw [ht] at h
      exact absurd h (by simp)
  | _ => exact absurd h (by simp [XItem.rhsPair])

/-- So the lookup stays inside the system. -/
theorem mem_xVarFinset_xRhsOf {p : Sigma α} (hp : p ∈ xVarFinset Γ) :
    xRhsOf p Γ ∈ xVarFinset Γ := by
  rcases xRhsOf_eq_or_mem (Γ := Γ) (p := p) with h | ⟨it, hit, q, hq⟩
  · rw [h]
    exact hp
  · exact mem_xVarFinset hit (XItem.mem_varsFinset_of_rhsPair hq)

end OfFintype

variable [Kinds S]

/-- Second- and first-order variables are disjoint, as §4.1 assumes: a constraint's second-order
variable occurs in no value, unless it is the variable it deduces — which is how chapter 3 writes
a constraint. -/
def XKindsOk (Γ : XSystem S α ι) : Prop :=
  ∀ it ∈ Γ, ∀ {τ : S.Srt} (X : α τ) (t : Val S α ι τ), it = XItem.ded X t →
    (⟨τ, X⟩ : Sigma α) ∉ xValVars Γ ∨ t = fun _ => Term.var X

/-- On a variable the values mention, the lookup is the identity: a second-order variable that
occurs in a value deduces itself. -/
theorem xRhsOf_eq_self_of_valVars (hwf : XSysWF Γ) (hpre : XPreResolved Γ) (hkinds : XKindsOk Γ)
    {p : Sigma α} (hp : p ∈ xValVars Γ) : xRhsOf p Γ = p := by
  by_cases hded : p ∈ xDed Γ
  · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hded
    cases it with
    | ded X t =>
      rw [XItem.dedVar, Option.some.injEq] at hdv
      obtain ⟨x, rfl⟩ := hpre.varRhs _ hit
      rcases hkinds _ hit X (fun _ => Term.var x) rfl with hnot | heq
      · exact absurd (hdv ▸ hp) hnot
      · have hxX : x = X := by
          simpa using congrFun heq (Classical.arbitrary ι)
        subst hxX
        rw [← hdv]
        exact xRhsOf_of_mem hwf hit
    | _ => exact absurd hdv (by simp [XItem.dedVar])
  · exact xRhsOf_eq_self hded

variable [Nonempty S.Srt] {E : Rules S α}

/-- **The data of §4.1.1's construction exists, avoiding any finite set of symbols.** With
infinitely many free public constants of each sort, one can be chosen for every variable — fresh for
the system, outside the set given, a constraint's second-order variable taking the constant of the
variable it deduces — so Proposition 4.5(1) applies to every well-formed, pre-resolved system whose
two kinds of variables are disjoint. The set is what the thesis' "quitte à renommer les constantes
libres" asks for: `prop:syst_resolus`(2) reads the construction's constants against *another* system
and two solutions, and that is a finite condition. -/
theorem exists_freshConsts_avoiding [Finite ι] (hinf : FreeConstsInfinite E) (hwf : XSysWF Γ)
    (hpre : XPreResolved Γ) (hkinds : XKindsOk Γ) (V : Finset S.Op) :
    ∃ hc : FreshConsts E Γ, (∀ f, Replaced hc.back f → f ∉ V) ∧
      ∀ f, Replaced hc.backSo f → f ∉ V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨c₀, -⟩ := exists_fresh_freeConst hinf ∅ (Classical.arbitrary S.Srt)
  obtain ⟨e, he, hinje⟩ := exists_fresh_freeConsts hinf (xOpFinset Γ ∪ V) c₀ (xVarFinset Γ)
  choose d hdpub hdar hdsort hdfree hdnot using
    fun τ : S.Srt => exists_fresh_freeConst hinf (xOpFinset Γ ∪ V ∪ (xVarFinset Γ).image e) τ
  -- the constant of a variable: the one of the variable it deduces
  set c : ∀ τ : S.Srt, α τ → S.Op :=
    fun τ x => if (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ then e (xRhsOf ⟨τ, x⟩ Γ) else d τ with hcdef
  have hc_mem : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ →
      c τ x = e (xRhsOf ⟨τ, x⟩ Γ) := by
    intro τ x hx
    rw [hcdef]
    exact ite_eq_left hx
  have hc_not : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∉ xVarFinset Γ → c τ x = d τ := by
    intro τ x hx
    rw [hcdef]
    exact ite_eq_right hx
  -- on a variable the values mention, the constant is simply `e`
  have hc_val : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ xValVars Γ →
      c τ x = e ⟨τ, x⟩ := by
    intro τ x hx
    rw [hc_mem τ x (mem_xVarFinset_of_valVars hx),
      xRhsOf_eq_self_of_valVars hwf hpre hkinds hx]
  -- and it is a free public constant of the right sort, fresh for the system
  have hcpub : ∀ (τ : S.Srt) (x : α τ), Kinds.Pub (c τ x) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ
    · rw [hc_mem τ x hx]
      exact (he _ (mem_xVarFinset_xRhsOf hx)).1
    · rw [hc_not τ x hx]
      exact hdpub τ
  have hcar : ∀ (τ : S.Srt) (x : α τ), S.arity (c τ x) = 0 := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ
    · rw [hc_mem τ x hx]
      exact (he _ (mem_xVarFinset_xRhsOf hx)).2.1
    · rw [hc_not τ x hx]
      exact hdar τ
  have hcsort : ∀ (τ : S.Srt) (x : α τ), S.resSort (c τ x) = τ := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ
    · rw [hc_mem τ x hx, (he _ (mem_xVarFinset_xRhsOf hx)).2.2.1]
      exact xRhsOf_fst
    · rw [hc_not τ x hx]
      exact hdsort τ
  have hcfree : ∀ (τ : S.Srt) (x : α τ), FreeSem E (c τ x) := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ
    · rw [hc_mem τ x hx]
      exact (he _ (mem_xVarFinset_xRhsOf hx)).2.2.2.1
    · rw [hc_not τ x hx]
      exact hdfree τ
  have hcnotIn : ∀ (τ : S.Srt) (x : α τ), c τ x ∉ xOpFinset Γ ∪ V := by
    intro τ x
    by_cases hx : (⟨τ, x⟩ : Sigma α) ∈ xVarFinset Γ
    · rw [hc_mem τ x hx]
      exact (he _ (mem_xVarFinset_xRhsOf hx)).2.2.2.2
    · rw [hc_not τ x hx]
      exact fun hmem => hdnot τ (Finset.mem_union_left _ hmem)
  -- the constants are pairwise distinct on the variables the values mention
  have hinj_val : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ∈ xValVarsFinset Γ →
      ∀ x : α τ, (⟨τ, x⟩ : Sigma α) ∈ xValVarsFinset Γ → c τ y = c τ x → y = x := by
    intro τ y hy x hx hyx
    have h1 : e ⟨τ, y⟩ = e ⟨τ, x⟩ := by
      rw [← hc_val τ y (mem_xValVarsFinset_iff.mp hy),
        ← hc_val τ x (mem_xValVarsFinset_iff.mp hx)]
      exact hyx
    have h2 := hinje ⟨τ, y⟩ (mem_xVarFinset_of_mem_xValVarsFinset hy) ⟨τ, x⟩
      (mem_xVarFinset_of_mem_xValVarsFinset hx) h1
    simpa using h2
  refine ⟨{
    c := c
    pub := hcpub
    arity := hcar
    sort := hcsort
    paired := ?_
    back := backOf (invOf Γ c)
    back_free := ?_
    back_arity := ?_
    back_notIn := ?_
    back_inv := ?_
    backSo := backOf (invIn (xVarFinset Γ \ xValVarsFinset Γ) c)
    backSo_free := ?_
    backSo_arity := ?_
    backSo_notIn := ?_
    backSo_inv := ?_ }, ?_, ?_⟩
  · -- the pairing
    intro τ X x hit
    have hX : (⟨τ, X⟩ : Sigma α) ∈ xVarFinset Γ :=
      mem_xVarFinset hit (by rw [XItem.varsFinset]; exact Finset.mem_insert_self _ _)
    have hx : (⟨τ, x⟩ : Sigma α) ∈ xValVars Γ :=
      Set.mem_iUnion₂.mpr ⟨_, hit, Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩⟩
    rw [hc_mem τ X hX, xRhsOf_of_mem hwf hit, hc_val τ x hx]
  · -- the replaced symbols are free
    intro f hf
    obtain ⟨y, hy, hcy⟩ := invOf_some Γ c (replaced_backOf hf)
    rw [← hcy]
    exact hcfree _ y
  · -- and are constants
    intro f hf
    obtain ⟨y, hy, hcy⟩ := invOf_some Γ c (replaced_backOf hf)
    rw [← hcy]
    exact hcar _ y
  · -- and do not occur in the system
    intro f hf hocc
    obtain ⟨y, hy, hcy⟩ := invOf_some Γ c (replaced_backOf hf)
    refine hcnotIn _ y (Finset.mem_union_left _ ?_)
    rw [hcy]
    exact mem_xOpFinset_of_occursOp hocc
  · -- replacing back returns the variable
    intro τ x hx
    exact replaceConsts_backOf' _ _
      (invOf_eq Γ c (mem_xValVarsFinset_iff.mpr hx)
        (fun y hy hyx => hinj_val τ y hy x (mem_xValVarsFinset_iff.mpr hx) hyx))
  · -- the second-order replacement's symbols are free too
    intro f hf
    obtain ⟨y, -, hcy⟩ := invIn_some _ c (replaced_backOf hf)
    rw [← hcy]
    exact hcfree _ y
  · intro f hf
    obtain ⟨y, -, hcy⟩ := invIn_some _ c (replaced_backOf hf)
    rw [← hcy]
    exact hcar _ y
  · intro f hf hocc
    obtain ⟨y, -, hcy⟩ := invIn_some _ c (replaced_backOf hf)
    refine hcnotIn _ y (Finset.mem_union_left _ ?_)
    rw [hcy]
    exact mem_xOpFinset_of_occursOp hocc
  · -- and on the second-order side it returns the second-order variable
    intro τ X hX
    have hXvar : (⟨τ, X⟩ : Sigma α) ∈ xVarFinset Γ := mem_xVarFinset_of_mem_xSoVars hX
    have hXmem : (⟨τ, X⟩ : Sigma α) ∈ xVarFinset Γ \ xValVarsFinset Γ :=
      Finset.mem_sdiff.mpr ⟨hXvar, fun hc => hX.2 (mem_xValVarsFinset_iff.mp hc)⟩
    refine replaceConsts_backOf' _ _ (invIn_eq _ c hXmem fun y hy hcy => ?_)
    obtain ⟨hyvar, hyval⟩ := Finset.mem_sdiff.mp hy
    have h1 : e (xRhsOf (⟨τ, y⟩ : Sigma α) Γ) = e (xRhsOf (⟨τ, X⟩ : Sigma α) Γ) := by
      rw [← hc_mem τ y hyvar, ← hc_mem τ X hXvar]
      exact hcy
    have h2 := hinje _ (mem_xVarFinset_xRhsOf hyvar) _ (mem_xVarFinset_xRhsOf hXvar) h1
    have h3 := xRhsOf_inj_of_not_valVars hwf hpre
      (fun hc => hyval (mem_xValVarsFinset_iff.mpr hc)) hX.2 h2
    simpa using h3
  · -- the first-order replacement's symbols avoid the extra set
    intro f hf hmem
    obtain ⟨y, -, hcy⟩ := invOf_some Γ c (replaced_backOf hf)
    refine hcnotIn _ y (Finset.mem_union_right _ ?_)
    rw [hcy]
    exact hmem
  · -- and so do the second-order replacement's
    intro f hf hmem
    obtain ⟨y, -, hcy⟩ := invIn_some _ c (replaced_backOf hf)
    refine hcnotIn _ y (Finset.mem_union_right _ ?_)
    rw [hcy]
    exact hmem


/-- **And the construction exists**, which is what `prop:syst_resolus`(1) needs. -/
theorem exists_freshConsts [Finite ι] (hinf : FreeConstsInfinite E) (hwf : XSysWF Γ)
    (hpre : XPreResolved Γ) (hkinds : XKindsOk Γ) : Nonempty (FreshConsts E Γ) :=
  ⟨(exists_freshConsts_avoiding hinf hwf hpre hkinds ∅).choose⟩


end Existence



/-! ## Proposition 4.5(1), unconditionally -/

/-- **Proposition 4.5(1)**: a resolved system is satisfiable. The constants the construction needs
exist, so nothing is assumed beyond the conventions of §4.1: the system is well formed, its records
of `σ` meet nothing else, its two kinds of variables are disjoint, and the rules of `R` contain no
symbol free in `E`. -/
theorem xSatisfiable_of_resolved' [Kinds S] [DecidableEq (Sigma α)] [Finite ι]
    [Nonempty ι] [Nonempty S.Srt] [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α}
    {Γ : XSystem S α ι} {Y : Set (Sigma α)}
    (hinf : FreeConstsInfinite E)
    (hRfree : ∀ p ∈ R, ∀ f, Occurs f p.lhs ∨ Occurs f p.rhs → ¬ FreeSem E f)
    (hwf : XSysWF Γ) (hσ : XSigmaOk Γ) (hres : XResolved E R Γ) (hkinds : XKindsOk Γ) :
    XSatisfiable E R Y Γ := by
  classical
  obtain ⟨hc⟩ := exists_freshConsts hinf hwf hres.pre hkinds
  exact xSatisfiable_of_resolved hRfree hwf hσ hres hc

end Procedure
