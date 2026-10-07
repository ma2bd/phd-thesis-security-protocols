import Compute.DecEq
import Procedure.Fresh

/-!
# The readings as finite sets

Layer 0 of `PLAN-TOOL.md`, second brick. The rules' side conditions test membership in
`xPars`, `xDed`, `xBound`, `xSolved`, `xSolvedFo`, `xSolvedSo`, `xIntro`, `xCovered` — all of them
`Set`s, so none of them decidable. Each has a finite twin here, with the one bridge lemma that
makes a proof about the `Set` a decision about the `Finset`.

Six of the eight are **selector-shaped**: `{p | some p ∈ Γ.map sel}` for an item-level
`sel : XItem S α ι → Option (Sigma α)`. One construction and one lemma serve all six. The other
two are unions over the items — `xIntro` because an equation introduces a *list* of binders,
`xCovered` because a constraint covers a value's variables — and take the shape `xVarFinset`
already has.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-! ## The selector-shaped readings -/

section Selector

/-- **What an item-level selector names, as a finite set.** -/
def xSelFinset (sel : XItem S α ι → Option (Sigma α)) (Γ : XSystem S α ι) : Finset (Sigma α) :=
  (Γ.filterMap sel).toFinset

@[simp] theorem mem_xSelFinset {sel : XItem S α ι → Option (Sigma α)} {Γ : XSystem S α ι}
    {p : Sigma α} : p ∈ xSelFinset sel Γ ↔ some p ∈ Γ.map sel := by
  simp only [xSelFinset, List.mem_toFinset, List.mem_filterMap, List.mem_map]

/-- `xPars` as a finite set. -/
def xParsFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.par Γ

@[simp] theorem mem_xParsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xParsFinset Γ ↔ p ∈ xPars Γ := mem_xSelFinset

/-- `xDed` as a finite set. -/
def xDedFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.dedVar Γ

@[simp] theorem mem_xDedFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xDedFinset Γ ↔ p ∈ xDed Γ := mem_xSelFinset

/-- `xBound` as a finite set. -/
def xBoundFinset' (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.bound Γ

@[simp] theorem mem_xBoundFinset' {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xBoundFinset' Γ ↔ p ∈ xBound Γ := mem_xSelFinset

/-- `xSolved` as a finite set. -/
def xSolvedFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedVar Γ

@[simp] theorem mem_xSolvedFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedFinset Γ ↔ p ∈ xSolved Γ := mem_xSelFinset

/-- `xSolvedFo` as a finite set. -/
def xSolvedFoFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedFo Γ

@[simp] theorem mem_xSolvedFoFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedFoFinset Γ ↔ p ∈ xSolvedFo Γ := mem_xSelFinset

/-- `xSolvedSo` as a finite set. -/
def xSolvedSoFinset (Γ : XSystem S α ι) : Finset (Sigma α) := xSelFinset XItem.solvedSo Γ

@[simp] theorem mem_xSolvedSoFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSolvedSoFinset Γ ↔ p ∈ xSolvedSo Γ := mem_xSelFinset

end Selector

/-! ## The two unions over the items -/

section Union

/-- What an item introduces, as a finite set. -/
def XItem.introFinset : XItem S α ι → Finset (Sigma α)
  | .eqn Zs _ _ => Zs.toFinset
  | it => (XItem.bound it).toFinset

@[simp] theorem mem_XItem_introFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.introFinset it ↔ p ∈ XItem.intro it := by
  cases it <;> simp [XItem.introFinset, XItem.intro, XItem.bound, eq_comm]

/-- `xIntro` as a finite set. -/
def xIntroFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.introFinset it ∪ acc) ∅

@[simp] theorem mem_xIntroFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xIntroFinset Γ ↔ p ∈ xIntro Γ := by
  induction Γ with
  | nil => simp [xIntroFinset, xIntro]
  | cons it rest ih =>
    rw [xIntroFinset, List.foldr_cons, Finset.mem_union, ← xIntroFinset, ih]
    constructor
    · rintro (h | h)
      · exact Set.mem_biUnion (List.mem_cons_self ..) (mem_XItem_introFinset.mp h)
      · obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_biUnion (List.mem_cons_of_mem _ hjt) hj
    · intro h
      obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
      rcases List.mem_cons.mp hjt with rfl | hc
      · exact Or.inl (mem_XItem_introFinset.mpr hj)
      · exact Or.inr (Set.mem_biUnion hc hj)

variable [Fintype ι]

/-- What a constraint covers, as a finite set. -/
def XItem.coveredFinset : XItem S α ι → Finset (Sigma α)
  | .ded _ t => Val.varsFinset t
  | _ => ∅

@[simp] theorem mem_XItem_coveredFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.coveredFinset it ↔ p ∈ XItem.covered it := by
  cases it with
  | ded X t =>
    exact ⟨fun h => Val.mem_vars_of_mem_varsFinset h, fun h => Val.mem_varsFinset h⟩
  | _ => simp [XItem.coveredFinset, XItem.covered]

/-- `xCovered` as a finite set. -/
def xCoveredFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.coveredFinset it ∪ acc) ∅

@[simp] theorem mem_xCoveredFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xCoveredFinset Γ ↔ p ∈ xCovered Γ := by
  induction Γ with
  | nil => simp [xCoveredFinset, xCovered]
  | cons it rest ih =>
    rw [xCoveredFinset, List.foldr_cons, Finset.mem_union, ← xCoveredFinset, ih]
    constructor
    · rintro (h | h)
      · exact Set.mem_biUnion (List.mem_cons_self ..) (mem_XItem_coveredFinset.mp h)
      · obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
        exact Set.mem_biUnion (List.mem_cons_of_mem _ hjt) hj
    · intro h
      obtain ⟨jt, hjt, hj⟩ := Set.mem_iUnion₂.mp h
      rcases List.mem_cons.mp hjt with rfl | hc
      · exact Or.inl (mem_XItem_coveredFinset.mpr hj)
      · exact Or.inr (Set.mem_biUnion hc hj)

end Union

/-! ## All the variables a system mentions

`xVarFinset` is **not** the twin this needs: it is contained in `xVars` but does not contain it, an
equation's bound variables being ones the system introduces without their occurring in either side
(`mem_xVars_of_mem_xVarFinset` is the only direction that holds). A rule that invents a variable
asks for freshness against `xVars`, so the test needs a finite set that *contains* it, and `xVars`'s
own three parts are each already finite: the values' (`xValVarsFinset`), the recipes' — which are a
`Finset` coerced, so the twin is immediate — and what the items introduce (`xIntroFinset`).
-/

section Vars

/-- The variables an item's recipes mention, as a finite set. -/
def XItem.recipeVarsFinset : XItem S α ι → Finset (Sigma α)
  | .know M _ => M.varFinset
  | .eqn _ M N => M.varFinset ∪ N.varFinset
  | .solSo _ M => M.varFinset
  | _ => ∅

@[simp] theorem XItem.mem_recipeVarsFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.recipeVarsFinset it ↔ p ∈ XItem.recipeVars it := by
  cases it <;> simp [XItem.recipeVarsFinset, XItem.recipeVars]

/-- And for the whole system. -/
def xRecipeVarsFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.recipeVarsFinset it ∪ acc) ∅

@[simp] theorem mem_xRecipeVarsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xRecipeVarsFinset Γ ↔ ∃ it ∈ Γ, p ∈ XItem.recipeVars it := by
  induction Γ with
  | nil => simp [xRecipeVarsFinset]
  | cons it rest ih =>
    have hcons : xRecipeVarsFinset (it :: rest)
        = XItem.recipeVarsFinset it ∪ xRecipeVarsFinset rest := rfl
    rw [hcons, Finset.mem_union, XItem.mem_recipeVarsFinset, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨it', hit', hp⟩)
      · exact ⟨it, Or.inl rfl, h⟩
      · exact ⟨it', Or.inr hit', hp⟩
    · rintro ⟨it', hit' | hit', hp⟩
      · exact Or.inl (hit' ▸ hp)
      · exact Or.inr ⟨it', hit', hp⟩

variable [Fintype ι]

/-- **`var(Σ)` as a finite set**, which is what a freshness test needs. -/
def xVarsFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  xValVarsFinset Γ ∪ xRecipeVarsFinset Γ ∪ xIntroFinset Γ

@[simp] theorem mem_xVarsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xVarsFinset Γ ↔ p ∈ xVars Γ := by
  rw [xVarsFinset, xVars, Finset.mem_union, Finset.mem_union, Set.mem_union, Set.mem_union,
    mem_xValVarsFinset_iff, mem_xIntroFinset, mem_xRecipeVarsFinset]
  simp only [Set.mem_iUnion, exists_prop]

instance decidableMemXVars {Γ : XSystem S α ι} {p : Sigma α} : Decidable (p ∈ xVars Γ) :=
  decidable_of_iff _ mem_xVarsFinset

end Vars

/-! ## And so every membership the rules test is decidable

One practical note. These are genuine, computing instances — `@decide _ (decidableMemXPars …)`
evaluates — but Lean does **not** find them by resolution: a `Decidable (p ∈ s)` whose `s` is a
`Set` is not indexed usefully in the discrimination tree, `Set` membership being a function
application. So the executable should compute with the `Finset` twins above and keep the `Set`
statements for the proofs, with the `mem_…` bridges between them; the instances below are for
supplying explicitly at a concrete site, not for `decide` to pick up. -/

section Decidable

variable {Γ : XSystem S α ι} {p : Sigma α}

instance decidableMemXPars : Decidable (p ∈ xPars Γ) := decidable_of_iff _ mem_xParsFinset
instance decidableMemXDed : Decidable (p ∈ xDed Γ) := decidable_of_iff _ mem_xDedFinset
instance decidableMemXBound : Decidable (p ∈ xBound Γ) := decidable_of_iff _ mem_xBoundFinset'
instance decidableMemXSolved : Decidable (p ∈ xSolved Γ) := decidable_of_iff _ mem_xSolvedFinset
instance decidableMemXSolvedFo : Decidable (p ∈ xSolvedFo Γ) :=
  decidable_of_iff _ mem_xSolvedFoFinset
instance decidableMemXSolvedSo : Decidable (p ∈ xSolvedSo Γ) :=
  decidable_of_iff _ mem_xSolvedSoFinset
instance decidableMemXIntro [Fintype ι] : Decidable (p ∈ xIntro Γ) :=
  decidable_of_iff _ mem_xIntroFinset
instance decidableMemXCovered [Fintype ι] : Decidable (p ∈ xCovered Γ) :=
  decidable_of_iff _ mem_xCoveredFinset

end Decidable

/-! ## The nodes of a system, and the variables its terms mention

`Narrowing` picks its redex among the nodes of the frame's and the constraints' own terms — the
thesis' `st¹(Φ, 𝒞)`, which is `xSt` — and asks that the redex's variables be ones those terms
mention, which is `xPhiVars`. Both are unions of finite things, so both have twins; what an
enumerator needs of the first is that it can be *listed*, since that is where the redex comes from.
-/

section St

variable [DecidableEq S.Srt] [DecidableEq S.Op]

/-- The subterms of a term, as a finite set. -/
def Term.subtermsFinset : ∀ {τ : S.Srt}, Term S α τ → Finset (STerm S α)
  | τ, .var x => {⟨τ, Term.var x⟩}
  | τ, .app f hf ts =>
    insert ⟨τ, Term.app f hf ts⟩ (Finset.univ.biUnion fun i => Term.subtermsFinset (ts i))

@[simp] theorem Term.mem_subtermsFinset : ∀ {τ : S.Srt} {t : Term S α τ} {q : STerm S α},
    q ∈ Term.subtermsFinset t ↔ q ∈ t.subterms
  | _, .var x, q => by simp [Term.subtermsFinset]
  | _, .app f hf ts, q => by
    rw [Term.subtermsFinset, Finset.mem_insert, Term.subterms_app, Set.mem_insert_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_iUnion]
    exact or_congr Iff.rfl ⟨fun ⟨i, hi⟩ => ⟨i, Term.mem_subtermsFinset.mp hi⟩,
      fun ⟨i, hi⟩ => ⟨i, Term.mem_subtermsFinset.mpr hi⟩⟩

theorem mem_foldr_subtermsFinset {i : ι} {q : STerm S α} :
    ∀ l : List ((τ : S.Srt) × Val S α ι τ),
      q ∈ l.foldr (fun r acc => Term.subtermsFinset (r.2 i) ∪ acc) ∅ ↔
        ∃ r ∈ l, q ∈ Term.subterms (r.2 i)
  | [] => by simp
  | r :: rest => by
    rw [List.foldr_cons, Finset.mem_union, Term.mem_subtermsFinset,
      mem_foldr_subtermsFinset rest]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨r', hr', h⟩)
      · exact ⟨r, Or.inl rfl, h⟩
      · exact ⟨r', Or.inr hr', h⟩
    · rintro ⟨r', hr' | hr', h⟩
      · exact Or.inl (hr' ▸ h)
      · exact Or.inr ⟨r', hr', h⟩

/-- **`st¹(Φ, 𝒞)` as a finite set**, which is where `Narrowing`'s redex comes from. -/
def xStFinset (Γ : XSystem S α ι) (i : ι) : Finset (STerm S α) :=
  (Γ.flatMap XItem.measVals).foldr (fun r acc => Term.subtermsFinset (r.2 i) ∪ acc) ∅

@[simp] theorem mem_xStFinset {Γ : XSystem S α ι} {i : ι} {q : STerm S α} :
    q ∈ xStFinset Γ i ↔ q ∈ xSt Γ i := by
  rw [xStFinset, mem_foldr_subtermsFinset, xSt]
  simp only [Set.mem_iUnion, exists_prop]

end St

section PhiVars

variable [Fintype ι]

/-- The variables an item's own terms mention, as a finite set. -/
def XItem.phiVarsFinset : XItem S α ι → Finset (Sigma α)
  | .ded _ t => Val.varsFinset t
  | .eq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .neq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .know _ t => Val.varsFinset t
  | _ => ∅

@[simp] theorem XItem.mem_phiVarsFinset {it : XItem S α ι} {p : Sigma α} :
    p ∈ XItem.phiVarsFinset it ↔ p ∈ XItem.phiVars it := by
  cases it with
  | eq u v =>
    simp only [XItem.phiVarsFinset, XItem.phiVars, Finset.mem_union, Set.mem_union]
    exact or_congr ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
      ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | neq u v =>
    simp only [XItem.phiVarsFinset, XItem.phiVars, Finset.mem_union, Set.mem_union]
    exact or_congr ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
      ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | ded X t =>
    exact ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | know M t =>
    exact ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | _ => simp [XItem.phiVarsFinset, XItem.phiVars]

/-- **`var(Φ, 𝒞)` as a finite set.** -/
def xPhiVarsFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun it acc => XItem.phiVarsFinset it ∪ acc) ∅

@[simp] theorem mem_xPhiVarsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xPhiVarsFinset Γ ↔ p ∈ xPhiVars Γ := by
  induction Γ with
  | nil => simp [xPhiVarsFinset, xPhiVars]
  | cons it rest ih =>
    have hcons : xPhiVarsFinset (it :: rest)
        = XItem.phiVarsFinset it ∪ xPhiVarsFinset rest := rfl
    rw [hcons, Finset.mem_union, XItem.mem_phiVarsFinset, ih, xPhiVars, xPhiVars]
    simp only [Set.mem_iUnion, List.mem_cons, exists_prop]
    constructor
    · rintro (h | ⟨it', hit', h⟩)
      · exact ⟨it, Or.inl rfl, h⟩
      · exact ⟨it', Or.inr hit', h⟩
    · rintro ⟨it', hit' | hit', h⟩
      · exact Or.inl (hit' ▸ h)
      · exact Or.inr ⟨it', hit', h⟩

end PhiVars

/-! ## Recipes

`Project` and `Discard` ask for a recipe to be **legal at a position**: a public term over the
parameters published so far and the second-order variables introduced so far. Both halves are
decidable — the first because the symbols of a term are a finite set with an `↔` to `Occurs`
(`mem_opFinset`), the second because the two readings have finite twins — and an enumerator has to
test it.
-/

section Recipes

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Op]

instance decidablePubTerm {τ : S.Srt} {M : Term S α τ} : Decidable (PubTerm M) :=
  decidable_of_iff (∀ f ∈ opFinset M, Kinds.Pub f)
    ⟨fun h f hf => h f (mem_opFinset.mpr hf), fun h f hf => h f (mem_opFinset.mp hf)⟩

instance decidableXRecipeOpen {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} :
    Decidable (XRecipeOpen Γ M) :=
  decidable_of_iff (PubTerm M ∧ ∀ p ∈ M.varFinset, p ∈ xParsFinset Γ ∪ xDedFinset Γ) (by
    rw [XRecipeOpen, RecipeIn]
    refine and_congr_right fun _ => ⟨fun h p hp => ?_, fun h p hp => ?_⟩
    · rcases Finset.mem_union.mp (h p (Finset.mem_coe.mp hp)) with hc | hc
      · exact Or.inl (mem_xParsFinset.mp hc)
      · exact Or.inr (mem_xDedFinset.mp hc)
    · rcases h (Finset.mem_coe.mpr hp) with hc | hc
      · exact Finset.mem_union_left _ (mem_xParsFinset.mpr hc)
      · exact Finset.mem_union_right _ (mem_xDedFinset.mpr hc))

end Recipes

/-! ## The second-order variables

`xSoVars` is the one reading that **subtracts**: a variable is second-order when a constraint, a
`solSo` or a recipe names it *and* no value does. Its three positive halves already have finite
twins, so the difference is the whole construction.
-/

section SoVars

variable [Fintype ι]

/-- **`xSoVars` as a finite set.** -/
def xSoVarsFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  (xDedFinset Γ ∪ xSolvedSoFinset Γ ∪ xRecipeVarsFinset Γ) \ xValVarsFinset Γ

@[simp] theorem mem_xSoVarsFinset {Γ : XSystem S α ι} {p : Sigma α} :
    p ∈ xSoVarsFinset Γ ↔ p ∈ xSoVars Γ := by
  rw [xSoVarsFinset, Finset.mem_sdiff, xSoVars, Set.mem_ofPred_eq]
  refine and_congr ?_ (not_congr mem_xValVarsFinset_iff)
  rw [Finset.mem_union, Finset.mem_union, mem_xDedFinset, mem_xSolvedSoFinset,
    mem_xRecipeVarsFinset, or_assoc]

end SoVars

/-! ## Chapter 3's own readings

`SysWF` — the condition the criterion asks of the system the *user* writes — is two finite tests per
item: the variable it binds is new, and the variables its values mention are already asked for.
`csBoundFinset` is in the specification already; the other two readings are here.
-/

section CSystem

variable [Fintype ι]

/-- **The variables an item's values mention, as a finite set.** -/
def Item.varSetFinset : Item S α ι → Finset (Sigma α)
  | .pub _ t => Val.varsFinset t
  | .ded _ => ∅
  | .eq u v => Val.varsFinset u ∪ Val.varsFinset v
  | .neq u v => Val.varsFinset u ∪ Val.varsFinset v

@[simp] theorem Item.mem_varSetFinset {it : Item S α ι} {p : Sigma α} :
    p ∈ Item.varSetFinset it ↔ p ∈ Item.varSet it := by
  cases it with
  | pub w t => exact ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | ded x => simp [Item.varSetFinset, Item.varSet]
  | eq u v =>
    simp only [Item.varSetFinset, Item.varSet, Finset.mem_union, Set.mem_union]
    exact or_congr ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
      ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
  | neq u v =>
    simp only [Item.varSetFinset, Item.varSet, Finset.mem_union, Set.mem_union]
    exact or_congr ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩
      ⟨Val.mem_vars_of_mem_varsFinset, Val.mem_varsFinset⟩

end CSystem

section CSystemDed

/-- **`var²(Σ)` as a finite set**: the variables the constraints ask a recipe for. -/
def csDedFinset (Γ : CSystem S α ι) : Finset (Sigma α) := (Γ.filterMap Item.dedVar).toFinset

@[simp] theorem mem_csDedFinset {Γ : CSystem S α ι} {p : Sigma α} :
    p ∈ csDedFinset Γ ↔ p ∈ csDed Γ := by
  simp [csDedFinset, csDed, List.mem_filterMap, List.mem_map, eq_comm]

end CSystemDed

end Compute
