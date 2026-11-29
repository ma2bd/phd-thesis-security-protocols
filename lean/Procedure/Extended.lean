import Specification.Bounds
import Specification.Constraints
import Procedure.Rewriting
import Procedure.Values

/-!
# Extended constraint systems (§4.1.1)

Chapter 4 solves the systems chapter 3 produced, by transforming *extended* constraint systems `Σ =
Φ; Ψ; 𝒞; 𝒩; σ` (`def:SCE`): environment rules `M ▷ t` saying the attacker knows `t` by the recipe
`M`, second-order equations `∀β. M ⋈ N`, chapter 3's constraints, terms required to be `R`-normal,
and the substitution collecting the resolved variables.

## The encoding

The thesis attaches an *arity* to every second-order variable `X`, and its conditions are
`maxpar(M), maxar(M) ≤ ar(X)`. Chapter 3 avoids arities by *position*: a system is the chronological
list of its items, the arity of a second-order variable is the number of `pub` items before it, and
the discipline is enforced by asking the recipe to be a public term over the parameters of the
**prefix** (`Specification.Recipe`). This file keeps that, and extends the item type with one
constructor per remaining component of `def:SCE`:

* `pub w t` and the rest are chapter 3's items, with `ded X t` generalised: the thesis'
  constraints are `X ▷? t` for an arbitrary `t`, and only *pre-resolved* systems have a variable
  on the right — so the second-order variable gets its own name `X`, where chapter 3 could
  identify it with the first-order variable it deduced;
* `know M t` is a *derived* environment rule (the ones the rules of §4.1.2 add to `Φ`): it
  publishes no parameter, so it does not shift any arity;
* `eqn Zs M N` is `∀Zs. M ⋈ N`, the bound variables taking their arity from the item's position —
  legitimate because in every rule of §4.1.2 all the fresh variables of one application share one
  arity;
* `norm t` is `t ∈ 𝒩`;
* `solFo x t` and `solSo X M` are the two halves of `σ`, which `def:SCE` keeps apart as well
  ("pour tout `x ∈ dom(σ)`, `xσ` est un terme du premier ordre; pour tout `X ∈ dom(σ)`, `Xσ` est
  un terme du second ordre").

What the position buys: Project's and Fail's two arity conditions collapse into "the recipe is
legal at this point" (`Recipe` over the prefix), Coalesce's `ar(X₁) ≤ ar(X₂)` into "X₁'s item
comes first", and the stratification invariant of §4.3 — which the thesis introduces as
"correspondant à la condition de régularité (2) des systèmes initiaux" — into a structural
condition on the list (`XSysWF`), the direct analogue of chapter 3's `SysWF`.

## Solutions

The thesis' `λ` assigns first-order terms to first-order variables and second-order terms to
second-order variables. Here, as in chapter 3, those are two different things: `rc` gives a
*recipe* (a `Term`) to each second-order variable and `lv` a *value* (a `Val`) to each first-order
variable and parameter — exactly chapter 3's `θ` and `ρ = fo θ Γ`. `def:solutions_sce` then reads
item by item (`XItemOk`), along the prefixes of the system (`XRuns`), and the weak solutions of
`def:std_deriv` are the same conditions with `=_E` in place of `=` and the normalisation conditions
dropped, which is the `weak` flag below.

## One naming convention, stated once

A definition here is `lowerCamelCase` when it is data (`xPars`, `xFacts`, `retestRc`) and
`UpperCamelCase` when it is `Prop`-valued (`XSol`, `XStdArity`, `XItem.IsEq`). That is Mathlib's
rule — a proposition is named like a type — and this development leans on it: a decidable twin and
its specification differ only in that capital, so `XItem.isEq : XItem S α ι → Bool` is the test and
`XItem.IsEq : XItem S α ι → Prop` is what it decides. Thirteen such pairs exist, and
`Compute/` is where the twins' soundness is proved.

`lem:sol_faibles` is here: a solution is a weak solution, and at an initial system the two agree.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-- With infinitely many variables of each sort, every sort has one distinct from a given
variable. -/
theorem exists_ne_sigma [∀ τ : S.Srt, Infinite (α τ)] (p : Sigma α) (υ : S.Srt) :
    ∃ y : α υ, (⟨υ, y⟩ : Sigma α) ≠ p := by
  classical
  by_cases hυ : υ = p.1
  · subst hυ
    obtain ⟨y, hy⟩ := exists_ne p.2
    exact ⟨y, fun hc => hy (eq_of_heq (Sigma.ext_iff.mp hc).2)⟩
  · exact ⟨Classical.arbitrary (α υ), fun hc => hυ (congrArg Sigma.fst hc)⟩

/-- With infinitely many variables of each sort, every sort has one outside a finite set. -/
theorem exists_fresh_sigma [∀ τ : S.Srt, Infinite (α τ)] {V : Set (Sigma α)} (hV : V.Finite)
    (υ : S.Srt) : ∃ y : α υ, (⟨υ, y⟩ : Sigma α) ∉ V := by
  by_contra hc
  have hc' : ∀ y : α υ, (⟨υ, y⟩ : Sigma α) ∈ V := by
    intro y
    by_contra hy
    exact hc ⟨y, hy⟩
  have hinj : Function.Injective (fun y : α υ => (⟨υ, y⟩ : Sigma α)) :=
    fun a b hab => eq_of_heq (Sigma.ext_iff.mp hab).2
  refine Set.infinite_range_of_injective hinj (hV.subset ?_)
  rintro q ⟨y, rfl⟩
  exact hc' y

/-- And a whole family of them, pairwise distinct: the "variables fraîches" of §4.1's rules. -/
theorem exists_fresh_family [∀ τ : S.Srt, Infinite (α τ)] :
    ∀ {n : ℕ} (σ : Fin n → S.Srt) {V : Set (Sigma α)}, V.Finite →
      ∃ Xs : (i : Fin n) → α (σ i), (∀ i, (⟨σ i, Xs i⟩ : Sigma α) ∉ V) ∧
        ∀ i j, (⟨σ i, Xs i⟩ : Sigma α) = ⟨σ j, Xs j⟩ → i = j
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, σ, V, hV => by
    obtain ⟨x, hx⟩ := exists_fresh_sigma hV (σ 0)
    obtain ⟨Ys, hfresh, hinj⟩ :=
      exists_fresh_family (fun i => σ i.succ) (V := insert (⟨σ 0, x⟩ : Sigma α) V) (hV.insert _)
    refine ⟨Fin.cases x Ys, ?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => exact hx
      | succ i => exact fun hc => hfresh i (Set.mem_insert_of_mem _ hc)
    · intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact fun _ => rfl
        | succ j =>
          intro hc
          exact absurd (hc ▸ Set.mem_insert _ V) (hfresh j)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          intro hc
          exact absurd (hc ▸ Set.mem_insert _ V) (hfresh i)
        | succ j => exact fun hc => congrArg Fin.succ (hinj i j hc)

/-! ## Items -/

/-- One line of an extended constraint system (`def:SCE`), in chronological order. -/
inductive XItem (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- `wₖ`: the frame publishes a **new parameter**, and nothing else. The rule `wₖ ▷ t` that
    goes with it is an ordinary `know` item beside it — the thesis' `Discard` removes `M ▷ t` from
    `Φ` while the parameter stays in `𝒲`, and here the two live in one list, so they have to be two
    items for the rule to be removable without renumbering every later arity. -/
    pub {τ : S.Srt} (w : α τ) : XItem S α ι
  | /-- `X ▷? t`: the attacker must build `t`, by a recipe of arity the number of `pub` items
    before this one. -/
    ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `u =ᴱ? v`. -/
    eq {τ : S.Srt} (u v : Val S α ι τ) : XItem S α ι
  | /-- `u ≠ᴱ? v`. -/
    neq {τ : S.Srt} (u v : Val S α ι τ) : XItem S α ι
  | /-- `M ▷ t`: a derived environment rule. It publishes no parameter. -/
    know {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `∀Zs. M ⋈ N`: an equation between second-order terms, the bound variables having the
    arity of this item's position. -/
    eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) : XItem S α ι
  | /-- `t ∈ 𝒩`: `t` must be `R`-normal. -/
    norm {τ : S.Srt} (t : Val S α ι τ) : XItem S α ι
  | /-- `x ↦ t` in `σ`, for a first-order variable. -/
    solFo {τ : S.Srt} (x : α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `X ↦ M` in `σ`, for a second-order variable. -/
    solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) : XItem S α ι

/-- An extended constraint system: its items, in chronological order. -/
abbrev XSystem (S : Signature) (α : S.Srt → Type) (ι : Type) : Type := List (XItem S α ι)

namespace XItem

/-- The parameter an item publishes, if any. -/
def par : XItem S α ι → Option (Sigma α)
  | .pub (τ := τ) w => some ⟨τ, w⟩
  | _ => none

/-- The second-order variable an item introduces, if any. -/
def dedVar : XItem S α ι → Option (Sigma α)
  | .ded (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

/-- The variable an item binds: a parameter, a second-order variable, or a resolved variable.
Well-formed systems bind each variable once. -/
def bound : XItem S α ι → Option (Sigma α)
  | .pub (τ := τ) w => some ⟨τ, w⟩
  | .ded (τ := τ) X _ => some ⟨τ, X⟩
  | .solFo (τ := τ) x _ => some ⟨τ, x⟩
  | .solSo (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

section Vars

variable [DecidableEq (Sigma α)]

/-- The first-order variables an item asks a recipe for: the right-hand side of a constraint.
For chapter 3's items, where a constraint is `X ▷? x`, this is `csDed`. -/
def covered : XItem S α ι → Set (Sigma α)
  | .ded _ t => Val.vars t
  | _ => ∅

/-- The first-order variables of an item's *environment rule*, if it is one. The stratification
invariant of §4.3 constrains exactly these. -/
def ruleVars : XItem S α ι → Set (Sigma α)
  | .know _ t => Val.vars t
  | _ => ∅

/-- The variables an item's recipes mention. -/
def recipeVars : XItem S α ι → Set (Sigma α)
  | .know M _ => ↑M.varFinset
  | .eqn _ M N => ↑M.varFinset ∪ ↑N.varFinset
  | .solSo _ M => ↑M.varFinset
  | _ => ∅

/-- The first-order variables an item's values mention. -/
def valVars : XItem S α ι → Set (Sigma α)
  | .pub _ => ∅
  | .ded _ t => Val.vars t
  | .eq u v => Val.vars u ∪ Val.vars v
  | .neq u v => Val.vars u ∪ Val.vars v
  | .know _ t => Val.vars t
  | .eqn _ _ _ => ∅
  | .norm t => Val.vars t
  | .solFo _ t => Val.vars t
  | .solSo _ _ => ∅

/-- **The first-order variables the values of `Φ` and `𝒞` mention** — the thesis' `var(Φ, 𝒞)`. An
equation of `Ψ`, a normality condition and a record of `σ` contribute nothing, which is what
separates this from `valVars`: §4.1.2's `Narrowing` picks its redex among the *terms of `Φ` and
`𝒞`* ("`t₀` est sous-terme de `Φ`, de `𝒞_=` ou de `𝒞_≠`"), and `𝒩` is where it may **not** be. -/
def phiVars : XItem S α ι → Set (Sigma α)
  | .ded _ t => Val.vars t
  | .eq u v => Val.vars u ∪ Val.vars v
  | .neq u v => Val.vars u ∪ Val.vars v
  | .know _ t => Val.vars t
  | _ => ∅

theorem phiVars_subset_valVars (it : XItem S α ι) : it.phiVars ⊆ it.valVars := by
  cases it <;> simp [XItem.phiVars, XItem.valVars]

end Vars

end XItem

/-! ## What a system offers -/

/-- The variables the values of a system mention. -/
def xValVars [DecidableEq (Sigma α)] (Γ : XSystem S α ι) : Set (Sigma α) :=
  ⋃ it ∈ Γ, XItem.valVars it

/-- **`var(Φ, 𝒞)` for the whole system**, which is where `Narrowing`'s redex lives. -/
def xPhiVars [DecidableEq (Sigma α)] (Γ : XSystem S α ι) : Set (Sigma α) :=
  ⋃ it ∈ Γ, XItem.phiVars it

theorem xPhiVars_subset_xValVars [DecidableEq (Sigma α)] (Γ : XSystem S α ι) :
    xPhiVars Γ ⊆ xValVars Γ := by
  intro p hp
  obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
  exact Set.mem_biUnion hit (XItem.phiVars_subset_valVars it hp')

/-- `param(Σ)`: the parameters the frame publishes. -/
def xPars (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.par}

/-- Being a parameter is **decidable**, the frame publishing finitely many: the canonical solution
of §4.1.1 keeps a parameter to itself, so it has to ask. `Compute/Finsets.lean` has the twins of
this for the other selectors, read through their `Finset`s. -/
instance decidableMemXPars [DecidableEq (Sigma α)] (Γ : XSystem S α ι) (p : Sigma α) :
    Decidable (p ∈ xPars Γ) :=
  decidable_of_iff (some p ∈ Γ.map XItem.par) Iff.rfl

/-- The second-order variables the constraints introduce. -/
def xDed (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.dedVar}

/-- The same, as a list. -/
def xDedList (Γ : XSystem S α ι) : List (Sigma α) := Γ.filterMap XItem.dedVar

theorem mem_xDedList {Γ : XSystem S α ι} {p : Sigma α} : p ∈ xDedList Γ ↔ p ∈ xDed Γ := by
  rw [xDedList, List.mem_filterMap]
  exact ⟨fun ⟨it, hit, hd⟩ => List.mem_map.mpr ⟨it, hit, hd⟩,
    fun h => by obtain ⟨it, hit, hd⟩ := List.mem_map.mp h; exact ⟨it, hit, hd⟩⟩

/-- The variables the system binds. -/
def xBound (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.bound}

/-- The variables an item **introduces**: the one it binds, or, for an equation, the ones it binds
in its recipes. A well-formed system introduces each variable once; for the equations that is the
thesis' "renaming the variables of `β` if necessary", read as a condition on the system rather
than as a renaming. -/
def XItem.intro : XItem S α ι → Set (Sigma α)
  | .eqn Zs _ _ => {p | p ∈ Zs}
  | it => {p | XItem.bound it = some p}

/-- Those a system introduces. -/
def xIntro (Γ : XSystem S α ι) : Set (Sigma α) := ⋃ it ∈ Γ, XItem.intro it

/-- **Every variable a system mentions**: in a value, in a recipe, or as one it introduces. This is
the thesis' `var(Σ)`, and what §4.1's "fresh variable" is fresh for — "of the appropriate sort
(here always fixed by the context), not appearing among the variables `var(Σ)` of the system the
rule under consideration starts from". A rule that
invents a variable needs that much: freshness for the variables the system *binds* would let its
new variable be a first-order variable of some value, and the three kinds of §4.1 would mix. -/
def xVars [DecidableEq (Sigma α)] (Γ : XSystem S α ι) : Set (Sigma α) :=
  xValVars Γ ∪ (⋃ it ∈ Γ, XItem.recipeVars it) ∪ xIntro Γ

theorem mem_xVars_of_mem_xIntro [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ xIntro Γ) : p ∈ xVars Γ := Or.inr h

/-- And it grows with the system. -/
theorem xVars_mono [DecidableEq (Sigma α)] {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) :
    xVars Γ ⊆ xVars Δ := by
  rintro p ((hp | hp) | hp)
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨it, h hit, hp'⟩))
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨it, h hit, hp'⟩))
  · obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp hp
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨it, h hit, hp'⟩)

theorem mem_xVars_of_mem_xValVars [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ xValVars Γ) : p ∈ xVars Γ := Or.inl (Or.inl h)

theorem mem_xVars_of_mem_recipeVars [DecidableEq (Sigma α)] {Γ : XSystem S α ι}
    {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α} (h : p ∈ XItem.recipeVars it) :
    p ∈ xVars Γ := Or.inl (Or.inr (Set.mem_biUnion hit h))

theorem XItem.mem_intro_of_bound {it : XItem S α ι} {p : Sigma α} (h : it.bound = some p) :
    p ∈ it.intro := by cases it <;> simp_all [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_pub {τ : S.Srt} (w : α τ) :
    (XItem.pub w : XItem S α ι).intro = {(⟨τ, w⟩ : Sigma α)} := by
  ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    (XItem.ded X t).intro = {(⟨τ, X⟩ : Sigma α)} := by ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_solFo {τ : S.Srt} (x : α τ) (t : Val S α ι τ) :
    (XItem.solFo x t).intro = {(⟨τ, x⟩ : Sigma α)} := by ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    (XItem.solSo (ι := ι) X M).intro = {(⟨τ, X⟩ : Sigma α)} := by
  ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_eqn (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) :
    (XItem.eqn (ι := ι) Zs M N).intro = {p | p ∈ Zs} := rfl

@[simp] theorem XItem.intro_eq {τ : S.Srt} (u v : Val S α ι τ) :
    (XItem.eq u v).intro = ∅ := by ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_neq {τ : S.Srt} (u v : Val S α ι τ) :
    (XItem.neq u v).intro = ∅ := by ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_know {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) :
    (XItem.know M t).intro = ∅ := by ext p; simp [XItem.intro, XItem.bound]

@[simp] theorem XItem.intro_norm {τ : S.Srt} (t : Val S α ι τ) :
    (XItem.norm t).intro = ∅ := by ext p; simp [XItem.intro, XItem.bound]

theorem mem_xIntro_of_mem {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ XItem.intro it) : p ∈ xIntro Γ := Set.mem_biUnion hit hp

/-- The fresh variables `Imitate` chooses differ from the one it resolves. -/
theorem ne_of_fresh_ded {Γ₁ Γ₂ : XSystem S α ι} {τ υ : S.Srt} {X : α τ} {Y : α υ}
    {t : Val S α ι τ} (h : (⟨υ, Y⟩ : Sigma α) ∉ xIntro (Γ₁ ++ XItem.ded X t :: Γ₂)) :
    (⟨υ, Y⟩ : Sigma α) ≠ ⟨τ, X⟩ := fun hc =>
  h (mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
    (by rw [hc, XItem.intro_ded]; rfl))

@[simp] theorem xIntro_nil : xIntro ([] : XSystem S α ι) = ∅ := by
  ext p; simp [xIntro]

@[simp] theorem xIntro_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xIntro (it :: Γ) = XItem.intro it ∪ xIntro Γ := by
  ext p
  simp only [xIntro, Set.mem_iUnion, Set.mem_union, List.mem_cons, exists_prop]
  constructor
  · rintro ⟨jt, rfl | hjt, hp⟩
    exacts [Or.inl hp, Or.inr ⟨jt, hjt, hp⟩]
  · rintro (hp | ⟨jt, hjt, hp⟩)
    exacts [⟨it, Or.inl rfl, hp⟩, ⟨jt, Or.inr hjt, hp⟩]

theorem XItem.intro_finite (it : XItem S α ι) : (XItem.intro it).Finite := by
  cases it with
  | eqn Zs M N => exact List.finite_toSet Zs
  | _ =>
    refine Set.Subsingleton.finite fun p hp q hq => ?_
    exact Option.some.inj (Eq.trans (Eq.symm hp) hq)

theorem xIntro_finite (Γ : XSystem S α ι) : (xIntro Γ).Finite :=
  Set.Finite.biUnion Γ.finite_toSet fun it _ => XItem.intro_finite it

/-- An item's recipes mention finitely many variables. -/
theorem XItem.recipeVars_finite [DecidableEq (Sigma α)] (it : XItem S α ι) :
    (XItem.recipeVars it).Finite := by
  cases it with
  | know M t => exact M.varFinset.finite_toSet
  | eqn Zs M N => exact (M.varFinset.finite_toSet).union N.varFinset.finite_toSet
  | solSo X M => exact M.varFinset.finite_toSet
  | _ => exact Set.finite_empty

/-- And so do its values, as long as they have finitely many components. -/
theorem XItem.valVars_finite [DecidableEq (Sigma α)] [Finite ι] (it : XItem S α ι) :
    (XItem.valVars it).Finite := by
  have hval : ∀ {τ : S.Srt} (t : Val S α ι τ), (Val.vars t).Finite := fun t =>
    Set.finite_iUnion fun i => (t i).varFinset.finite_toSet
  cases it with
  | pub w => exact Set.finite_empty
  | ded X t => exact hval t
  | eq u v => exact (hval u).union (hval v)
  | neq u v => exact (hval u).union (hval v)
  | know M t => exact hval t
  | eqn Zs M N => exact Set.finite_empty
  | norm t => exact hval t
  | solFo x t => exact hval t
  | solSo X M => exact Set.finite_empty

/-- **A system mentions finitely many variables**, which is what a rule needs to pick a fresh
one. -/
theorem xVars_finite [DecidableEq (Sigma α)] [Finite ι] (Γ : XSystem S α ι) :
    (xVars Γ).Finite :=
  ((Set.Finite.biUnion Γ.finite_toSet fun it _ => XItem.valVars_finite it).union
      (Set.Finite.biUnion Γ.finite_toSet fun it _ => XItem.recipeVars_finite it)).union
    (xIntro_finite Γ)

/-! The three selectors nest: a parameter and a constraint's variable are variables the system
**binds**, and a bound variable is one it introduces. Every freshness condition stated over
`xVars` is spent along this chain. -/

/-- **A parameter is a variable the system binds**: a `pub` item is the item that binds it. -/
theorem xPars_subset_xBound (Γ : XSystem S α ι) : xPars Γ ⊆ xBound Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it <;> simp_all [XItem.par, XItem.bound]

/-- **And so is the second-order variable a constraint introduces**, the constraint binding it. -/
theorem xDed_subset_xBound (Γ : XSystem S α ι) : xDed Γ ⊆ xBound Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it <;> simp_all [XItem.dedVar, XItem.bound]

/-- **And a variable the system binds is one it introduces** — the other way an item introduces a
variable being an equation's binders, which no item *binds*. -/
theorem xBound_subset_xIntro (Γ : XSystem S α ι) : xBound Γ ⊆ xIntro Γ := by
  intro p hp
  obtain ⟨it, hit, heq⟩ := List.mem_map.mp hp
  exact Set.mem_biUnion hit (XItem.mem_intro_of_bound heq)

/-- The first-order variables the constraints ask a recipe for. -/
def xCovered [DecidableEq (Sigma α)] (Γ : XSystem S α ι) : Set (Sigma α) :=
  ⋃ it ∈ Γ, XItem.covered it

/-- What a constraint asks a recipe for, its value mentions. -/
theorem XItem.covered_subset_valVars [DecidableEq (Sigma α)] (it : XItem S α ι) :
    it.covered ⊆ it.valVars := by
  cases it <;> simp [XItem.covered, XItem.valVars]

/-- **A variable the constraints ask for is one the system's values mention.** -/
theorem mem_xValVars_of_mem_xCovered [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ xCovered Γ) : p ∈ xValVars Γ := by
  obtain ⟨it, hit, hp⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_biUnion hit (it.covered_subset_valVars hp)

/-- **And so one the system mentions.** -/
theorem mem_xVars_of_mem_xCovered [DecidableEq (Sigma α)] {Γ : XSystem S α ι} {p : Sigma α}
    (h : p ∈ xCovered Γ) : p ∈ xVars Γ :=
  mem_xVars_of_mem_xValVars (mem_xValVars_of_mem_xCovered h)

@[simp] theorem xPars_append (Γ Δ : XSystem S α ι) : xPars (Γ ++ Δ) = xPars Γ ∪ xPars Δ := by
  ext p; simp [xPars, List.mem_append]

theorem xPars_cons (it : XItem S α ι) (Γ : XSystem S α ι) :
    xPars (it :: Γ) = xPars [it] ∪ xPars Γ := by
  rw [show it :: Γ = [it] ++ Γ from rfl, xPars_append]

@[simp] theorem xDed_append (Γ Δ : XSystem S α ι) : xDed (Γ ++ Δ) = xDed Γ ∪ xDed Δ := by
  ext p; simp [xDed, List.mem_append]

@[simp] theorem xBound_append (Γ Δ : XSystem S α ι) : xBound (Γ ++ Δ) = xBound Γ ∪ xBound Δ := by
  ext p; simp [xBound, List.mem_append]

@[simp] theorem xIntro_append (Γ Δ : XSystem S α ι) :
    xIntro (Γ ++ Δ) = xIntro Γ ∪ xIntro Δ := by
  ext p
  simp only [xIntro, Set.mem_iUnion, Set.mem_union, List.mem_append, exists_prop]
  constructor
  · rintro ⟨it, hit | hit, hp⟩
    exacts [Or.inl ⟨it, hit, hp⟩, Or.inr ⟨it, hit, hp⟩]
  · rintro (⟨it, hit, hp⟩ | ⟨it, hit, hp⟩)
    exacts [⟨it, Or.inl hit, hp⟩, ⟨it, Or.inr hit, hp⟩]

@[simp] theorem xCovered_append [DecidableEq (Sigma α)] (Γ Δ : XSystem S α ι) :
    xCovered (Γ ++ Δ) = xCovered Γ ∪ xCovered Δ := by
  ext p
  simp only [xCovered, Set.mem_iUnion, Set.mem_union, List.mem_append, exists_prop]
  constructor
  · rintro ⟨it, hit | hit, hp⟩
    exacts [Or.inl ⟨it, hit, hp⟩, Or.inr ⟨it, hit, hp⟩]
  · rintro (⟨it, hit, hp⟩ | ⟨it, hit, hp⟩)
    exacts [⟨it, Or.inl hit, hp⟩, ⟨it, Or.inr hit, hp⟩]

@[simp] theorem xPars_nil : xPars ([] : XSystem S α ι) = ∅ := by ext p; simp [xPars]

@[simp] theorem xDed_nil : xDed ([] : XSystem S α ι) = ∅ := by ext p; simp [xDed]

@[simp] theorem xBound_nil : xBound ([] : XSystem S α ι) = ∅ := by ext p; simp [xBound]

/-! ## Recipes

A recipe is a *public* term over a set of allowed variables: the parameters published so far for
a closed recipe (the thesis' `maxpar(M) ≤ ar(X)`), those and the second-order variables
introduced so far for one that still has holes (`maxar(M) ≤ ar(X)` on top). Both of the thesis'
arity conditions are this one condition, read at the position of the item. -/

section Recipe

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A public term over the variables `V`. -/
def RecipeIn (V : Set (Sigma α)) {τ : S.Srt} (M : Term S α τ) : Prop :=
  PubTerm M ∧ ↑M.varFinset ⊆ V

theorem RecipeIn.mono {V V' : Set (Sigma α)} (h : V ⊆ V') {τ : S.Srt} {M : Term S α τ}
    (hM : RecipeIn V M) : RecipeIn V' M := ⟨hM.1, hM.2.trans h⟩

/-- A *closed* recipe at this point: the thesis' second-order term of arity the number of `pub`
items in `Γ`. This is chapter 3's `Recipe`. -/
abbrev XRecipe (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  RecipeIn (xPars Γ) M

/-- A recipe that may still mention the second-order variables introduced so far. -/
abbrev XRecipeOpen (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  RecipeIn (xPars Γ ∪ xDed Γ) M

theorem xRecipe_open {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} (h : XRecipe Γ M) :
    XRecipeOpen Γ M := RecipeIn.mono Set.subset_union_left h

theorem xRecipe_mono {Γ Δ : XSystem S α ι} (h : xPars Γ ⊆ xPars Δ) {τ : S.Srt}
    {M : Term S α τ} (hM : XRecipe Γ M) : XRecipe Δ M := RecipeIn.mono h hM

end Recipe

/-! ## Deducibility

`M ▷_{Φ,𝒞} t` of `def:ded_phi_c`: a public context over the environment rules of `Φ` and the
constraints of `𝒞`. Rather than quantify over contexts, this is the closure of the facts the
system offers under public symbols, as chapter 3 does for `Deducible`. -/

/-- A fact: the recipe `M` computes the value `t`, as the triple
`(τ : S.Srt) × Term S α τ × Val S α ι τ`. The recipe is a single term and the value is one term per
component, which is the asymmetry of §3.1.4: the attacker runs *one* computation on both sides of
a `diff`, and a fact that held only on one side would not be one. -/
abbrev XFact (S : Signature) (α : S.Srt → Type) (ι : Type) : Type :=
  (τ : S.Srt) × Term S α τ × Val S α ι τ

section Ded

/-- The fact an *environment rule* offers, under an assignment: the frame offers its parameter, a
derived rule its recipe. `def:solutions_sce`(i) reads `Xλ ▷_{Φλ} tλ`, over the rules of `Φ` alone —
the relation `▷_{Φ,𝒞}`, which also uses the constraints, is `XItem.factC` below and serves the side
conditions of the rules. -/
def XItem.fact (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    XItem S α ι → Option (XFact S α ι)
  | .know (τ := τ) M t => some ⟨τ, M.subst rc, Val.isubst lv t⟩
  | _ => none

/-- The same, with the constraints of `𝒞` as well: `▷_{Φ,𝒞}`. -/
def XItem.factC (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    XItem S α ι → Option (XFact S α ι)
  | .ded (τ := τ) X t => some ⟨τ, rc τ X, Val.isubst lv t⟩
  | it => it.fact rc lv

/-- `Φλ` as a set of facts. -/
def xFacts (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) :
    Set (XFact S α ι) := {F | some F ∈ Γ.map (XItem.fact rc lv)}

/-- `Φλ, 𝒞λ` as a set of facts. -/
def xFactsC (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) :
    Set (XFact S α ι) := {F | some F ∈ Γ.map (XItem.factC rc lv)}

theorem xFacts_subset_xFactsC (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : xFacts rc lv Γ ⊆ xFactsC rc lv Γ := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  refine List.mem_map.mpr ⟨it, hit, ?_⟩
  cases it with
  | ded X t => exact absurd hfact (by simp [XItem.fact])
  | _ => simpa [XItem.factC] using hfact

theorem xFacts_mono (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xFacts rc lv Γ ⊆ xFacts rc lv Δ := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  exact List.mem_map.mpr ⟨it, h hit, hfact⟩

theorem xFactsC_mono (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xFactsC rc lv Γ ⊆ xFactsC rc lv Δ := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  exact List.mem_map.mpr ⟨it, h hit, hfact⟩

variable [Kinds S]

/-- `M ▷_F t`: the recipe `M` computes the value `t` out of the facts `F`. -/
inductive XDed (F : Set (XFact S α ι)) : ∀ {τ : S.Srt}, Term S α τ → Val S α ι τ → Prop
  | /-- A fact of the system. -/
    fact {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ F) :
      XDed F M t
  | /-- A public symbol applied to computed values. -/
    app {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
      (Ms : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (h : ∀ i, XDed F (Ms i) (ts i)) :
      XDed F (.app f hf Ms) (fun j => .app f hf fun i => ts i j)

theorem XDed.mono {F F' : Set (XFact S α ι)} (hsub : F ⊆ F') {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : XDed F M t) : XDed F' M t := by
  induction h with
  | fact hk => exact .fact (hsub hk)
  | app hf hpub Ms ts _ ih => exact .app hf hpub Ms ts ih

/-- **A variable of a recipe names a fact the derivation uses, and that fact's value is part of what
is derived.** The derivation's leaves are facts and its nodes are public symbols applied to them, so
a variable of the recipe sits in some leaf's recipe, and that leaf's value sits inside the value the
whole derivation computes.

This is the one thing about derivations, rather than about the shape of a system, that
`Procedure/Travel.lean` needs: `Discard`'s equation carries a recipe the rule *found*, and what
keeps it clear of a given set of variables is that a recipe reaching for a constraint would drag
that constraint's value into what it derives. -/
theorem XDed.exists_fact_of_mem_varFinset [DecidableEq (Sigma α)] {F : Set (XFact S α ι)} :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      ∀ {p : Sigma α}, p ∈ M.varFinset →
        ∃ (υ : S.Srt) (M₀ : Term S α υ) (t₀ : Val S α ι υ),
          (⟨υ, M₀, t₀⟩ : XFact S α ι) ∈ F ∧ p ∈ M₀.varFinset ∧ Val.vars t₀ ⊆ Val.vars t := by
  intro τ M t h
  induction h with
  | @fact υ M₀ t₀ hk => exact fun hp => ⟨υ, M₀, t₀, hk, hp, subset_rfl⟩
  | @app υ f hf hpub Ms ts hd ih =>
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hpi⟩ := hp
    obtain ⟨υ₀, M₀, t₀, hk, hp₀, hsub⟩ := ih i hpi
    refine ⟨υ₀, M₀, t₀, hk, hp₀, hsub.trans ?_⟩
    intro q hq
    obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hq
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by simpa using hqj⟩

/-- **A derivation is a rule of the frame or a public symbol applied to derivations**, which is what
the inductive says read as a case analysis. -/
theorem XDed.cases_app {F : Set (XFact S α ι)} {τ : S.Srt} {N : Term S α τ} {v : Val S α ι τ}
    (h : XDed F N v) :
    (⟨τ, N, v⟩ : XFact S α ι) ∈ F ∨
      ∃ (f : S.Op) (hf : S.resSort f = τ) (Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
        (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)), Kinds.Pub f ∧
          N = Term.app f hf Ns ∧ v = (fun j => Term.app f hf fun i => ts i j) ∧
            ∀ i, XDed F (Ns i) (ts i) := by
  cases h with
  | fact hmem => exact Or.inl hmem
  | app hf hpub Ns ts hall => exact Or.inr ⟨_, hf, Ns, ts, hpub, rfl, rfl, hall⟩

/-- **Deducibility survives substituting the recipes**, as soon as every fact's recipe, substituted,
still computes that fact's value. -/
theorem XDed.substSo_of_facts {F F' : Set (XFact S α ι)} {ρ : Subst S α α}
    (hmap : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F →
      XDed F' (M.subst ρ) t) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t → XDed F' (M.subst ρ) t := by
  intro τ M t h
  induction h with
  | fact hk => exact hmap _ _ _ hk
  | app hf hpub Ms ts _ ih =>
    rw [Term.subst_app]
    exact .app hf hpub _ _ ih

end Ded

/-! ## What a deduction uses, and what it cannot produce

Two statements about `XDed` that the rules need and the definition does not make: a deduction reads
only the facts whose recipe its own recipe contains, and it produces no symbol that is neither
public nor carried by one of those facts. Both come from the same property of recipes — a recipe
reaches a rule of `Φ` only by naming it — and both are used where a rule has to be shown *not* to
apply, or a fact shown not to matter.
-/

section Reads

variable [Kinds S] {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
  {Γ : XSystem S α ι}

/-- A `know` item offers its value under its own recipe. -/
theorem xDed_know {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} (hmem : XItem.know M t ∈ Γ) :
    XDed (xFacts rc lv Γ) (M.subst rc) (Val.isubst lv t) :=
  .fact (List.mem_map.mpr ⟨_, hmem, rfl⟩)

/-- **A deduction reads only the facts whose recipe its own recipe contains.** A recipe names the
rules it uses, and what it names occurs in it; so a fact whose recipe is not a subterm of `M` takes
no part in `M`'s deduction. This is what the soundness of `Context-1` needs of the rule that rule
adds to `Φ`: the fresh variables in the new recipe make it too large to sit inside theirs. -/
theorem XDed.restrict {F F' : Set (XFact S α ι)} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hsub : ∀ G ∈ F, (⟨G.1, G.2.1⟩ : (υ : S.Srt) × Term S α υ) ∈ M₀.subterms → G ∈ F') :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ},
      (⟨τ, M⟩ : (υ : S.Srt) × Term S α υ) ∈ M₀.subterms → XDed F M t → XDed F' M t := by
  intro τ M t hM h
  induction h with
  | @fact υ M' t' hmem => exact .fact (hsub ⟨υ, M', t'⟩ hmem hM)
  | @app υ f hf hpub Ms ts _ ih =>
    refine .app hf hpub Ms ts fun i => ih i ?_
    exact Term.subterms_subset hM (by
      rw [Term.subterms_app]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)))

/-- **A redundant rule can be dropped.** If the value a fact offers is already deducible by its own
recipe, up to `=ᴱ`, then a deduction that uses that fact has a counterpart that does not, with an
`=ᴱ`-equal value. This is the cut rule of deducibility modulo `E`, and it is what the soundness of
`Context-1` needs of the rule that rule adds to `Φ`: the new rule computes, from the frame alone,
something `E`-equal to what it offers. -/
theorem XDed.cut {E : Rules S α} {F : Set (XFact S α ι)} {F₀ : XFact S α ι}
    (h₀ : ∃ u : Val S α ι F₀.1, XDed F F₀.2.1 u ∧ Val.Eqv E u F₀.2.2) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (insert F₀ F) M t →
      ∃ t' : Val S α ι τ, XDed F M t' ∧ Val.Eqv E t' t := by
  intro τ M t h
  induction h with
  | @fact υ M' t' hmem =>
    rcases Set.mem_insert_iff.mp hmem with heq | hmem
    · obtain ⟨u, hu, heqv⟩ := h₀
      subst heq
      exact ⟨u, hu, heqv⟩
    · exact ⟨t', .fact hmem, Val.Eqv.refl _⟩
  | @app υ f hf hpub Ms ts _ ih =>
    choose t' hd heqv using ih
    exact ⟨fun j => .app f hf fun i => t' i j, .app hf hpub Ms t' hd,
      fun j => conv_congr fun i => heqv i j⟩

/-- **A public context over deducible values is deducible**, up to `=ᴱ`. This is what `Imitate` does
in one step and what the two `Context` rules do through their decomposition: the context is public,
so the attacker applies it itself, and what it computes is the context over the values. -/
theorem xDed_inst [DecidableEq (Sigma α)] {E : Rules S α} {F : Set (XFact S α ι)}
    {rcp : Subst S α α} {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} :
    ∀ {τ : S.Srt} {D : Term S α τ}, PubTerm D →
      (∀ p ∈ D.varFinset, ∃ u, XDed F (rcp p.1 p.2) u ∧ Val.Eqv E u (vs p.1 p.2)) →
      ∃ u, XDed F (D.subst rcp) u ∧ Val.Eqv E u (dsubst vs D)
  | _, .var x, _, h => by
    obtain ⟨u, hu, heqv⟩ := h ⟨_, x⟩ (by simp)
    exact ⟨u, hu, heqv⟩
  | _, .app f hf ts, hD, h => by
    have key : ∀ i, ∃ u, XDed F ((ts i).subst rcp) u ∧ Val.Eqv E u (dsubst vs (ts i)) := by
      intro i
      refine xDed_inst (fun g hg => hD g (Occurs.arg ts i hg)) fun p hp => h p ?_
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
    choose u hu heqv using key
    refine ⟨fun j => .app f hf fun i => u i j, ?_,
      fun j => by rw [dsubst_app]; exact conv_congr fun i => heqv i j⟩
    rw [Term.subst_app]
    exact .app hf (hD f (Occurs.head hf ts)) _ u hu

/-- In particular a public closed term is deducible, and computes itself. -/
theorem xDed_closed [DecidableEq (Sigma α)] {E : Rules S α} {F : Set (XFact S α ι)}
    {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {D : Term S α τ} (hD : PubTerm D)
    (hcl : D.varFinset = ∅) : ∃ u, XDed F D u ∧ Val.Eqv E u (fun _ => D) := by
  obtain ⟨u, hu, heqv⟩ := xDed_inst (E := E) (rcp := fun _ x => .var x) (vs := vs) hD (by
    intro p hp
    rw [hcl] at hp
    exact absurd hp (by simp))
  have hD' : dsubst vs D = fun _ => D :=
    funext fun _ => subst_eq_self_of_varFinset_empty hcl _
  rw [hD'] at heqv
  rw [Term.subst_id] at hu
  exact ⟨u, hu, heqv⟩

variable [DecidableEq (Sigma α)]

/-- **A non-public symbol that the reachable facts do not carry, no recipe produces.** The facts
in question are those whose own recipe the given recipe may mention: a recipe reaches a rule of
`Φ` by naming its parameter, so a fact whose recipe uses a variable outside `V` is beyond every
recipe over `V`, whatever else the system publishes. -/
theorem not_occurs_of_xDed {n : S.Op} (hn : ¬ Kinds.Pub n) {V : Set (Sigma α)}
    (hF : ∀ F ∈ xFacts rc lv Γ, ↑F.2.1.varFinset ⊆ V → ∀ j, ¬ Occurs n (F.2.2 j)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFacts rc lv Γ) M t →
      ↑M.varFinset ⊆ V → ∀ j, ¬ Occurs n (t j) := by
  intro τ M t h
  induction h with
  | @fact υ M' t' hmem => exact fun hM => hF ⟨υ, M', t'⟩ hmem hM
  | @app υ f hf hpub Ms ts _ ih =>
    intro hM j hocc
    have hocc' : Occurs n (Term.app f hf fun i => ts i j) := hocc
    rcases hocc'.app_inv with rfl | ⟨i, hi⟩
    · exact hn hpub
    · refine ih i (fun p hp => hM ?_) j hi
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

end Reads

/-! ## The facts of a concatenation -/

@[simp] theorem xFacts_append (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ Δ : XSystem S α ι) :
    xFacts rc lv (Γ ++ Δ) = xFacts rc lv Γ ∪ xFacts rc lv Δ := by
  ext F
  simp [xFacts, List.mem_append]

@[simp] theorem xFacts_nil (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFacts rc lv ([] : XSystem S α ι) = ∅ := by ext F; simp [xFacts]

/-- A block of constraints, equations and normalisation conditions offers no environment rule. -/
theorem xFacts_eq_empty (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {Γ : XSystem S α ι} (h : ∀ it ∈ Γ, XItem.fact rc lv it = none) : xFacts rc lv Γ = ∅ := by
  ext F
  simp only [xFacts, List.mem_map, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists]
  rintro it ⟨hit, hfact⟩
  rw [h it hit] at hfact
  exact absurd hfact (by simp)

/-- A block of constraints, equations and normalisation conditions publishes no parameter. -/
theorem xPars_eq_empty {Γ : XSystem S α ι} (h : ∀ it ∈ Γ, XItem.par it = none) :
    xPars Γ = ∅ := by
  ext p
  simp only [xPars, List.mem_map, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists]
  rintro it ⟨hit, hp⟩
  rw [h it hit] at hp
  exact absurd hp (by simp)

/-- Two items publishing the same parameter are interchangeable as far as arities go. -/
theorem xPars_eq_of_par_eq {it it' : XItem S α ι} (h : XItem.par it = XItem.par it') :
    xPars [it] = xPars [it'] := by ext p; simp [xPars, h]

/-! ## Solutions -/

section Sol

variable [Kinds S] [DecidableEq (Sigma α)]

/-- What an item of a system asks of an assignment: `def:solutions_sce` for `weak = false`, and
`def:std_deriv`'s weak solutions for `weak = true`, which ask `▷^E` instead of `▷`, weaken the
extension of `σ` to `=_E`, and drop the normalisation conditions. `Γ` is the whole system — `Φ` and
`𝒞` are sets, so a recipe may use any of their facts — and `pre` the prefix before the item, which
is what fixes the arity of its second-order variable. -/
def XItemOk (E R : Rules S α) (weak : Bool) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ pre : XSystem S α ι) : XItem S α ι → Prop
  | .pub _ => True
  | .ded X t =>
      XRecipe pre (rc _ X) ∧
        (match weak with
          | true => ∃ t', XDed (xFacts rc lv Γ) (rc _ X) t' ∧ Val.Eqv E t' (Val.isubst lv t)
          | false => XDed (xFacts rc lv Γ) (rc _ X) (Val.isubst lv t))
  | .eq u v => Val.Eqv E (Val.isubst lv u) (Val.isubst lv v)
  | .neq u v => Val.Neqv E (Val.isubst lv u) (Val.isubst lv v)
  | .know _ _ => True
  | .eqn _ _ _ => True
  | .norm t => match weak with
      | true => True
      | false => ∀ i, Normal R ((Val.isubst lv t) i)
  | .solFo x t => match weak with
      | true => Val.Eqv E (lv _ x) (Val.isubst lv t)
      | false => lv _ x = Val.isubst lv t
  | .solSo X M => rc _ X = M.subst rc

/-- The items of `Δ` hold, each read in the prefix that stands before it, `pre` being the part of
the system already traversed. Reading the system left to right, with the prefix as an accumulator,
is what makes the rules — which insert and replace items in the middle — easy to handle. -/
def XRunsFrom (E R : Rules S α) (weak : Bool) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) :
    XSystem S α ι → XSystem S α ι → Prop
  | _, [] => True
  | pre, it :: rest =>
      XItemOk E R weak rc lv Γ pre it ∧ XRunsFrom E R weak rc lv Γ (pre ++ [it]) rest

/-- `θ, λ ⊨ Σ` (`def:solutions_sce`) and `θ, λ ⊨♯ Σ` (`def:std_deriv`): the pair `(rc, lv)`
satisfies every item of the system, each read in its own prefix. The remaining condition of
`def:solutions_sce`, relating `θ` to `λ` on `𝒴` through `⋈_Ψ`, comes with the equations. -/
def XSatBy (E R : Rules S α) (weak : Bool) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) : Prop :=
  XRunsFrom E R weak rc lv Γ [] Γ

variable {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

@[simp] theorem XRunsFrom_nil (Γ pre : XSystem S α ι) :
    XRunsFrom E R weak rc lv Γ pre [] := trivial

@[simp] theorem XRunsFrom_cons (Γ pre : XSystem S α ι) (it : XItem S α ι)
    (rest : XSystem S α ι) :
    XRunsFrom E R weak rc lv Γ pre (it :: rest) ↔
      XItemOk E R weak rc lv Γ pre it ∧ XRunsFrom E R weak rc lv Γ (pre ++ [it]) rest := Iff.rfl

/-- Traversing a concatenation. -/
theorem XRunsFrom_append (Γ pre : XSystem S α ι) : ∀ Δ Θ : XSystem S α ι,
    XRunsFrom E R weak rc lv Γ pre (Δ ++ Θ) ↔
      XRunsFrom E R weak rc lv Γ pre Δ ∧ XRunsFrom E R weak rc lv Γ (pre ++ Δ) Θ
  | [], Θ => by simp
  | it :: Δ, Θ => by
    rw [List.cons_append, XRunsFrom_cons, XRunsFrom_cons,
      XRunsFrom_append Γ (pre ++ [it]) Δ Θ, List.append_assoc, List.cons_append, List.nil_append]
    tauto

/-- A solution is a weak solution. -/
theorem XItemOk.weaken {E R : Rules S α} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ pre : XSystem S α ι} {it : XItem S α ι}
    (h : XItemOk E R false rc lv Γ pre it) : XItemOk E R true rc lv Γ pre it := by
  cases it with
  | ded X t => exact ⟨h.1, _, h.2, fun i => .refl _⟩
  | norm t => trivial
  | solFo x t =>
    have h' : lv _ x = Val.isubst lv t := h
    change Val.Eqv E (lv _ x) (Val.isubst lv t)
    rw [h']
    exact fun i => .refl _
  | _ => exact h

theorem XRunsFrom.weaken {E R : Rules S α} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι} : ∀ {pre Δ : XSystem S α ι},
    XRunsFrom E R false rc lv Γ pre Δ → XRunsFrom E R true rc lv Γ pre Δ
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1.weaken, XRunsFrom.weaken h.2⟩

end Sol

/-! ## Reading a run item by item -/

section Read

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Conversely, a run is built item by item. -/
theorem XRunsFrom.of_forall {Γ : XSystem S α ι} : ∀ {pre Δ : XSystem S α ι},
    (∀ (Θ : XSystem S α ι) (it : XItem S α ι) (Θ' : XSystem S α ι), Δ = Θ ++ it :: Θ' →
      XItemOk E R weak rc lv Γ (pre ++ Θ) it) → XRunsFrom E R weak rc lv Γ pre Δ
  | _, [], _ => trivial
  | pre, it :: rest, h =>
    ⟨by simpa using h [] it rest rfl,
      XRunsFrom.of_forall fun Θ it' Θ' heq => by
        have h1 := h (it :: Θ) it' Θ' (by rw [heq]; rfl)
        simpa using h1⟩

/-- The condition of any one item, read in its own prefix. -/
theorem XRunsFrom.ok_of_eq {Γ pre Δ Θ : XSystem S α ι} {it : XItem S α ι}
    (h : XRunsFrom E R weak rc lv Γ pre Δ) (hdec : Δ = Θ ++ it :: Θ') :
    XItemOk E R weak rc lv Γ (pre ++ Θ) it := by
  subst hdec
  exact ((XRunsFrom_append Γ pre Θ (it :: Θ')).mp h).2.1

/-- Knowing more facts can only help. -/
theorem XItemOk.mono_facts {Γ Γ' pre : XSystem S α ι} {it : XItem S α ι}
    (hsub : xFacts rc lv Γ ⊆ xFacts rc lv Γ')
    (h : XItemOk E R weak rc lv Γ pre it) : XItemOk E R weak rc lv Γ' pre it := by
  cases it with
  | ded X t =>
    refine ⟨h.1, ?_⟩
    cases weak with
    | false => exact h.2.mono hsub
    | true =>
      obtain ⟨t', hd, he⟩ := h.2
      exact ⟨t', hd.mono hsub, he⟩
  | _ => exact h

/-- And so can having more parameters available. -/
theorem XItemOk.mono_pre {Γ pre pre' : XSystem S α ι} {it : XItem S α ι}
    (hsub : xPars pre ⊆ xPars pre') (h : XItemOk E R weak rc lv Γ pre it) :
    XItemOk E R weak rc lv Γ pre' it := by
  cases it with
  | ded X t => exact ⟨xRecipe_mono hsub h.1, h.2⟩
  | _ => exact h

/-- If the items traversed publish nothing, each of them holds already at the starting prefix:
what a rule inserts — constraints, equations, records — never shifts an arity. -/
theorem XRunsFrom.ok_of_mem_of_noPars {Γ : XSystem S α ι} :
    ∀ {pre Δ : XSystem S α ι}, xPars Δ = ∅ → XRunsFrom E R weak rc lv Γ pre Δ →
      ∀ it ∈ Δ, XItemOk E R weak rc lv Γ pre it
  | _, [], _, _, _, hit => absurd hit (by simp)
  | pre, it₀ :: rest, hp, h, it, hit => by
    have hsplit : xPars ([it₀] : XSystem S α ι) = ∅ ∧ xPars rest = ∅ := by
      have h1 : xPars ([it₀] ++ rest) = ∅ := hp
      rw [xPars_append] at h1
      simp only [Set.union_empty_iff] at h1
      exact h1
    obtain ⟨hp₀, hprest⟩ := hsplit
    rcases List.mem_cons.mp hit with rfl | hit
    · exact h.1
    · refine XItemOk.mono_pre ?_ (XRunsFrom.ok_of_mem_of_noPars hprest h.2 it hit)
      rw [xPars_append, hp₀, Set.union_empty]

theorem XRunsFrom.mono_facts {Γ Γ' : XSystem S α ι} (hsub : xFacts rc lv Γ ⊆ xFacts rc lv Γ') :
    ∀ {pre Δ : XSystem S α ι}, XRunsFrom E R weak rc lv Γ pre Δ →
      XRunsFrom E R weak rc lv Γ' pre Δ
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨h.1.mono_facts hsub, XRunsFrom.mono_facts hsub h.2⟩

end Read

/-! ## Substituting through a system

A rule applies a first-order substitution `μ` (from unification) or a second-order one `ρ`
(replacing a resolved second-order variable by its recipe) to the whole system. The two act on
disjoint parts of an item: `μ` on its values, `ρ` on its recipes. -/

section Subst

/-- A first-order substitution read as an assignment of values: the same term in every
component. -/
def diag (μ : Subst S α α) : ∀ τ : S.Srt, α τ → Val S α ι τ := fun _ x _ => μ _ x

/-- The assignment `μ` then `lv`. -/
def compFo (μ : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ := fun τ x => dsubst lv (μ τ x)

/-- **An assignment that unifies absorbs the most general unifier**, component by component: this
is `Mgu.general` read at each index, and it is what every rule that unifies asks of the assignment
(`hlv : compFo μ lv = lv`). Note that idempotence is not needed — being *most general* says
directly that the assignment is one of the unifier's instances. -/
theorem compFo_of_mgu {μ : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {eqs : List (Rule S α)} (hm : Mgu μ eqs)
    (h : ∀ i : ι, UnifiesAll (fun υ z => lv υ z i) eqs) : compFo μ lv = lv := by
  funext τ x
  funext i
  exact (hm.general (fun υ z => lv υ z i) (h i) τ x).symm

/-! ### The assignment extended at a listed set of variables

A rule that rewrites — `Narrowing`, and the two `Context` rules — matches a rewrite rule whose own
variables are fresh for the system, so the assignment the completeness proof moves to is the
thesis' `λ ⊎ μ₀`: `λ` where the system reads it, and the matcher on the rule's variables. -/

/-- The assignment, changed at a listed set of variables. -/
def updVars [DecidableEq (Sigma α)] (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (V : Finset (Sigma α)) (vs : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι τ := fun τ y =>
  if (⟨τ, y⟩ : Sigma α) ∈ V then vs τ y else lv τ y

section UpdVars

variable [DecidableEq (Sigma α)] {lv vs : ∀ τ : S.Srt, α τ → Val S α ι τ} {V : Finset (Sigma α)}

@[simp] theorem updVars_of_mem {τ : S.Srt} {y : α τ} (h : (⟨τ, y⟩ : Sigma α) ∈ V) :
    updVars lv V vs τ y = vs τ y := by simp [updVars, h]

@[simp] theorem updVars_of_not_mem {τ : S.Srt} {y : α τ} (h : (⟨τ, y⟩ : Sigma α) ∉ V) :
    updVars lv V vs τ y = lv τ y := by simp [updVars, h]

/-- **A value the update does not reach is read as before.** -/
theorem isubst_updVars_of_not_mem {τ : S.Srt} {t : Val S α ι τ}
    (h : ∀ p ∈ Val.vars t, p ∉ V) : Val.isubst (updVars lv V vs) t = Val.isubst lv t :=
  funext fun i => subst_congr_of_vars fun υ y hy =>
    congrFun (updVars_of_not_mem (h ⟨υ, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩))) i

/-- **And one it reaches everywhere is read by the update.** -/
theorem isubst_updVars_of_subset {τ : S.Srt} {t : Val S α ι τ}
    (h : ∀ p ∈ Val.vars t, p ∈ V) : Val.isubst (updVars lv V vs) t = Val.isubst vs t :=
  funext fun i => subst_congr_of_vars fun υ y hy =>
    congrFun (updVars_of_mem (h ⟨υ, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩))) i

end UpdVars

/-- And the assignment of *recipes*, changed at a listed set of variables: what a rule that invents
second-order variables gives them. -/
def updRc [DecidableEq (Sigma α)] (rc : Subst S α α) (V : Finset (Sigma α))
    (rs : Subst S α α) : Subst S α α := fun τ y =>
  if (⟨τ, y⟩ : Sigma α) ∈ V then rs τ y else rc τ y

section UpdRc

variable [DecidableEq (Sigma α)] {rc rs : Subst S α α} {V : Finset (Sigma α)}

@[simp] theorem updRc_of_mem {τ : S.Srt} {y : α τ} (h : (⟨τ, y⟩ : Sigma α) ∈ V) :
    updRc rc V rs τ y = rs τ y := by simp [updRc, h]

@[simp] theorem updRc_of_not_mem {τ : S.Srt} {y : α τ} (h : (⟨τ, y⟩ : Sigma α) ∉ V) :
    updRc rc V rs τ y = rc τ y := by simp [updRc, h]

/-- **A recipe the update does not reach is read as before.** -/
theorem subst_updRc_of_not_mem {τ : S.Srt} {M : Term S α τ} (h : ∀ p ∈ M.varFinset, p ∉ V) :
    M.subst (updRc rc V rs) = M.subst rc :=
  subst_congr_of_vars fun υ y hy => updRc_of_not_mem (h ⟨υ, y⟩ hy)

end UpdRc

/-- And at an injective *family* of variables: what `Imitate` gives the fresh variables it
invents.

This is the one definition on the executable's path that genuinely needs the classical instance:
`n` is an arbitrary type, so `∃ k : n, ⟨σ k, ys k⟩ = ⟨τ, z⟩` is undecidable. At the one place
`Imitate` uses it `n` is `Fin (S.arity f)`, a `Fintype`, so a computable twin exists —
`Compute/` has it. -/
noncomputable def updFam {n : Type} (rc : Subst S α α) (σ : n → S.Srt)
    (ys : (k : n) → α (σ k)) (Ms : (k : n) → Term S α (σ k)) : Subst S α α := fun τ z =>
  haveI : Decidable (∃ k, (⟨σ k, ys k⟩ : Sigma α) = ⟨τ, z⟩) := Classical.propDecidable _
  if h : ∃ k, (⟨σ k, ys k⟩ : Sigma α) = ⟨τ, z⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h.choose_spec)) (Ms h.choose)
  else rc τ z

section UpdFam

variable {rc : Subst S α α} {n : Type} {σ : n → S.Srt} {ys : (k : n) → α (σ k)}
  {Ms : (k : n) → Term S α (σ k)}

/-- **At a variable of the family the update gives that variable's term**, the family listing each
variable once. -/
theorem updFam_of_mem (hinj : ∀ k k' : n, (⟨σ k, ys k⟩ : Sigma α) = ⟨σ k', ys k'⟩ → k = k')
    (k : n) : updFam rc σ ys Ms (σ k) (ys k) = Ms k := by
  classical
  have h : ∃ k', (⟨σ k', ys k'⟩ : Sigma α) = ⟨σ k, ys k⟩ := ⟨k, rfl⟩
  have hk : h.choose = k := hinj _ _ h.choose_spec
  simp only [updFam, h, dite_true]
  refine eq_of_heq ((cast_heq _ _).trans ?_)
  rw [hk]

/-- **And away from it the old one.** -/
theorem updFam_of_not_mem {τ : S.Srt} {z : α τ}
    (h : ∀ k : n, (⟨σ k, ys k⟩ : Sigma α) ≠ ⟨τ, z⟩) :
    updFam rc σ ys Ms τ z = rc τ z := by
  classical
  have hn : ¬ ∃ k, (⟨σ k, ys k⟩ : Sigma α) = ⟨τ, z⟩ := by
    rintro ⟨k, hk⟩
    exact h k hk
  simp only [updFam, hn, dite_false]

end UpdFam

/-- The substitution `ρ` then `rc`. -/
def compSo (ρ rc : Subst S α α) : Subst S α α := fun τ x => (ρ τ x).subst rc

/-- The one-point substitution `{x ↦ M}`. -/
def oneSubst [DecidableEq (Sigma α)] {τ₀ : S.Srt} (x : α τ₀) (M : Term S α τ₀) :
    Subst S α α := fun τ y =>
  if h : (⟨τ, y⟩ : Sigma α) = ⟨τ₀, x⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h).symm) M
  else .var y

@[simp] theorem oneSubst_self [DecidableEq (Sigma α)] {τ₀ : S.Srt} (x : α τ₀) (M : Term S α τ₀) :
    oneSubst x M τ₀ x = M := by simp [oneSubst]

theorem oneSubst_of_ne [DecidableEq (Sigma α)] {τ₀ τ : S.Srt} (x : α τ₀) (M : Term S α τ₀)
    (y : α τ)
    (h : (⟨τ, y⟩ : Sigma α) ≠ ⟨τ₀, x⟩) : oneSubst x M τ y = .var y := by
  simp [oneSubst, h]

/-- `Σμ` for a first-order `μ`: the values are substituted, the recipes untouched. -/
def XItem.substFo (μ : Subst S α α) : XItem S α ι → XItem S α ι
  | .pub w => .pub w
  | .ded X t => .ded X (Val.isubst (diag μ) t)
  | .eq u v => .eq (Val.isubst (diag μ) u) (Val.isubst (diag μ) v)
  | .neq u v => .neq (Val.isubst (diag μ) u) (Val.isubst (diag μ) v)
  | .know M t => .know M (Val.isubst (diag μ) t)
  | .eqn Zs M N => .eqn Zs M N
  | .norm t => .norm (Val.isubst (diag μ) t)
  | .solFo x t => .solFo x (Val.isubst (diag μ) t)
  | .solSo X M => .solSo X M

/-- `Σρ` for a second-order `ρ`: the recipes are substituted, the values untouched. -/
def XItem.substSo (ρ : Subst S α α) : XItem S α ι → XItem S α ι
  | .know M t => .know (M.subst ρ) t
  | .eqn Zs M N => .eqn Zs (M.subst ρ) (N.subst ρ)
  | .solSo X M => .solSo X (M.subst ρ)
  | it => it

/-- `Σμ`. -/
def xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) : XSystem S α ι := Γ.map (XItem.substFo μ)

/-- `Σρ`. -/
def xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) : XSystem S α ι := Γ.map (XItem.substSo ρ)

/-- **Substituting the recipes twice is substituting by the composite.** -/
theorem XItem.substSo_substSo (ρ ρ' : Subst S α α) (it : XItem S α ι) :
    XItem.substSo ρ' (XItem.substSo ρ it) = XItem.substSo (compSo ρ ρ') it := by
  have hc : compSo ρ ρ' = fun υ x => Term.subst ρ' (ρ υ x) := rfl
  cases it <;> simp only [XItem.substSo, Term.subst_subst, hc]

theorem xSubstSo_xSubstSo (ρ ρ' : Subst S α α) (Γ : XSystem S α ι) :
    xSubstSo ρ' (xSubstSo ρ Γ) = xSubstSo (compSo ρ ρ') Γ := by
  rw [xSubstSo, xSubstSo, xSubstSo, List.map_map]
  exact List.map_congr_left fun it _ => XItem.substSo_substSo ρ ρ' it

/-- Evaluating a substituted value is evaluating under the composed assignment. -/
theorem isubst_diag (μ : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (t : Val S α ι τ) : Val.isubst lv (Val.isubst (diag μ) t) = Val.isubst (compFo μ lv) t := by
  funext i
  simp only [Val.isubst, diag, compFo, dsubst, Term.subst_subst]

/-- **And substituting the values.** -/
theorem XDed.substFo_of_facts [Kinds S] {F F' : Set (XFact S α ι)} {μ : Subst S α α}
    (hmap : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F →
      XDed F' M (Val.isubst (diag μ) t)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      XDed F' M (Val.isubst (diag μ) t) := by
  intro τ M t h
  induction h with
  | fact hk => exact hmap _ _ _ hk
  | @app υ g hg hpub Ms ts _ ih =>
    have heq : Val.isubst (diag μ) (fun j => Term.app g hg fun i => ts i j)
        = fun j => Term.app g hg fun i => Val.isubst (diag μ) (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [heq]
    exact .app hg hpub _ _ ih

/-- **And both at once, with the two substitutions separate**: the recipes move by `ρ` and the
values by `μ`. That is the shape of a rule which resolves a second-order variable *and* unifies, and
`Project` is the one that does both — `XDed.substSo_of_facts` and `XDed.substFo_of_facts` are this
read at `μ = id` and at `ρ = id`. -/
theorem XDed.subst_of_facts [Kinds S] {F F' : Set (XFact S α ι)} {ρ μ : Subst S α α}
    (hmap : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), (⟨τ, M, t⟩ : XFact S α ι) ∈ F →
      XDed F' (M.subst ρ) (Val.isubst (diag μ) t)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      XDed F' (M.subst ρ) (Val.isubst (diag μ) t) := by
  intro τ M t h
  induction h with
  | fact hk => exact hmap _ _ _ hk
  | @app υ g hg hpub Ms ts _ ih =>
    have heq : Val.isubst (diag μ) (fun j => Term.app g hg fun i => ts i j)
        = fun j => Term.app g hg fun i => Val.isubst (diag μ) (ts i) j := by
      funext j
      rw [Val.isubst, Term.subst_app]
      rfl
    rw [heq, Term.subst_app]
    exact .app hg hpub _ _ ih

/-- **A derivation whose value hides no redex survives a replacement.** `Narrowing` replaces the
redex throughout the system instead of substituting, so a fact's value moves and every derivation
over it moves too. What saves the invariant is the shape of a derivation: the `app` rule builds its
value out of the arguments', so every fact the derivation uses has its value among the **subterms**
of the value derived. A value with no redex among its subterms therefore uses no fact that moves. -/
theorem XDed.narrows_of_facts [Kinds S] {F F' : Set (XFact S α ι)} {ρ₀ : ElemRepl S α}
    (hmap : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), (⟨υ, N, u⟩ : XFact S α ι) ∈ F →
      (∀ i, (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ : (ω : S.Srt) × Term S α ω)
        ∉ (u i).subterms) → (⟨υ, N, u⟩ : XFact S α ι) ∈ F') :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed F M t →
      (∀ i, (⟨S.resSort ρ₀.head, Term.app ρ₀.head rfl ρ₀.args⟩ : (ω : S.Srt) × Term S α ω)
        ∉ (t i).subterms) → XDed F' M t := by
  intro τ M t h
  induction h with
  | fact hk => exact fun hno => .fact (hmap _ _ _ hk hno)
  | @app υ g hg hpub Ms ts _ ih =>
    intro hno
    refine .app hg hpub _ _ fun i => ih i fun j hc => hno j ?_
    rw [show ((fun j => Term.app g hg fun i => ts i j) : Val S α ι υ) j
      = Term.app g hg fun i => ts i j from rfl, Term.subterms_app]
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hc⟩)

/-- The assignment `μ` then `lv`, on a simple term. -/
theorem dsubst_compFo (μ : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : dsubst (compFo μ lv) M = dsubst lv (M.subst μ) := by
  funext i
  simp only [dsubst, compFo, Term.subst_subst]

/-- Neither substitution changes what a system publishes: the parameters are the frame's, and
the frame is fixed. -/
@[simp] theorem XItem.par_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).par = it.par := by cases it <;> rfl

@[simp] theorem XItem.par_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo ρ it).par = it.par := by cases it <;> rfl

@[simp] theorem XItem.dedVar_substFo (μ : Subst S α α) (it : XItem S α ι) :
    (XItem.substFo μ it).dedVar = it.dedVar := by cases it <;> rfl

@[simp] theorem XItem.dedVar_substSo (ρ : Subst S α α) (it : XItem S α ι) :
    (XItem.substSo ρ it).dedVar = it.dedVar := by cases it <;> rfl

@[simp] theorem xPars_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xPars (xSubstFo μ Γ) = xPars Γ := by
  ext p
  simp only [xPars, xSubstFo, List.map_map, Function.comp_def, XItem.par_substFo]

@[simp] theorem xPars_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xPars (xSubstSo ρ Γ) = xPars Γ := by
  ext p
  simp only [xPars, xSubstSo, List.map_map, Function.comp_def, XItem.par_substSo]

@[simp] theorem xDed_substFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xDed (xSubstFo μ Γ) = xDed Γ := by
  ext p
  simp only [xDed, xSubstFo, List.map_map, Function.comp_def, XItem.dedVar_substFo]

@[simp] theorem xDed_substSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xDed (xSubstSo ρ Γ) = xDed Γ := by
  ext p
  simp only [xDed, xSubstSo, List.map_map, Function.comp_def, XItem.dedVar_substSo]

end Subst

/-! ## Singleton systems -/

@[simp] theorem xIntro_singleton (it : XItem S α ι) : xIntro [it] = XItem.intro it := by
  rw [show ([it] : XSystem S α ι) = it :: [] from rfl, xIntro_cons, xIntro_nil, Set.union_empty]

@[simp] theorem xCovered_nil [DecidableEq (Sigma α)] :
    xCovered ([] : XSystem S α ι) = ∅ := by ext p; simp [xCovered]

@[simp] theorem xCovered_singleton [DecidableEq (Sigma α)] (it : XItem S α ι) :
    xCovered [it] = XItem.covered it := by
  ext p
  simp only [xCovered, Set.mem_iUnion, List.mem_singleton, exists_prop]
  constructor
  · rintro ⟨jt, rfl, hp⟩
    exact hp
  · intro hp
    exact ⟨it, rfl, hp⟩

@[simp] theorem xCovered_cons [DecidableEq (Sigma α)] (it : XItem S α ι) (Γ : XSystem S α ι) :
    xCovered (it :: Γ) = XItem.covered it ∪ xCovered Γ := by
  rw [show (it :: Γ : XSystem S α ι) = [it] ++ Γ from rfl, xCovered_append, xCovered_singleton]


@[simp] theorem xPars_pub {τ : S.Srt} (w : α τ) :
    xPars [(XItem.pub w : XItem S α ι)] = {(⟨τ, w⟩ : Sigma α)} := by
  ext p; simp [xPars, XItem.par]

@[simp] theorem xPars_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    xPars [XItem.ded X t] = ∅ := by ext p; simp [xPars, XItem.par]

@[simp] theorem xPars_solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    xPars ([XItem.solSo X M] : XSystem S α ι) = ∅ := by ext p; simp [xPars, XItem.par]

@[simp] theorem xDed_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    xDed [XItem.ded X t] = {(⟨τ, X⟩ : Sigma α)} := by ext p; simp [xDed, XItem.dedVar]

@[simp] theorem xDed_solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    xDed ([XItem.solSo X M] : XSystem S α ι) = ∅ := by ext p; simp [xDed, XItem.dedVar]

/-- The items a rule inserts publish nothing. -/
@[simp] theorem xPars_ofFn_ded {n : ℕ} {υ : Fin n → S.Srt} (Xs : (i : Fin n) → α (υ i))
    (ts : (i : Fin n) → Val S α ι (υ i)) :
    xPars (List.ofFn fun i => XItem.ded (Xs i) (ts i)) = ∅ := by
  ext p
  simp only [xPars, List.mem_map, List.mem_ofFn, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false, not_exists]
  rintro it ⟨⟨i, rfl⟩, hp⟩
  exact absurd hp (by simp [XItem.par])

/-! ## The records `σ` keeps of a unifier

A rule that unifies applies `μ` to the whole system and records its bindings in `σ`, on its support
`xs`. The records are what let the soundness proofs keep the assignment fixed, as
`def:solutions_sce`'s conditions (iv)–(v) do. -/

section Records

variable {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}
  {xs : List (Sigma α)}

/-- The records `σ` keeps for the unifier `μ` on its support `xs`. -/
def xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) : XSystem S α ι :=
  xs.map fun p => let t := μ p.1 p.2; XItem.solFo p.2 (fun _ => t)

@[simp] theorem xPars_xRecordsFo : xPars (xRecordsFo (ι := ι) xs μ) = ∅ :=
  xPars_eq_empty fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

@[simp] theorem xFacts_xRecordsFo : xFacts rc lv (xRecordsFo (ι := ι) xs μ) = ∅ :=
  xFacts_eq_empty rc lv fun it hit => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    rfl

/-- **A unifier of two values may be taken with finite support.** Over a single component —
which is chapter 4's setting — restricting it to the variables of the two terms leaves it a
unifier, so the support a rule has to record can always be found. -/
theorem exists_unifier_val_suppIn [Subsingleton ι] [Nonempty ι]
    {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α}
    (h : Val.isubst (diag μ) u = Val.isubst (diag μ) v) :
    ∃ (μ' : Subst S α α) (xs : List (Sigma α)),
      Val.isubst (diag μ') u = Val.isubst (diag μ') v ∧
        ∀ p : Sigma α, p ∉ xs → μ' p.1 p.2 = .var p.2 := by
  classical
  set i₀ := Classical.arbitrary ι with hi₀
  set V := (u i₀).varFinset ∪ (v i₀).varFinset with hV
  refine ⟨μ.restrict V, V.toList, ?_, ?_⟩
  · funext i
    rw [Subsingleton.elim i i₀]
    have h' : (u i₀).subst μ = (v i₀).subst μ := congrFun h i₀
    change (u i₀).subst (μ.restrict V) = (v i₀).subst (μ.restrict V)
    rw [Subst.subst_restrict Finset.subset_union_left,
      Subst.subst_restrict Finset.subset_union_right, h']
  · intro p hp
    have hpV : (⟨p.1, p.2⟩ : Sigma α) ∉ V := fun hc => hp (Finset.mem_toList.mpr hc)
    simp [Subst.restrict, hpV]

end Records

/-! ## Applying a second-order substitution to a solution

The rules that resolve a second-order variable apply `ρ = {X ↦ M}` to the whole system. An
assignment that already respects `ρ` — which is what the `solSo X M` record asks of it — satisfies
the substituted system exactly when it satisfies the original. -/

section SubstSol

variable {rc ρ : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- An assignment that already respects `ρ`. -/
def SoClosed (ρ rc : Subst S α α) : Prop := ∀ (τ : S.Srt) (y : α τ), (ρ τ y).subst rc = rc τ y

theorem subst_substSo (h : SoClosed ρ rc) {τ : S.Srt} (M : Term S α τ) :
    (M.subst ρ).subst rc = M.subst rc := by
  rw [Term.subst_subst, show (fun (υ : S.Srt) (x : α υ) => (ρ υ x).subst rc) = rc from
    funext fun υ => funext fun y => h υ y]

/-- The assignment respects `{x ↦ M}` as soon as it identifies the two recipes. -/
theorem soClosed_oneSubst [DecidableEq (Sigma α)] {τ₀ : S.Srt} {x : α τ₀} {M : Term S α τ₀}
    (h : rc τ₀ x = M.subst rc) : SoClosed (oneSubst x M) rc := by
  intro υ y
  by_cases hy : (⟨υ, y⟩ : Sigma α) = ⟨τ₀, x⟩
  · have hυ : υ = τ₀ := congrArg Sigma.fst hy
    subst hυ
    have hyx : y = x := by simpa using hy
    subst hyx
    rw [oneSubst_self, h]
  · rw [oneSubst_of_ne _ _ _ hy, Term.subst_var]

@[simp] theorem XItem.fact_substSo (h : SoClosed ρ rc) (it : XItem S α ι) :
    XItem.fact rc lv (XItem.substSo ρ it) = XItem.fact rc lv it := by
  cases it <;> simp [XItem.substSo, XItem.fact, subst_substSo h]

theorem xFacts_substSo (h : SoClosed ρ rc) (Γ : XSystem S α ι) :
    xFacts rc lv (xSubstSo ρ Γ) = xFacts rc lv Γ := by
  ext F
  simp only [xFacts, xSubstSo, List.map_map, Function.comp_def, XItem.fact_substSo h]

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}

theorem XItemOk_substSo (h : SoClosed ρ rc) (Γ pre : XSystem S α ι) (it : XItem S α ι) :
    XItemOk E R weak rc lv (xSubstSo ρ Γ) (xSubstSo ρ pre) (XItem.substSo ρ it) ↔
      XItemOk E R weak rc lv Γ pre it := by
  cases it with
  | ded X t =>
    simp only [XItem.substSo, XItemOk, XRecipe, RecipeIn, xPars_substSo, xFacts_substSo h]
  | solSo X M => simp only [XItem.substSo, XItemOk, subst_substSo h]
  | _ => simp only [XItem.substSo, XItemOk]

theorem XRunsFrom_substSo (h : SoClosed ρ rc) (Γ : XSystem S α ι) :
    ∀ pre Δ : XSystem S α ι,
      XRunsFrom E R weak rc lv (xSubstSo ρ Γ) (xSubstSo ρ pre) (xSubstSo ρ Δ) ↔
        XRunsFrom E R weak rc lv Γ pre Δ
  | _, [] => by simp [xSubstSo]
  | pre, it :: rest => by
    have h1 : xSubstSo ρ (it :: rest) = XItem.substSo ρ it :: xSubstSo ρ rest := rfl
    have h2 : xSubstSo ρ pre ++ [XItem.substSo ρ it] = xSubstSo ρ (pre ++ [it]) := by
      simp [xSubstSo]
    rw [h1, XRunsFrom_cons, XRunsFrom_cons, XItemOk_substSo h, h2,
      XRunsFrom_substSo h Γ (pre ++ [it]) rest]

theorem XSatBy_substSo (h : SoClosed ρ rc) (Γ : XSystem S α ι) :
    XSatBy E R weak rc lv (xSubstSo ρ Γ) ↔ XSatBy E R weak rc lv Γ := by
  have h1 := XRunsFrom_substSo (E := E) (R := R) (weak := weak) (lv := lv) h Γ [] Γ
  simpa [XSatBy, xSubstSo] using h1

end SubstSol

/-! ## Applying a first-order substitution to a solution

A rule that unifies applies a first-order substitution to the whole system. It acts on the values
and leaves the recipes alone, so it composes with the value half of the assignment — provided it
leaves the parameters and the already resolved variables alone, which is the thesis' convention
that substitutions are well formed and that `supp σ` is disjoint from `var(Φ,Ψ,𝒞,𝒩)`. -/

section SubstFoSol

variable {μ : Subst S α α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- The variable an item records as resolved. -/
def XItem.solvedVar : XItem S α ι → Option (Sigma α)
  | .solFo (τ := τ) x _ => some ⟨τ, x⟩
  | .solSo (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

/-- The support of `σ`: the variables the system records as resolved. -/
def xSolved (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.solvedVar}

section Perm

variable {Γ Δ : XSystem S α ι}

/-! ### What a reordering does not change

A list is the encoding's system, and the *order* of its items carries the arities — which is why `≥`
is read on the list. But every reading that is a **set** of variables is blind to the order, and
that is what makes a `pub`-free block movable: the arities are the only thing to check. -/

theorem xPars_perm (h : Γ.Perm Δ) : xPars Γ = xPars Δ := by
  ext p; exact (h.map _).mem_iff

theorem xDed_perm (h : Γ.Perm Δ) : xDed Γ = xDed Δ := by
  ext p; exact (h.map _).mem_iff

theorem xBound_perm (h : Γ.Perm Δ) : xBound Γ = xBound Δ := by
  ext p; exact (h.map _).mem_iff

theorem xIntro_perm (h : Γ.Perm Δ) : xIntro Γ = xIntro Δ := by
  ext p
  simp only [xIntro, Set.mem_iUnion₂]
  exact ⟨fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mp hit, hp⟩,
    fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mpr hit, hp⟩⟩

theorem xSolved_perm (h : Γ.Perm Δ) : xSolved Γ = xSolved Δ := by
  ext p; exact (h.map _).mem_iff

section PermFo

variable [DecidableEq (Sigma α)]

theorem xValVars_perm (h : Γ.Perm Δ) : xValVars Γ = xValVars Δ := by
  ext p
  simp only [xValVars, Set.mem_iUnion₂]
  exact ⟨fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mp hit, hp⟩,
    fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mpr hit, hp⟩⟩

theorem xCovered_perm (h : Γ.Perm Δ) : xCovered Γ = xCovered Δ := by
  ext p
  simp only [xCovered, Set.mem_iUnion₂]
  exact ⟨fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mp hit, hp⟩,
    fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mpr hit, hp⟩⟩

theorem xVars_perm (h : Γ.Perm Δ) : xVars Γ = xVars Δ := by
  have hrec : (⋃ it ∈ Γ, XItem.recipeVars it) = ⋃ it ∈ Δ, XItem.recipeVars it := by
    ext p
    simp only [Set.mem_iUnion₂]
    exact ⟨fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mp hit, hp⟩,
      fun ⟨it, hit, hp⟩ => ⟨it, h.mem_iff.mpr hit, hp⟩⟩
  rw [xVars, xVars, xValVars_perm h, xIntro_perm h, hrec]

end PermFo

end Perm

/-- A first-order substitution well formed for `Γ`: it leaves the variables already resolved
alone, which is the thesis' condition that `supp σ` is disjoint from `var(Φ,Ψ,𝒞,𝒩)`. -/
def FoOk (μ : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  ∀ p ∈ xSolved Γ, μ p.1 p.2 = .var p.2

theorem compFo_of_fixed {τ : S.Srt} {x : α τ} (h : μ τ x = .var x) :
    compFo μ lv τ x = lv τ x := by rw [compFo, h, dsubst_var]

@[simp] theorem XItem.fact_substFo (it : XItem S α ι) :
    XItem.fact rc lv (XItem.substFo μ it) = XItem.fact rc (compFo μ lv) it := by
  cases it <;> simp [XItem.substFo, XItem.fact, isubst_diag]

theorem xFacts_substFo (Γ : XSystem S α ι) :
    xFacts rc lv (xSubstFo μ Γ) = xFacts rc (compFo μ lv) Γ := by
  ext F
  simp only [xFacts, xSubstFo, List.map_map, Function.comp_def, XItem.fact_substFo]

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}

theorem XItemOk_substFo {Γ : XSystem S α ι} (hμ : FoOk μ Γ) {it : XItem S α ι} (hit : it ∈ Γ)
    (pre : XSystem S α ι) :
    XItemOk E R weak rc lv (xSubstFo μ Γ) (xSubstFo μ pre) (XItem.substFo μ it) ↔
      XItemOk E R weak rc (compFo μ lv) Γ pre it := by
  cases it with
  | ded X t =>
    simp only [XItem.substFo, XItemOk, XRecipe, RecipeIn, xPars_substFo, xFacts_substFo,
      isubst_diag]
  | solFo x t =>
    have hx : μ _ x = .var x := hμ _ (List.mem_map.mpr ⟨_, hit, rfl⟩)
    cases weak <;>
      simp only [XItem.substFo, XItemOk, isubst_diag, compFo_of_fixed hx]
  | _ => simp only [XItem.substFo, XItemOk, isubst_diag]

theorem XRunsFrom_substFo {Γ : XSystem S α ι} (hμ : FoOk μ Γ) :
    ∀ pre Δ : XSystem S α ι, (∀ it ∈ Δ, it ∈ Γ) →
      (XRunsFrom E R weak rc lv (xSubstFo μ Γ) (xSubstFo μ pre) (xSubstFo μ Δ) ↔
        XRunsFrom E R weak rc (compFo μ lv) Γ pre Δ)
  | _, [], _ => by simp [xSubstFo]
  | pre, it :: rest, hsub => by
    have h1 : xSubstFo μ (it :: rest) = XItem.substFo μ it :: xSubstFo μ rest := rfl
    have h2 : xSubstFo μ pre ++ [XItem.substFo μ it] = xSubstFo μ (pre ++ [it]) := by
      simp [xSubstFo]
    rw [h1, XRunsFrom_cons, XRunsFrom_cons,
      XItemOk_substFo hμ (hsub it (List.mem_cons_self ..)), h2,
      XRunsFrom_substFo hμ (pre ++ [it]) rest fun it' hit' =>
        hsub it' (List.mem_cons_of_mem _ hit')]

theorem XSatBy_substFo {Γ : XSystem S α ι} (hμ : FoOk μ Γ) :
    XSatBy E R weak rc lv (xSubstFo μ Γ) ↔ XSatBy E R weak rc (compFo μ lv) Γ := by
  have h1 := XRunsFrom_substFo (E := E) (R := R) (weak := weak) (rc := rc) (lv := lv) hμ [] Γ
    fun _ hit => hit
  simpa [XSatBy, xSubstFo] using h1

end SubstFoSol

/-! ## More on reading runs -/

section Read2

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Reading one item of a satisfied system. -/
theorem XSatBy.ok_of_eq {Γ Θ Θ' : XSystem S α ι} {it : XItem S α ι}
    (h : XSatBy E R weak rc lv Γ) (hdec : Γ = Θ ++ it :: Θ') :
    XItemOk E R weak rc lv Γ Θ it := by
  have h1 := XRunsFrom.ok_of_eq (pre := []) h hdec
  simpa using h1

/-- Reading a whole segment of a satisfied system. -/
theorem XSatBy.runs_of_eq {Γ Θ Θ₀ Θ' : XSystem S α ι}
    (h : XSatBy E R weak rc lv Γ) (hdec : Γ = Θ ++ Θ₀ ++ Θ') :
    XRunsFrom E R weak rc lv Γ Θ Θ₀ := by
  subst hdec
  rw [XSatBy, XRunsFrom_append, XRunsFrom_append] at h
  simpa using h.1.2

/-- A longer prefix publishes at least as much, which is all the conditions read off it. -/
theorem XRunsFrom.mono_pre {Γ : XSystem S α ι} :
    ∀ {pre pre' Δ : XSystem S α ι}, xPars pre ⊆ xPars pre' →
      XRunsFrom E R weak rc lv Γ pre Δ → XRunsFrom E R weak rc lv Γ pre' Δ
  | _, _, [], _, _ => trivial
  | pre, pre', it :: rest, hsub, h =>
    ⟨h.1.mono_pre hsub, XRunsFrom.mono_pre (by
      simp only [xPars_append]
      exact Set.union_subset_union_left _ hsub) h.2⟩

end Read2

/-! ## Recipes of an assignment -/

section RecipeSubst

variable [DecidableEq (Sigma α)]

/-- The assignment leaves the parameters alone: they are the thesis' constants `𝒲`. -/
def RcOk (rc : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  ∀ p ∈ xPars Γ, rc p.1 p.2 = .var p.2

/-- **The parameters keep themselves under an update** that leaves them alone: what a rule that
invents second-order variables does to the assignment of recipes. -/
theorem rcOk_updRc {rc rs : Subst S α α} {V : Finset (Sigma α)} {Γ : XSystem S α ι}
    (hrc : RcOk rc Γ) (hV : ∀ p ∈ xPars Γ, p ∉ V) : RcOk (updRc rc V rs) Γ := fun p hp => by
  rw [updRc_of_not_mem (hV p hp)]
  exact hrc p hp

/-- Publicity of a substituted term needs only the variables that occur in it. -/
theorem pubTerm_subst_of_varFinset [Kinds S] {θ : Subst S α α} :
    ∀ {τ : S.Srt} {t : Term S α τ}, PubTerm t →
      (∀ p ∈ t.varFinset, PubTerm (θ p.1 p.2)) → PubTerm (t.subst θ)
  | _, .var x, _, hθ => hθ ⟨_, x⟩ (by simp)
  | _, .app f hf ts, ht, hθ => by
    intro g hg
    rw [Term.subst_app] at hg
    rcases hg.app_inv with rfl | ⟨i, hi⟩
    · exact ht _ (Occurs.head hf ts)
    · refine pubTerm_subst_of_varFinset (fun m hm => ht m (Occurs.arg ts i hm)) (fun p hp => ?_)
        g hi
      exact hθ p (by
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)

variable [Kinds S] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- Any item of a traversed list holds at some prefix of it. -/
theorem XRunsFrom.exists_ok_of_mem {Γ : XSystem S α ι} :
    ∀ {pre Δ : XSystem S α ι}, XRunsFrom E R weak rc lv Γ pre Δ → ∀ it ∈ Δ,
      ∃ pre', xPars pre' ⊆ xPars pre ∪ xPars Δ ∧ XItemOk E R weak rc lv Γ pre' it
  | _, [], _, _, hit => absurd hit (by simp)
  | pre, it₀ :: rest, h, it, hit => by
    rcases List.mem_cons.mp hit with rfl | hit
    · exact ⟨pre, Set.subset_union_left, h.1⟩
    · obtain ⟨pre', hp', hok⟩ := XRunsFrom.exists_ok_of_mem h.2 it hit
      refine ⟨pre', hp'.trans (Set.union_subset ?_ ?_), hok⟩
      · rw [xPars_append]
        refine Set.union_subset Set.subset_union_left fun p hp => Or.inr ?_
        rw [xPars_cons]
        exact Or.inl hp
      · refine fun p hp => Or.inr ?_
        rw [xPars_cons]
        exact Or.inr hp

/-- **A public term over recipes is a recipe.** This is how every rule that builds a recipe out of
smaller ones — `Imitate`, and the two `Context` rules through their decomposition — knows that what
it builds is legal. -/
theorem recipeIn_subst {V : Set (Sigma α)} {σ : Subst S α α} {τ : S.Srt} {t : Term S α τ}
    (ht : PubTerm t) (hσ : ∀ p ∈ t.varFinset, RecipeIn V (σ p.1 p.2)) :
    RecipeIn V (t.subst σ) := by
  refine ⟨pubTerm_subst_of_varFinset ht fun p hp => (hσ p hp).1, ?_⟩
  rw [Term.varFinset_subst]
  intro q hq
  rw [Finset.coe_biUnion] at hq
  obtain ⟨p, hp, hq⟩ := Set.mem_iUnion₂.mp hq
  exact (hσ p (by simpa using hp)).2 hq

/-- **A recipe legal at this point becomes a closed recipe under the assignment.** Its
second-order variables are introduced earlier, so the assignment gives them closed recipes over
the parameters of a shorter prefix. -/
theorem xRecipe_subst {Γ Γ₁ : XSystem S α ι} (hrc : RcOk rc Γ₁)
    (hrun : XRunsFrom E R weak rc lv Γ [] Γ₁) {τ : S.Srt} {M : Term S α τ}
    (hM : XRecipeOpen Γ₁ M) : XRecipe Γ₁ (M.subst rc) := by
  have key : ∀ p ∈ M.varFinset, PubTerm (rc p.1 p.2) ∧ ↑(rc p.1 p.2).varFinset ⊆ xPars Γ₁ := by
    intro p hp
    rcases hM.2 hp with hpar | hded
    · rw [hrc p hpar]
      exact ⟨pubTerm_var _, by simpa using Set.singleton_subset_iff.mpr hpar⟩
    · obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hded
      obtain ⟨pre', hpre', hok⟩ := hrun.exists_ok_of_mem it hit
      cases it with
      | ded Y t =>
        rw [XItem.dedVar, Option.some.injEq] at hdv
        subst hdv
        exact ⟨hok.1.1, hok.1.2.trans (by simpa using hpre')⟩
      | _ => exact absurd hdv (by simp [XItem.dedVar])
  exact recipeIn_subst hM.1 fun p hp => key p hp

end RecipeSubst

/-! ## The rules of `tab:proc_rules1`

The rules that act on the deduction constraints, in the positional encoding: a resolved second-order
variable keeps its item — and so its arity — as a `solSo` record, and the fresh variables of Imitate
are inserted at that same position, which is what "of the same arity" means here. `Fail` is the
`none` case of the relation, which is why the transformation lives on `Option (XSystem …)`.
`Project` unifies, and the records its unifier leaves are appended as `xRecordsFo xs μ`; the
priority order the four fire in is `Procedure/Standard.lean`'s. -/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `(M ▷ t) ∈ Φ`: an environment rule of the system, from the frame or derived. -/
def XRule (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  XItem.know M t ∈ Γ

/-- **The four rules of `tab:proc_rules1`**: `Coalesce`, `Imitate` and `Project`, which transform
the system, and `Fail`, which takes it to `none`. -/
inductive XStep : XSystem S α ι → Option (XSystem S α ι) → Prop
  | /-- **Coalesce**: two constraints on the same term. Keep the one that comes first — the one of
    smaller arity — and resolve the other to it. -/
    coalesce {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
      (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩) :
      XStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
        (some (xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))))
  | /-- **Imitate**: the attacker applies a public symbol, with fresh variables of the same
    arity — inserted at the same position. -/
    imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} (hf : S.resSort f = τ)
      (hpub : Kinds.Pub f) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
        xVars (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
      (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
      XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)))
  | /-- **Project**: an environment rule meets the constraint, its recipe being legal at the
    constraint's position — the thesis' `maxpar(M), maxar(M) ≤ ar(X)` — and `μ` unifying the two
    terms. The bindings of `μ`, on its support `xs`, are recorded in `σ`, and both its support and
    the variables of its images stay inside the variables of the two terms unified: that is §4.1's
    convention that the unification algorithm is chosen "never to create variables", of which
    the support half is `Preliminaires.exists_unifier_suppIn`. §4.3's invariants need both
    halves — the support one for `prop:inv_calN`, the image one for `lem:vnps`. -/
    project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {M : Term S α τ}
      {f : S.Op} (hf : S.resSort f = τ) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) M t)
      (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
      (hcovt : Val.vars t ⊆ xCovered Γ₁)
      (hunif : Val.isubst (diag μ) t
        = Val.isubst (diag μ) (fun j => .app f hf fun i => ts i j))
      (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2)
      (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => .app f hf fun i => ts i j))
      (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs,
        p ∉ xIntro (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
      (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
        q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂))
      (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∈ Val.vars t ∪ Val.vars (fun j => .app f hf fun i => ts i j : Val S α ι τ))
      (hmgu : ∀ i : ι,
        Mgu μ [(⟨τ, t i, Term.app f hf fun k => ts k i⟩ : Rule S α)]) :
      XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ))
  | /-- **Fail**: the constraint asks for a term whose head is not public, and no environment rule
    meets it — the system has no solution. -/
    fail {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op} (hf : S.resSort f = τ)
      (hnpub : ¬ Kinds.Pub f) (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
      (hnorule : ∀ (M : Term S α τ) (t : Val S α ι τ),
        XRule (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) M t →
        XRecipeOpen Γ₁ M → (⟨τ, X⟩ : Sigma α) ∉ M.varFinset →
        Val.vars t ⊆ xCovered Γ₁ →
        ∀ (μ : Subst S α α) (xs : List (Sigma α)),
          FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) →
          (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) →
          (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => .app f hf fun i => ts i j)) →
          xs.Nodup →
          (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++
            XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)) →
          (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
            q ∉ xSolved (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)) →
          (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
            q ∈ Val.vars t ∪ Val.vars (fun j => .app f hf fun i => ts i j : Val S α ι τ)) →
          (∀ i : ι, Mgu μ [(⟨τ, t i, Term.app f hf fun k => ts k i⟩ : Rule S α)]) →
          Val.isubst (diag μ) t ≠ Val.isubst (diag μ) (fun j => .app f hf fun i => ts i j)) :
      XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) none

/-- **`Fail`, with the constraint's value given by an equation instead of a pattern.** The rule as
stated matches the value against `f(t₁,…,tₙ)` read diagonally; for a *constant* that presentation is
not definitionally the value — the argument tuples are functions out of `Fin 0` and agree only by
`funext` — and `Fail` applies precisely when the head is not public, which in a signature whose
private symbols are names means always to a constant. So this is the form a caller wants. -/
theorem XStep.fail' {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t : Val S α ι τ} {f : S.Op}
    (hf : S.resSort f = τ) (hnpub : ¬ Kinds.Pub f)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (ht : t = fun j => .app f hf fun i => ts i j)
    (hnorule : ∀ (M : Term S α τ) (t' : Val S α ι τ),
      XRule (Γ₁ ++ XItem.ded X t :: Γ₂) M t' → XRecipeOpen Γ₁ M →
      (⟨τ, X⟩ : Sigma α) ∉ M.varFinset → Val.vars t' ⊆ xCovered Γ₁ →
      ∀ (μ : Subst S α α) (xs : List (Sigma α)),
        FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) →
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = .var p.2) →
        (∀ p ∈ xs, p ∈ Val.vars t' ∪ Val.vars t) →
        xs.Nodup → (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X t :: Γ₂)) →
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
          q ∉ xSolved (Γ₁ ++ XItem.ded X t :: Γ₂)) →
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t' ∪ Val.vars t) →
        (∀ i : ι, Mgu μ [(⟨τ, t' i, t i⟩ : Rule S α)]) →
        Val.isubst (diag μ) t' ≠ Val.isubst (diag μ) t) :
    XStep (Γ₁ ++ XItem.ded X t :: Γ₂) none := by
  subst ht
  exact XStep.fail hf hnpub ts hnorule

end Rules

/-! ## Coalesce is sound

The acid test of the encoding: a solution of the transformed system is a solution of the original,
and the same assignment works — the resolution record `solSo X₂ X₁` is exactly the statement that
the assignment already respects the substitution the rule applied. -/

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

theorem coalesce_sound {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (h : XSatBy E R weak rc lv (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :
    XSatBy E R weak rc lv (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  classical
  -- the resolution record forces the assignment to identify the two recipes
  have hX : rc τ X₂ = rc τ X₁ := by
    have hdec : xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))
        = (xSubstSo (oneSubst X₂ (Term.var X₁)) Γ₁ ++
            XItem.substSo (oneSubst X₂ (Term.var X₁)) (XItem.ded X₁ t) ::
              xSubstSo (oneSubst X₂ (Term.var X₁)) Γ₂) ++
          XItem.substSo (oneSubst X₂ (Term.var X₁)) (XItem.solSo X₂ (Term.var X₁)) ::
            xSubstSo (oneSubst X₂ (Term.var X₁)) Γ₃ := by
      simp [xSubstSo]
    have hit := h.ok_of_eq hdec
    rw [XItem.substSo, XItemOk, Term.subst_var, oneSubst_of_ne _ _ _ hne, Term.subst_var] at hit
    exact hit
  -- so the substitution the rule applied can be undone
  have h₀ : XSatBy E R weak rc lv
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)) :=
    (XSatBy_substSo (soClosed_oneSubst (by rw [hX, Term.subst_var])) _).mp h
  -- write both systems as `A` followed by the item that differs
  have hS0 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
  have hS1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
  rw [hS0] at h₀
  rw [hS1]
  -- neither item is an environment rule, so the facts of `Φ` are the same
  have hfacts : xFacts rc lv ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++
        XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      ⊆ xFacts rc lv ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃) := by
    intro F hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    rcases List.mem_append.mp hit with h1 | h1
    · exact List.mem_map.mpr ⟨it, List.mem_append.mpr (Or.inl h1), hfact⟩
    · rcases List.mem_cons.mp h1 with rfl | h1
      · simp [XItem.fact] at hfact
      · exact List.mem_map.mpr
          ⟨it, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)), hfact⟩
  -- the constraint on `X₁`, which is the one we transport to `X₂`
  have hX₁ : XItemOk E R weak rc lv
      ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) Γ₁
      (XItem.ded X₁ t) := by
    have h1 := XRunsFrom.ok_of_eq (pre := []) (Θ := Γ₁)
      (Θ' := Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃) h₀
      (by rw [List.append_assoc, List.cons_append])
    simpa using h1
  -- rebuild the run
  rw [XSatBy, XRunsFrom_append] at h₀ ⊢
  obtain ⟨hA, hrest⟩ := h₀
  refine ⟨hA.mono_facts hfacts, ?_⟩
  rw [XRunsFrom_cons] at hrest ⊢
  obtain ⟨-, htail⟩ := hrest
  refine ⟨?_, ?_⟩
  · -- `X₂ ▷? t` holds, by the very recipe `X₁` uses
    refine ⟨?_, ?_⟩
    · rw [hX]
      exact xRecipe_mono (by simp) hX₁.1
    · rw [hX]
      cases weak with
      | false => exact hX₁.2.mono hfacts
      | true =>
        obtain ⟨t', hd, he⟩ := hX₁.2
        exact ⟨t', hd.mono hfacts, he⟩
  · -- the tail: the same items, a prefix publishing the same parameters, more facts
    have hp : xPars ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ [XItem.solSo X₂ (Term.var X₁)])
        = xPars ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ [XItem.ded X₂ t]) := by
      simp only [xPars_append, xPars_ded, xPars_solSo]
    exact XRunsFrom.mono_pre hp.subset (htail.mono_facts hfacts)

/-- **Imitate is sound.** The attacker applies a public symbol: the constraint on `f(t₁,…,tₙ)` is
met by applying `f` to the recipes the fresh constraints ask for, and those constraints sit at the
position the resolved one had — which is what "fresh variables of the same arity" means here. -/
theorem imitate_sound {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f) {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ ⟨τ, X⟩)
    (h : XSatBy E R weak rc lv (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))) :
    XSatBy E R weak rc lv (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := by
  classical
  set M : Term S α τ := .app f hf fun i => .var (Xs i) with hM
  set D : XSystem S α ι := List.ofFn fun i => XItem.ded (Xs i) (ts i) with hD
  -- the substitution fixes the fresh variables, so the record reads `rc X = M rc`
  have hMρ : M.subst (oneSubst X M) = M := by
    rw [hM, Term.subst_app]
    exact congrArg _ (funext fun i => by
      rw [Term.subst_var, oneSubst_of_ne _ _ _ (hXs i)])
  have hX : rc τ X = M.subst rc := by
    have hdec : xSubstSo (oneSubst X M) (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)
        = (xSubstSo (oneSubst X M) Γ₁ ++ xSubstSo (oneSubst X M) D) ++
          XItem.substSo (oneSubst X M) (XItem.solSo X M) ::
            xSubstSo (oneSubst X M) Γ₂ := by
      simp [xSubstSo]
    have hit := h.ok_of_eq hdec
    rw [XItem.substSo, XItemOk, hMρ] at hit
    exact hit
  have hsc : SoClosed (oneSubst X M) rc := soClosed_oneSubst hX
  have h₀ : XSatBy E R weak rc lv (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂) :=
    (XSatBy_substSo hsc _).mp h
  -- the environment rules are the same on both sides
  have hfacts : xFacts rc lv (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)
      ⊆ xFacts rc lv (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := by
    intro F hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    rcases List.mem_append.mp hit with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_map.mpr ⟨it, List.mem_append.mpr (Or.inl h2), hfact⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hD ▸ h2)
        exact absurd hfact (by simp [XItem.fact])
    · rcases List.mem_cons.mp h1 with rfl | h1
      · simp [XItem.fact] at hfact
      · exact List.mem_map.mpr
          ⟨it, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)), hfact⟩
  -- read the fresh constraints off the run: they all hold at `Γ₁`, publishing nothing
  rw [XSatBy, XRunsFrom_append, XRunsFrom_append] at h₀
  obtain ⟨⟨hΓ₁, hDok⟩, htail⟩ := h₀
  have hDall : ∀ i, XItemOk E R weak rc lv (Γ₁ ++ D ++ XItem.solSo X M :: Γ₂)
      ([] ++ Γ₁) (XItem.ded (Xs i) (ts i)) := fun i =>
    XRunsFrom.ok_of_mem_of_noPars (by rw [hD]; exact xPars_ofFn_ded Xs ts) hDok _
      (hD ▸ List.mem_ofFn.mpr ⟨i, rfl⟩)
  rw [XRunsFrom_cons] at htail
  -- and rebuild the run of the original system
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
  refine ⟨hΓ₁.mono_facts hfacts, ⟨?_, ?_⟩, ?_⟩
  · -- the recipe is `f` applied to the fresh ones, legal where they are
    rw [hX, hM, Term.subst_app]
    refine ⟨fun g hg => ?_, ?_⟩
    · rcases hg.app_inv with rfl | ⟨i, hi⟩
      · exact hpub
      · exact ((hDall i).1.1) g hi
    · intro p hp
      rw [Term.varFinset_app, Finset.coe_biUnion] at hp
      obtain ⟨i, -, hpi⟩ := Set.mem_iUnion₂.mp hp
      exact (hDall i).1.2 hpi
  · -- and it computes the term, by the deduction rule for a public symbol
    have hval : Val.isubst lv (fun j => (Term.app f hf fun i => ts i j))
        = fun j => .app f hf fun i => (Val.isubst lv (ts i)) j := by
      funext j
      simp [Val.isubst]
    rw [hX, hM, Term.subst_app, hval]
    cases weak with
    | false =>
      exact XDed.app hf hpub _ _ fun i => ((hDall i).2).mono hfacts
    | true =>
      refine ⟨fun j => .app f hf fun i => ((hDall i).2).choose j, ?_, ?_⟩
      · exact XDed.app hf hpub _ _ fun i => ((hDall i).2).choose_spec.1.mono hfacts
      · intro j
        exact conv_congr fun i => ((hDall i).2).choose_spec.2 j
  · -- the tail: same items, a prefix publishing the same parameters, the same rules
    refine XRunsFrom.mono_pre ?_ (htail.2.mono_facts hfacts)
    simp only [hD, List.nil_append, xPars_append, xPars_ded, xPars_solSo, xPars_ofFn_ded,
      Set.union_empty]
    exact subset_rfl

/-- **Project is sound.** An environment rule meets the constraint, and the unifier makes the two
terms equal, so the constraint holds — but only up to `=_E`, which is why the chapter states its
soundness for *weak* solutions. -/
theorem project_sound {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t v : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α}
    (hrule : XRule (Γ₁ ++ XItem.solSo X M :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) v)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X v :: Γ₂))
    (h : XSatBy E R true rc lv
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))) :
    XSatBy E R true rc (compFo μ lv) (Γ₁ ++ XItem.ded X v :: Γ₂) := by
  classical
  set lv' := compFo μ lv with hlv'
  have hrc₁ : RcOk rc Γ₁ := fun p hp => hrc p (by
    rw [xPars_append]
    exact Or.inl hp)
  -- undo the unifier
  have h₁ : XSatBy E R true rc lv' (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) :=
    (XSatBy_substFo hμ).mp h
  -- the record forces the assignment to respect the resolution
  have hMρ : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_eq_var fun p hp => oneSubst_of_ne _ _ _ fun hc => hX (hc ▸ hp)
  have hXrc : rc τ X = M.subst rc := by
    have hdec : xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)
        = xSubstSo (oneSubst X M) Γ₁ ++
          XItem.substSo (oneSubst X M) (XItem.solSo X M) :: xSubstSo (oneSubst X M) Γ₂ := by
      simp [xSubstSo]
    have hit := h₁.ok_of_eq hdec
    rw [XItem.substSo, XItemOk, hMρ] at hit
    exact hit
  have h₀ : XSatBy E R true rc lv' (Γ₁ ++ XItem.solSo X M :: Γ₂) :=
    (XSatBy_substSo (soClosed_oneSubst hXrc) _).mp h₁
  -- the environment rules are the same on both sides
  have hfacts : xFacts rc lv' (Γ₁ ++ XItem.solSo X M :: Γ₂)
      ⊆ xFacts rc lv' (Γ₁ ++ XItem.ded X v :: Γ₂) := by
    intro F hF
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    rcases List.mem_append.mp hit with h1 | h1
    · exact List.mem_map.mpr ⟨it, List.mem_append.mpr (Or.inl h1), hfact⟩
    · rcases List.mem_cons.mp h1 with rfl | h1
      · simp [XItem.fact] at hfact
      · exact List.mem_map.mpr
          ⟨it, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)), hfact⟩
  -- the rule's fact, in the original system
  have hfact : (⟨τ, M.subst rc, Val.isubst lv' t⟩ : XFact S α ι)
      ∈ xFacts rc lv' (Γ₁ ++ XItem.ded X v :: Γ₂) := by
    refine List.mem_map.mpr ⟨XItem.know M t, ?_, rfl⟩
    rcases List.mem_append.mp hrule with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
  -- rebuild the run
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons] at h₀
  obtain ⟨hΓ₁, -, htail⟩ := h₀
  rw [XSatBy, XRunsFrom_append, XRunsFrom_cons]
  refine ⟨hΓ₁.mono_facts hfacts, ⟨?_, ?_⟩, ?_⟩
  · -- the recipe is legal where the constraint stands
    rw [hXrc]
    exact xRecipe_mono (by simp) (xRecipe_subst hrc₁ (by simpa using hΓ₁) hleg)
  · -- and it computes a term the unifier makes equal to the demanded one
    refine ⟨Val.isubst lv' t, ?_, ?_⟩
    · rw [hXrc]
      exact .fact hfact
    · have h2 : Val.isubst lv (Val.isubst (diag μ) t) = Val.isubst lv (Val.isubst (diag μ) v) := by
        rw [hunif]
      rw [isubst_diag, isubst_diag] at h2
      rw [hlv', h2]
      exact fun i => .refl _
  · -- the tail
    refine XRunsFrom.mono_pre ?_ (htail.mono_facts hfacts)
    simp only [List.nil_append, xPars_append, xPars_ded, xPars_solSo, Set.union_empty]
    exact subset_rfl

end Sound

/-! ## The congruence the equations generate

`⋈_Ψ` of `def:ded_phi_c`: rewriting a second-order term by an equation `∀β. M ⋈ N` of `Ψ`, the bound
variables instantiated by any well-formed substitution. The thesis defines it through positions;
here it is the congruence closure, as chapter 2 does for `→_R`. The relation `⋈` being read as a
commutative symbol, the closure is symmetric. -/

section Eqv

/-- `M ⋈_Ψ N`. -/
inductive XEqv (Γ : XSystem S α ι) : ∀ {τ : S.Srt}, Term S α τ → Term S α τ → Prop
  | /-- An instance of an equation of `Ψ`, only its bound variables instantiated. -/
    step {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ} (h : XItem.eqn Zs M N ∈ Γ)
      (σ : Subst S α α) (hσ : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ Zs → σ υ y = .var y) :
      XEqv Γ (M.subst σ) (N.subst σ)
  | /-- Reflexivity. -/
    refl {τ : S.Srt} (M : Term S α τ) : XEqv Γ M M
  | /-- Symmetry, which the relation has because `⋈` is read as a commutative symbol. -/
    symm {τ : S.Srt} {M N : Term S α τ} (h : XEqv Γ M N) : XEqv Γ N M
  | /-- Transitivity. -/
    trans {τ : S.Srt} {M N P : Term S α τ} (h₁ : XEqv Γ M N) (h₂ : XEqv Γ N P) : XEqv Γ M P
  | /-- A congruence: the same symbol applied to related terms. -/
    app {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
      (Ms Ns : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
      (h : ∀ i, XEqv Γ (Ms i) (Ns i)) : XEqv Γ (.app f hf Ms) (.app f hf Ns)

theorem XEqv.mono {Γ Δ : XSystem S α ι} (hsub : Γ ⊆ Δ) {τ : S.Srt} {M N : Term S α τ}
    (h : XEqv Γ M N) : XEqv Δ M N := by
  induction h with
  | step hit σ hσ => exact .step (hsub hit) σ hσ
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

end Eqv

/-! ## Solutions of a system

`def:solutions_sce` in full: an assignment satisfying every item, and a solution `θ` on the fixed
set `𝒴` of second-order variables of the initial problem, related to the assignment through the
equations. `def:std_deriv`'s weak solutions are the same with the `weak` flag set. -/

section Sol2

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `def:solutions_sce`(vi): `θ` is related to the assignment by the equations of `Ψλ`. -/
def XLinked (Y : Set (Sigma α)) (θ rc : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  ∀ p ∈ Y, XEqv (xSubstSo rc Γ) (θ p.1 p.2) (rc p.1 p.2)

/-- `θ ⊨ Σ` (`def:solutions_sce`) and `θ ⊨♯ Σ` (`def:std_deriv`). The assignment leaves the
parameters alone (`RcOk`): `def:solutions_sce` asks `θ` and `λ` to be substitutions of the
*variables*, the parameters being constants, and this encoding — having one kind of unknown — has to
say so. A marking discharges the condition once and for all (`Procedure/Marking.lean`). -/
def XSol (E R : Rules S α) (weak : Bool) (Y : Set (Sigma α)) (θ : Subst S α α)
    (Γ : XSystem S α ι) : Prop :=
  ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
    RcOk rc Γ ∧ XSatBy E R weak rc lv Γ ∧ XLinked Y θ rc Γ

/-- A solution is a weak solution. -/
theorem XSol.weaken {E R : Rules S α} {Y : Set (Sigma α)} {θ : Subst S α α}
    {Γ : XSystem S α ι} (h : XSol E R false Y θ Γ) : XSol E R true Y θ Γ := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  exact ⟨rc, lv, hrc, hsat.weaken, hlink⟩

/-- A system is satisfiable when it has a solution. -/
def XSatisfiable (E R : Rules S α) (Y : Set (Sigma α)) (Γ : XSystem S α ι) : Prop :=
  ∃ θ, XSol E R false Y θ Γ

/-- Satisfiability asks no more than an assignment: the solution `θ` may be the assignment's own
recipes, the equations then relating them by reflexivity. -/
theorem xSatisfiable_iff (E R : Rules S α) (Y : Set (Sigma α)) (Γ : XSystem S α ι) :
    XSatisfiable E R Y Γ ↔ ∃ rc lv, RcOk rc Γ ∧ XSatBy E R false rc lv Γ := by
  constructor
  · rintro ⟨θ, rc, lv, hrc, h, -⟩
    exact ⟨rc, lv, hrc, h⟩
  · rintro ⟨rc, lv, hrc, h⟩
    exact ⟨rc, rc, lv, hrc, h, fun p _ => .refl _⟩

end Sol2

/-! ## Well-formed systems

The stratification invariant of §4.3 — which the thesis presents as the extension of chapter 3's
regularity condition (2) — becomes a structural condition: each item binds a variable the system
has not bound, its environment rule mentions only first-order variables an earlier constraint
covers, and its recipes are legal at its position. -/

section WF

variable [Kinds S] [DecidableEq (Sigma α)]

/-- The recipes of an item are legal at this point. An equation may mention its own bound
variables, whose arity is that of the item. -/
def XItem.RecipesOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .know M _ => XRecipeOpen Γ M
  | .eqn Zs M N =>
      RecipeIn (xPars Γ ∪ xDed Γ ∪ {p | p ∈ Zs}) M ∧
        RecipeIn (xPars Γ ∪ xDed Γ ∪ {p | p ∈ Zs}) N
  | .solSo _ M => XRecipeOpen Γ M
  | _ => True

/-- A well-formed (*stratified*) system. -/
inductive XSysWF : XSystem S α ι → Prop
  | /-- The empty system. -/
    nil : XSysWF []
  | /-- One item more at the end, well formed in the system that precedes it: the variables it
    introduces are new (`hb`), the variables its values mention are covered by a constraint already
    there (`hv`), and its recipes are legal at its own position (`hr`). -/
    snoc {Γ : XSystem S α ι} {it : XItem S α ι} (h : XSysWF Γ)
      (hb : ∀ p ∈ XItem.intro it, p ∉ xIntro Γ)
      (hv : XItem.ruleVars it ⊆ xCovered Γ)
      (hr : XItem.RecipesOk Γ it) : XSysWF (Γ ++ [it])

theorem XSysWF.snoc_inv {Γ : XSystem S α ι} {it : XItem S α ι} (h : XSysWF (Γ ++ [it])) :
    XSysWF Γ ∧ (∀ p ∈ XItem.intro it, p ∉ xIntro Γ) ∧
      XItem.ruleVars it ⊆ xCovered Γ ∧ XItem.RecipesOk Γ it := by
  generalize hΔ : Γ ++ [it] = Δ at h
  cases h with
  | nil => simp at hΔ
  | @snoc Δ it' h hb hv hr =>
    obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
    rw [List.cons.injEq] at hit
    obtain ⟨rfl, -⟩ := hit
    exact ⟨h, hb, hv, hr⟩

/-- **A well-formed system binds each variable once.** Two selectors that both name a *bound*
variable of an item, and that never name one at the same item, therefore pick disjoint sets. This is
what says that a parameter is neither a constraint's variable nor resolved by `σ` — the thesis has
it from its three kinds of variable, this encoding from the structural condition. -/
theorem XSysWF.disjoint_of_bound {f g : XItem S α ι → Option (Sigma α)}
    (hf : ∀ (it : XItem S α ι) (p : Sigma α), f it = some p → XItem.bound it = some p)
    (hg : ∀ (it : XItem S α ι) (p : Sigma α), g it = some p → XItem.bound it = some p)
    (hfg : ∀ (it : XItem S α ι) (p q : Sigma α), f it = some p → g it = some q → False) :
    ∀ {Γ : XSystem S α ι}, XSysWF Γ → ∀ p : Sigma α,
      some p ∈ Γ.map f → some p ∈ Γ.map g → False := by
  intro Γ h
  induction h with
  | nil => intro p hp; simp at hp
  | @snoc Δ it h hb hv hr ih =>
    intro p hp hq
    rw [List.map_append, List.map_cons, List.map_nil] at hp hq
    have hbound : ∀ {k : XItem S α ι → Option (Sigma α)},
        (∀ (it' : XItem S α ι) (q : Sigma α), k it' = some q → XItem.bound it' = some q) →
        some p ∈ Δ.map k → p ∈ xBound Δ := by
      intro k hk hmem
      obtain ⟨it', hit', heq⟩ := List.mem_map.mp hmem
      exact List.mem_map.mpr ⟨it', hit', hk it' p heq ▸ rfl⟩
    rcases List.mem_append.mp hp with hp' | hp'
    · rcases List.mem_append.mp hq with hq' | hq'
      · exact ih p hp' hq'
      · rw [List.mem_singleton] at hq'
        exact hb p (XItem.mem_intro_of_bound (hg it p hq'.symm))
          (xBound_subset_xIntro _ (hbound hf hp'))
    · rw [List.mem_singleton] at hp'
      rcases List.mem_append.mp hq with hq' | hq'
      · exact hb p (XItem.mem_intro_of_bound (hf it p hp'.symm))
          (xBound_subset_xIntro _ (hbound hg hq'))
      · rw [List.mem_singleton] at hq'
        exact hfg it p p hp'.symm hq'.symm

/-- In particular a parameter is not a constraint's second-order variable. -/
theorem XSysWF.not_mem_xDed {Γ : XSystem S α ι} (h : XSysWF Γ) {p : Sigma α}
    (hp : p ∈ xPars Γ) : p ∉ xDed Γ :=
  XSysWF.disjoint_of_bound (fun it q hq => by cases it <;> simp_all [XItem.par, XItem.bound])
    (fun it q hq => by cases it <;> simp_all [XItem.dedVar, XItem.bound])
    (fun it q q' hq hq' => by cases it <;> simp_all [XItem.par, XItem.dedVar]) h p hp

end WF

/-! ## Chapter 3's systems are extended systems

An intruder constraint system is an extended one with no derived rule, no equation, no
normalisation constraint and an empty `σ` — and its regularity condition (`SysWF`) is exactly the
stratification condition `XSysWF`, which is the point of the encoding. -/

section OfCSystem

/-- Chapter 3's items as extended ones. A `pub` item becomes **two**: the parameter it declares,
which is what the arities count, and the rule it offers, which is an ordinary `know` item like any
rule the procedure derives — so that `Discard` can reach it.

A constraint `X ▷? x` keeps chapter 3's reading, where the second-order variable is named by the
variable it deduces. -/
def ofItem : Item S α ι → List (XItem S α ι)
  | .pub (τ := τ) w t => [.pub w, .know (Term.var w : Term S α τ) t]
  | .ded x => [.ded x (fun _ => .var x)]
  | .eq u v => [.eq u v]
  | .neq u v => [.neq u v]

/-- An intruder constraint system as an extended one. -/
def ofCSystem (Γ : CSystem S α ι) : XSystem S α ι := Γ.flatMap ofItem

@[simp] theorem ofCSystem_nil : ofCSystem ([] : CSystem S α ι) = [] := rfl

@[simp] theorem ofCSystem_cons (it : Item S α ι) (Γ : CSystem S α ι) :
    ofCSystem (it :: Γ) = ofItem it ++ ofCSystem Γ := rfl

@[simp] theorem ofCSystem_append (Γ Δ : CSystem S α ι) :
    ofCSystem (Γ ++ Δ) = ofCSystem Γ ++ ofCSystem Δ := List.flatMap_append ..

@[simp] theorem ofCSystem_singleton (it : Item S α ι) : ofCSystem [it] = ofItem it := by
  simp [ofCSystem]

/-! ### The selectors read the same on both sides

The `know` item an embedded `pub` carries declares nothing, so each selector sees exactly what it
saw of the one chapter-3 item it came from. -/

@[simp] theorem xPars_ofItem (it : Item S α ι) : xPars (ofItem it) = {p | it.par = some p} := by
  cases it <;> ext p <;> simp [ofItem, xPars, XItem.par, Item.par]

@[simp] theorem xDed_ofItem (it : Item S α ι) : xDed (ofItem it) = {p | it.dedVar = some p} := by
  cases it <;> ext p <;> simp [ofItem, xDed, XItem.dedVar, Item.dedVar]

@[simp] theorem xBound_ofItem (it : Item S α ι) :
    xBound (ofItem it) = {p | it.bound = some p} := by
  cases it <;> ext p <;> simp [ofItem, xBound, XItem.bound, Item.bound]

@[simp] theorem xIntro_ofItem (it : Item S α ι) :
    xIntro (ofItem it) = {p | it.bound = some p} := by
  cases it <;> ext p <;> simp [ofItem, xIntro, XItem.intro, XItem.bound, Item.bound]

@[simp] theorem xPars_ofCSystem (Γ : CSystem S α ι) : xPars (ofCSystem Γ) = csPars Γ := by
  induction Γ with
  | nil => simp [xPars, csPars]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xPars_append, ih, xPars_ofItem]
    ext p
    simp [csPars, eq_comm]

@[simp] theorem xDed_ofCSystem (Γ : CSystem S α ι) : xDed (ofCSystem Γ) = csDed Γ := by
  induction Γ with
  | nil => simp [xDed, csDed]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xDed_append, ih, xDed_ofItem]
    ext p
    simp [csDed, eq_comm]

@[simp] theorem xBound_ofCSystem (Γ : CSystem S α ι) : xBound (ofCSystem Γ) = csBound Γ := by
  induction Γ with
  | nil => simp [xBound, csBound]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xBound_append, ih, xBound_ofItem]
    ext p
    simp [csBound, eq_comm]

theorem xIntro_ofCSystem (Γ : CSystem S α ι) : xIntro (ofCSystem Γ) = xBound (ofCSystem Γ) := by
  induction Γ with
  | nil => simp [xIntro, xBound]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xIntro_append, xBound_append, ih, xIntro_ofItem, xBound_ofItem]

/-! ### And so chapter 3's three families of variable are variables of the encoding

`csPars`, `csDed` and `csBound` are what chapter 3 reads off a system; each of them is, through the
encoding, one of `xVars`. The three statements are one chain — a parameter or a constraint's
variable is one the system *binds*, and a bound variable is one it introduces, hence one it
mentions — and they are what a freshness condition stated over `xVars` is spent on.
-/

section Mentions

variable [DecidableEq (Sigma α)]

/-- A variable the system takes as a parameter is one it mentions. -/
theorem csPars_subset_xVars {Γ : CSystem S α ι} {p : Sigma α} (hp : p ∈ csPars Γ) :
    p ∈ xVars (ofCSystem Γ) :=
  mem_xVars_of_mem_xIntro
    (xBound_subset_xIntro _ (xPars_subset_xBound _ (by rwa [xPars_ofCSystem])))

/-- And so is one it asks a recipe for. -/
theorem csDed_subset_xVars {Γ : CSystem S α ι} {p : Sigma α} (hp : p ∈ csDed Γ) :
    p ∈ xVars (ofCSystem Γ) :=
  mem_xVars_of_mem_xIntro
    (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rwa [xDed_ofCSystem])))

/-- And so is one it binds. -/
theorem csBound_subset_xVars {Γ : CSystem S α ι} {p : Sigma α} (hp : p ∈ csBound Γ) :
    p ∈ xVars (ofCSystem Γ) :=
  mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (by rwa [xBound_ofCSystem]))

end Mentions

section Covered

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- The variable a chapter 3 constraint covers is the one it asks a recipe for. -/
@[simp] theorem xCovered_ofItem (it : Item S α ι) :
    xCovered (ofItem it) = {p | it.dedVar = some p} := by
  cases it with
  | ded x =>
    ext p
    simp only [ofItem, xCovered, XItem.covered, Val.vars, Item.dedVar, Set.mem_iUnion,
      Term.varFinset_var, Finset.coe_singleton, Set.mem_singleton_iff, exists_const,
      Option.some.injEq, List.mem_singleton, Set.iUnion_iUnion_eq_left]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | _ => ext p; simp [ofItem, xCovered, XItem.covered, Item.dedVar]

@[simp] theorem xCovered_ofCSystem (Γ : CSystem S α ι) : xCovered (ofCSystem Γ) = csDed Γ := by
  induction Γ with
  | nil => simp [xCovered, csDed]
  | cons it Δ ih =>
    rw [ofCSystem_cons, xCovered_append, ih, xCovered_ofItem]
    ext p
    simp [csDed, eq_comm]

end Covered

section WF

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **One chapter-3 item appended, well-formedly.** For a `pub` the two items go on in order: the
parameter, which declares a variable and offers no rule, and then the rule, whose recipe is that
very parameter — legal because the parameter has just been published — and whose values chapter 3's
regularity already placed. -/
theorem xSysWF_append_ofItem {Γ : XSystem S α ι} {it : Item S α ι} (h : XSysWF Γ)
    (hb : ∀ p, it.bound = some p → p ∉ xIntro Γ)
    (hv : Item.varSet it ⊆ xCovered Γ) : XSysWF (Γ ++ ofItem it) := by
  cases it with
  | pub w t =>
    have h₁ : XSysWF (Γ ++ [(XItem.pub w : XItem S α ι)]) :=
      .snoc h (fun p hp => hb p (by simpa [Item.bound, eq_comm] using hp))
        (by simp [XItem.ruleVars]) trivial
    have hgoal : Γ ++ ofItem (Item.pub w t) =
        (Γ ++ [(XItem.pub w : XItem S α ι)]) ++ [XItem.know (Term.var w) t] := by
      simp [ofItem]
    rw [hgoal]
    refine .snoc h₁ (by simp [XItem.intro, XItem.bound]) ?_ ⟨pubTerm_var _, ?_⟩
    · rw [xCovered_append]
      exact (hv.trans Set.subset_union_left : Item.varSet (Item.pub w t) ⊆ _)
    · simp only [Term.varFinset_var, Finset.coe_singleton, Set.singleton_subset_iff]
      exact Or.inl (by simp)
  | ded x =>
    have hgoal : Γ ++ ofItem (Item.ded x) =
        Γ ++ [XItem.ded x (fun _ => (Term.var x : Term S α _))] := by simp [ofItem]
    rw [hgoal]
    exact .snoc h (fun p hp => hb p (by simpa [Item.bound, eq_comm] using hp))
      (by simp [XItem.ruleVars]) trivial
  | eq u v =>
    have hgoal : Γ ++ ofItem (Item.eq u v) = Γ ++ [XItem.eq u v] := by simp [ofItem]
    rw [hgoal]
    exact .snoc h (by simp [XItem.intro, XItem.bound]) (by simp [XItem.ruleVars]) trivial
  | neq u v =>
    have hgoal : Γ ++ ofItem (Item.neq u v) = Γ ++ [XItem.neq u v] := by simp [ofItem]
    rw [hgoal]
    exact .snoc h (by simp [XItem.intro, XItem.bound]) (by simp [XItem.ruleVars]) trivial

variable [Nonempty ι]

/-- **Chapter 3's regularity is chapter 4's stratification.** -/
theorem xSysWF_ofCSystem {Γ : CSystem S α ι} (h : SysWF Γ) : XSysWF (ofCSystem Γ) := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    rw [ofCSystem_append, ofCSystem_singleton]
    refine xSysWF_append_ofItem (ih hwf) (fun p hp => ?_) ?_
    · rw [xIntro_ofCSystem, xBound_ofCSystem]
      exact hb p hp
    · rw [xCovered_ofCSystem]
      exact hv

end WF

end OfCSystem

/-! ## The slack items

The components the rules only ever *write* — the normality conditions, the records of either order
and the visible equations — against the ones they read. Subsumption (`Procedure/Rename.lean`) lets
the subsumed system have more of the former, and the cut a `Context-1` phase is tested at
(`Procedure/NoUnif.lean`, `Compute/Decide.lean`) counts positions among the latter, so the notion
sits here, upstream of both. -/

section Slack

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **Whether an item is one the subsumption order lets the subsumed system have more of**: a
visible equation, a normality condition, or a **record** of either order — in one phrase, the
components the rules only ever *write*, `Ψ`, `𝒩` and `σ`, as against the ones they read.

The thesis asks `𝒩ρ ⊆ 𝒩'` of the conditions, and of the records its display asks `σρ = σ'`, while
the prose right after it asks only that `σ'` be "`σ` augmentée d'une substitution portant sur des
variables n'apparaissant pas dans `var*(Σ)`" (procedure.tex:1663–1667). The prose is the reading the
endgame needs, and `𝒴` — the family `var*` reads `σ` at — is *finitely many variables fixed with the
structure* (procedure.tex:66–70), so a record at a variable the problem did not ask for is invisible
to `var*` whatever its order. As a `Bool` so that it can filter a list. -/
def XItem.isSlack : XItem S α ι → Bool
  | .norm _ => true
  | .solFo _ _ => true
  | .solSo _ _ => true
  | .eqn _ _ _ => true
  | _ => false

/-- **The system without those** — the parameters, `Φ`, `𝒞` and the equality and disequality
constraints, which are what the rules read and what the subsumption order asks to agree
*exactly*. -/
def xDropSlack (Γ : XSystem S α ι) : XSystem S α ι := Γ.filter fun it => !XItem.isSlack it

@[simp] theorem XItem.isSlack_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.isSlack (XItem.substFo μ it) = XItem.isSlack it := by cases it <;> rfl

@[simp] theorem XItem.isSlack_substSo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.isSlack (XItem.substSo μ it) = XItem.isSlack it := by cases it <;> rfl

@[simp] theorem xDropSlack_nil : xDropSlack ([] : XSystem S α ι) = [] := rfl

@[simp] theorem xDropSlack_append (A B : XSystem S α ι) :
    xDropSlack (A ++ B) = xDropSlack A ++ xDropSlack B := List.filter_append ..

theorem xDropSlack_subset {Γ : XSystem S α ι} : xDropSlack Γ ⊆ Γ :=
  fun _ h => List.mem_of_mem_filter h

theorem xDropSlack_cons_slack {it : XItem S α ι} (h : XItem.isSlack it = true)
    (Γ : XSystem S α ι) : xDropSlack (it :: Γ) = xDropSlack Γ := by
  rw [xDropSlack, List.filter_cons, xDropSlack]
  simp [h]

theorem xDropSlack_cons_not_slack {it : XItem S α ι} (h : XItem.isSlack it = false)
    (Γ : XSystem S α ι) : xDropSlack (it :: Γ) = it :: xDropSlack Γ := by
  rw [xDropSlack, List.filter_cons, xDropSlack]
  simp [h]

/-- **A frame item**: a parameter, an environment rule, or an equality or disequality constraint —
what is neither slack nor a constraint of `𝒞`. These are the items no pre-resolution rule creates
or removes, so a position among them is stable along a pre-resolution run, which is how the rule a
`Context-1` step adds is found again at the phase's end (`XPolicyRun`). -/
def XItem.isFrame (it : XItem S α ι) : Bool := !XItem.isSlack it && (XItem.dedVar it).isNone

/-- **The items `≥` compares apart from the constraints**: the parameters, the environment rules,
and the equality and disequality constraints. This is `xDropSlack` with `𝒞` taken out as well — what
the pre-resolution rules leave entirely alone, up to substituting the recipes. -/
def xFrameList (Γ : XSystem S α ι) : XSystem S α ι :=
  Γ.filter fun it => !XItem.isSlack it && (XItem.dedVar it).isNone

@[simp] theorem xFrameList_append (A B : XSystem S α ι) :
    xFrameList (A ++ B) = xFrameList A ++ xFrameList B := List.filter_append ..

theorem xFrameList_cons_ded {τ : S.Srt} {X : α τ} {t : Val S α ι τ} (Γ : XSystem S α ι) :
    xFrameList (XItem.ded X t :: Γ) = xFrameList Γ := by
  rw [xFrameList, List.filter_cons, xFrameList]
  simp [XItem.dedVar]

theorem xFrameList_cons_slack {it : XItem S α ι} (h : XItem.isSlack it = true)
    (Γ : XSystem S α ι) : xFrameList (it :: Γ) = xFrameList Γ := by
  rw [xFrameList, List.filter_cons, xFrameList]
  simp [h]

theorem xFrameList_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    xFrameList (xSubstSo ρ Γ) = xSubstSo ρ (xFrameList Γ) := by
  rw [xFrameList, xFrameList, xSubstSo, xSubstSo, List.filter_map]
  congr 1
  refine List.filter_congr fun it _ => ?_
  rw [Function.comp_apply, XItem.isSlack_substSo, XItem.dedVar_substSo]

/-- **A block of records, conditions and constraints contributes nothing to it.** -/
theorem xFrameList_eq_nil {A : XSystem S α ι}
    (h : ∀ it ∈ A, XItem.isSlack it = true ∨ (XItem.dedVar it).isSome) : xFrameList A = [] := by
  rw [xFrameList, List.filter_eq_nil_iff]
  intro it hit
  rcases h it hit with hc | hc
  · simp [hc]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hc
    simp [hp]

theorem xFrameList_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    xFrameList (xRecordsFo (ι := ι) xs μ) = [] := by
  refine xFrameList_eq_nil fun it hit => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  exact Or.inl rfl

theorem xFrameList_eq_filter_isFrame (Γ : XSystem S α ι) :
    xFrameList Γ = Γ.filter XItem.isFrame := rfl

theorem xFrameList_cons_frame {it : XItem S α ι} (h : XItem.isFrame it = true)
    (Γ : XSystem S α ι) : xFrameList (it :: Γ) = it :: xFrameList Γ := by
  rw [xFrameList_eq_filter_isFrame, List.filter_cons, xFrameList_eq_filter_isFrame]
  simp [h]

theorem xFrameList_cons_not_frame {it : XItem S α ι} (h : XItem.isFrame it = false)
    (Γ : XSystem S α ι) : xFrameList (it :: Γ) = xFrameList Γ := by
  rw [xFrameList_eq_filter_isFrame, List.filter_cons, xFrameList_eq_filter_isFrame]
  simp [h]

/-- **The frame items are the non-slack items that are no constraint**, so two systems agreeing
away from the slack agree on them. -/
theorem xFrameList_eq_filter_dropSlack (Γ : XSystem S α ι) :
    xFrameList Γ = (xDropSlack Γ).filter fun it => (XItem.dedVar it).isNone := by
  rw [xFrameList, xDropSlack, List.filter_filter]
  exact List.filter_congr fun it _ => Bool.and_comm _ _

theorem xFrameList_eq_of_dropSlack_eq {Γ Γ' : XSystem S α ι}
    (h : xDropSlack Γ = xDropSlack Γ') : xFrameList Γ = xFrameList Γ' := by
  rw [xFrameList_eq_filter_dropSlack, xFrameList_eq_filter_dropSlack, h]

theorem xFrameList_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xFrameList (xSubstFo μ Γ) = xSubstFo μ (xFrameList Γ) := by
  rw [xFrameList, xFrameList, xSubstFo, xSubstFo, List.filter_map]
  congr 1
  exact List.filter_congr fun it _ => by cases it <;> rfl

theorem xFrameList_subset {Γ : XSystem S α ι} : xFrameList Γ ⊆ Γ :=
  fun _ h => List.mem_of_mem_filter h

/-- An environment rule is a frame item. -/
theorem mem_xFrameList_of_know {Γ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (h : XItem.know M t ∈ Γ) : XItem.know M t ∈ xFrameList Γ :=
  List.mem_filter.mpr ⟨h, rfl⟩

/-- **A cut of the frame list is a cut of the system**: an item of the frame list splits the system
at a frame item with the two halves' frame lists the two sides. -/
theorem exists_cut_of_frameList_eq {it : XItem S α ι} (hit : it.isFrame = true) :
    ∀ {Δ A B : XSystem S α ι}, xFrameList Δ = A ++ it :: B →
      ∃ Λ₁ Λ₂ : XSystem S α ι, Δ = Λ₁ ++ it :: Λ₂ ∧ xFrameList Λ₁ = A ∧ xFrameList Λ₂ = B
  | [], _, _, h => by simp [xFrameList] at h
  | jt :: Δ, A, B, h => by
    by_cases hs : jt.isFrame = true
    · rw [xFrameList_cons_frame hs] at h
      cases A with
      | nil =>
        rw [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        exact ⟨[], Δ, rfl, rfl, h⟩
      | cons a A =>
        rw [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨Λ₁, Λ₂, rfl, h₁, h₂⟩ := exists_cut_of_frameList_eq hit h
        exact ⟨jt :: Λ₁, Λ₂, rfl, by rw [xFrameList_cons_frame hs, h₁], h₂⟩
    · rw [Bool.not_eq_true] at hs
      rw [xFrameList_cons_not_frame hs] at h
      obtain ⟨Λ₁, Λ₂, rfl, h₁, h₂⟩ := exists_cut_of_frameList_eq hit h
      exact ⟨jt :: Λ₁, Λ₂, rfl, by rw [xFrameList_cons_not_frame hs, h₁], h₂⟩

/-- **And a frame item is pinned by its position in the frame list**: two cuts of one system at
frame items with as many frame items before them are the same cut. -/
theorem cut_unique_frame {it it' : XItem S α ι} (hit : it.isFrame = true)
    (hit' : it'.isFrame = true) :
    ∀ {Λ₁ Λ₂ Λ₁' Λ₂' : XSystem S α ι}, Λ₁ ++ it :: Λ₂ = Λ₁' ++ it' :: Λ₂' →
      (xFrameList Λ₁).length = (xFrameList Λ₁').length → Λ₁ = Λ₁' ∧ it = it' ∧ Λ₂ = Λ₂'
  | [], _, [], _, h, _ => by
    rw [List.nil_append, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], _, _ :: Λ₁', _, h, hlen => by
    rw [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [xFrameList_cons_frame hit] at hlen
    simp [xFrameList] at hlen
  | _ :: Λ₁, _, [], _, h, hlen => by
    rw [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    rw [xFrameList_cons_frame hit'] at hlen
    simp [xFrameList] at hlen
  | a :: Λ₁, Λ₂, b :: Λ₁', Λ₂', h, hlen => by
    rw [List.cons_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hlen' : (xFrameList Λ₁).length = (xFrameList Λ₁').length := by
      by_cases hs : a.isFrame = true
      · rw [xFrameList_cons_frame hs, xFrameList_cons_frame hs, List.length_cons,
          List.length_cons] at hlen
        omega
      · rw [Bool.not_eq_true] at hs
        rwa [xFrameList_cons_not_frame hs, xFrameList_cons_not_frame hs] at hlen
    obtain ⟨rfl, h₂, rfl⟩ := cut_unique_frame hit hit' h hlen'
    exact ⟨rfl, h₂, rfl⟩

/-- **And a non-slack item is pinned by its position in the non-slack list**: two cuts of one
system at non-slack items with as many non-slack items before them are the same cut. -/
theorem cut_unique {it it' : XItem S α ι} (hit : it.isSlack = false)
    (hit' : it'.isSlack = false) :
    ∀ {Λ₁ Λ₂ Λ₁' Λ₂' : XSystem S α ι}, Λ₁ ++ it :: Λ₂ = Λ₁' ++ it' :: Λ₂' →
      (xDropSlack Λ₁).length = (xDropSlack Λ₁').length → Λ₁ = Λ₁' ∧ it = it' ∧ Λ₂ = Λ₂'
  | [], _, [], _, h, _ => by
    rw [List.nil_append, List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | [], _, _ :: Λ₁', _, h, hlen => by
    rw [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [xDropSlack, hit] at hlen
  | _ :: Λ₁, _, [], _, h, hlen => by
    rw [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [xDropSlack, hit'] at hlen
  | a :: Λ₁, Λ₂, b :: Λ₁', Λ₂', h, hlen => by
    rw [List.cons_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hlen' : (xDropSlack Λ₁).length = (xDropSlack Λ₁').length := by
      by_cases hs : a.isSlack = true
      · rwa [xDropSlack_cons_slack hs, xDropSlack_cons_slack hs] at hlen
      · rw [Bool.not_eq_true] at hs
        rw [xDropSlack_cons_not_slack hs, xDropSlack_cons_not_slack hs, List.length_cons,
          List.length_cons] at hlen
        omega
    obtain ⟨rfl, h₂, rfl⟩ := cut_unique hit hit' h hlen'
    exact ⟨rfl, h₂, rfl⟩

end Slack

/-! ## The terms of a system

`st(Σ)`, the thesis' first-order subterms of `Φ` and `𝒞`. It sits here, upstream of the rules,
because `Narrowing`'s own premise reads it: the rule fires at a term
`t₀ ∈ st¹(Φ,𝒞) − st(𝒩) − 𝒳` (procedure.tex:1230–1236), and the first of those three conditions is
a condition on the *system*, not on the step's data.

Read at one index, as everything in this development is: a term of the system is a subterm of one of
the components of the values the system carries.
-/

section St

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- A first-order term with its sort. -/
abbrev STerm (S : Signature) (α : S.Srt → Type) : Type := (τ : S.Srt) × Term S α τ

/-- The first-order terms an item puts at the top of an environment rule or a constraint. -/
def XItem.measVals : XItem S α ι → List ((τ : S.Srt) × Val S α ι τ)
  | .ded (τ := τ) _ t => [⟨τ, t⟩]
  | .know (τ := τ) _ t => [⟨τ, t⟩]
  | .eq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | .neq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | _ => []

/-- **The thesis' `st¹(Φ, 𝒞)`, at the index the values are read at** — the nodes of the frame's and
the constraints' own terms, which is the set `Narr(Σ)` is carved out of
(procedure.tex:6073) and the one §4.5's first and fourth components are read over.

It is **not** the thesis' `st(Σ)`, whose representation (procedure.tex:5939–5963) gives a vertex of
`Σ¹` to every term of `𝒩` and to every value of `σ` as well; `xStSys` is that whole dag and `xStSol`
its records' part, and §4.6 is where the difference between the two is read. -/
def xSt (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  ⋃ q ∈ Γ.flatMap XItem.measVals, Term.subterms (q.2 i)

/-- **Every value an item carries**, the records of `σ` and the normality conditions included — the
values the thesis' representation of a system gives a vertex of `Σ¹` to (procedure.tex:5939–5963).
`measVals` is the half of it that `Narr(Σ)` and `Nmatch(Σ)` are read over. -/
def XItem.sysVals : XItem S α ι → List ((τ : S.Srt) × Val S α ι τ)
  | .ded (τ := τ) _ t => [⟨τ, t⟩]
  | .know (τ := τ) _ t => [⟨τ, t⟩]
  | .eq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | .neq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | .norm (τ := τ) t => [⟨τ, t⟩]
  | .solFo (τ := τ) _ t => [⟨τ, t⟩]
  | _ => []

/-- **The thesis' `st(Σ)` and its size `|Σ|¹_st`**, at the index the values are read at: the nodes
of every value the system carries. This is what `lem:term_princ`'s second and third conclusions and
`prop:terminaison`'s second clause are stated at, and what §4.6 reads its witness off — `λ` on
`var¹(Σ₀)` being the records. -/
def xStSys (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  ⋃ q ∈ Γ.flatMap XItem.sysVals, Term.subterms (q.2 i)

/-- **The narrow reading is part of the wide one.** -/
theorem measVals_subset_sysVals (it : XItem S α ι) :
    ∀ q ∈ XItem.measVals it, q ∈ XItem.sysVals it := by
  cases it <;> simp [XItem.measVals, XItem.sysVals]

/-- A value of the system is one of its terms. -/
theorem mem_xSt_of_mem_measVals {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ)
    {q : (τ : S.Srt) × Val S α ι τ} (hq : q ∈ XItem.measVals it) (i : ι) :
    (⟨q.1, q.2 i⟩ : STerm S α) ∈ xSt Γ i :=
  Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) (Term.self_mem_subterms _)

end St

end Procedure
