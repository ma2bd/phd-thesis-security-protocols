import Specification.Constraints

/-!
# Extended constraint systems (§4.1.1)

Chapter 4 solves the systems chapter 3 produced, by transforming *extended* constraint systems
`Σ = Φ; Ψ; 𝒞; 𝒩; σ` (Definition 4.1): environment rules `M ⊩ t` saying the attacker knows `t`
by the recipe `M`, second-order equations `∀β. M ≐ N`, chapter 3's constraints, terms required to
be `R`-normal, and the substitution collecting the resolved variables.

## The encoding

The thesis attaches an *arity* to every second-order variable `X`, and its conditions are
`maxpar(M), maxar(M) ≤ ar(X)`. Chapter 3 avoids arities by *position*: a system is the
chronological list of its items, the arity of a second-order variable is the number of `pub`
items before it, and the discipline is enforced by asking the recipe to be a public term over the
parameters of the **prefix** (`Specification.Recipe`). This file keeps that, and extends the item
type with one constructor per remaining component of Definition 4.1:

* `pub w t` and the rest are chapter 3's items, with `ded X t` generalised: the thesis'
  constraints are `X ⊩ t` for an arbitrary `t`, and only *pre-resolved* systems have a variable
  on the right — so the second-order variable gets its own name `X`, where chapter 3 could
  identify it with the first-order variable it deduced;
* `know M t` is a *derived* environment rule (the ones the rules of §4.1.2 add to `Φ`): it
  publishes no parameter, so it does not shift any arity;
* `eqn Zs M N` is `∀Zs. M ≐ N`, the bound variables taking their arity from the item's position —
  legitimate because in every rule of §4.1.2 all the fresh variables of one application share one
  arity;
* `norm t` is `t ∈ 𝒩`;
* `solFo x t` and `solSo X M` are the two halves of `σ`, which Definition 4.1 keeps apart as well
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
variable and parameter — exactly chapter 3's `θ` and `ρ = fo θ Γ`. Definition 4.4 then reads item
by item (`XItemOk`), along the prefixes of the system (`XRuns`), and the weak solutions of
Definition 4.6 are the same conditions with `=_E` in place of `=` and the normalisation conditions
dropped, which is the `weak` flag below.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Items -/

/-- One line of an extended constraint system (Definition 4.1), in chronological order. -/
inductive XItem (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- `wₖ ⊩ t`: the frame publishes `t` under the parameter `w`. -/
    pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `X ⊩ t`: the attacker must build `t`, by a recipe of arity the number of `pub` items
    before this one. -/
    ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `u =ᴱ? v`. -/
    eq {τ : S.Srt} (u v : Val S α ι τ) : XItem S α ι
  | /-- `u ≠ᴱ? v`. -/
    neq {τ : S.Srt} (u v : Val S α ι τ) : XItem S α ι
  | /-- `M ⊩ t`: a derived environment rule. It publishes no parameter. -/
    know {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : XItem S α ι
  | /-- `∀Zs. M ≐ N`: an equation between second-order terms, the bound variables having the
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
  | .pub (τ := τ) w _ => some ⟨τ, w⟩
  | _ => none

/-- The second-order variable an item introduces, if any. -/
def dedVar : XItem S α ι → Option (Sigma α)
  | .ded (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

/-- The variable an item binds: a parameter, a second-order variable, or a resolved variable.
Well-formed systems bind each variable once. -/
def bound : XItem S α ι → Option (Sigma α)
  | .pub (τ := τ) w _ => some ⟨τ, w⟩
  | .ded (τ := τ) X _ => some ⟨τ, X⟩
  | .solFo (τ := τ) x _ => some ⟨τ, x⟩
  | .solSo (τ := τ) X _ => some ⟨τ, X⟩
  | _ => none

section Vars

variable [DecidableEq (Sigma α)]

/-- The first-order variables an item asks a recipe for: the right-hand side of a constraint.
For chapter 3's items, where a constraint is `X ⊩ x`, this is `csDed`. -/
def covered : XItem S α ι → Set (Sigma α)
  | .ded _ t => Val.vars t
  | _ => ∅

/-- The first-order variables of an item's *environment rule*, if it is one. The stratification
invariant of §4.3 constrains exactly these. -/
def ruleVars : XItem S α ι → Set (Sigma α)
  | .pub _ t => Val.vars t
  | .know _ t => Val.vars t
  | _ => ∅

/-- The first-order variables an item's values mention. -/
def valVars : XItem S α ι → Set (Sigma α)
  | .pub _ t => Val.vars t
  | .ded _ t => Val.vars t
  | .eq u v => Val.vars u ∪ Val.vars v
  | .neq u v => Val.vars u ∪ Val.vars v
  | .know _ t => Val.vars t
  | .eqn _ _ _ => ∅
  | .norm t => Val.vars t
  | .solFo _ t => Val.vars t
  | .solSo _ _ => ∅

end Vars

end XItem

/-! ## What a system offers -/

/-- `param(Σ)`: the parameters the frame publishes. -/
def xPars (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.par}

/-- The second-order variables the constraints introduce. -/
def xDed (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.dedVar}

/-- The variables the system binds. -/
def xBound (Γ : XSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map XItem.bound}

/-- The first-order variables the constraints ask a recipe for. -/
def xCovered [DecidableEq (Sigma α)] (Γ : XSystem S α ι) : Set (Sigma α) :=
  ⋃ it ∈ Γ, XItem.covered it

@[simp] theorem xPars_append (Γ Δ : XSystem S α ι) : xPars (Γ ++ Δ) = xPars Γ ∪ xPars Δ := by
  ext p; simp [xPars, List.mem_append]

@[simp] theorem xDed_append (Γ Δ : XSystem S α ι) : xDed (Γ ++ Δ) = xDed Γ ∪ xDed Δ := by
  ext p; simp [xDed, List.mem_append]

@[simp] theorem xBound_append (Γ Δ : XSystem S α ι) : xBound (Γ ++ Δ) = xBound Γ ∪ xBound Δ := by
  ext p; simp [xBound, List.mem_append]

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

`M ⊩_{Φ,𝒞} t` of §4.1.1: a public context over the environment rules of `Φ` and the constraints
of `𝒞`. Rather than quantify over contexts, this is the closure of the facts the system offers
under public symbols, as chapter 3 does for `Deducible`. -/

/-- A fact: the recipe `M` computes the value `t`. -/
abbrev XFact (S : Signature) (α : S.Srt → Type) (ι : Type) : Type :=
  (τ : S.Srt) × Term S α τ × Val S α ι τ

section Ded

/-- The facts the items of a system offer, under an assignment: a frame rule offers its
parameter, a derived rule its recipe, a constraint its second-order variable. -/
def XItem.fact (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    XItem S α ι → Option (XFact S α ι)
  | .pub (τ := τ) w t => some ⟨τ, .var w, Val.isubst lv t⟩
  | .know (τ := τ) M t => some ⟨τ, M.subst rc, Val.isubst lv t⟩
  | .ded (τ := τ) X t => some ⟨τ, rc τ X, Val.isubst lv t⟩
  | _ => none

/-- `Φλ, 𝒞λ` as a set of facts. -/
def xFacts (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) :
    Set (XFact S α ι) := {F | some F ∈ Γ.map (XItem.fact rc lv)}

theorem xFacts_mono (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {Γ Δ : XSystem S α ι} (h : Γ ⊆ Δ) : xFacts rc lv Γ ⊆ xFacts rc lv Δ := by
  intro F hF
  obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
  exact List.mem_map.mpr ⟨it, h hit, hfact⟩

variable [Kinds S]

/-- `M ⊩_F t`: the recipe `M` computes the value `t` out of the facts `F`. -/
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

end Ded

/-! ## Solutions -/

section Sol

variable [Kinds S] [DecidableEq (Sigma α)]

/-- What an item of a system asks of an assignment: Definition 4.4 for `weak = false`, and
Definition 4.6's weak solutions for `weak = true`, which ask `⊩^E` instead of `⊩`, weaken the
extension of `σ` to `=_E`, and drop the normalisation conditions. `Γ` is the whole system —
`Φ` and `𝒞` are sets, so a recipe may use any of their facts — and `pre` the prefix before the
item, which is what fixes the arity of its second-order variable. -/
def XItemOk (E R : Rules S α) (weak : Bool) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ pre : XSystem S α ι) : XItem S α ι → Prop
  | .pub w t => lv _ w = Val.isubst lv t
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

/-- `θ, λ ⊨ Σ` (Definition 4.4) and `θ, λ ⊨♯ Σ` (Definition 4.6): the pair `(rc, lv)` satisfies
every item of the system, each read in its own prefix. The remaining condition of Definition 4.4,
relating `θ` to `λ` on `𝒴` through `≐_Ψ`, comes with the equations. -/
def XSatBy (E R : Rules S α) (weak : Bool) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) : Prop :=
  XRunsFrom E R weak rc lv Γ [] Γ

/-- A system is satisfiable when some assignment satisfies it. -/
def XSatisfiable (E R : Rules S α) (Γ : XSystem S α ι) : Prop :=
  ∃ rc lv, XSatBy E R false rc lv Γ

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

/-- The substitution `ρ` then `rc`. -/
def compSo (ρ rc : Subst S α α) : Subst S α α := fun τ x => (ρ τ x).subst rc

/-- The one-point substitution `{x ↦ M}`. -/
noncomputable def oneSubst [DecidableEq (Sigma α)] {τ₀ : S.Srt} (x : α τ₀) (M : Term S α τ₀) :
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
  | .pub w t => .pub w (Val.isubst (diag μ) t)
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

/-- Evaluating a substituted value is evaluating under the composed assignment. -/
theorem isubst_diag (μ : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (t : Val S α ι τ) : Val.isubst lv (Val.isubst (diag μ) t) = Val.isubst (compFo μ lv) t := by
  funext i
  simp only [Val.isubst, diag, compFo, dsubst, Term.subst_subst]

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

@[simp] theorem xPars_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    xPars [XItem.pub w t] = {(⟨τ, w⟩ : Sigma α)} := by ext p; simp [xPars, XItem.par]

@[simp] theorem xPars_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    xPars [XItem.ded X t] = ∅ := by ext p; simp [xPars, XItem.par]

@[simp] theorem xPars_solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    xPars ([XItem.solSo X M] : XSystem S α ι) = ∅ := by ext p; simp [xPars, XItem.par]

@[simp] theorem xDed_ded {τ : S.Srt} (X : α τ) (t : Val S α ι τ) :
    xDed [XItem.ded X t] = {(⟨τ, X⟩ : Sigma α)} := by ext p; simp [xDed, XItem.dedVar]

@[simp] theorem xDed_solSo {τ : S.Srt} (X : α τ) (M : Term S α τ) :
    xDed ([XItem.solSo X M] : XSystem S α ι) = ∅ := by ext p; simp [xDed, XItem.dedVar]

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

/-! ## Three rules of Table 4.1

The rules that act on the deduction constraints, in the positional encoding: a resolved
second-order variable keeps its item — and so its arity — as a `solSo` record, and the fresh
variables of Imitate are inserted at that same position, which is what "of the same arity" means
here. `Fail` is the `none` case of the relation. The first-order records that `σ` accumulates for
Project's unifier are left out of this prototype, as is the priority strategy. -/

section Rules

variable [Kinds S] [DecidableEq (Sigma α)]

/-- `(M ⊩ t) ∈ Φ`: an environment rule of the system, from the frame or derived. -/
def XRule (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ) : Prop :=
  (∃ w : α τ, M = .var w ∧ XItem.pub w t ∈ Γ) ∨ XItem.know M t ∈ Γ

/-- Three of the pre-resolution rules of Table 4.1. -/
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
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) :
      XStep (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂)))
  | /-- **Project**: an environment rule meets the constraint, its recipe being legal at the
    constraint's position — the thesis' `maxpar(M), maxar(M) ≤ ar(X)` — and `μ` unifying the two
    terms. -/
    project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t v : Val S α ι τ} {M : Term S α τ}
      {μ : Subst S α α} (hrule : XRule (Γ₁ ++ XItem.ded X v :: Γ₂) M t)
      (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
      (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) v) :
      XStep (Γ₁ ++ XItem.ded X v :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))))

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
  -- the facts only grow: the record offers none, the constraint offers one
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
  · -- `X₂ ⊩ t` holds, by the very recipe `X₁` uses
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

end Sound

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
  | nil : XSysWF []
  | snoc {Γ : XSystem S α ι} {it : XItem S α ι} (h : XSysWF Γ)
      (hb : ∀ p, XItem.bound it = some p → p ∉ xBound Γ)
      (hv : XItem.ruleVars it ⊆ xCovered Γ)
      (hr : XItem.RecipesOk Γ it) : XSysWF (Γ ++ [it])

theorem XSysWF.snoc_inv {Γ : XSystem S α ι} {it : XItem S α ι} (h : XSysWF (Γ ++ [it])) :
    XSysWF Γ ∧ (∀ p, XItem.bound it = some p → p ∉ xBound Γ) ∧
      XItem.ruleVars it ⊆ xCovered Γ ∧ XItem.RecipesOk Γ it := by
  generalize hΔ : Γ ++ [it] = Δ at h
  cases h with
  | nil => simp at hΔ
  | @snoc Δ it' h hb hv hr =>
    obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
    rw [List.cons.injEq] at hit
    obtain ⟨rfl, -⟩ := hit
    exact ⟨h, hb, hv, hr⟩

end WF

/-! ## Chapter 3's systems are extended systems

An intruder constraint system is an extended one with no derived rule, no equation, no
normalisation constraint and an empty `σ` — and its regularity condition (`SysWF`) is exactly the
stratification condition `XSysWF`, which is the point of the encoding. -/

section OfCSystem

/-- Chapter 3's items as extended ones. A constraint `X ⊩ x` keeps chapter 3's reading, where the
second-order variable is named by the variable it deduces. -/
def ofItem : Item S α ι → XItem S α ι
  | .pub w t => .pub w t
  | .ded x => .ded x (fun _ => .var x)
  | .eq u v => .eq u v
  | .neq u v => .neq u v

/-- An intruder constraint system as an extended one. -/
def ofCSystem (Γ : CSystem S α ι) : XSystem S α ι := Γ.map ofItem

@[simp] theorem XItem.par_ofItem (it : Item S α ι) : (ofItem it).par = it.par := by
  cases it <;> rfl

@[simp] theorem XItem.bound_ofItem (it : Item S α ι) : (ofItem it).bound = it.bound := by
  cases it <;> rfl

@[simp] theorem xPars_ofCSystem (Γ : CSystem S α ι) : xPars (ofCSystem Γ) = csPars Γ := by
  ext p
  simp only [xPars, csPars, ofCSystem, List.map_map, Function.comp_def, XItem.par_ofItem]

@[simp] theorem xBound_ofCSystem (Γ : CSystem S α ι) : xBound (ofCSystem Γ) = csBound Γ := by
  ext p
  simp only [xBound, csBound, ofCSystem, List.map_map, Function.comp_def, XItem.bound_ofItem]

section Covered

variable [DecidableEq (Sigma α)] [Nonempty ι]

/-- The variables a chapter 3 constraint covers are the one it asks a recipe for. -/
theorem mem_covered_ofItem {it : Item S α ι} {p : Sigma α} :
    p ∈ (ofItem it).covered ↔ it.dedVar = some p := by
  cases it with
  | ded x =>
    simp only [ofItem, XItem.covered, Val.vars, Item.dedVar, Set.mem_iUnion, Term.varFinset_var,
      Finset.coe_singleton, Set.mem_singleton_iff, exists_const, Option.some.injEq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  | _ => simp [ofItem, XItem.covered, Item.dedVar]

@[simp] theorem xCovered_ofCSystem (Γ : CSystem S α ι) : xCovered (ofCSystem Γ) = csDed Γ := by
  ext p
  constructor
  · intro hp
    obtain ⟨it, hit, hcov⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨it', hit', rfl⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨it', hit', mem_covered_ofItem.mp hcov⟩
  · intro hp
    obtain ⟨it, hit, hdv⟩ := List.mem_map.mp hp
    exact Set.mem_iUnion₂.mpr
      ⟨ofItem it, List.mem_map.mpr ⟨it, hit, rfl⟩, mem_covered_ofItem.mpr hdv⟩

end Covered

section WF

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **Chapter 3's regularity is chapter 4's stratification.** -/
theorem xSysWF_ofCSystem {Γ : CSystem S α ι} (h : SysWF Γ) : XSysWF (ofCSystem Γ) := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Δ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    have hmap : ofCSystem (Δ ++ [it]) = ofCSystem Δ ++ [ofItem it] := by simp [ofCSystem]
    rw [hmap]
    refine .snoc (ih hwf) (fun p hp => ?_) ?_ ?_
    · rw [XItem.bound_ofItem] at hp
      rw [xBound_ofCSystem]
      exact hb p hp
    · rw [xCovered_ofCSystem]
      refine subset_trans ?_ hv
      cases it <;> simp [ofItem, XItem.ruleVars, Item.varSet]
    · cases it <;> trivial

end WF

end OfCSystem

end Procedure
