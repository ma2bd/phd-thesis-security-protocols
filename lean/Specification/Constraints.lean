import Preliminaires.Degenerate
import Specification.Contexts
import Specification.Open

/-!
# Intruder constraint systems (§3.4.1)

The symbolic semantics of §3.4 replaces the attacker's messages by variables and records, as a
*constraint system*, what the run demands of them. This file defines those systems, their solutions,
and the four relations §3.4.1 puts on them: satisfiability, universality, equivalence and
S-equivalence (`def:sci` and `def:sat`, `prop:rel_sat_equiv`).

## The encoding

The thesis writes a system as a pair `Σ = Φ; 𝒞` where `Φ = {w₁ ▷ t₁, …, wₙ ▷ tₙ}` is the
sequence of messages the attacker has seen and `𝒞` a *set* of constraints `X ▷? x`,
`s =ᴱ? s'`, `s ≠ᴱ? s'`, subject to two regularity conditions: every first-order variable is
bound by exactly one `X ▷? x`, every `X` is used once, and the variables of `t_k` are bound by
variables of arity `< k`. Those conditions say that the system is *stratified*: it is the
chronological record of a run.

So a system is taken here to be the list of its items, in the order the run produced them:

* `Item.pub w t` is `w ▷ t`, the parameter `w` naming the published message `t`;
* `Item.ded x` is `X ▷? x` — the second-order variable `X` is not named, since regularity
  makes it determined by `x`, and its arity is not stored either, being the number of `pub`
  items before it;
* `Item.eq u v` and `Item.neq u v` are `u =ᴱ? v` and `u ≠ᴱ? v`.

Both the parameters `wₖ` and the first-order variables `x` are variables of `α`: nothing in
this chapter needs `=_E` on a term containing a parameter, a recipe being applied to the frame
before any comparison, so the thesis' separate set `𝒲` of free constants would buy nothing.
Keeping parameters in `α` means a *recipe* — the thesis' closed second-order term — is a
public term over the parameters published so far (`Recipe`), and applying one to the frame is
the `dsubst` of §3.3, so that `Deducible` and recipes are already related
(`deducible_dsubst`, `exists_dsubst_of_deducible`).

## Solutions

`Runs E θ Γ ρ` says that `ρ` is the first-order solution `λ` associated with the second-order
solution `θ`, *and* that the constraints hold along the way: the items are processed in order,
each `pub` and `ded` extending `ρ`, each `eq`/`neq` checking its constraint. The regularity
conditions make `λ` unique (`Runs.unique`), which is why the thesis can speak of *the*
first-order solution associated with `θ`. `Sol E Γ θ` is then `∃ ρ, Runs E θ Γ ρ`.

Solutions are total substitutions, as everywhere in this development, and `Sol` reads only
their values on the `ded` variables of the system; two systems with the same structure — the
same items up to the values they carry, which is the only case the thesis compares — therefore
have their solutions in the same type, and `Equiv` can be a plain `↔`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Systems -/

/-- One line of an intruder constraint system (`def:sci`), in chronological order. -/
inductive Item (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- `wₖ ▷ t`: the message `t` is published, and named by the parameter `w`. -/
    pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) : Item S α ι
  | /-- `X ▷? x`: the attacker builds `x` out of the messages published so far. -/
    ded {τ : S.Srt} (x : α τ) : Item S α ι
  | /-- `u =ᴱ? v`. -/
    eq {τ : S.Srt} (u v : Val S α ι τ) : Item S α ι
  | /-- `u ≠ᴱ? v`. -/
    neq {τ : S.Srt} (u v : Val S α ι τ) : Item S α ι

/-- An intruder constraint system `Σ = Φ; 𝒞`: its items, in the order the run produced them. -/
abbrev CSystem (S : Signature) (α : S.Srt → Type) (ι : Type) : Type := List (Item S α ι)

namespace Item

/-- Reindexing an item, value by value. -/
def map (f : ι' → ι) : Item S α ι → Item S α ι'
  | .pub w t => .pub w (t.map f)
  | .ded x => .ded x
  | .eq u v => .eq (u.map f) (v.map f)
  | .neq u v => .neq (u.map f) (v.map f)

/-- The variable an item binds, if any: the parameter of a `pub`, the variable of a `ded`. -/
def bound : Item S α ι → Option (Sigma α)
  | .pub (τ := τ) w _ => some ⟨τ, w⟩
  | .ded (τ := τ) x => some ⟨τ, x⟩
  | .eq _ _ => none
  | .neq _ _ => none

/-- The parameter an item publishes, if any. -/
def par : Item S α ι → Option (Sigma α)
  | .pub (τ := τ) w _ => some ⟨τ, w⟩
  | _ => none

/-- The variable an item asks a recipe for, if any. -/
def dedVar : Item S α ι → Option (Sigma α)
  | .ded (τ := τ) x => some ⟨τ, x⟩
  | _ => none

/-- The variables the values of an item mention. -/
def varSet [DecidableEq (Sigma α)] : Item S α ι → Set (Sigma α)
  | .pub _ t => Val.vars t
  | .ded _ => ∅
  | .eq u v => Val.vars u ∪ Val.vars v
  | .neq u v => Val.vars u ∪ Val.vars v

end Item

/-- Reindexing a system. -/
def csMap (f : ι' → ι) (Γ : CSystem S α ι) : CSystem S α ι' := Γ.map (Item.map f)

/-- The first projection of a double system. -/
abbrev csFst (Γ : CSystem S α Bool) : CSystem S α Unit := csMap (fun _ => true) Γ

/-- The second projection of a double system. -/
abbrev csSnd (Γ : CSystem S α Bool) : CSystem S α Unit := csMap (fun _ => false) Γ

/-- `param(Σ)`: the parameters the system publishes. -/
def csPars (Γ : CSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map Item.par}

/-- The variables the system binds, by a `pub` or by a `ded`. -/
def csBound (Γ : CSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map Item.bound}

/-- `var²(Σ)`, through the first-order variables that name its second-order variables: the
variables a solution has to give a recipe for. -/
def csDed (Γ : CSystem S α ι) : Set (Sigma α) := {p | some p ∈ Γ.map Item.dedVar}

/-- **And membership in it is decidable**, which is what lets the reading of an extended assignment
(`csRead`) be computed rather than merely defined. -/
instance decidableMemCsPars [DecidableEq (Sigma α)] (p : Sigma α) (Γ : CSystem S α ι) :
    Decidable (p ∈ csPars Γ) :=
  decidable_of_iff (some p ∈ Γ.map Item.par) Iff.rfl

@[simp] theorem csPars_append (Γ Δ : CSystem S α ι) :
    csPars (Γ ++ Δ) = csPars Γ ∪ csPars Δ := by
  ext p; simp [csPars, List.mem_append]

@[simp] theorem csBound_append (Γ Δ : CSystem S α ι) :
    csBound (Γ ++ Δ) = csBound Γ ∪ csBound Δ := by
  ext p; simp [csBound, List.mem_append]

@[simp] theorem csDed_append (Γ Δ : CSystem S α ι) :
    csDed (Γ ++ Δ) = csDed Γ ∪ csDed Δ := by
  ext p; simp [csDed, List.mem_append]

@[simp] theorem csDed_ded {τ : S.Srt} (x : α τ) :
    csDed ([.ded x] : CSystem S α ι) = {⟨τ, x⟩} := by
  ext p; simp [csDed, Item.dedVar]

/-- The variables the values of the system mention. -/
def csVarSet [DecidableEq (Sigma α)] (Γ : CSystem S α ι) : Set (Sigma α) :=
  ⋃ it ∈ Γ, Item.varSet it

@[simp] theorem csPars_nil : csPars ([] : CSystem S α ι) = ∅ := by
  ext p; simp [csPars]

@[simp] theorem csPars_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    csPars [Item.pub w t] = {(⟨τ, w⟩ : Sigma α)} := by
  ext p; simp [csPars, Item.par]

@[simp] theorem csPars_ded {τ : S.Srt} (x : α τ) :
    csPars ([.ded x] : CSystem S α ι) = ∅ := by
  ext p; simp [csPars, Item.par]

@[simp] theorem csPars_eq {τ : S.Srt} (u v : Val S α ι τ) :
    csPars [Item.eq u v] = ∅ := by
  ext p; simp [csPars, Item.par]

@[simp] theorem csPars_neq {τ : S.Srt} (u v : Val S α ι τ) :
    csPars [Item.neq u v] = ∅ := by
  ext p; simp [csPars, Item.par]

@[simp] theorem csBound_nil : csBound ([] : CSystem S α ι) = ∅ := by
  ext p; simp [csBound]

@[simp] theorem csBound_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    csBound [Item.pub w t] = {(⟨τ, w⟩ : Sigma α)} := by
  ext p; simp [csBound, Item.bound]

@[simp] theorem csBound_ded {τ : S.Srt} (x : α τ) :
    csBound ([.ded x] : CSystem S α ι) = {(⟨τ, x⟩ : Sigma α)} := by
  ext p; simp [csBound, Item.bound]

@[simp] theorem csBound_eq {τ : S.Srt} (u v : Val S α ι τ) :
    csBound [Item.eq u v] = ∅ := by
  ext p; simp [csBound, Item.bound]

@[simp] theorem csBound_neq {τ : S.Srt} (u v : Val S α ι τ) :
    csBound [Item.neq u v] = ∅ := by
  ext p; simp [csBound, Item.bound]

@[simp] theorem csDed_nil : csDed ([] : CSystem S α ι) = ∅ := by
  ext p; simp [csDed]

@[simp] theorem csDed_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    csDed [Item.pub w t] = ∅ := by
  ext p; simp [csDed, Item.dedVar]

@[simp] theorem csDed_eq {τ : S.Srt} (u v : Val S α ι τ) :
    csDed [Item.eq u v] = ∅ := by
  ext p; simp [csDed, Item.dedVar]

@[simp] theorem csDed_neq {τ : S.Srt} (u v : Val S α ι τ) :
    csDed [Item.neq u v] = ∅ := by
  ext p; simp [csDed, Item.dedVar]

/-- A `ded` item binds only its own variable. -/
theorem not_mem_csPars_of_not_mem_csBound {Γ : CSystem S α ι} {p : Sigma α}
    (h : p ∉ csBound Γ) : p ∉ csPars Γ := fun hp => h (by
  obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [Item.par, Item.bound]⟩)

/-! ## Recipes -/

section Recipe

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A *recipe* over `Γ`: the thesis' closed second-order term of arity `|Φ|`, that is, a
public term over the parameters `Γ` has published. Applying it to the frame is `dsubst`. -/
def Recipe (Γ : CSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  PubTerm M ∧ ↑M.varFinset ⊆ csPars Γ

theorem Recipe.mono {Γ Γ' : CSystem S α ι} (h : csPars Γ ⊆ csPars Γ') {τ : S.Srt}
    {M : Term S α τ} (hM : Recipe Γ M) : Recipe Γ' M :=
  ⟨hM.1, hM.2.trans h⟩

end Recipe

/-! ## Instantiating values -/

/-- Applying a substitution with values to a value, component by component. This is the
`dsubst` of §3.3 for a value in place of a simple term. -/
def Val.isubst (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (t : Val S α ι τ) :
    Val S α ι τ :=
  fun i => (t i).subst fun υ y => ρ υ y i

@[simp] theorem Val.isubst_diag (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : Val.isubst ρ (fun _ => M) = dsubst ρ M := rfl

@[simp] theorem isubst_var (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (x : α τ) :
    Val.isubst ρ (fun _ => (Term.var x : Term S α τ)) = ρ τ x := rfl

/-- Updating a substitution at one variable. -/
def updSubst [DecidableEq (Sigma α)] (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {υ₀ : S.Srt} (x : α υ₀) (v : Val S α ι υ₀) : ∀ τ : S.Srt, α τ → Val S α ι τ :=
  fun υ w =>
    if h : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩ then
      cast (congrArg (Val S α ι) (congrArg Sigma.fst h).symm) v
    else ρ υ w

@[simp] theorem updSubst_self [DecidableEq (Sigma α)] (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {υ₀ : S.Srt} (x : α υ₀) (v : Val S α ι υ₀) : updSubst ρ x v υ₀ x = v := by
  simp [updSubst]

theorem updSubst_of_ne [DecidableEq (Sigma α)] (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {υ₀ υ : S.Srt} (x : α υ₀) (v : Val S α ι υ₀) (y : α υ)
    (h : (⟨υ, y⟩ : Sigma α) ≠ ⟨υ₀, x⟩) : updSubst ρ x v υ y = ρ υ y := by
  simp [updSubst, h]

/-! ## Solutions -/

section Runs

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- `Runs E θ Γ ρ`: running the system `Γ` with the second-order solution `θ` produces the
first-order solution `ρ` — the thesis' `λ` — and every constraint of `Γ` holds. The items are
processed in order, so the recipe `θ x` of a `ded x` is required to use only the parameters
published *before* `x`, which is the thesis' condition `ar(X) ≤ k`. -/
inductive Runs (E : Rules S α) (θ : Subst S α α) :
    CSystem S α ι → (∀ τ : S.Srt, α τ → Val S α ι τ) → Prop
  | /-- The empty system: `λ` is empty, i.e. the identity. -/
    nil : Runs E θ [] (dsubstVars S α ι)
  | /-- A published message: the parameter takes the value the message has by now. -/
    pub {Γ : CSystem S α ι} {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {w : α τ}
      {t : Val S α ι τ} (h : Runs E θ Γ ρ) :
      Runs E θ (Γ ++ [.pub w t]) (updSubst ρ w (Val.isubst ρ t))
  | /-- A deduction: `x` takes the value of the recipe `θ x` applied to the frame. -/
    ded {Γ : CSystem S α ι} {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {x : α τ}
      (h : Runs E θ Γ ρ) (hrec : Recipe Γ (θ τ x)) :
      Runs E θ (Γ ++ [.ded x]) (updSubst ρ x (dsubst ρ (θ τ x)))
  | /-- An equality constraint, which the values must satisfy. -/
    eq {Γ : CSystem S α ι} {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
      {u v : Val S α ι τ} (h : Runs E θ Γ ρ)
      (heq : Val.Eqv E (Val.isubst ρ u) (Val.isubst ρ v)) :
      Runs E θ (Γ ++ [.eq u v]) ρ
  | /-- A disequality constraint. -/
    neq {Γ : CSystem S α ι} {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
      {u v : Val S α ι τ} (h : Runs E θ Γ ρ)
      (hne : Val.Neqv E (Val.isubst ρ u) (Val.isubst ρ v)) :
      Runs E θ (Γ ++ [.neq u v]) ρ

/-- `θ ∈ sol(Σ)`: some first-order solution goes with `θ`. -/
def Sol (E : Rules S α) (Γ : CSystem S α ι) (θ : Subst S α α) : Prop :=
  ∃ ρ, Runs E θ Γ ρ

/-- `Σ` is satisfiable. -/
def Satisfiable (E : Rules S α) (Γ : CSystem S α ι) : Prop := ∃ θ, Sol E Γ θ

end Runs

/-! ## The first-order solution as a function

The regularity conditions make `λ` a function of `θ` and the system, which is what lets the
thesis speak of *the* first-order solution associated with `θ`. Computing it separately from
the constraints is what makes the projections easy: `fo` commutes with reindexing
(`fo_map`), so a double system and its two projections share one `λ`. -/

section Fo

variable [DecidableEq (Sigma α)]

/-- The first-order solution `λ` built from a starting one, item by item. -/
def foFrom (θ : Subst S α α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    CSystem S α ι → (∀ τ : S.Srt, α τ → Val S α ι τ)
  | [] => ρ
  | .pub w t :: rest => foFrom θ (updSubst ρ w (Val.isubst ρ t)) rest
  | .ded x :: rest => foFrom θ (updSubst ρ x (dsubst ρ (θ _ x))) rest
  | .eq _ _ :: rest => foFrom θ ρ rest
  | .neq _ _ :: rest => foFrom θ ρ rest

/-- `λ`: the first-order solution associated with `θ` in `Γ`. -/
def fo (θ : Subst S α α) (Γ : CSystem S α ι) :
    ∀ τ : S.Srt, α τ → Val S α ι τ :=
  foFrom θ (dsubstVars S α ι) Γ

theorem foFrom_append (θ : Subst S α α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ Δ : CSystem S α ι) : foFrom θ ρ (Γ ++ Δ) = foFrom θ (foFrom θ ρ Γ) Δ := by
  induction Γ generalizing ρ with
  | nil => rfl
  | cons it rest ih => cases it <;> simp only [List.cons_append, foFrom, ih]

@[simp] theorem fo_nil (θ : Subst S α α) : fo (ι := ι) θ [] = dsubstVars S α ι := rfl

@[simp] theorem fo_append_pub (θ : Subst S α α) (Γ : CSystem S α ι) {τ : S.Srt} (w : α τ)
    (t : Val S α ι τ) :
    fo θ (Γ ++ [.pub w t]) = updSubst (fo θ Γ) w (Val.isubst (fo θ Γ) t) := by
  simp [fo, foFrom_append, foFrom]

@[simp] theorem fo_append_ded (θ : Subst S α α) (Γ : CSystem S α ι) {τ : S.Srt} (x : α τ) :
    fo θ (Γ ++ [.ded x]) = updSubst (fo θ Γ) x (dsubst (fo θ Γ) (θ τ x)) := by
  simp [fo, foFrom_append, foFrom]

@[simp] theorem fo_append_eq (θ : Subst S α α) (Γ : CSystem S α ι) {τ : S.Srt}
    (u v : Val S α ι τ) : fo θ (Γ ++ [.eq u v]) = fo θ Γ := by
  simp [fo, foFrom_append, foFrom]

@[simp] theorem fo_append_neq (θ : Subst S α α) (Γ : CSystem S α ι) {τ : S.Srt}
    (u v : Val S α ι τ) : fo θ (Γ ++ [.neq u v]) = fo θ Γ := by
  simp [fo, foFrom_append, foFrom]

end Fo

section RunsFo

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- The first-order solution is the one `fo` computes. -/
theorem Runs.fo_eq {Γ : CSystem S α ι} {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : Runs E θ Γ ρ) : ρ = fo θ Γ := by
  induction h with
  | nil => rfl
  | @pub Γ ρ τ w t _ ih => rw [fo_append_pub, ih]
  | @ded Γ ρ τ x _ _ ih => rw [fo_append_ded, ih]
  | @eq Γ ρ τ u v _ _ ih => rw [fo_append_eq, ih]
  | @neq Γ ρ τ u v _ _ ih => rw [fo_append_neq, ih]

/-- Two first-order solutions associated with the same `θ` are equal. -/
theorem Runs.unique {Γ : CSystem S α ι} {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (h : Runs E θ Γ ρ) (h' : Runs E θ Γ ρ') : ρ = ρ' := h.fo_eq.trans h'.fo_eq.symm

theorem Sol_iff {Γ : CSystem S α ι} : Sol E Γ θ ↔ Runs E θ Γ (fo θ Γ) :=
  ⟨fun ⟨_, h⟩ => h.fo_eq ▸ h, fun h => ⟨_, h⟩⟩

end RunsFo

/-! ## One item at a time -/

section Snoc

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- What a system asks of `θ` at its last item, the previous ones being already run. -/
def ItemOk (E : Rules S α) (θ : Subst S α α) (Γ : CSystem S α ι) : Item S α ι → Prop
  | .pub _ _ => True
  | .ded (τ := τ) x => Recipe Γ (θ τ x)
  | .eq u v => Val.Eqv E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v)
  | .neq u v => Val.Neqv E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v)

/-- What an item asks depends on the system before it only through its parameters and its
first-order solution. -/
theorem ItemOk_congr {Γ Δ : CSystem S α ι} (hfo : fo θ Δ = fo θ Γ)
    (hpars : csPars Δ = csPars Γ) (it : Item S α ι) :
    ItemOk E θ Δ it ↔ ItemOk E θ Γ it := by
  cases it <;> simp [ItemOk, Recipe, hfo, hpars]

/-- A system is solved item by item: this is the induction the whole section runs on. -/
theorem Sol_snoc {Γ : CSystem S α ι} {it : Item S α ι} :
    Sol E (Γ ++ [it]) θ ↔ Sol E Γ θ ∧ ItemOk E θ Γ it := by
  constructor
  · rintro ⟨ρ, h⟩
    generalize hΔ : Γ ++ [it] = Δ at h
    cases h with
    | nil => simp at hΔ
    | @pub Δ ρ τ w t hr =>
      obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
      refine ⟨⟨_, hr⟩, ?_⟩
      rw [List.cons.injEq] at hit
      obtain ⟨rfl, -⟩ := hit
      trivial
    | @ded Δ ρ τ x hr hrec =>
      obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
      refine ⟨⟨_, hr⟩, ?_⟩
      rw [List.cons.injEq] at hit
      obtain ⟨rfl, -⟩ := hit
      exact hrec
    | @eq Δ ρ τ u v hr heq =>
      obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
      refine ⟨⟨_, hr⟩, ?_⟩
      rw [List.cons.injEq] at hit
      obtain ⟨rfl, -⟩ := hit
      rwa [hr.fo_eq] at heq
    | @neq Δ ρ τ u v hr hne =>
      obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
      refine ⟨⟨_, hr⟩, ?_⟩
      rw [List.cons.injEq] at hit
      obtain ⟨rfl, -⟩ := hit
      rwa [hr.fo_eq] at hne
  · rintro ⟨hΓ, hit⟩
    rw [Sol_iff] at hΓ
    cases it with
    | pub w t => exact ⟨_, hΓ.pub⟩
    | ded x => exact ⟨_, hΓ.ded hit⟩
    | eq u v => exact ⟨_, hΓ.eq hit⟩
    | neq u v => exact ⟨_, hΓ.neq hit⟩

@[simp] theorem Sol_nil : Sol E ([] : CSystem S α ι) θ := ⟨_, .nil⟩

end Snoc

/-! ## Monotonicity of the first-order solution -/

section Mono

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- Running further items does not change the value of a variable they do not bind. -/
theorem fo_append_of_not_mem {Γ Δ : CSystem S α ι} {τ : S.Srt} {x : α τ}
    (h : (⟨τ, x⟩ : Sigma α) ∉ csBound Δ) : fo θ (Γ ++ Δ) τ x = fo θ Γ τ x := by
  induction Δ using List.reverseRecOn with
  | nil => simp
  | append_singleton Δ it ih =>
    have hΔ : (⟨τ, x⟩ : Sigma α) ∉ csBound Δ := fun hc => h (by simp [hc])
    have hit : (⟨τ, x⟩ : Sigma α) ∉ csBound [it] := fun hc => h (by simp [hc])
    rw [← List.append_assoc]
    cases it with
    | pub w t =>
      rw [fo_append_pub, updSubst_of_ne _ _ _ _ (by simpa using hit), ih hΔ]
    | ded y => rw [fo_append_ded, updSubst_of_ne _ _ _ _ (by simpa using hit), ih hΔ]
    | eq u v => rw [fo_append_eq, ih hΔ]
    | neq u v => rw [fo_append_neq, ih hΔ]

/-- Substituting reads a term only at its variables. -/
theorem subst_congr_of_vars {β : S.Srt → Type} {σ σ' : Subst S α β} {τ : S.Srt}
    {t : Term S α τ}
    (h : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∈ t.varFinset → σ υ y = σ' υ y) :
    t.subst σ = t.subst σ' := by
  induction t with
  | var x => exact h _ x (by simp)
  | app f hf ts ih =>
    rw [Term.subst_app, Term.subst_app]
    refine congrArg _ (funext fun j => ih j fun υ y hy => h υ y ?_)
    simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, hy⟩

/-- Instantiating a value whose variables the further items do not bind. -/
theorem isubst_append_of_not_mem {Γ Δ : CSystem S α ι} {τ : S.Srt} {t : Val S α ι τ}
    (h : ∀ p ∈ Val.vars t, p ∉ csBound Δ) :
    Val.isubst (fo θ (Γ ++ Δ)) t = Val.isubst (fo θ Γ) t :=
  funext fun i => subst_congr_of_vars fun υ y hy =>
    congrFun (fo_append_of_not_mem (h ⟨υ, y⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hy⟩))) i

end Mono

/-! ## Well-formed systems

The regularity conditions of `def:sci` say that a system is the chronological record of a run: each
item binds a variable that is new, and mentions only variables bound before it by a `ded`. That is
what makes the first-order solution well defined, and what identifies the
instantiated frame with the attacker's knowledge (`frameKnows_eq_img`). -/

theorem csDed_subset_csBound (Γ : CSystem S α ι) : csDed Γ ⊆ csBound Γ := fun p hp => by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [Item.dedVar, Item.bound]⟩

theorem csPars_subset_csBound (Γ : CSystem S α ι) : csPars Γ ⊆ csBound Γ := fun p hp => by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [Item.par, Item.bound]⟩

theorem csBound_mono {Γ Δ : CSystem S α ι} : csBound Γ ⊆ csBound (Γ ++ Δ) := by
  simp only [csBound_append]; exact Set.subset_union_left

theorem csDed_mono {Γ Δ : CSystem S α ι} : csDed Γ ⊆ csDed (Γ ++ Δ) := by
  simp only [csDed_append]; exact Set.subset_union_left


section WF

variable [DecidableEq (Sigma α)]

/-- The regularity conditions of `def:sci`. -/
inductive SysWF : CSystem S α ι → Prop
  | /-- The empty system. -/
    nil : SysWF []
  | /-- One more item, binding a new variable and mentioning only earlier ones. -/
    snoc {Γ : CSystem S α ι} {it : Item S α ι} (h : SysWF Γ)
      (hb : ∀ p, Item.bound it = some p → p ∉ csBound Γ)
      (hv : Item.varSet it ⊆ csDed Γ) : SysWF (Γ ++ [it])

theorem SysWF.snoc_inv {Γ : CSystem S α ι} {it : Item S α ι} (h : SysWF (Γ ++ [it])) :
    SysWF Γ ∧ (∀ p, Item.bound it = some p → p ∉ csBound Γ) ∧ Item.varSet it ⊆ csDed Γ := by
  generalize hΔ : Γ ++ [it] = Δ at h
  cases h with
  | nil => simp at hΔ
  | @snoc Δ it' h hb hv =>
    obtain ⟨rfl, hit⟩ := List.append_inj' hΔ.symm rfl
    rw [List.cons.injEq] at hit
    obtain ⟨rfl, -⟩ := hit
    exact ⟨h, hb, hv⟩

/-- **A prefix of a well-formed system is well formed.** `SysWF` is built one item at a time on
the right, so this is `snoc_inv` read along the list — and it is what makes the decision procedure
for `SysWF` complete as well as sound: a failure at one item is a failure of the system. -/
theorem SysWF.of_append_left {Γ Δ : CSystem S α ι} (h : SysWF (Γ ++ Δ)) : SysWF Γ := by
  induction Δ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton Δ it ih =>
    refine ih ?_
    rw [← List.append_assoc] at h
    exact h.snoc_inv.1

/-- In a well-formed system every item mentions only variables the system binds by a `ded`. -/
theorem SysWF.varSet_subset {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    ∀ it ∈ Γ, Item.varSet it ⊆ csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    obtain ⟨hwf', hb, hv⟩ := hwf.snoc_inv
    intro it' hit'
    rcases List.mem_append.mp hit' with h | h
    · exact (ih hwf' it' h).trans csDed_mono
    · rw [List.mem_singleton.mp h]
      exact hv.trans csDed_mono

/-- **In a well-formed system a parameter is not a variable a constraint asks for.** Each item binds
a variable the earlier ones do not, and an item binds at most one — a `pub` publishes, a `ded`
asks. -/
theorem SysWF.csPars_disjoint {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    ∀ p ∈ csPars Γ, p ∉ csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    obtain ⟨hwf', hb, -⟩ := hwf.snoc_inv
    have hpar : ∀ q, Item.par it = some q → Item.bound it = some q := by
      intro q h; cases it <;> simp_all [Item.par, Item.bound]
    have hded : ∀ q, Item.dedVar it = some q → Item.bound it = some q := by
      intro q h; cases it <;> simp_all [Item.dedVar, Item.bound]
    have hmem_par : ∀ q ∈ csPars [it], Item.par it = some q := by
      intro q hq
      simpa [csPars, eq_comm] using hq
    have hmem_ded : ∀ q ∈ csDed [it], Item.dedVar it = some q := by
      intro q hq
      simpa [csDed, eq_comm] using hq
    intro p hp hc
    rw [csPars_append] at hp
    rw [csDed_append] at hc
    rcases hp with hp | hp
    · rcases hc with hc | hc
      · exact ih hwf' p hp hc
      · exact hb p (hded p (hmem_ded p hc)) (csPars_subset_csBound Γ hp)
    · rcases hc with hc | hc
      · exact hb p (hpar p (hmem_par p hp)) (csDed_subset_csBound Γ hc)
      · have h1 := hmem_par p hp
        have h2 := hmem_ded p hc
        cases it <;> simp_all [Item.par, Item.dedVar]

/-- The value of a parameter is the message it names. -/
theorem SysWF.fo_pub {θ : Subst S α α} {Γ : CSystem S α ι} (hwf : SysWF Γ) {τ : S.Srt}
    {w : α τ} {t : Val S α ι τ} (hmem : Item.pub w t ∈ Γ) :
    fo θ Γ τ w = Val.isubst (fo θ Γ) t := by
  induction Γ using List.reverseRecOn with
  | nil => simp at hmem
  | append_singleton Γ it ih =>
    obtain ⟨hwf', hb, hv⟩ := hwf.snoc_inv
    have hvars : ∀ {τ' : S.Srt} {t' : Val S α ι τ'}, Val.vars t' ⊆ csDed Γ →
        Val.isubst (fo θ (Γ ++ [it])) t' = Val.isubst (fo θ Γ) t' := by
      intro τ' t' ht'
      refine isubst_append_of_not_mem fun p hp hpb => ?_
      obtain ⟨q, hq, rfl⟩ : ∃ q, Item.bound it = some q ∧ q = p := by
        obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hpb
        rw [List.mem_singleton.mp hit'] at hbd
        exact ⟨p, hbd, rfl⟩
      exact hb _ hq (csDed_subset_csBound Γ (ht' hp))
    rcases List.mem_append.mp hmem with h | h
    · have hwne : (⟨τ, w⟩ : Sigma α) ∉ csBound [it] := by
        intro hc
        obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
        rw [List.mem_singleton.mp hit'] at hbd
        exact hb _ hbd (csPars_subset_csBound Γ
          (List.mem_map.mpr ⟨_, h, rfl⟩))
      rw [fo_append_of_not_mem hwne, ih hwf' h, hvars ((hwf'.varSet_subset _ h))]
    · obtain rfl : it = Item.pub w t := (List.mem_singleton.mp h).symm
      rw [hvars hv, fo_append_pub, updSubst_self]

end WF

/-! ## Projections

A system with `ι`-indexed values is solved exactly when each of its components is
(`Sol_iff_forall_proj`); for a double system this is the pair `fst(Σ)`, `snd(Σ)` of simple
systems the thesis works with. -/

/-- Reindexing a substitution with values. -/
def mapSubst (f : ι' → ι) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι' τ := fun τ x => Val.map f (ρ τ x)

theorem dsubst_mapSubst (f : ι' → ι) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (M : Term S α τ) : dsubst (mapSubst f ρ) M = Val.map f (dsubst ρ M) := rfl

theorem isubst_proj (i : ι) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (u : Val S α ι τ) :
    Val.isubst (mapSubst (fun _ : Unit => i) ρ) (Val.map (fun _ : Unit => i) u) =
      fun _ => Val.isubst ρ u i := rfl

section Proj

variable [DecidableEq (Sigma α)]

theorem mapSubst_updSubst (f : ι' → ι) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {υ₀ : S.Srt}
    (x : α υ₀) (v : Val S α ι υ₀) :
    mapSubst f (updSubst ρ x v) = updSubst (mapSubst f ρ) x (Val.map f v) := by
  funext υ y
  by_cases h : (⟨υ, y⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hy⟩ := Sigma.ext_iff.mp h
    obtain rfl := eq_of_heq hy
    simp [mapSubst]
  · simp [mapSubst, updSubst_of_ne _ _ _ _ h]

theorem foFrom_map (f : ι' → ι) (θ : Subst S α α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : CSystem S α ι) :
    mapSubst f (foFrom θ ρ Γ) = foFrom θ (mapSubst f ρ) (csMap f Γ) := by
  induction Γ generalizing ρ with
  | nil => rfl
  | cons it rest ih =>
    cases it <;>
      simp only [csMap, List.map_cons, Item.map, foFrom, ih, mapSubst_updSubst] <;> rfl

/-- The `λ` of a projection is the projection of the `λ`. -/
theorem fo_map (f : ι' → ι) (θ : Subst S α α) (Γ : CSystem S α ι) :
    mapSubst f (fo θ Γ) = fo θ (csMap f Γ) :=
  foFrom_map f θ _ Γ

end Proj

section Pars

@[simp] theorem Item.par_map (f : ι' → ι) (it : Item S α ι) :
    Item.par (Item.map f it) = Item.par it := by cases it <;> rfl

@[simp] theorem csPars_csMap (f : ι' → ι) (Γ : CSystem S α ι) :
    csPars (csMap f Γ) = csPars Γ := by
  simp only [csPars, csMap, List.map_map, Function.comp_def, Item.par_map]

@[simp] theorem Item.dedVar_map (f : ι' → ι) (it : Item S α ι) :
    Item.dedVar (Item.map f it) = Item.dedVar it := by cases it <;> rfl

@[simp] theorem csDed_csMap (f : ι' → ι) (Γ : CSystem S α ι) :
    csDed (csMap f Γ) = csDed Γ := by
  simp only [csDed, csMap, List.map_map, Function.comp_def, Item.dedVar_map]

@[simp] theorem Item.bound_map (f : ι' → ι) (it : Item S α ι) :
    Item.bound (Item.map f it) = Item.bound it := by cases it <;> rfl

@[simp] theorem csBound_csMap (f : ι' → ι) (Γ : CSystem S α ι) :
    csBound (csMap f Γ) = csBound Γ := by
  simp only [csBound, csMap, List.map_map, Function.comp_def, Item.bound_map]

/-- The `i`-th component of a system, as a simple system. -/
abbrev csProj (i : ι) (Γ : CSystem S α ι) : CSystem S α Unit := csMap (fun _ => i) Γ

@[simp] theorem csMap_append (f : ι' → ι) (Γ Δ : CSystem S α ι) :
    csMap f (Γ ++ Δ) = csMap f Γ ++ csMap f Δ := List.map_append ..

@[simp] theorem csMap_nil (f : ι' → ι) : csMap f ([] : CSystem S α ι) = [] := rfl

@[simp] theorem csMap_singleton (f : ι' → ι) (it : Item S α ι) :
    csMap f [it] = [Item.map f it] := rfl

end Pars

section CongrFo

variable [DecidableEq (Sigma α)]

/-- A solution is read only at the variables the system asks a recipe for. -/
theorem fo_congr {θ θ' : Subst S α α} {Γ : CSystem S α ι}
    (h : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → θ τ x = θ' τ x) :
    fo (ι := ι) θ Γ = fo θ' Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    have hΓ : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → θ τ x = θ' τ x :=
      fun τ x hx => h τ x (by simp [hx])
    cases it with
    | pub w t => rw [fo_append_pub, fo_append_pub, ih hΓ]
    | ded x => rw [fo_append_ded, fo_append_ded, ih hΓ, h _ x (by simp [csDed_ded])]
    | eq u v => rw [fo_append_eq, fo_append_eq, ih hΓ]
    | neq u v => rw [fo_append_neq, fo_append_neq, ih hΓ]

end CongrFo

section Congr

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

theorem Sol_congr {θ θ' : Subst S α α} {Γ : CSystem S α ι}
    (h : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → θ τ x = θ' τ x) :
    Sol E Γ θ ↔ Sol E Γ θ' := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    have hΓ : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → θ τ x = θ' τ x :=
      fun τ x hx => h τ x (by simp [hx])
    rw [Sol_snoc, Sol_snoc, ih hΓ]
    refine and_congr_right fun _ => ?_
    cases it with
    | pub w t => rfl
    | ded x => rw [ItemOk, ItemOk, h _ x (by simp [csDed_ded])]
    | eq u v => rw [ItemOk, ItemOk, fo_congr hΓ]
    | neq u v => rw [ItemOk, ItemOk, fo_congr hΓ]

end Congr

section Components

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- An item asks of `θ` exactly what its components ask. -/
theorem ItemOk_iff_forall_proj [Nonempty ι] {Γ : CSystem S α ι} {it : Item S α ι} :
    ItemOk E θ Γ it ↔ ∀ i, ItemOk E θ (csProj i Γ) (Item.map (fun _ => i) it) := by
  cases it with
  | pub w t => simp [ItemOk, Item.map]
  | ded x =>
    simp only [ItemOk, Item.map, Recipe, csPars_csMap]
    exact ⟨fun h _ => h, fun h => h (Classical.arbitrary ι)⟩
  | eq u v =>
    simp only [ItemOk, Item.map, ← fo_map, isubst_proj, Val.Eqv]
    exact ⟨fun h i _ => h i, fun h i => h i ()⟩
  | neq u v =>
    simp only [ItemOk, Item.map, ← fo_map, isubst_proj, Val.Neqv]
    exact ⟨fun h i _ => h i, fun h i => h i ()⟩

/-- A system is solved exactly when every component is: for a double system, this is the
pair `fst(Σ)`, `snd(Σ)` the thesis compares. -/
theorem Sol_iff_forall_proj [Nonempty ι] {Γ : CSystem S α ι} :
    Sol E Γ θ ↔ ∀ i, Sol E (csProj i Γ) θ := by
  induction Γ using List.reverseRecOn with
  | nil => exact ⟨fun _ _ => Sol_nil, fun _ => Sol_nil⟩
  | append_singleton Γ it ih =>
    rw [Sol_snoc, ih, ItemOk_iff_forall_proj, ← forall_and]
    exact forall_congr' fun i => by
      simp only [csProj, csMap_append, csMap_singleton, Sol_snoc]

end Components

/-! ## Equivalence and S-equivalence (`def:sat`) -/

section Dsubst

variable [DecidableEq (Sigma α)]

/-- Substituting reads a term only at its variables. -/
theorem dsubst_congr {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∈ M.varFinset → ρ υ y = ρ' υ y) :
    dsubst ρ M = dsubst ρ' M := by
  induction M with
  | var x => exact h _ x (by simp)
  | app f hf ts ih =>
    rw [dsubst_app, dsubst_app]
    refine funext fun i => congrArg _ (funext fun j => ?_)
    refine congrFun (ih j fun υ y hy => h υ y ?_) i
    simp only [Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨j, hy⟩


end Dsubst

section Equiv

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

@[simp] theorem Recipe_append_ded {Γ : CSystem S α ι} {τ : S.Srt} (x : α τ) {υ : S.Srt}
    (M : Term S α υ) : Recipe (Γ ++ [Item.ded x]) M ↔ Recipe Γ M := by
  simp [Recipe]

/-- Two systems are *equivalent* when they have the same solutions. -/
def CEquiv (E : Rules S α) (Γ₁ Γ₂ : CSystem S α ι) : Prop := ∀ θ, Sol E Γ₁ θ ↔ Sol E Γ₂ θ

/-- The test S-equivalence appends: two recipes over the whole frame, and the demand that
their values agree. -/
def sTest {τ : S.Srt} (x y : α τ) : CSystem S α ι :=
  [.ded x, .ded y, .eq (fun _ => .var x) (fun _ => .var y)]

/-- Two systems are *S-equivalent* when adding that test to both leaves them equivalent. The
thesis takes `X, x, Y, y` outside `var(Σ₁, Σ₂)`; here they are only required not to be bound
already, which is what the definition needs, and `SEquiv_iff` shows the choice does not
matter — the thesis' parenthetical remark. -/
def SEquivAt (E : Rules S α) (τ : S.Srt) (Γ₁ Γ₂ : CSystem S α ι) : Prop :=
  ∀ x y : α τ, (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩ →
    (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁ → (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₁ →
    (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂ → (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₂ →
    CEquiv E (Γ₁ ++ sTest x y) (Γ₂ ++ sTest x y)

/-- Two systems are *S-equivalent* when that holds at every sort. -/
def SEquiv (E : Rules S α) (Γ₁ Γ₂ : CSystem S α ι) : Prop :=
  ∀ τ : S.Srt, SEquivAt E τ Γ₁ Γ₂

/-- A double system is *coherent* when its two projections are equivalent. -/
def Coherent (E : Rules S α) (Γ : CSystem S α Bool) : Prop := CEquiv E (csFst Γ) (csSnd Γ)

/-- What the appended test asks: two recipes over the frame of `Γ`, whose values agree. -/
theorem Sol_append_sTest {Γ : CSystem S α ι} {τ : S.Srt} {x y : α τ}
    (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) (hx : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ) :
    Sol E (Γ ++ sTest x y) θ ↔
      Sol E Γ θ ∧ Recipe Γ (θ τ x) ∧ Recipe Γ (θ τ y) ∧
        Val.Eqv E (dsubst (fo θ Γ) (θ τ x)) (dsubst (fo θ Γ) (θ τ y)) := by
  have hxp : (⟨τ, x⟩ : Sigma α) ∉ csPars Γ := not_mem_csPars_of_not_mem_csBound hx
  have hassoc : Γ ++ sTest x y = ((Γ ++ [Item.ded x]) ++ [Item.ded y]) ++
      [Item.eq (fun _ => (Term.var x : Term S α τ)) (fun _ => (Term.var y : Term S α τ))] := by
    simp [sTest]
  have hfox : fo θ ((Γ ++ [Item.ded x]) ++ [Item.ded y]) τ x = dsubst (fo θ Γ) (θ τ x) := by
    rw [fo_append_ded, updSubst_of_ne _ _ _ _ hxy, fo_append_ded, updSubst_self]
  have hfoy : Recipe Γ (θ τ y) →
      fo θ ((Γ ++ [Item.ded x]) ++ [Item.ded y]) τ y = dsubst (fo θ Γ) (θ τ y) := by
    intro hrec
    rw [fo_append_ded, updSubst_self, fo_append_ded]
    exact dsubst_congr fun υ z hz =>
      updSubst_of_ne _ _ _ _ fun hzx => hxp (hzx ▸ hrec.2 hz)
  rw [hassoc, Sol_snoc, Sol_snoc, Sol_snoc, ItemOk, ItemOk, ItemOk, Recipe_append_ded,
    isubst_var, isubst_var, hfox]
  constructor
  · rintro ⟨⟨⟨hΓ, hrx⟩, hry⟩, heq⟩
    exact ⟨hΓ, hrx, hry, (hfoy hry) ▸ heq⟩
  · rintro ⟨hΓ, hrx, hry, heq⟩
    exact ⟨⟨⟨hΓ, hrx⟩, hry⟩, (hfoy hry).symm ▸ heq⟩

/-! ### The choice of the test variables does not matter -/

end Equiv

section Fresh

variable [DecidableEq (Sigma α)]

/-- The variables a system binds, as a finite set. -/
def csBoundFinset (Γ : CSystem S α ι) : Finset (Sigma α) := (Γ.filterMap Item.bound).toFinset

@[simp] theorem mem_csBoundFinset {Γ : CSystem S α ι} {p : Sigma α} :
    p ∈ csBoundFinset Γ ↔ p ∈ csBound Γ := by
  simp [csBoundFinset, csBound, List.mem_filterMap, List.mem_map, eq_comm]

/-- **`var²(Σ)` as a finite set**: the variables the constraints ask a recipe for. -/
def csDedFinset (Γ : CSystem S α ι) : Finset (Sigma α) := (Γ.filterMap Item.dedVar).toFinset

@[simp] theorem mem_csDedFinset {Γ : CSystem S α ι} {p : Sigma α} :
    p ∈ csDedFinset Γ ↔ p ∈ csDed Γ := by
  simp [csDedFinset, csDed, List.mem_filterMap, List.mem_map, eq_comm]

/-- Updating a second-order solution at one variable. -/
def updRecipe (θ : Subst S α α) {υ₀ : S.Srt} (x : α υ₀) (M : Term S α υ₀) :
    Subst S α α := fun υ w =>
  if h : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h).symm) M
  else θ υ w

@[simp] theorem updRecipe_self (θ : Subst S α α) {υ₀ : S.Srt} (x : α υ₀)
    (M : Term S α υ₀) : updRecipe θ x M υ₀ x = M := by
  simp [updRecipe]

theorem updRecipe_of_ne (θ : Subst S α α) {υ₀ υ : S.Srt} (x : α υ₀) (M : Term S α υ₀)
    (y : α υ) (h : (⟨υ, y⟩ : Sigma α) ≠ ⟨υ₀, x⟩) : updRecipe θ x M υ y = θ υ y := by
  simp [updRecipe, h]

/-- **Appending it keeps a system well formed**, the two variables being fresh and distinct: each
constraint binds a variable the earlier items do not, and the equality mentions only the two they
ask for. So the question S-equivalence poses is a question about a *well-formed* system, which is
what `def:sci` and §4.6's criterion both read. -/
theorem sysWF_append_sTest [Nonempty ι] {Γ : CSystem S α ι} {τ : S.Srt}
    {x y : α τ} (hwf : SysWF Γ) (hx : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ)
    (hy : (⟨τ, y⟩ : Sigma α) ∉ csBound Γ) (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩) :
    SysWF (Γ ++ sTest x y) := by
  have h1 : SysWF (Γ ++ [(Item.ded x : Item S α ι)]) :=
    hwf.snoc (fun p hp => by rw [← Option.some_inj.mp hp]; exact hx) (by simp [Item.varSet])
  have h2 : SysWF ((Γ ++ [(Item.ded x : Item S α ι)]) ++ [(Item.ded y : Item S α ι)]) := by
    refine h1.snoc (fun p hp => ?_) (by simp [Item.varSet])
    rw [← Option.some_inj.mp hp, csBound_append]
    rintro (hc | hc)
    · exact hy hc
    · have hyx : (⟨τ, y⟩ : Sigma α) = ⟨τ, x⟩ := by simpa [csBound, Item.bound] using hc
      exact hxy hyx.symm
  have heq : Γ ++ sTest x y
      = ((Γ ++ [(Item.ded x : Item S α ι)]) ++ [(Item.ded y : Item S α ι)]) ++
        [(Item.eq (fun _ : ι => Term.var x) (fun _ : ι => Term.var y) : Item S α ι)] := by
    simp [sTest]
  rw [heq]
  refine h2.snoc (by simp [Item.bound]) ?_
  intro p hp
  simp only [Item.varSet, Set.mem_union] at hp
  rw [csDed_append, csDed_append]
  rcases hp with hp | hp
  · refine Or.inl (Or.inr ?_)
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hpi
    simp [csDed, Item.dedVar, hpi]
  · refine Or.inr ?_
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    simp only [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hpi
    simp [csDed, Item.dedVar, hpi]

end Fresh

/-- A variable of a given sort that a system does not bind, avoiding a finite set. -/
theorem exists_fresh_one [∀ τ : S.Srt, Infinite (α τ)] (τ : S.Srt) (Γ : CSystem S α ι)
    (F : Finset (Sigma α)) :
    ∃ x : α τ, (⟨τ, x⟩ : Sigma α) ∉ csBound Γ ∧ (⟨τ, x⟩ : Sigma α) ∉ F := by
  classical
  obtain ⟨x, hx⟩ := Preliminaires.exists_fresh_var (csBoundFinset Γ ∪ F) τ
  simp only [Finset.mem_union, mem_csBoundFinset, not_or] at hx
  exact ⟨x, hx.1, hx.2⟩

/-- Two distinct variables of a given sort, bound by neither system. -/
theorem exists_fresh_two [∀ τ : S.Srt, Infinite (α τ)] (τ : S.Srt) (Γ₁ Γ₂ : CSystem S α ι) :
    ∃ x y : α τ, (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩ ∧ (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁ ∧
      (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₁ ∧ (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂ ∧
      (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₂ := by
  classical
  obtain ⟨x, hx⟩ := Preliminaires.exists_fresh_var (csBoundFinset Γ₁ ∪ csBoundFinset Γ₂) τ
  obtain ⟨y, hy⟩ :=
    Preliminaires.exists_fresh_var (insert ⟨τ, x⟩ (csBoundFinset Γ₁ ∪ csBoundFinset Γ₂)) τ
  simp only [Finset.mem_union, mem_csBoundFinset, not_or] at hx
  simp only [Finset.mem_insert, Finset.mem_union, mem_csBoundFinset, not_or] at hy
  exact ⟨x, y, fun h => hy.1 h.symm, hx.1, hy.2.1, hx.2, hy.2.2⟩

/-- A variable a system does not bind is not one it asks a recipe for. -/
theorem not_mem_csDed_of_not_mem_csBound {Γ : CSystem S α ι} {p : Sigma α}
    (h : p ∉ csBound Γ) : p ∉ csDed Γ := fun hp => h (by
  obtain ⟨it, hit, hd⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, hit, by cases it <;> simp_all [Item.dedVar, Item.bound]⟩)

section SEquivIff

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- S-equivalence, with the two recipes named rather than hidden in the added constraints.
In particular the relation does not depend on the variables chosen for the test, which the
thesis states as an aside. -/
theorem sEquivAt_iff [∀ τ : S.Srt, Infinite (α τ)] {τ : S.Srt} {Γ₁ Γ₂ : CSystem S α ι} :
    SEquivAt E τ Γ₁ Γ₂ ↔
      ∀ (M N : Term S α τ) (θ : Subst S α α),
        (Sol E Γ₁ θ ∧ Recipe Γ₁ M ∧ Recipe Γ₁ N ∧
            Val.Eqv E (dsubst (fo θ Γ₁) M) (dsubst (fo θ Γ₁) N)) ↔
          (Sol E Γ₂ θ ∧ Recipe Γ₂ M ∧ Recipe Γ₂ N ∧
            Val.Eqv E (dsubst (fo θ Γ₂) M) (dsubst (fo θ Γ₂) N)) := by
  constructor
  · intro h M N θ
    obtain ⟨x, y, hxy, hx1, hy1, hx2, hy2⟩ := exists_fresh_two (α := α) (ι := ι) τ Γ₁ Γ₂
    set θ' := updRecipe (updRecipe θ x M) y N with hθ'
    have hθx : θ' τ x = M := by
      rw [hθ', updRecipe_of_ne _ _ _ _ hxy, updRecipe_self]
    have hθy : θ' τ y = N := by rw [hθ', updRecipe_self]
    have hagree : ∀ (Γ : CSystem S α ι), (⟨τ, x⟩ : Sigma α) ∉ csBound Γ →
        (⟨τ, y⟩ : Sigma α) ∉ csBound Γ →
        ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ∈ csDed Γ → θ υ z = θ' υ z := by
      intro Γ hxΓ hyΓ υ z hz
      have hzy : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩ := fun he =>
        not_mem_csDed_of_not_mem_csBound hyΓ (he ▸ hz)
      have hzx : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩ := fun he =>
        not_mem_csDed_of_not_mem_csBound hxΓ (he ▸ hz)
      rw [hθ', updRecipe_of_ne _ _ _ _ hzy, updRecipe_of_ne _ _ _ _ hzx]
    have h1 := hagree Γ₁ hx1 hy1
    have h2 := hagree Γ₂ hx2 hy2
    have key := h x y hxy hx1 hy1 hx2 hy2 θ'
    rw [Sol_append_sTest hxy hx1, Sol_append_sTest hxy hx2, hθx, hθy,
      ← Sol_congr h1, ← Sol_congr h2, ← fo_congr h1, ← fo_congr h2] at key
    exact key
  · intro h x y hxy hx1 hy1 hx2 hy2 θ
    rw [Sol_append_sTest hxy hx1, Sol_append_sTest hxy hx2]
    exact h (θ τ x) (θ τ y) θ

/-- **One fresh pair suffices**: the two systems with the test at a pair of fresh, distinct
variables appended being equivalent, they are S-equivalent at that sort — the argument of
`sEquivAt_iff`'s forward direction, read at a pair of the caller's choosing rather than one taken
from the supply. -/
theorem sEquivAt_of_cEquiv_sTest [∀ τ : S.Srt, Infinite (α τ)] {τ : S.Srt}
    {Γ₁ Γ₂ : CSystem S α ι} {x y : α τ} (hxy : (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩)
    (hx1 : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁) (hy1 : (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₁)
    (hx2 : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂) (hy2 : (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₂)
    (h : CEquiv E (Γ₁ ++ sTest x y) (Γ₂ ++ sTest x y)) : SEquivAt E τ Γ₁ Γ₂ := by
  refine sEquivAt_iff.mpr fun M N θ => ?_
  set θ' := updRecipe (updRecipe θ x M) y N with hθ'
  have hθx : θ' τ x = M := by
    rw [hθ', updRecipe_of_ne _ _ _ _ hxy, updRecipe_self]
  have hθy : θ' τ y = N := by rw [hθ', updRecipe_self]
  have hagree : ∀ (Γ : CSystem S α ι), (⟨τ, x⟩ : Sigma α) ∉ csBound Γ →
      (⟨τ, y⟩ : Sigma α) ∉ csBound Γ →
      ∀ (υ : S.Srt) (z : α υ), (⟨υ, z⟩ : Sigma α) ∈ csDed Γ → θ υ z = θ' υ z := by
    intro Γ hxΓ hyΓ υ z hz
    have hzy : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, y⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hyΓ (he ▸ hz)
    have hzx : (⟨υ, z⟩ : Sigma α) ≠ ⟨τ, x⟩ := fun he =>
      not_mem_csDed_of_not_mem_csBound hxΓ (he ▸ hz)
    rw [hθ', updRecipe_of_ne _ _ _ _ hzy, updRecipe_of_ne _ _ _ _ hzx]
  have h1 := hagree Γ₁ hx1 hy1
  have h2 := hagree Γ₂ hx2 hy2
  have key := h θ'
  rw [Sol_append_sTest hxy hx1, Sol_append_sTest hxy hx2, hθx, hθy,
    ← Sol_congr h1, ← Sol_congr h2, ← fo_congr h1, ← fo_congr h2] at key
  exact key

/-- S-equivalence, with the two recipes named rather than hidden in the added constraints. -/
theorem SEquiv_iff [∀ τ : S.Srt, Infinite (α τ)] {Γ₁ Γ₂ : CSystem S α ι} :
    SEquiv E Γ₁ Γ₂ ↔
      ∀ (τ : S.Srt) (M N : Term S α τ) (θ : Subst S α α),
        (Sol E Γ₁ θ ∧ Recipe Γ₁ M ∧ Recipe Γ₁ N ∧
            Val.Eqv E (dsubst (fo θ Γ₁) M) (dsubst (fo θ Γ₁) N)) ↔
          (Sol E Γ₂ θ ∧ Recipe Γ₂ M ∧ Recipe Γ₂ N ∧
            Val.Eqv E (dsubst (fo θ Γ₂) M) (dsubst (fo θ Γ₂) N)) :=
  forall_congr' fun _ => sEquivAt_iff

end SEquivIff

/-! ## `⊤(Σ)` and `⊥(Σ)`, universality and satisfiability -/

/-- Whether an item is one of the two kinds of test. -/
def Item.isTest : Item S α ι → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | _ => false

/-- `⊤(Σ)`: the system with its equality and disequality constraints removed. -/
def csTop (Γ : CSystem S α ι) : CSystem S α ι := Γ.filter fun it => !it.isTest

@[simp] theorem csTop_append (Γ Δ : CSystem S α ι) :
    csTop (Γ ++ Δ) = csTop Γ ++ csTop Δ := List.filter_append ..

@[simp] theorem csTop_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    csTop [Item.pub w t] = [Item.pub w t] := rfl

@[simp] theorem csTop_ded {τ : S.Srt} (x : α τ) :
    csTop [(Item.ded x : Item S α ι)] = [Item.ded x] := rfl

@[simp] theorem csTop_eq {τ : S.Srt} (u v : Val S α ι τ) :
    csTop [Item.eq u v] = [] := rfl

@[simp] theorem csTop_neq {τ : S.Srt} (u v : Val S α ι τ) :
    csTop [Item.neq u v] = [] := rfl

@[simp] theorem csPars_csTop (Γ : CSystem S α ι) : csPars (csTop Γ) = csPars Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih => cases it <;> simp [ih]

@[simp] theorem csBound_csTop (Γ : CSystem S α ι) : csBound (csTop Γ) = csBound Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih => cases it <;> simp [ih]

@[simp] theorem csDed_csTop (Γ : CSystem S α ι) : csDed (csTop Γ) = csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih => cases it <;> simp [ih]

section TopFo

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

@[simp] theorem fo_csTop (Γ : CSystem S α ι) : fo (ι := ι) θ (csTop Γ) = fo θ Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih => cases it <;> simp [ih]

end TopFo

section Top

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

@[simp] theorem Recipe_csProj {Γ : CSystem S α ι} (i : ι) {τ : S.Srt} (M : Term S α τ) :
    Recipe (csProj i Γ) M ↔ Recipe Γ M := by simp [Recipe]

@[simp] theorem Recipe_csTop {Γ : CSystem S α ι} {τ : S.Srt} (M : Term S α τ) :
    Recipe (csTop Γ) M ↔ Recipe Γ M := by simp [Recipe]

/-- Dropping the tests keeps the solutions: `sol(Σ) ⊆ sol(⊤(Σ))`. -/
theorem Sol.csTop {Γ : CSystem S α ι} (h : Sol E Γ θ) : Sol E (csTop Γ) θ := by
  induction Γ using List.reverseRecOn with
  | nil => exact h
  | append_singleton Γ it ih =>
    rw [Sol_snoc] at h
    cases it with
    | pub w t =>
      rw [csTop_append, csTop_pub, Sol_snoc]
      exact ⟨ih h.1, trivial⟩
    | ded x =>
      rw [csTop_append, csTop_ded, Sol_snoc]
      exact ⟨ih h.1, (Recipe_csTop _).mpr h.2⟩
    | eq u v => simpa using ih h.1
    | neq u v => simpa using ih h.1

/-- `Σ` is *universal*: every second-order solution of `⊤(Σ)`, that is, every assignment of
recipes to its variables, is a solution. -/
def Universal (E : Rules S α) (Γ : CSystem S α ι) : Prop :=
  ∀ θ, Sol E (csTop Γ) θ → Sol E Γ θ

end Top

section Closed

variable [DecidableEq (Sigma α)]

/-- A closed value is unchanged by instantiation. -/
theorem subst_eq_self_of_varFinset_empty {τ : S.Srt} {t : Term S α τ}
    (ht : t.varFinset = ∅) (σ : Subst S α α) : t.subst σ = t := by
  induction t with
  | var x => simp at ht
  | app f hf ts ih =>
    rw [Term.subst_app]
    refine congrArg _ (funext fun i => ih i ?_)
    rw [Term.varFinset_app, Finset.eq_empty_iff_forall_notMem] at ht
    exact Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
      ht p (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩)

theorem Val.isubst_closed {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {u : Val S α ι τ} (hu : Val.Closed u) : Val.isubst ρ u = u :=
  funext fun i => subst_eq_self_of_varFinset_empty (hu i) _

end Closed

/-! ### Casting along a sort equality -/

section Cast

theorem varFinset_cast [DecidableEq (Sigma α)] {τ τ' : S.Srt} (h : τ = τ')
    (M : Term S α τ) : (h ▸ M : Term S α τ').varFinset = M.varFinset := by
  cases h; rfl

theorem occurs_cast {f : S.Op} {τ τ' : S.Srt} (h : τ = τ') (M : Term S α τ) :
    Occurs f (h ▸ M : Term S α τ') ↔ Occurs f M := by cases h; rfl

theorem conv_cast {E : Rules S α} {τ τ' : S.Srt} (h : τ = τ') (M N : Term S α τ) :
    Conv E (h ▸ M : Term S α τ') (h ▸ N) ↔ Conv E M N := by cases h; rfl

theorem dsubst_cast (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ τ' : S.Srt} (h : τ = τ')
    (M : Term S α τ) : dsubst ρ (h ▸ M : Term S α τ') = h ▸ dsubst ρ M := by cases h; rfl

theorem val_cast_apply {τ τ' : S.Srt} (h : τ = τ') (v : Val S α ι τ) (i : ι) :
    (h ▸ v : Val S α ι τ') i = h ▸ (v i) := by cases h; rfl

theorem app_eq_cast {τ₀ : S.Srt} {h : S.Op} (hres : S.resSort h = τ₀)
    (ts : (i : Fin (S.arity h)) → Term S α (S.argSort h i)) :
    (Term.app h hres ts : Term S α τ₀) = hres ▸ (Term.app h rfl ts) := by cases hres; rfl

end Cast

/-! ## `prop:rel_sat_equiv` -/

section Prop312Basic

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- `prop:rel_sat_equiv`(2): `Σ` is universal exactly when it is equivalent to `⊤(Σ)`, and exactly
when it is S-equivalent to it. -/
theorem universal_iff_cEquiv_csTop {Γ : CSystem S α ι} :
    Universal E Γ ↔ CEquiv E Γ (csTop Γ) :=
  ⟨fun h θ => ⟨Sol.csTop, h θ⟩, fun h θ hθ => (h θ).mpr hθ⟩

/-- `prop:rel_sat_equiv`(3): `Σ` is satisfiable exactly when it is *not* equivalent to the
unsatisfiable `⊥(Σ)`, and exactly when it is not S-equivalent to it. Here `⊥(Σ)` adds a constraint
between two closed values the theory keeps apart. -/
theorem satisfiable_iff_not_cEquiv_csBot [Nonempty ι] {Γ : CSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} (hu : Val.Closed u) (hv : Val.Closed v) (huv : ¬ Val.Eqv E u v) :
    Satisfiable E Γ ↔ ¬ CEquiv E Γ (Γ ++ [Item.eq u v]) := by
  have hbot : ∀ θ, ¬ Sol E (Γ ++ [Item.eq u v]) θ := by
    intro θ hθ
    rw [Sol_snoc, ItemOk, Val.isubst_closed hu, Val.isubst_closed hv] at hθ
    exact huv hθ.2
  constructor
  · rintro ⟨θ, hθ⟩ hEq
    exact hbot θ ((hEq θ).mp hθ)
  · intro h
    by_contra hsat
    exact h fun θ => ⟨fun hθ => absurd ⟨θ, hθ⟩ hsat, fun hθ => absurd hθ (hbot θ)⟩

end Prop312Basic

section Prop312

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

/-- `prop:rel_sat_equiv`(1): S-equivalent systems are equivalent. -/
theorem SEquiv.cEquiv [Nonempty S.Srt] (hinf : FreeConstsInfinite E) {Γ₁ Γ₂ : CSystem S α ι}
    (h : SEquiv E Γ₁ Γ₂) : CEquiv E Γ₁ Γ₂ := by
  obtain ⟨c, hcpub, hcar, hcsort, -, -⟩ :=
    exists_fresh_freeConst hinf ∅ (Classical.arbitrary S.Srt)
  set M : Term S α _ := constTerm hcar hcsort with hM
  have hrec : ∀ Γ : CSystem S α ι, Recipe Γ M :=
    fun Γ => ⟨fun g hg => eq_of_occurs_constTerm hcar hcsort hg ▸ hcpub, by simp [hM]⟩
  have hEqv : ∀ (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ), Val.Eqv E (dsubst ρ M) (dsubst ρ M) :=
    fun _ _ => Relation.EqvGen.refl _
  intro θ
  have key := SEquiv_iff.mp h _ M M θ
  exact ⟨fun hs => (key.mp ⟨hs, hrec _, hrec _, hEqv _⟩).1,
    fun hs => (key.mpr ⟨hs, hrec _, hrec _, hEqv _⟩).1⟩

theorem universal_iff_sEquiv_csTop [Nonempty S.Srt] (hinf : FreeConstsInfinite E)
    {Γ : CSystem S α ι} : Universal E Γ ↔ SEquiv E Γ (csTop Γ) := by
  refine ⟨fun h => ?_, fun h => universal_iff_cEquiv_csTop.mpr (h.cEquiv hinf)⟩
  intro τ x y hxy hx1 hy1 _ _ θ
  rw [Sol_append_sTest hxy hx1, Sol_append_sTest hxy (by simpa using hx1)]
  simp only [Recipe_csTop, fo_csTop]
  exact and_congr_left fun _ => ⟨Sol.csTop, h θ⟩

theorem satisfiable_iff_not_sEquiv_csBot [Nonempty ι] [Nonempty S.Srt]
    (hinf : FreeConstsInfinite E) {Γ : CSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    (hu : Val.Closed u) (hv : Val.Closed v) (huv : ¬ Val.Eqv E u v) :
    Satisfiable E Γ ↔ ¬ SEquiv E Γ (Γ ++ [Item.eq u v]) := by
  refine ⟨fun hs hSe => (satisfiable_iff_not_cEquiv_csBot hu hv huv).mp hs (hSe.cEquiv hinf),
    fun h => ?_⟩
  by_contra hsat
  refine h fun υ x y hxy hx1 hy1 hx2 hy2 θ => ?_
  have hbot : ∀ θ' : Subst S α α, ¬ Sol E ((Γ ++ [Item.eq u v]) ++ sTest x y) θ' := by
    intro θ' hθ'
    rw [Sol_append_sTest hxy hx2, Sol_snoc, ItemOk, Val.isubst_closed hu,
      Val.isubst_closed hv] at hθ'
    exact huv hθ'.1.2
  have hleft : ∀ θ' : Subst S α α, ¬ Sol E (Γ ++ sTest x y) θ' := by
    intro θ' hθ'
    rw [Sol_append_sTest hxy hx1] at hθ'
    exact hsat ⟨θ', hθ'.1⟩
  exact ⟨fun hθ => absurd hθ (hleft θ), fun hθ => absurd hθ (hbot θ)⟩

end Prop312

/-! ### `prop:rel_sat_equiv`(4): one sort is enough -/

section Collapse

variable [Kinds S] {E : Rules S α}

/-- The hypothesis of `prop:rel_sat_equiv`(4): a sort `τ₀` the theory does not collapse, into which
every other sort is carried by a free public symbol. -/
structure Collapsing (E : Rules S α) (τ₀ : S.Srt) : Prop where
  /-- The sort is not degenerate. -/
  nonDeg : ¬ Degenerate E τ₀
  /-- Every other sort maps into it by a free public unary symbol. -/
  hom : ∀ τ : S.Srt, τ ≠ τ₀ → ∃ h : S.Op, Kinds.Pub h ∧ FreeSem E h ∧ S.arity h = 1 ∧
    ∃ _ : S.resSort h = τ₀, ∀ i, S.argSort h i = τ

/-- The image of a term under such a symbol. -/
def liftTerm {τ₀ τ : S.Srt} {h : S.Op} (hres : S.resSort h = τ₀)
    (hargs : ∀ i, S.argSort h i = τ) (M : Term S α τ) : Term S α τ₀ :=
  .app h hres fun i => (hargs i).symm ▸ M

theorem pubTerm_liftTerm {τ₀ τ : S.Srt} {h : S.Op} (hpub : Kinds.Pub h)
    (hres : S.resSort h = τ₀) (hargs : ∀ i, S.argSort h i = τ) {M : Term S α τ}
    (hM : PubTerm M) : PubTerm (liftTerm (α := α) hres hargs M) := by
  intro g hg
  rw [liftTerm] at hg
  cases hg with
  | head => exact hpub
  | arg ts i hi => exact hM g ((occurs_cast _ M).mp hi)

end Collapse

section CollapseVars

variable [DecidableEq (Sigma α)]

theorem varFinset_liftTerm {τ₀ τ : S.Srt} {h : S.Op} (har : S.arity h = 1)
    (hres : S.resSort h = τ₀) (hargs : ∀ i, S.argSort h i = τ) (M : Term S α τ) :
    (liftTerm (α := α) hres hargs M).varFinset = M.varFinset := by
  have hi : Fin (S.arity h) := ⟨0, by omega⟩
  rw [liftTerm, Term.varFinset_app]
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun j _ => ?_) fun p hp => ?_
  · rw [varFinset_cast]
  · exact Finset.mem_biUnion.mpr ⟨hi, Finset.mem_univ hi, by rw [varFinset_cast]; exact hp⟩

end CollapseVars

theorem conv_liftTerm_iff [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α} {τ₀ τ : S.Srt}
    {h : S.Op} (hfree : FreeSem E h)
    (hnd : ¬ Degenerate E τ₀) (har : S.arity h = 1) (hres : S.resSort h = τ₀)
    (hargs : ∀ i, S.argSort h i = τ) {M N : Term S α τ} :
    Conv E (liftTerm (α := α) hres hargs M) (liftTerm hres hargs N) ↔ Conv E M N := by
  have hi : Fin (S.arity h) := ⟨0, by omega⟩
  cases hres
  constructor
  · intro hc
    exact (conv_cast (hargs hi).symm M N).mp (conv_args_of_conv_app hfree hnd hc hi)
  · intro hc
    exact conv_congr fun j => (conv_cast (hargs j).symm M N).mpr hc

/-- Instantiating commutes with the lifting. -/
theorem dsubst_liftTerm (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ₀ τ : S.Srt} {h : S.Op}
    (hres : S.resSort h = τ₀) (hargs : ∀ i, S.argSort h i = τ) (M : Term S α τ) (i : ι) :
    dsubst ρ (liftTerm (α := α) hres hargs M) i =
      liftTerm (α := α) hres hargs (dsubst ρ M i) := by
  cases hres
  rw [liftTerm, dsubst_app]
  refine congrArg _ (funext fun j => ?_)
  exact (congrFun (dsubst_cast (α := α) (ι := ι) ρ (hargs j).symm M) i).trans
    (val_cast_apply _ _ i)

section CollapseMain

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

/-- **`prop:rel_sat_equiv`(4)**: under `Collapsing`, S-equivalence is decided at the single sort
`τ₀` — testing the two systems with two recipes of that sort is enough. -/
theorem sEquiv_iff_sort {τ₀ : S.Srt} (hcol : Collapsing E τ₀)
    {Γ₁ Γ₂ : CSystem S α ι} : SEquiv E Γ₁ Γ₂ ↔ SEquivAt E τ₀ Γ₁ Γ₂ := by
  rw [sEquivAt_iff]
  refine ⟨fun h M N θ => SEquiv_iff.mp h τ₀ M N θ, fun h => SEquiv_iff.mpr fun τ M N θ => ?_⟩
  by_cases hτ : τ = τ₀
  · subst hτ
    exact h M N θ
  obtain ⟨g, hpub, hfree, har, hres, hargs⟩ := hcol.hom τ hτ
  have hrec : ∀ (Γ : CSystem S α ι) (P : Term S α τ),
      Recipe Γ (liftTerm (α := α) hres hargs P) ↔ Recipe Γ P := by
    intro Γ P
    have hi : Fin (S.arity g) := ⟨0, by omega⟩
    constructor
    · rintro ⟨hp, hv⟩
      refine ⟨fun f hf => hp f ?_, by rwa [varFinset_liftTerm har] at hv⟩
      rw [liftTerm]
      exact Occurs.arg _ hi ((occurs_cast _ P).mpr hf)
    · rintro ⟨hp, hv⟩
      exact ⟨pubTerm_liftTerm hpub hres hargs hp, by rwa [varFinset_liftTerm har]⟩
  have heqv : ∀ (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P Q : Term S α τ),
      Val.Eqv E (dsubst ρ (liftTerm (α := α) hres hargs P))
          (dsubst ρ (liftTerm hres hargs Q)) ↔
        Val.Eqv E (dsubst ρ P) (dsubst ρ Q) := by
    intro ρ P Q
    constructor
    · intro hc i
      have := hc i
      rw [dsubst_liftTerm ρ hres hargs P i, dsubst_liftTerm ρ hres hargs Q i] at this
      exact (conv_liftTerm_iff hfree hcol.nonDeg har hres hargs).mp this
    · intro hc i
      rw [dsubst_liftTerm ρ hres hargs P i, dsubst_liftTerm ρ hres hargs Q i]
      exact (conv_liftTerm_iff hfree hcol.nonDeg har hres hargs).mpr (hc i)
  have key := h (liftTerm (α := α) hres hargs M) (liftTerm hres hargs N) θ
  rw [hrec Γ₁ M, hrec Γ₁ N, hrec Γ₂ M, hrec Γ₂ N, heqv _ M N, heqv _ M N] at key
  exact key

end CollapseMain

end Specification
