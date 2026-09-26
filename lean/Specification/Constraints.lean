import Specification.Open

/-!
# Intruder constraint systems (§3.4.1)

The symbolic semantics of §3.4 replaces the attacker's messages by variables and records, as
a *constraint system*, what the run demands of them. This file defines those systems, their
solutions, and the four relations §3.4.1 puts on them: satisfiability, universality,
equivalence and S-equivalence (Definitions 3.12 and 3.13, Proposition 3.12).

## The encoding

The thesis writes a system as a pair `Σ = Φ; 𝒞` where `Φ = {w₁ ⊩ t₁, …, wₙ ⊩ tₙ}` is the
sequence of messages the attacker has seen and `𝒞` a *set* of constraints `X ⊩ x`,
`s =ᴱ? s'`, `s ≠ᴱ? s'`, subject to two regularity conditions: every first-order variable is
bound by exactly one `X ⊩ x`, every `X` is used once, and the variables of `t_k` are bound by
variables of arity `< k`. Those conditions say that the system is *stratified*: it is the
chronological record of a run.

So a system is taken here to be the list of its items, in the order the run produced them:

* `Item.pub w t` is `w ⊩ t`, the parameter `w` naming the published message `t`;
* `Item.ded x` is `X ⊩ x` — the second-order variable `X` is not named, since regularity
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

/-- One line of an intruder constraint system (Definition 3.12), in chronological order. -/
inductive Item (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- `wₖ ⊩ t`: the message `t` is published, and named by the parameter `w`. -/
    pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) : Item S α ι
  | /-- `X ⊩ x`: the attacker builds `x` out of the messages published so far. -/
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
  | .pub _ t => ⋃ i, ↑(t i).varFinset
  | .ded _ => ∅
  | .eq u v => (⋃ i, ↑(u i).varFinset) ∪ ⋃ i, ↑(v i).varFinset
  | .neq u v => (⋃ i, ↑(u i).varFinset) ∪ ⋃ i, ↑(v i).varFinset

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

@[simp] theorem csPars_ded {τ : S.Srt} (x : α τ) :
    csPars ([.ded x] : CSystem S α ι) = ∅ := by
  ext p; simp [csPars, Item.par]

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
noncomputable def updSubst [DecidableEq (Sigma α)] (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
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
noncomputable def foFrom (θ : Subst S α α) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    CSystem S α ι → (∀ τ : S.Srt, α τ → Val S α ι τ)
  | [] => ρ
  | .pub w t :: rest => foFrom θ (updSubst ρ w (Val.isubst ρ t)) rest
  | .ded x :: rest => foFrom θ (updSubst ρ x (dsubst ρ (θ _ x))) rest
  | .eq _ _ :: rest => foFrom θ ρ rest
  | .neq _ _ :: rest => foFrom θ ρ rest

/-- `λ`: the first-order solution associated with `θ` in `Γ`. -/
noncomputable def fo (θ : Subst S α α) (Γ : CSystem S α ι) :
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

/-! ## Projections

A system with `ι`-indexed values is solved exactly when each of its components is
(`Sol_iff_forall_proj`); for a double system this is the pair `fst(Σ)`, `snd(Σ)` of simple
systems the thesis works with. -/

/-- Reindexing a substitution with values. -/
def mapSubst (f : ι' → ι) (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    ∀ τ : S.Srt, α τ → Val S α ι' τ := fun τ x => Val.map f (ρ τ x)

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

/-- The `i`-th component of a system, as a simple system. -/
abbrev csProj (i : ι) (Γ : CSystem S α ι) : CSystem S α Unit := csMap (fun _ => i) Γ

@[simp] theorem csMap_append (f : ι' → ι) (Γ Δ : CSystem S α ι) :
    csMap f (Γ ++ Δ) = csMap f Γ ++ csMap f Δ := List.map_append ..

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

/-! ## Equivalence and S-equivalence (Definition 3.13) -/

section Dsubst

variable [DecidableEq (Sigma α)]

/-- Substituting reads a term only at its variables. -/
theorem dsubst_congr {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∈ M.varFinset → ρ υ y = ρ' υ y) :
    dsubst ρ M = dsubst ρ' M := by
  induction M with
  | var x => exact h _ x (by simp)
  | app f hf ts ih =>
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
def SEquiv (E : Rules S α) (Γ₁ Γ₂ : CSystem S α ι) : Prop :=
  ∀ (τ : S.Srt) (x y : α τ), (⟨τ, x⟩ : Sigma α) ≠ ⟨τ, y⟩ →
    (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₁ → (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₁ →
    (⟨τ, x⟩ : Sigma α) ∉ csBound Γ₂ → (⟨τ, y⟩ : Sigma α) ∉ csBound Γ₂ →
    CEquiv E (Γ₁ ++ sTest x y) (Γ₂ ++ sTest x y)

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

end Equiv

end Specification
