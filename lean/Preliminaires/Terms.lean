import Mathlib.Basic.IsEmpty.Defs

/-!
# Many-sorted first-order terms

§2.1 of the thesis, including sorts. Positions are not here: the rewrite relation is a congruence
closure (see `Preliminaires.Rewriting`), and chapter 2 needs positions only for critical pairs —
which is what `Preliminaires.Position` is for, where a position is a **one-hole context** rather
than a list of argument indices, that being the shape the congruence closure already has.

Terms are indexed by their sort, so only well-sorted terms exist and `sort(T)` is the type
index. The sort of an application is an index *variable* `τ` constrained by a field
`S.resSort f = τ`, rather than the computed `S.resSort f`; without that, dependent case
analysis on a term of sort `S.resSort h` fails ("failed to solve `S.resSort h = S.resSort
f`"), which is exactly what the replacement machinery of §2.5 needs.

Substitutions are total, sort-preserving functions, so the thesis' bookkeeping about
domain, support and finiteness disappears.
-/

namespace Preliminaires

/-- A many-sorted signature. (`Sort` is reserved in Lean, hence `Srt`.) -/
structure Signature where
  /-- The sorts. -/
  Srt : Type
  /-- The function symbols. -/
  Op : Type
  /-- The number of arguments of each symbol. -/
  arity : Op → Nat
  /-- The sort of each argument. -/
  argSort : (f : Op) → Fin (arity f) → Srt
  /-- The sort of the result. -/
  resSort : Op → Srt
  /-- **A designated constant of each sort.** §3.1.1 assumes the signature has infinitely many free
  public constants of each sort, and §4.1 fixes one of them, `c_τ`, once and for all; the
  `Context-1` rule *names* it, at the holes its right-hand side does not see. One constant per sort
  is all the development ever needs of that assumption — much less than §3.1.1 grants — and it is a
  field rather than a hypothesis because a rule cannot name what a hypothesis chooses: a rule free
  to pick its own closed public recipe each time would branch infinitely. Publicness is *not*
  required here: it is a `Kinds` matter, and the signature of `prop:3sat` has no public constant at
  all. -/
  cst : Srt → Op
  /-- `c_τ` is a constant. -/
  cst_arity : ∀ τ : Srt, arity (cst τ) = 0
  /-- And it has the sort it is chosen for. -/
  cst_sort : ∀ τ : Srt, resSort (cst τ) = τ

/-- Well-sorted terms over `S`, with `α τ` the variables of sort `τ`. -/
inductive Term (S : Signature) (α : S.Srt → Type) : S.Srt → Type where
  | /-- A variable. -/
    var {τ : S.Srt} : α τ → Term S α τ
  | /-- A symbol applied to arguments of the declared sorts. -/
    app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) : Term S α τ

/-- A substitution: `∀ τ, α τ → Term S β τ`, a **total** function taking each variable of `α` to a
term over `β` of the *same* sort.

Three things follow from that shape. Totality removes §2.2's bookkeeping about domain, support and
finiteness — a variable the substitution does not move is sent to itself, and a support is recovered
as a predicate (`Subst.SuppIn`) where a proof needs one. The sort is carried by the type rather than
by a side condition, so an ill-sorted substitution does not typecheck and no lemma assumes
sort-preservation. And the two variable supplies may differ, which is what lets a substitution
change the variable type and what makes `Term.subst_subst` compose a `Subst S α β` with a
`Subst S β γ`. -/
abbrev Subst (S : Signature) (α β : S.Srt → Type) := ∀ τ, α τ → Term S β τ

namespace Term

variable {S : Signature} {α β γ : S.Srt → Type}

/-- The identity substitution. -/
abbrev idSubst : Subst S α α := fun _ x => .var x

/-- Eagerly materialized dependent array over `Fin n`, so `Term.subst` evaluates children once
instead of stacking nested closure chains. -/
structure MemoFin {n : Nat} (P : Fin n → Type*) where
  arr : Array (Sigma P)
  size_eq : arr.size = n
  fst_eq : ∀ i : Fin n, (arr[i.1]'(size_eq.symm ▸ i.2)).1 = i

/-- Materialize a dependent function over `Fin n` into a flat `Array`. -/
def mkMemoFin {n : Nat} {P : Fin n → Type*} (g : (i : Fin n) → P i) : MemoFin P where
  arr := Array.ofFn fun i => ⟨i, g i⟩
  size_eq := Array.size_ofFn
  fst_eq i := by simp

/-- Read an entry of a materialized `MemoFin`. -/
def MemoFin.get {n : Nat} {P : Fin n → Type*} (m : MemoFin P) (i : Fin n) : P i :=
  (m.fst_eq i) ▸ (m.arr[i.1]'(m.size_eq.symm ▸ i.2)).2

private theorem eq_of_sigma_eq {α : Type*} {P : α → Type*} {a b : α} {x : P a} {y : P b}
    (h : (⟨a, x⟩ : Sigma P) = ⟨b, y⟩) (ha : a = b) : ha ▸ x = y := by
  cases ha; cases h; rfl

theorem MemoFin.get_mk {n : Nat} {P : Fin n → Type*} (g : (i : Fin n) → P i) (i : Fin n) :
    (mkMemoFin g).get i = g i :=
  eq_of_sigma_eq (Array.getElem_ofFn (f := fun j => (⟨j, g j⟩ : Sigma P)) _) _

/-- Applying a substitution to a term, eagerly materializing substituted children. -/
def subst (σ : Subst S α β) : ∀ {τ}, Term S α τ → Term S β τ
  | _, .var x => σ _ x
  | _, .app f hf ts =>
    let m := mkMemoFin fun i => subst σ (ts i)
    .app f hf m.get

@[simp] theorem subst_var (σ : Subst S α β) {τ : S.Srt} (x : α τ) :
    (Term.var x).subst σ = σ τ x := rfl

@[simp] theorem subst_app (σ : Subst S α β) {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    (Term.app f hf ts).subst σ = .app f hf fun i => (ts i).subst σ := by
  simp only [subst]
  congr 1
  funext i
  exact MemoFin.get_mk _ i

@[simp] theorem subst_id {τ : S.Srt} (t : Term S α τ) : t.subst idSubst = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih => rw [subst_app]; exact congrArg _ (funext fun i => ih i)

/-- Substitution composes: this is `(T θ) λ = T (θ λ)` of §2.2. -/
theorem subst_subst {τ : S.Srt} (t : Term S α τ) (σ : Subst S α β) (θ : Subst S β γ) :
    (t.subst σ).subst θ = t.subst fun υ x => (σ υ x).subst θ := by
  induction t with
  | var x => rfl
  | app f hf ts ih => rw [subst_app, subst_app, subst_app]; exact congrArg _ (funext fun i => ih i)

/-- **Renaming the variables and renaming them back is the identity.** A renaming of the variables
is a substitution like any other here; what makes it one is a second renaming undoing it, and that
is the only form the invertibility is ever used in. -/
theorem subst_ren_inv {ρ σ : ∀ τ : S.Srt, α τ → α τ}
    (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt} (t : Term S α τ) :
    (t.subst fun υ y => Term.var (ρ υ y)).subst (fun υ y => Term.var (σ υ y)) = t := by
  rw [Term.subst_subst]
  have h : (fun (υ : S.Srt) (x : α υ) =>
      (Term.var (ρ υ x) : Term S α υ).subst fun υ y => Term.var (σ υ y))
      = (Term.idSubst : Subst S α α) := by
    funext υ x
    rw [Term.subst_var, hinv]
  rw [h, Term.subst_id]

/-- **And so an invertible renaming is injective on terms.** -/
theorem subst_ren_injective {ρ σ : ∀ τ : S.Srt, α τ → α τ}
    (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {τ : S.Srt} {t u : Term S α τ}
    (h : (t.subst fun υ y => Term.var (ρ υ y)) = u.subst fun υ y => Term.var (ρ υ y)) : t = u := by
  rw [← subst_ren_inv hinv t, ← subst_ren_inv hinv u, h]

/-- A term without variables is unaffected by substitution. -/
theorem subst_eq_self [hα : ∀ τ, IsEmpty (α τ)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α α) : t.subst σ = t := by
  induction t with
  | var x => exact ((hα _).false x).elim
  | app f hf ts ih => rw [subst_app]; exact congrArg _ (funext fun i => ih i)

/-- The substitution sending the variable `x` (of sort `υ₀`) to `t`, and every other
variable to itself. -/
def substVar [DecidableEq (Sigma α)] {υ₀ : S.Srt}
    (x : α υ₀) (t : Term S α υ₀) : Subst S α α := fun υ w =>
  if h : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h).symm) t
  else .var w

@[simp] theorem substVar_self [DecidableEq (Sigma α)] {υ₀ : S.Srt}
    (x : α υ₀) (t : Term S α υ₀) : substVar x t υ₀ x = t := by
  simp [substVar]

/-- The substitution acting as `g` on the variables of sort `υ₀` and as the identity
elsewhere. -/
noncomputable def substAt [DecidableEq S.Srt] {υ₀ : S.Srt} (g : α υ₀ → Term S α υ₀) :
    Subst S α α := fun ν w =>
  if h : ν = υ₀ then cast (congrArg (Term S α) h.symm) (g (cast (congrArg α h) w))
  else .var w

@[simp] theorem substAt_self [DecidableEq S.Srt] {υ₀ : S.Srt} (g : α υ₀ → Term S α υ₀)
    (w : α υ₀) : substAt g υ₀ w = g w := by
  simp [substAt]

theorem substVar_of_ne [DecidableEq (Sigma α)] {υ₀ υ : S.Srt}
    (x : α υ₀) (t : Term S α υ₀) (w : α υ) (h : (⟨υ, w⟩ : Sigma α) ≠ ⟨υ₀, x⟩) :
    substVar x t υ w = .var w := by
  simp [substVar, h]

end Term

/-- `s` is a proper subterm of `t`. Subterms cross sorts, so the relation is heterogeneous
in both sorts. -/
inductive IsProperSubterm {S : Signature} {α : S.Srt → Type} :
    ∀ {τ τ' : S.Srt}, Term S α τ → Term S α τ' → Prop
  | /-- An argument is a proper subterm. -/
    direct {τ' : S.Srt} {f : S.Op} (hf : S.resSort f = τ')
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f)) :
      IsProperSubterm (ts i) (.app f hf ts)
  | /-- A proper subterm of an argument is a proper subterm. -/
    nested {τ' : S.Srt} {f : S.Op} (hf : S.resSort f = τ')
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f))
      {τ : S.Srt} {s : Term S α τ} :
      IsProperSubterm s (ts i) → IsProperSubterm s (.app f hf ts)

namespace IsProperSubterm

variable {S : Signature} {α : S.Srt → Type}

theorem trans {τ₁ τ₂ τ₃ : S.Srt} {a : Term S α τ₁} {b : Term S α τ₂} {c : Term S α τ₃}
    (hab : IsProperSubterm a b) (hbc : IsProperSubterm b c) : IsProperSubterm a c := by
  induction hbc with
  | direct hf ts i => exact IsProperSubterm.nested hf ts i hab
  | nested hf ts i _ ih => exact IsProperSubterm.nested hf ts i (ih hab)

theorem subst {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (h : IsProperSubterm u s) (σ : Subst S α α) :
    IsProperSubterm (u.subst σ) (s.subst σ) := by
  induction h with
  | direct hf ts i =>
    rw [Term.subst_app]; exact IsProperSubterm.direct hf (fun j => (ts j).subst σ) i
  | nested hf ts i _ ih =>
    rw [Term.subst_app]; exact IsProperSubterm.nested hf (fun j => (ts j).subst σ) i ih

theorem var_inv {τ τ' : S.Srt} {a : Term S α τ} {x : α τ'} :
    ¬ IsProperSubterm a (.var x) := by
  intro h; cases h

end IsProperSubterm

/-- `a` is `b` or a proper subterm of `b`. -/
inductive SubOrSelf {S : Signature} {α : S.Srt → Type} :
    ∀ {τ τ' : S.Srt}, Term S α τ → Term S α τ' → Prop
  | /-- The term itself. -/
    refl {τ : S.Srt} (t : Term S α τ) : SubOrSelf t t
  | /-- A proper subterm. -/
    proper {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'} :
      IsProperSubterm a b → SubOrSelf a b

namespace SubOrSelf

variable {S : Signature} {α : S.Srt → Type}

theorem var_inv {τ τ' : S.Srt} {a : Term S α τ} {x : α τ'} (h : SubOrSelf a (.var x)) :
    HEq a (Term.var x : Term S α τ') := by
  cases h with
  | refl _ => rfl
  | proper hp => exact absurd hp IsProperSubterm.var_inv

theorem app_inv {τ τ' : S.Srt} {a : Term S α τ} {f : S.Op} {hf : S.resSort f = τ'}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : SubOrSelf a (.app f hf ts)) :
    HEq a (Term.app f hf ts) ∨ ∃ i, SubOrSelf a (ts i) := by
  cases h with
  | refl _ => exact Or.inl HEq.rfl
  | proper hp =>
    cases hp with
    | direct _ ts i => exact Or.inr ⟨i, SubOrSelf.refl _⟩
    | nested _ ts i hi => exact Or.inr ⟨i, SubOrSelf.proper hi⟩

theorem subst {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (h : SubOrSelf u s) (σ : Subst S α α) : SubOrSelf (u.subst σ) (s.subst σ) := by
  cases h with
  | refl _ => exact SubOrSelf.refl _
  | proper hp => exact SubOrSelf.proper (hp.subst σ)

end SubOrSelf

section Occurrences

variable {S : Signature} {α : S.Srt → Type}

/-! ## Occurrences of a symbol -/

/-- `h` occurs in the term. -/
inductive Occurs (h : S.Op) : ∀ {τ : S.Srt}, Term S α τ → Prop
  | /-- At the root. -/
    head {τ : S.Srt} (hf : S.resSort h = τ)
      (ts : (i : Fin (S.arity h)) → Term S α (S.argSort h i)) : Occurs h (.app h hf ts)
  | /-- In an argument. -/
    arg {τ : S.Srt} {f : S.Op} {hf : S.resSort f = τ}
      (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) (i : Fin (S.arity f)) :
      Occurs h (ts i) → Occurs h (.app f hf ts)

theorem Occurs.var_inv {h : S.Op} {τ : S.Srt} {x : α τ} :
    ¬ Occurs h (.var x : Term S α τ) := by
  intro hc; cases hc

theorem Occurs.app_inv {h f : S.Op} {τ : S.Srt} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (hocc : Occurs h (.app f hf ts)) : f = h ∨ ∃ i, Occurs h (ts i) := by
  cases hocc with
  | head _ _ => exact Or.inl rfl
  | arg _ i hi => exact Or.inr ⟨i, hi⟩

/-- **A symbol occurring in a substituted term occurs in the term or in the substitution.** -/
theorem occurs_subst {f : S.Op} {τ : S.Srt} {t : Term S α τ} {σ : Subst S α α}
    (h : Occurs f (t.subst σ)) :
    Occurs f t ∨ ∃ (υ : S.Srt) (x : α υ), Occurs f (σ υ x) := by
  induction t with
  | var x => exact Or.inr ⟨_, x, h⟩
  | app g hg ts ih =>
    rw [Term.subst_app] at h
    cases h with
    | head _ _ => exact Or.inl (Occurs.head hg ts)
    | arg _ i hi =>
      rcases ih i hi with h' | h'
      · exact Or.inl (Occurs.arg ts i h')
      · exact Or.inr h'

/-- **A symbol of what `substVar` puts somewhere is a symbol of the term it puts.** -/
theorem occurs_substVar [DecidableEq (Sigma α)] {f : S.Op} {υ₀ : S.Srt} {x : α υ₀}
    {t : Term S α υ₀} {υ : S.Srt} {w : α υ} (h : Occurs f (Term.substVar x t υ w)) :
    Occurs f t := by
  by_cases hw : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hx⟩ := Sigma.mk.injEq .. ▸ hw
    cases eq_of_heq hx
    rwa [Term.substVar_self] at h
  · rw [Term.substVar_of_ne _ _ _ hw] at h
    exact absurd h Occurs.var_inv

/-- **And a variable-for-variable substitution neither loses nor invents symbols.** -/
theorem occurs_subst_var_iff {f : S.Op} {τ : S.Srt} {t : Term S α τ}
    {g : ∀ υ : S.Srt, α υ → α υ} :
    Occurs f (t.subst fun υ x => Term.var (g υ x)) ↔ Occurs f t := by
  induction t with
  | var x => exact ⟨fun h => absurd h Occurs.var_inv, fun h => absurd h Occurs.var_inv⟩
  | app g' hg ts ih =>
    rw [Term.subst_app]
    constructor
    · intro h
      cases h with
      | head _ _ => exact Occurs.head hg ts
      | arg _ i hi => exact Occurs.arg ts i ((ih i).mp hi)
    · intro h
      cases h with
      | head _ _ => exact Occurs.head hg _
      | arg _ i hi => exact Occurs.arg _ i ((ih i).mpr hi)

end Occurrences

end Preliminaires
