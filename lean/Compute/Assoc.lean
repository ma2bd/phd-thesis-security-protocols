import Compute.DecEq

/-!
# Substitutions as data

`Subst S α β = ∀ τ, α τ → Term S β τ` is a *function*, which an algorithm cannot build, compare or
return. What the matcher and the unifier produce is an association list, read as a function that is
the identity off its domain.

The one lemma everything downstream wants is `toSubst_eq_var_of_not_mem_dom`: the denoted
substitution fixes every variable the list does not mention, which is §4.1's convention that a
unifier's **support** is what it records (`hsupp`, and `Subst.SuppIn`).
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **A substitution as data.** -/
abbrev Assoc (S : Signature) (α : S.Srt → Type) : Type :=
  List ((τ : S.Srt) × α τ × Term S α τ)

namespace Assoc

/-- The variables the list mentions. -/
def dom (σ : Assoc S α) : List (Sigma α) := List.map (fun p => ⟨p.1, p.2.1⟩) σ

@[simp] theorem dom_nil : Assoc.dom ([] : Assoc S α) = [] := rfl

@[simp] theorem dom_cons (p : (τ : S.Srt) × α τ × Term S α τ) (σ : Assoc S α) :
    Assoc.dom (p :: σ) = ⟨p.1, p.2.1⟩ :: Assoc.dom σ := rfl

/-! ## Agreeing with a substitution

The matcher's accumulator is a partial record of a substitution it is reconstructing. What makes the
reconstruction correct is that every entry already in the list records that substitution's value —
a condition on the list's **entries**, so consing maintains it — and consing is all the matcher
does.
-/

/-- **The list records `θ`'s values**: every entry holds the value `θ` gives its variable. -/
def Agrees (θ : Subst S α α) (acc : Assoc S α) : Prop :=
  ∀ p ∈ acc, p.2.2 = θ p.1 p.2.1

@[simp] theorem agrees_nil (θ : Subst S α α) : Assoc.Agrees θ ([] : Assoc S α) := by
  simp [Agrees]

theorem agrees_cons {θ : Subst S α α} {acc : Assoc S α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    (ht : t = θ τ x) (hacc : Assoc.Agrees θ acc) :
    Assoc.Agrees θ ((⟨τ, x, t⟩ : (υ : S.Srt) × α υ × Term S α υ) :: acc) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ht
  · exact hacc p hp


variable [DecidableEq (Sigma α)]

/-- The entry for a variable, if the list has one. -/
def find? (σ : Assoc S α) (τ : S.Srt) (x : α τ) : Option (Term S α τ) :=
  List.findSome? (fun p =>
    if h : (⟨p.1, p.2.1⟩ : Sigma α) = ⟨τ, x⟩ then
      some (cast (congrArg (Term S α) (congrArg Sigma.fst h)) p.2.2)
    else none) σ

/-- **The substitution the list denotes**: the identity off its domain. -/
def toSubst (σ : Assoc S α) : Subst S α α :=
  fun τ x => (Assoc.find? σ τ x).getD (Term.var x)

@[simp] theorem find?_nil {τ : S.Srt} {x : α τ} :
    Assoc.find? ([] : Assoc S α) τ x = none := rfl

theorem find?_cons_self {τ : S.Srt} (x : α τ) (t : Term S α τ) (σ : Assoc S α) :
    Assoc.find? ((⟨τ, x, t⟩ : (υ : S.Srt) × α υ × Term S α υ) :: σ) τ x = some t := by
  simp [find?]

theorem find?_cons_of_ne {p : (υ : S.Srt) × α υ × Term S α υ} {σ : Assoc S α} {τ : S.Srt}
    {x : α τ} (h : (⟨p.1, p.2.1⟩ : Sigma α) ≠ ⟨τ, x⟩) :
    Assoc.find? (p :: σ) τ x = Assoc.find? σ τ x := by
  simp [find?, h]

/-- **A variable the list does not mention is one it has no entry for.** -/
theorem find?_eq_none_of_not_mem_dom {σ : Assoc S α} {τ : S.Srt} {x : α τ}
    (h : (⟨τ, x⟩ : Sigma α) ∉ Assoc.dom σ) : Assoc.find? σ τ x = none := by
  induction σ with
  | nil => rfl
  | cons p rest ih =>
    rw [dom_cons, List.mem_cons, not_or] at h
    rw [find?_cons_of_ne (Ne.symm h.1)]
    exact ih h.2

/-- **So the denoted substitution fixes it** — §4.1's convention on a unifier's support. -/
theorem toSubst_eq_var_of_not_mem_dom {σ : Assoc S α} {τ : S.Srt} {x : α τ}
    (h : (⟨τ, x⟩ : Sigma α) ∉ Assoc.dom σ) : Assoc.toSubst σ τ x = Term.var x := by
  rw [toSubst, find?_eq_none_of_not_mem_dom h, Option.getD_none]

theorem toSubst_of_find?_eq_some {σ : Assoc S α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    (h : Assoc.find? σ τ x = some t) : Assoc.toSubst σ τ x = t := by
  rw [toSubst, h, Option.getD_some]

@[simp] theorem toSubst_nil {τ : S.Srt} (x : α τ) :
    Assoc.toSubst ([] : Assoc S α) τ x = Term.var x := rfl

theorem toSubst_cons_self {τ : S.Srt} (x : α τ) (t : Term S α τ) (σ : Assoc S α) :
    Assoc.toSubst ((⟨τ, x, t⟩ : (υ : S.Srt) × α υ × Term S α υ) :: σ) τ x = t :=
  toSubst_of_find?_eq_some (find?_cons_self x t σ)

theorem toSubst_cons_of_ne {p : (υ : S.Srt) × α υ × Term S α υ} {σ : Assoc S α} {τ : S.Srt}
    {x : α τ} (h : (⟨p.1, p.2.1⟩ : Sigma α) ≠ ⟨τ, x⟩) :
    Assoc.toSubst (p :: σ) τ x = Assoc.toSubst σ τ x := by
  rw [toSubst, toSubst, find?_cons_of_ne h]

/-- **A variable with an entry is one the list mentions.** -/
theorem mem_dom_of_find?_eq_some {σ : Assoc S α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    (h : Assoc.find? σ τ x = some t) : (⟨τ, x⟩ : Sigma α) ∈ Assoc.dom σ := by
  induction σ with
  | nil => simp at h
  | cons p rest ih =>
    rw [dom_cons, List.mem_cons]
    by_cases hp : (⟨p.1, p.2.1⟩ : Sigma α) = ⟨τ, x⟩
    · exact Or.inl hp.symm
    · rw [find?_cons_of_ne hp] at h
      exact Or.inr (ih h)

/-- **And a lookup returns the entry it finds**, when the list mentions no variable twice. -/
theorem find?_eq_some_of_mem {σ : Assoc S α} (hnd : (Assoc.dom σ).Nodup)
    {p : (τ : S.Srt) × α τ × Term S α τ} (hp : p ∈ σ) :
    Assoc.find? σ p.1 p.2.1 = some p.2.2 := by
  induction σ with
  | nil => simp at hp
  | cons q rest ih =>
    rw [dom_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp
    · exact find?_cons_self p.2.1 p.2.2 rest
    · have hq : (⟨q.1, q.2.1⟩ : Sigma α) ≠ ⟨p.1, p.2.1⟩ := by
        intro hc
        exact hnd.1 (hc ▸ List.mem_map_of_mem (f := fun r => (⟨r.1, r.2.1⟩ : Sigma α)) hp)
      rw [find?_cons_of_ne hq]
      exact ih hnd.2 hp

/-- **The entry a lookup returns is one of the list's own**, head included. -/
theorem mem_of_find?_eq_some {σ : Assoc S α} {τ : S.Srt} {x : α τ} {t : Term S α τ}
    (h : Assoc.find? σ τ x = some t) :
    (⟨τ, x, t⟩ : (υ : S.Srt) × α υ × Term S α υ) ∈ σ := by
  induction σ with
  | nil => simp at h
  | cons p rest ih =>
    rw [List.mem_cons]
    by_cases hp : (⟨p.1, p.2.1⟩ : Sigma α) = ⟨τ, x⟩
    · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hp
      cases eq_of_heq hz
      have hps : Assoc.find? (p :: rest) p.1 p.2.1 = some p.2.2 :=
        find?_cons_self p.2.1 p.2.2 rest
      exact Or.inl (by rw [Option.some_inj.mp (h.symm.trans hps)])
    · rw [find?_cons_of_ne hp] at h
      exact Or.inr (ih h)

/-- **And a variable with no entry is one the list does not mention** — the converse. -/
theorem not_mem_dom_of_find?_eq_none {σ : Assoc S α} {τ : S.Srt} {x : α τ}
    (h : Assoc.find? σ τ x = none) : (⟨τ, x⟩ : Sigma α) ∉ Assoc.dom σ := by
  induction σ with
  | nil => simp
  | cons p rest ih =>
    rw [dom_cons, List.mem_cons, not_or]
    by_cases hp : (⟨p.1, p.2.1⟩ : Sigma α) = ⟨τ, x⟩
    · obtain ⟨rfl, hz⟩ := Sigma.mk.injEq .. ▸ hp
      cases eq_of_heq hz
      rw [show p = ⟨p.1, p.2.1, p.2.2⟩ from rfl, find?_cons_self] at h
      exact absurd h (by simp)
    · rw [find?_cons_of_ne hp] at h
      exact ⟨Ne.symm hp, ih h⟩

/-- **Extending a list at the front leaves it alone on its own domain**, as soon as the extension's
domain is disjoint from it. This is what makes the matcher's accumulator stable: an equation checked
against the bindings found so far stays checked as more are found. -/
theorem toSubst_append_of_disjoint {δ acc : Assoc S α}
    (h : ∀ p ∈ Assoc.dom δ, p ∉ Assoc.dom acc) {τ : S.Srt} {x : α τ}
    (hx : (⟨τ, x⟩ : Sigma α) ∈ Assoc.dom acc) :
    Assoc.toSubst (δ ++ acc) τ x = Assoc.toSubst acc τ x := by
  induction δ with
  | nil => rfl
  | cons p rest ih =>
    have hp : (⟨p.1, p.2.1⟩ : Sigma α) ≠ ⟨τ, x⟩ := by
      intro hc
      exact h ⟨p.1, p.2.1⟩ (by simp) (hc ▸ hx)
    rw [List.cons_append, toSubst_cons_of_ne hp]
    exact ih fun q hq => h q (by simp [hq])

/-- **What a lookup returns is `θ`'s value**, when the list agrees with `θ`. -/
theorem eq_of_find?_eq_some_of_agrees {θ : Subst S α α} {acc : Assoc S α}
    (hacc : Assoc.Agrees θ acc) {τ : S.Srt} {x : α τ}
    {t : Term S α τ} (h : Assoc.find? acc τ x = some t) : t = θ τ x :=
  hacc _ (mem_of_find?_eq_some h)

end Assoc

end Compute
