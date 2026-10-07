import Mathlib.Logic.Relation

/-!
# Abstract rewriting systems

The abstract half of §2.3 of the thesis (chapter 2, *Préliminaires*): termination,
(local) confluence, normal forms, Newman's lemma, and the Church–Rosser property.

Nothing here mentions terms: everything is stated for an arbitrary relation, exactly as
the thesis does when it says "les notions usuelles" of rewriting.

Mathlib supplies the closures (`Relation.ReflTransGen`, `Relation.EqvGen`); it does not
supply Newman's lemma, which is proved here.
-/

namespace Preliminaires.ARS

open Relation

variable {α : Type*} (r : α → α → Prop)

/-- `a` and `b` reduce to a common term. -/
def Joinable (a b : α) : Prop :=
  ∃ c, ReflTransGen r a c ∧ ReflTransGen r b c

/-- Confluence: `←* · →*` is contained in `→* · ←*`. -/
def Confluent : Prop :=
  ∀ a b c, ReflTransGen r a b → ReflTransGen r a c → Joinable r b c

/-- Local confluence: one step on each side can be joined. -/
def LocallyConfluent : Prop :=
  ∀ a b c, r a b → r a c → Joinable r b c

/-- Termination: there is no infinite rewrite sequence `a₀ → a₁ → ⋯`.

Stated as well-foundedness of the converse relation, which is what makes it usable for
well-founded induction. -/
def Terminating : Prop :=
  WellFounded (fun b a => r a b)

/-- `a` is in normal form: no rule applies to it. -/
def Normal (a : α) : Prop :=
  ∀ b, ¬ r a b

/-- `b` is a normal form of `a`. -/
def NormalFormOf (a b : α) : Prop :=
  ReflTransGen r a b ∧ Normal r b

/-- Convergence: terminating and confluent. -/
def Convergent : Prop :=
  Terminating r ∧ Confluent r

variable {r}

/-- Induction along a terminating relation: to prove `C a` it suffices to prove `C x`
assuming `C y` for every `y` reachable from `x` in one step. -/
theorem Terminating.induction {C : α → Prop} (h : Terminating r) (a : α)
    (ind : ∀ x, (∀ y, r x y → C y) → C x) : C a :=
  WellFounded.induction h a ind

theorem Joinable.refl (a : α) : Joinable r a a :=
  ⟨a, .refl, .refl⟩

theorem Joinable.symm {a b : α} (h : Joinable r a b) : Joinable r b a := by
  obtain ⟨c, hac, hbc⟩ := h
  exact ⟨c, hbc, hac⟩

/-- A normal term reduces only to itself. -/
theorem Normal.eq_of_reflTransGen {a b : α} (ha : Normal r a) (h : ReflTransGen r a b) :
    a = b := by
  rcases h.cases_head with rfl | ⟨c, hac, _⟩
  · rfl
  · exact absurd hac (ha c)

/-- **A terminating relation has no cycles.** -/
theorem Terminating.not_transGen_self (h : Terminating r) (x : α) :
    ¬ Relation.TransGen r x x := by
  refine h.induction (C := fun x => ¬ Relation.TransGen r x x) x ?_
  intro z ih hcyc
  obtain ⟨y, hzy, hyz⟩ := Relation.TransGen.head'_iff.mp hcyc
  exact ih y hzy (Relation.TransGen.tail' hyz hzy)

/-- In particular it is irreflexive: nothing reduces to itself. -/
theorem Terminating.irrefl (h : Terminating r) {a : α} : ¬ r a a :=
  fun hc => h.not_transGen_self a (Relation.TransGen.single hc)

/-- **So two terms that reduce to each other are equal.** This is what reads a *strict* decrease
off a reduction: a value that reduces to another and back has not moved. -/
theorem Terminating.eq_of_reflTransGen (h : Terminating r) {a b : α} (hab : ReflTransGen r a b)
    (hba : ReflTransGen r b a) : a = b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hpos
  · rfl
  · exact absurd (hpos.trans_right hba) (h.not_transGen_self _)

/-- **Newman's lemma**: a terminating, locally confluent relation is confluent. -/
theorem newman (hterm : Terminating r) (hloc : LocallyConfluent r) : Confluent r := by
  intro a
  refine hterm.induction
    (C := fun a => ∀ b c, ReflTransGen r a b → ReflTransGen r a c → Joinable r b c) a ?_
  clear a
  intro a ih b c hab hac
  rcases hab.cases_head with rfl | ⟨b₁, hab₁, hb₁b⟩
  · exact ⟨c, hac, .refl⟩
  rcases hac.cases_head with rfl | ⟨c₁, hac₁, hc₁c⟩
  · exact ⟨b, .refl, hab⟩
  -- join the two one-step reducts, then use the induction hypothesis twice
  obtain ⟨d, hb₁d, hc₁d⟩ := hloc a b₁ c₁ hab₁ hac₁
  obtain ⟨e, hbe, hde⟩ := ih b₁ hab₁ b d hb₁b hb₁d
  obtain ⟨f, hcf, hef⟩ := ih c₁ hac₁ c e hc₁c (hc₁d.trans hde)
  exact ⟨f, hbe.trans hef, hcf⟩

/-- A terminating relation has normal forms. -/
theorem exists_normalForm (hterm : Terminating r) (a : α) : ∃ b, NormalFormOf r a b := by
  refine hterm.induction (C := fun a => ∃ b, NormalFormOf r a b) a ?_
  clear a
  intro a ih
  by_cases h : ∃ b, r a b
  · obtain ⟨b, hab⟩ := h
    obtain ⟨c, hbc, hc⟩ := ih b hab
    exact ⟨c, .head hab hbc, hc⟩
  · exact ⟨a, .refl, fun b hb => h ⟨b, hb⟩⟩

/-- **Reduction is conversion**: the direction of Church–Rosser that needs no hypothesis. -/
theorem eqvGen_of_reflTransGen {a b : α} (h : ReflTransGen r a b) : EqvGen r a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- Under confluence, normal forms are unique. -/
theorem normalFormOf_unique (hconf : Confluent r) {a b₁ b₂ : α}
    (h₁ : NormalFormOf r a b₁) (h₂ : NormalFormOf r a b₂) : b₁ = b₂ := by
  obtain ⟨d, h₁d, h₂d⟩ := hconf a b₁ b₂ h₁.1 h₂.1
  rw [h₁.2.eq_of_reflTransGen h₁d, h₂.2.eq_of_reflTransGen h₂d]

/-- Church–Rosser: under confluence, convertible terms are joinable.

This is the direction the thesis uses implicitly whenever it argues "par confluence"
from an equality `=_R`. -/
theorem joinable_of_eqvGen (hconf : Confluent r) {a b : α} (h : EqvGen r a b) :
    Joinable r a b := by
  induction h with
  | rel x y hxy => exact ⟨y, .single hxy, .refl⟩
  | refl x => exact Joinable.refl x
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz =>
    obtain ⟨d, hxd, hyd⟩ := ihxy
    obtain ⟨e, hye, hze⟩ := ihyz
    obtain ⟨f, hdf, hef⟩ := hconf y d e hyd hye
    exact ⟨f, hxd.trans hdf, hze.trans hef⟩

/-- Convertible normal terms are equal: the form in which uniqueness of normal forms is
used throughout chapter 2. -/
theorem eq_of_eqvGen_of_normal (hconf : Confluent r) {a b : α}
    (ha : Normal r a) (hb : Normal r b) (h : EqvGen r a b) : a = b := by
  obtain ⟨c, hac, hbc⟩ := joinable_of_eqvGen hconf h
  rw [ha.eq_of_reflTransGen hac, hb.eq_of_reflTransGen hbc]

end Preliminaires.ARS
