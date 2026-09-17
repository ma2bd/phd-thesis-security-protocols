import Preliminaires.Rewriting
import Mathlib.Order.WellFounded

/-!
# A counterexample to Proposition 2.6 of the thesis

Proposition 2.6 claims that for a convergent `R`,

  `R' = { l → r↓ | (l → r) ∈ R and l is (R \ {l → r})-reduced }`

is convergent, interreduced and generates the same equational theory.

Take the ground system over three constants

  `R₀ = { a → b, a → c, b → c }`,

which is convergent. Each of the two rules with left-hand side `a` makes `a` reducible
for the other, so both are dropped and `R' = { b → c }`. Then `a =_R₀ c` while
`a ≠_R' c`: `R'` does not generate the same theory.

This file proves exactly that. The fix is the `VariantFree` hypothesis (or, equivalently,
normalising right-hand sides *before* filtering, which merges the two `a`-rules).
-/

namespace Preliminaires.Counterexample

open Preliminaires ARS

/-- A signature with three constants. -/
def three : Signature := ⟨Fin 3, fun _ => 0⟩

/-- Ground terms over `three`. -/
abbrev G := Term three Empty

/-- The `i`-th constant. -/
def cst (i : Fin 3) : G := .app i Fin.elim0

/-- The constant `a`. -/
def ca : G := cst 0

/-- The constant `b`. -/
def cb : G := cst 1

/-- The constant `c`. -/
def cc : G := cst 2

/-- Reads off which constant a ground term is. -/
def idx : G → Fin 3
  | .var x => x.elim
  | .app f _ => f

@[simp] theorem idx_cst (i : Fin 3) : idx (cst i) = i := rfl

theorem cst_ne {i j : Fin 3} (h : i ≠ j) : cst i ≠ cst j := fun he => h (by
  have := congrArg idx he; simpa using this)

theorem ca_ne_cb : ca ≠ cb := cst_ne (by decide)
theorem ca_ne_cc : ca ≠ cc := cst_ne (by decide)
theorem cb_ne_cc : cb ≠ cc := cst_ne (by decide)

/-! ## Over this signature, a rewrite step is exactly a rule -/

/-- Every step is a rule applied at the root: there are no arguments to rewrite inside,
and substitution does nothing on ground terms. -/
theorem step_iff_mem {R : Rules three Empty} {s t : G} : Step R s t ↔ (s, t) ∈ R := by
  constructor
  · intro h
    cases h with
    | rule σ hr => rwa [Term.subst_eq_self, Term.subst_eq_self]
    | congr i _ _ => exact i.elim0
  · exact Step.of_mem

theorem normal_iff {R : Rules three Empty} {s : G} :
    Normal (Step R) s ↔ ∀ t, (s, t) ∉ R := by
  constructor
  · intro h t hmem; exact h t (step_iff_mem.mpr hmem)
  · intro h t hst; exact h t (step_iff_mem.mp hst)

/-! ## The system `R₀ = {a → b, a → c, b → c}` -/

/-- The three rules. -/
def R₀ : Rules three Empty := {(ca, cb), (ca, cc), (cb, cc)}

theorem mem_R₀ {p : G × G} : p ∈ R₀ ↔ p = (ca, cb) ∨ p = (ca, cc) ∨ p = (cb, cc) := by
  simp [R₀]

/-- Componentwise form, convenient for case analysis. -/
theorem mem_R₀' {s t : G} :
    ((s, t) ∈ R₀) ↔ (s = ca ∧ t = cb) ∨ (s = ca ∧ t = cc) ∨ (s = cb ∧ t = cc) := by
  simp [R₀, Prod.ext_iff]

/-- A measure witnessing termination: `a ↦ 2`, `b ↦ 1`, `c ↦ 0`. -/
def measure (t : G) : Nat :=
  if idx t = 0 then 2 else if idx t = 1 then 1 else 0

theorem measure_decreasing {s t : G} (h : Step R₀ s t) : measure t < measure s := by
  rw [step_iff_mem, mem_R₀'] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem R₀_terminating : Terminating (Step R₀) :=
  Subrelation.wf (fun h => measure_decreasing h) (InvImage.wf measure wellFounded_lt)

theorem R₀_locallyConfluent : LocallyConfluent (Step R₀) := by
  have hbc : Relation.ReflTransGen (Step R₀) cb cc :=
    .single (step_iff_mem.mpr (mem_R₀'.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  intro s t u hst hsu
  rw [step_iff_mem, mem_R₀'] at hst hsu
  rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hsu with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact ⟨cb, .refl, .refl⟩
  · exact ⟨cc, hbc, .refl⟩
  · exact absurd h ca_ne_cb
  · exact ⟨cc, .refl, hbc⟩
  · exact ⟨cc, .refl, .refl⟩
  · exact absurd h ca_ne_cb
  · exact absurd h.symm ca_ne_cb
  · exact absurd h.symm ca_ne_cb
  · exact ⟨cc, .refl, .refl⟩

/-- `R₀` is convergent, so Proposition 2.6 applies to it. -/
theorem R₀_convergent : Convergent (Step R₀) :=
  ⟨R₀_terminating, newman R₀_terminating R₀_locallyConfluent⟩

/-! ## The thesis' construction drops both `a`-rules -/

theorem ca_not_normal_without_ab : ¬ Normal (Step (R₀ \ {((ca, cb) : G × G)})) ca := by
  rw [normal_iff]
  intro h
  exact h cc ⟨mem_R₀'.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by simp [Prod.ext_iff, cb_ne_cc.symm]⟩

theorem ca_not_normal_without_ac : ¬ Normal (Step (R₀ \ {((ca, cc) : G × G)})) ca := by
  rw [normal_iff]
  intro h
  exact h cb ⟨mem_R₀'.mpr (Or.inl ⟨rfl, rfl⟩), by simp [Prod.ext_iff, cb_ne_cc]⟩

theorem cb_normal_without_bc : Normal (Step (R₀ \ {((cb, cc) : G × G)})) cb := by
  rw [normal_iff]
  rintro t ⟨hmem, hne⟩
  rw [mem_R₀'] at hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨_, rfl⟩
  · exact absurd h.symm ca_ne_cb
  · exact absurd h.symm ca_ne_cb
  · exact hne rfl

/-- The system produced by the thesis' construction is `{b → c↓}`: both rules for `a`
are gone. -/
theorem thesisReduct_R₀ (nf : G → G) : thesisReduct R₀ nf = {((cb, nf cc) : G × G)} := by
  ext q
  constructor
  · rintro ⟨p, hp, hnormal, rfl⟩
    rw [mem_R₀] at hp
    rcases hp with rfl | rfl | rfl
    · exact absurd hnormal ca_not_normal_without_ab
    · exact absurd hnormal ca_not_normal_without_ac
    · rfl
  · rintro rfl
    exact ⟨(cb, cc), mem_R₀'.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), cb_normal_without_bc, rfl⟩

/-- `R₀` is exactly what the corrected statement excludes: the two rules for `a` have
left-hand sides that are variants (they are equal), so `R₀` is not `VariantFree`. -/
theorem R₀_not_variantFree : ¬ VariantFree R₀ := by
  intro h
  have hvar : IsVariant ca ca :=
    ⟨⟨Term.var, (Term.subst_id ca).symm⟩, ⟨Term.var, (Term.subst_id ca).symm⟩⟩
  have := h (ca, cb) (mem_R₀'.mpr (Or.inl ⟨rfl, rfl⟩))
    (ca, cc) (mem_R₀'.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hvar
  rw [Prod.mk.injEq] at this
  exact cb_ne_cc this.2

/-! ## Hence the theory changes -/

/-- An invariant of a rewriting system is an invariant of its equational theory. -/
theorem conv_invariant {R : Rules three Empty} (P : G → Prop)
    (hstep : ∀ s t, Step R s t → (P s ↔ P t)) {s t : G} (h : Conv R s t) : P s ↔ P t := by
  induction h with
  | rel x y hxy => exact hstep x y hxy
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz

/-- **The counterexample.** `R₀` is convergent, but the system `R'` built by
Proposition 2.6 does not generate the same equational theory: `a =_R₀ c` and `a ≠_R' c`.

`hnf` says only that the normalisation function does not rename `c`, which any genuine
normalisation function satisfies, since `c` is `R₀`-normal. -/
theorem thesisReduct_changes_theory (nf : G → G) (hnf : nf cc = cc) :
    Convergent (Step R₀) ∧ Conv R₀ ca cc ∧ ¬ Conv (thesisReduct R₀ nf) ca cc := by
  refine ⟨R₀_convergent,
    .rel _ _ (step_iff_mem.mpr (mem_R₀'.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_⟩
  intro hconv
  -- being equal to `a` is invariant for `R' = {b → c}`, but `a` and `c` differ on it
  have : (ca = ca) ↔ (cc = ca) := by
    refine conv_invariant (fun t => t = ca) (fun s t hst => ?_) hconv
    rw [step_iff_mem, thesisReduct_R₀ nf, Set.mem_singleton_iff, Prod.mk.injEq] at hst
    obtain ⟨rfl, rfl⟩ := hst
    rw [hnf]
    exact iff_of_false ca_ne_cb.symm ca_ne_cc.symm
  exact ca_ne_cc (this.mp rfl).symm

end Preliminaires.Counterexample
