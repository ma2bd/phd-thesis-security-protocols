import Preliminaires.Rewriting
import Mathlib.Order.WellFounded

/-!
# A counterexample to `prop:syst_canoniques` of the thesis

`prop:syst_canoniques` claims that for a convergent `R`,

  `R' = { l → r↓ | (l → r) ∈ R and l is (R \ {l → r})-reduced }`

is convergent, interreduced and generates the same equational theory.

Take the ground system over three constants

  `R₀ = { a → b, a → c, b → c }`,

which is convergent. Each of the two rules with left-hand side `a` makes `a` reducible for
the other, so both are dropped and `R' = { b → c }`. Then `a =_R₀ c` while `a ≠_R' c`.

The signature has a single sort, so this is also a sanity check that the many-sorted
development specialises correctly to the unsorted case.
-/

namespace Preliminaires.Counterexample

open Preliminaires

/-- A signature with one sort and three constants. -/
def three : Signature where
  Srt := Unit
  Op := Fin 3
  arity := fun _ => 0
  argSort := fun _ i => i.elim0
  resSort := fun _ => ()
  cst := fun _ => 0
  cst_arity := fun _ => rfl
  cst_sort := fun _ => rfl

/-- No variables. -/
abbrev V : three.Srt → Type := fun _ => Empty

instance : ∀ τ, IsEmpty (V τ) := fun _ => inferInstance

/-- Ground terms over `three`. -/
abbrev G := Term three V ()

/-- The `i`-th constant. -/
def cst (i : Fin 3) : G := .app i rfl (fun j => j.elim0)

/-- The constant `a`. -/
def ca : G := cst 0

/-- The constant `b`. -/
def cb : G := cst 1

/-- The constant `c`. -/
def cc : G := cst 2

/-- Reads off which constant a ground term is. -/
def idx : G → Fin 3
  | .var x => x.elim
  | .app f _ _ => f

@[simp] theorem idx_cst (i : Fin 3) : idx (cst i) = i := by simp [idx, cst]

theorem cst_ne {i j : Fin 3} (h : i ≠ j) : cst i ≠ cst j := fun he => h (by
  have := congrArg idx he; simpa using this)

theorem ca_ne_cb : ca ≠ cb := cst_ne (by decide)
theorem ca_ne_cc : ca ≠ cc := cst_ne (by decide)
theorem cb_ne_cc : cb ≠ cc := cst_ne (by decide)

/-! ## Over this signature, a rewrite step is exactly a rule -/

theorem step_iff_mem {R : Rules three V} {τ : three.Srt} {s t : Term three V τ} :
    Step R s t ↔ (⟨τ, s, t⟩ : Rule three V) ∈ R := by
  constructor
  · intro h
    cases h with
    | rule σ hr =>
      rw [Term.subst_eq_self, Term.subst_eq_self]
      exact hr
    | congr i _ _ => exact i.elim0
  · intro h
    exact Step.of_mem (p := ⟨τ, s, t⟩) h

theorem normal_iff {R : Rules three V} {τ : three.Srt} {s : Term three V τ} :
    Normal R s ↔ ∀ t, (⟨τ, s, t⟩ : Rule three V) ∉ R := by
  constructor
  · intro h t hmem; exact h t (step_iff_mem.mpr hmem)
  · intro h t hst; exact h t (step_iff_mem.mp hst)

/-! ## The system `R₀ = {a → b, a → c, b → c}` -/

/-- The three rules. -/
def R₀ : Rules three V :=
  {(⟨(), ca, cb⟩ : Rule three V), ⟨(), ca, cc⟩, ⟨(), cb, cc⟩}

theorem mem_R₀ {s t : G} :
    ((⟨(), s, t⟩ : Rule three V) ∈ R₀) ↔
      (s = ca ∧ t = cb) ∨ (s = ca ∧ t = cc) ∨ (s = cb ∧ t = cc) := by
  simp [R₀, Sigma.ext_iff, Prod.ext_iff]
  tauto

/-- A measure witnessing termination: `a ↦ 2`, `b ↦ 1`, `c ↦ 0`. -/
def measure (t : G) : Nat := if idx t = 0 then 2 else if idx t = 1 then 1 else 0

@[simp] theorem measure_ca : measure ca = 2 := by simp [measure, ca]
@[simp] theorem measure_cb : measure cb = 1 := by simp [measure, cb]
@[simp] theorem measure_cc : measure cc = 0 := by simp [measure, cc]

theorem measure_decreasing {s t : G} (h : Step R₀ s t) : measure t < measure s := by
  rcases mem_R₀.mp (step_iff_mem.mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

theorem R₀_terminating : Terminating R₀ := fun _ =>
  Subrelation.wf (fun h => measure_decreasing h) (InvImage.wf measure wellFounded_lt)

theorem R₀_locallyConfluent : LocallyConfluent R₀ := by
  have hbc : Relation.ReflTransGen (Step R₀) cb cc :=
    .single (step_iff_mem.mpr (mem_R₀.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
  rintro ⟨⟩ s t u hst hsu
  replace hst := mem_R₀.mp (step_iff_mem.mp hst)
  replace hsu := mem_R₀.mp (step_iff_mem.mp hsu)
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

/-- `R₀` is convergent, so `prop:syst_canoniques` applies to it. -/
theorem R₀_convergent : Convergent R₀ :=
  ⟨R₀_terminating, newman R₀_terminating R₀_locallyConfluent⟩

/-! ## The thesis' construction drops both `a`-rules -/

theorem ca_not_normal_without_ab :
    ¬ Normal (R₀ \ {(⟨(), ca, cb⟩ : Rule three V)}) ca := by
  intro h
  exact normal_iff.mp h cc ⟨mem_R₀.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), by
    simp [Sigma.ext_iff, Prod.ext_iff, cb_ne_cc.symm]⟩

theorem ca_not_normal_without_ac :
    ¬ Normal (R₀ \ {(⟨(), ca, cc⟩ : Rule three V)}) ca := by
  intro h
  exact normal_iff.mp h cb ⟨mem_R₀.mpr (Or.inl ⟨rfl, rfl⟩), by
    simp [Sigma.ext_iff, Prod.ext_iff, cb_ne_cc]⟩

theorem cb_normal_without_bc :
    Normal (R₀ \ {(⟨(), cb, cc⟩ : Rule three V)}) cb := by
  refine normal_iff.mpr ?_
  rintro t ⟨hmem, hne⟩
  replace hmem := mem_R₀.mp hmem
  rcases hmem with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨_, rfl⟩
  · exact absurd h.symm ca_ne_cb
  · exact absurd h.symm ca_ne_cb
  · exact hne rfl

/-- `R₀` is exactly what the corrected statement excludes: the two rules for `a` have
left-hand sides that are variants (they are equal), so `R₀` is not `VariantFree`. -/
theorem R₀_not_variantFree : ¬ VariantFree R₀ := by
  intro h
  have hvar : IsVariant ca ca :=
    ⟨⟨Term.idSubst, heq_of_eq (Term.subst_id ca).symm⟩,
      ⟨Term.idSubst, heq_of_eq (Term.subst_id ca).symm⟩⟩
  have := h ⟨(), ca, cb⟩ (mem_R₀.mpr (Or.inl ⟨rfl, rfl⟩))
    ⟨(), ca, cc⟩ (mem_R₀.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hvar
  rw [Sigma.ext_iff] at this
  have hpair : (ca, cb) = (ca, cc) := eq_of_heq this.2
  exact cb_ne_cc (congrArg Prod.snd hpair)

/-- The system produced by the thesis' construction is `{b → c↓}`: both rules for `a` are
gone. -/
theorem thesisReduct_R₀ (nf : Normaliser three V) :
    thesisReduct R₀ nf = {(⟨(), cb, nf () cc⟩ : Rule three V)} := by
  ext q
  constructor
  · rintro ⟨⟨⟨⟩, pl, pr⟩, hp, hnormal, rfl⟩
    replace hp := mem_R₀.mp hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd hnormal ca_not_normal_without_ab
    · exact absurd hnormal ca_not_normal_without_ac
    · rfl
  · rintro rfl
    exact ⟨⟨(), cb, cc⟩, mem_R₀.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)), cb_normal_without_bc, rfl⟩

/-! ## Hence the theory changes -/

/-- An invariant of a rewriting system is an invariant of its equational theory. -/
theorem conv_invariant {R : Rules three V} (P : G → Prop)
    (hstep : ∀ s t, Step R s t → (P s ↔ P t)) {s t : G} (h : Conv R s t) : P s ↔ P t := by
  induction h with
  | rel x y hxy => exact hstep x y hxy
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz

/-- **The counterexample.** `R₀` is convergent, but the system `R'` built by `prop:syst_canoniques`
does not generate the same equational theory. -/
theorem thesisReduct_changes_theory (nf : Normaliser three V) (hnf : nf () cc = cc) :
    Convergent R₀ ∧ Conv R₀ ca cc ∧ ¬ Conv (thesisReduct R₀ nf) ca cc := by
  refine ⟨R₀_convergent,
    .rel _ _ (step_iff_mem.mpr (mem_R₀.mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))), ?_⟩
  intro hconv
  have : (ca = ca) ↔ (cc = ca) := by
    refine conv_invariant (fun t => t = ca) (fun s t hst => ?_) hconv
    replace hst := step_iff_mem.mp hst
    rw [thesisReduct_R₀ nf, Set.mem_singleton_iff, Sigma.ext_iff] at hst
    obtain ⟨_, hst⟩ := hst
    have hpair : (s, t) = (cb, nf () cc) := eq_of_heq hst
    have hs : s = cb := congrArg Prod.fst hpair
    have ht : t = nf () cc := congrArg Prod.snd hpair
    rw [hs, ht, hnf]
    exact iff_of_false ca_ne_cb.symm ca_ne_cc.symm
  exact ca_ne_cc (this.mp rfl).symm

end Preliminaires.Counterexample
