import Preliminaires.Equational
import Preliminaires.Unification
import Preliminaires.SubtermConvergent

/-!
# Fresh rules issued from a rewriting system

§4.1.2's three rewriting rules — `Narrowing`, `Context-1` and `Context-2` — do not read a rule of
`R`. Each has the premise "`l → r` **règle fraîche issue de `R`**", and §4.1.2 says what that is:
"une règle de la forme `lρ → rρ` où `(l → r) ∈ R` [et] `ρ` est un renommage frais". So the set of
rules the procedure reads is not `R` but its **closure under renaming**, and `R` itself may
perfectly well be finite: the thesis asks finiteness of §4.5's termination and §4.6's conclusion,
never of §4.4's completeness ("complète pour tout système `R` sous-terme-convergent, et termine
pour tout système `R` sous-terme-convergent *et* fini").

This file builds that closure, `renClosure R`, and shows it costs nothing: `→_{renClosure R}` is
*literally* `→_R`, as relations. So every property the chapter asks of the rules — normality, the
equational theory it generates, confluence, termination, the subterm property, a left-hand side
that is not a variable, a right-hand side whose variables are the left-hand side's — holds of
`renClosure R` exactly when it holds of `R`, while `renClosure R` is closed under renaming by
construction. That closure is what discharges §4.1's renaming convention outright.

One remark on the convention, for the record: §4.1.2 asks `ρ` to have domain
"`var(l,r) = var(r)` (`R` étant convergent)". The parenthesis is right and the equation is a slip
for `var(l,r) = var(l)` — it is `var(r) ⊆ var(l)` that convergence gives, a rule creating a
variable on the right being non-terminating.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-! ## Renamings -/

/-- **A renaming**: a substitution that sends every variable to a variable of its own sort. The
thesis' "renommage bien formé"; freshness and injectivity are not asked here, because the closure
below quantifies over all of them and the fresh injective one is chosen where it is needed. -/
def IsRen (ρ : Subst S α α) : Prop := ∀ (τ : S.Srt) (x : α τ), ∃ y : α τ, ρ τ x = Term.var y

theorem isRen_idSubst : IsRen (Term.idSubst : Subst S α α) := fun _ x => ⟨x, rfl⟩

/-- Renamings compose. -/
theorem IsRen.comp {ρ ρ' : Subst S α α} (h : IsRen ρ) (h' : IsRen ρ') :
    IsRen (Subst.comp ρ ρ') := by
  intro τ x
  obtain ⟨y, hy⟩ := h τ x
  obtain ⟨z, hz⟩ := h' τ y
  exact ⟨z, by rw [Subst.comp, hy, Term.subst_var, hz]⟩

/-- A proper subterm mentions no variable the term does not. -/
theorem varFinset_subset_of_isProperSubterm [DecidableEq (Sigma α)] {τ τ' : S.Srt}
    {a : Term S α τ} {b : Term S α τ'} (h : IsProperSubterm a b) :
    a.varFinset ⊆ b.varFinset := by
  induction h with
  | direct hf ts i =>
    intro p hp
    rw [Term.varFinset_app]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
  | nested hf ts i _ ih =>
    intro p hp
    rw [Term.varFinset_app]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ih hp⟩

/-! ## The renaming closure -/

/-- **The fresh rules issued from `R`**: every renaming of every rule of `R`. The thesis' rules
read this set, not `R`. -/
def renClosure (R : Rules S α) : Rules S α :=
  { q | ∃ (l r : Term S α q.sort) (ρ : Subst S α α),
      (⟨q.sort, l, r⟩ : Rule S α) ∈ R ∧ IsRen ρ ∧ q.lhs = l.subst ρ ∧ q.rhs = r.subst ρ }

/-- **A renaming of a rule has the rule's symbols**, the renaming putting only variables — so a
condition on the symbols of `ℛ` passes to its renaming closure, which is what §4.6 reads it
through. -/
theorem occurs_of_mem_renClosure {R : Rules S α} {q : Rule S α} (hq : q ∈ renClosure R)
    {f : S.Op} (hf : Occurs f q.lhs ∨ Occurs f q.rhs) :
    ∃ p ∈ R, Occurs f p.lhs ∨ Occurs f p.rhs := by
  obtain ⟨l, r, ρ, hmem, hren, hl, hr⟩ := hq
  refine ⟨⟨q.sort, l, r⟩, hmem, ?_⟩
  have hnone : ∀ (υ : S.Srt) (x : α υ), ¬ Occurs f (ρ υ x) := by
    intro υ x hc
    obtain ⟨y, hy⟩ := hren υ x
    rw [hy] at hc
    exact absurd hc Occurs.var_inv
  rcases hf with hf | hf
  · rw [hl] at hf
    exact Or.inl ((occurs_subst hf).resolve_right fun ⟨υ, x, h⟩ => hnone υ x h)
  · rw [hr] at hf
    exact Or.inr ((occurs_subst hf).resolve_right fun ⟨υ, x, h⟩ => hnone υ x h)

/-- Membership read at an explicit rule. -/
theorem mem_renClosure_iff {τ : S.Srt} {a b : Term S α τ} :
    (⟨τ, a, b⟩ : Rule S α) ∈ renClosure R ↔
      ∃ (l r : Term S α τ) (ρ : Subst S α α), (⟨τ, l, r⟩ : Rule S α) ∈ R ∧ IsRen ρ ∧
        a = l.subst ρ ∧ b = r.subst ρ := Iff.rfl

/-- A rule is one of its own renamings. -/
theorem subset_renClosure : R ⊆ renClosure R := fun q hq =>
  ⟨q.lhs, q.rhs, Term.idSubst, by simpa using hq, isRen_idSubst, by simp, by simp⟩

/-- **And the closure is closed**: a renaming of a fresh rule is a fresh rule. This is what makes
§4.1's renaming convention a theorem rather than a hypothesis. -/
theorem mem_renClosure_subst {τ : S.Srt} {a b : Term S α τ}
    (hq : (⟨τ, a, b⟩ : Rule S α) ∈ renClosure R) {ρ' : Subst S α α} (hρ' : IsRen ρ') :
    (⟨τ, a.subst ρ', b.subst ρ'⟩ : Rule S α) ∈ renClosure R := by
  obtain ⟨l, r, ρ, hR, hρ, rfl, rfl⟩ := mem_renClosure_iff.mp hq
  exact ⟨l, r, Subst.comp ρ ρ', hR, hρ.comp hρ', (Term.subst_comp l ρ ρ').symm,
    (Term.subst_comp r ρ ρ').symm⟩

/-! ## It changes no rewriting -/

/-- **The closure rewrites exactly as `R` does**: applying a renamed rule under `σ` is applying the
rule itself under `ρσ`. -/
theorem step_renClosure_iff {τ : S.Srt} {t u : Term S α τ} :
    Step (renClosure R) t u ↔ Step R t u := by
  constructor
  · intro h
    induction h with
    | rule σ hmem =>
      obtain ⟨l₀, r₀, ρ, hR, -, rfl, rfl⟩ := mem_renClosure_iff.mp hmem
      rw [← Term.subst_comp, ← Term.subst_comp]
      exact Step.rule _ hR
    | congr i _ hj ih => exact Step.congr i ih hj
  · exact Step.mono subset_renClosure

/-- The two step relations are the same relation, which is what every property below rewrites
with. -/
theorem step_renClosure (τ : S.Srt) :
    (Step (renClosure R) (τ := τ)) = (Step R (τ := τ)) := by
  funext t u
  exact propext step_renClosure_iff

/-! ## So every property of the rules transfers -/

theorem normal_renClosure_iff {τ : S.Srt} {t : Term S α τ} :
    Normal (renClosure R) t ↔ Normal R t := by
  rw [Normal, Normal, ARS.Normal, ARS.Normal, step_renClosure]

theorem terminating_renClosure_iff : Terminating (renClosure R) ↔ Terminating R := by
  rw [Terminating, Terminating]
  exact forall_congr' fun τ => by rw [step_renClosure]

theorem confluent_renClosure_iff : Confluent (renClosure R) ↔ Confluent R := by
  rw [Confluent, Confluent]
  exact forall_congr' fun τ => by rw [step_renClosure]

theorem convergent_renClosure_iff : Convergent (renClosure R) ↔ Convergent R := by
  rw [Convergent, Convergent, terminating_renClosure_iff, confluent_renClosure_iff]

theorem conv_renClosure_iff {τ : S.Srt} {t u : Term S α τ} :
    Conv (renClosure R) t u ↔ Conv R t u := by
  rw [Conv, Conv, step_renClosure]

/-- **The subterm property survives the closure**: a renaming keeps a proper subterm proper, and it
does not touch a closed right-hand side at all. -/
theorem subtermProperty_renClosure (hsub : SubtermProperty R) :
    SubtermProperty (renClosure R) := by
  intro q hq
  obtain ⟨l, r, ρ, hR, -, hl, hr⟩ := hq
  rcases hsub ⟨q.sort, l, r⟩ hR with hps | ⟨hg, hn⟩
  · exact Or.inl (by rw [hl, hr]; exact hps.subst ρ)
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hr, hg ρ]; exact hg
    · rw [hr, hg ρ]; exact normal_renClosure_iff.mpr hn

/-- The equational theory the rules are correct for is unchanged. -/
theorem conv_of_mem_renClosure {E : Rules S α} (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) :
    ∀ p ∈ renClosure R, Conv E p.lhs p.rhs := by
  intro q hq
  obtain ⟨l, r, ρ, hR, -, hl, hr⟩ := hq
  rw [hl, hr]
  exact conv_subst (hRE ⟨q.sort, l, r⟩ hR) ρ

/-- **A left-hand side that is no variable stays one**: a renaming sends an application to an
application. This is the `Narrowing`/`Context` side condition of §4.1.2. -/
theorem lhs_ne_var_renClosure
    (h : ∀ (υ : S.Srt) (l r : Term S α υ), (⟨υ, l, r⟩ : Rule S α) ∈ R → ∀ y : α υ,
      l ≠ Term.var y) :
    ∀ (υ : S.Srt) (a b : Term S α υ), (⟨υ, a, b⟩ : Rule S α) ∈ renClosure R → ∀ y : α υ,
      a ≠ Term.var y := by
  intro υ a b hmem y hc
  obtain ⟨l, r, ρ, hR, -, rfl, -⟩ := mem_renClosure_iff.mp hmem
  cases l with
  | var x => exact h υ _ r hR x rfl
  | app f hf ts => simp at hc

/-- **And so does a right-hand side whose variables are the left-hand side's** — the condition
§4.1.2 reads off convergence. -/
theorem rhsVars_renClosure [DecidableEq (Sigma α)]
    (h : ∀ p ∈ R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset) :
    ∀ p ∈ renClosure R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset := by
  intro q hq
  obtain ⟨l, r, ρ, hR, -, hl, hr⟩ := hq
  intro p hp
  rw [hr, Term.varFinset_subst] at hp
  obtain ⟨z, hz, hpz⟩ := Finset.mem_biUnion.mp hp
  rw [hl]
  refine Finset.mem_coe.mpr (Term.varFinset_subst l ρ ▸ Finset.mem_biUnion.mpr ⟨z, ?_, hpz⟩)
  exact Finset.mem_coe.mp (h ⟨q.sort, l, r⟩ hR (Finset.mem_coe.mpr hz))

end Preliminaires
