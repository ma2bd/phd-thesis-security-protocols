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

/-- **A renaming puts no node a term does not have**: every node of `tρ` is the image of a node of
`t`. Substituting in general adds the dags of the values put at the variables
(`Term.subterms_subst`); a renaming's values are variables, and a variable of `t` is already a node
of `t`, so the second half of that inclusion collapses into the first. -/
theorem subterms_subst_of_isRen {ρ : Subst S α α} (hρ : IsRen ρ)
    {τ : S.Srt} (t : Term S α τ) :
    (t.subst ρ).subterms ⊆
      (fun p : (υ : S.Srt) × Term S α υ => (⟨p.1, p.2.subst ρ⟩ : (υ : S.Srt) × Term S α υ)) ''
        t.subterms := by
  classical
  refine (Term.subterms_subst t ρ).trans (Set.union_subset subset_rfl ?_)
  refine Set.iUnion₂_subset fun p hp => ?_
  obtain ⟨y, hy⟩ := hρ p.1 p.2
  rw [hy, Term.subterms_var]
  exact Set.singleton_subset_iff.mpr
    ⟨⟨p.1, Term.var p.2⟩, Term.var_mem_subterms (Finset.mem_coe.mp hp),
      by simp only [Term.subst_var, hy]⟩

/-- **So a renaming does not enlarge the dag.** -/
theorem ncard_subterms_subst_of_isRen {ρ : Subst S α α} (hρ : IsRen ρ)
    {τ : S.Srt} (t : Term S α τ) : (t.subst ρ).subterms.ncard ≤ t.subterms.ncard :=
  le_trans (Set.ncard_le_ncard (subterms_subst_of_isRen hρ t) ((Term.subterms_finite t).image _))
    (Set.ncard_image_le (Term.subterms_finite t))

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

/-- **The subterm property survives the closure**: a renaming keeps a proper subterm proper. -/
theorem subtermProperty_renClosure (hsub : SubtermProperty R) :
    SubtermProperty (renClosure R) := by
  intro q hq
  obtain ⟨l, r, ρ, hR, -, hl, hr⟩ := hq
  rw [hl, hr]
  exact (hsub ⟨q.sort, l, r⟩ hR).subst ρ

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


/-! ## And the closure the thesis means

`IsRen` says a substitution takes every variable to a variable; it does **not** say it takes two
different ones to two different ones. So `renClosure R` contains copies of a rule that *collapse*
two of its variables, and a step at such a copy is an **instance** of the step at a copy that does
not — not a renaming of it. The thesis' rules read a "règle fraîche issue de `ℛ`", one fresh
variable per variable of the rule, and that is the closure below.

Nothing already proved changes: the two closures rewrite alike (`step_renClosureInj_iff`, since a
collapsed copy's step is one of the rule's and the identity is injective), so every property of the
rules transfers to either; and the *enumerators* produce injective copies anyway, which is what
makes their completeness statable at all.
-/

section Injective

/-- **Nothing is a proper subterm of a variable.** -/
theorem not_isProperSubterm_var {τ τ' : S.Srt} {s : Term S α τ} {y : α τ'} :
    ¬ IsProperSubterm s (Term.var y) := by
  intro h
  cases h

/-- **The subterm property already forbids a variable on the left.** A rule `x → r` would need `r`
to be a proper subterm of a variable, and a variable has none. So the chapter's condition that no
rule's left-hand side is a variable is not an extra assumption on `ℛ`: it follows from Definition
2.2, which a tool can decide. -/
theorem lhs_ne_var_of_subtermProperty {R : Rules S α} (h : SubtermProperty R) :
    ∀ (υ : S.Srt) (l r : Term S α υ), (⟨υ, l, r⟩ : Rule S α) ∈ R → ∀ y : α υ, l ≠ Term.var y := by
  intro υ l r hmem y hc
  exact not_isProperSubterm_var (hc ▸ h ⟨υ, l, r⟩ hmem)

/-- **And it forbids inventing a variable.** A proper subterm's variables are among the term's, so
the chapter's `var(r) ⊆ var(l)` is also a consequence of Definition 2.2 rather than a condition
beside it. -/
theorem rhs_varFinset_subset_of_subtermProperty [DecidableEq (Sigma α)] {R : Rules S α}
    (h : SubtermProperty R) : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset :=
  fun p hp => varFinset_subset_of_isProperSubterm (h p hp)

/-- **A proper subterm of a renamed term is a renamed proper subterm.** A renaming's images are
variables, and nothing is a proper subterm of a variable, so the nodes a renamed term has below its
root are exactly the renamings of the term's own. -/
theorem exists_isProperSubterm_of_ren {ρ : Subst S α α} (hρ : IsRen ρ) :
    ∀ {τ' : S.Srt} {t : Term S α τ'} {τ : S.Srt} {s : Term S α τ},
      IsProperSubterm s (t.subst ρ) → ∃ s₀ : Term S α τ, IsProperSubterm s₀ t ∧ s = s₀.subst ρ
  | _, .var y, _, _, h => by
    obtain ⟨z, hz⟩ := hρ _ y
    rw [Term.subst_var, hz] at h
    exact absurd h not_isProperSubterm_var
  | _, .app f hf ts, _, _, h => by
    rw [Term.subst_app] at h
    cases h with
    | direct _ _ i => exact ⟨ts i, .direct hf ts i, rfl⟩
    | nested _ _ i h' =>
      obtain ⟨s₀, hs₀, rfl⟩ := exists_isProperSubterm_of_ren hρ h'
      exact ⟨s₀, .nested hf ts i hs₀, rfl⟩

variable [DecidableEq (Sigma α)]

/-- **Injective where it matters**: a renaming that identifies no two variables of the given
term. -/
def InjOnVars (ρ : Subst S α α) {τ : S.Srt} (t : Term S α τ) : Prop :=
  ∀ (υ : S.Srt) (x y : α υ), (⟨υ, x⟩ : Sigma α) ∈ t.varFinset →
    (⟨υ, y⟩ : Sigma α) ∈ t.varFinset → ρ υ x = ρ υ y → x = y

theorem injOnVars_idSubst {τ : S.Srt} (t : Term S α τ) :
    InjOnVars (Term.idSubst : Subst S α α) t := fun _ _ _ _ _ h => Term.var.inj h

/-- **A renaming injective on a term's variables has a left inverse there**, so a renamed term has
the same instances as the term itself. This is what makes the conditions §4.5 reads at a rule blind
to which fresh copy of it a step fired at. -/
theorem exists_subst_subst_eq_self {ρ : Subst S α α} (hρ : IsRen ρ)
    {τ : S.Srt} {t : Term S α τ} (hinj : InjOnVars ρ t) :
    ∃ σ : Subst S α α, (t.subst ρ).subst σ = t := by
  classical
  refine ⟨fun υ z => if h : ∃ x : α υ, (⟨υ, x⟩ : Sigma α) ∈ t.varFinset ∧ ρ υ x = Term.var z
    then Term.var h.choose else Term.var z, ?_⟩
  rw [Term.subst_subst]
  refine Term.subst_eq_self_of_eq_var fun p hp => ?_
  obtain ⟨z, hz⟩ := hρ p.1 p.2
  have hex : ∃ x : α p.1, (⟨p.1, x⟩ : Sigma α) ∈ t.varFinset ∧ ρ p.1 x = Term.var z :=
    ⟨p.2, hp, hz⟩
  rw [hz, Term.subst_var, dite_eq_left hex]
  exact congrArg Term.var (hinj p.1 hex.choose p.2 hex.choose_spec.1 hp
    (by rw [hex.choose_spec.2, hz]))

/-- **The fresh rules issued from `R`**: every renaming of every rule of `R` that identifies none
of its variables. -/
def renClosureInj (R : Rules S α) : Rules S α :=
  { q | ∃ (l r : Term S α q.sort) (ρ : Subst S α α),
      (⟨q.sort, l, r⟩ : Rule S α) ∈ R ∧ IsRen ρ ∧ InjOnVars ρ l ∧
        q.lhs = l.subst ρ ∧ q.rhs = r.subst ρ }

/-- Membership read at an explicit rule. -/
theorem mem_renClosureInj_iff {τ : S.Srt} {a b : Term S α τ} :
    (⟨τ, a, b⟩ : Rule S α) ∈ renClosureInj R ↔
      ∃ (l r : Term S α τ) (ρ : Subst S α α), (⟨τ, l, r⟩ : Rule S α) ∈ R ∧ IsRen ρ ∧
        InjOnVars ρ l ∧ a = l.subst ρ ∧ b = r.subst ρ := Iff.rfl

/-- **It is part of the bigger closure**, so every condition stated over that one restricts to
it. -/
theorem renClosureInj_subset_renClosure : renClosureInj R ⊆ renClosure R := by
  rintro q ⟨l, r, ρ, hR, hren, -, hl, hr⟩
  exact ⟨l, r, ρ, hR, hren, hl, hr⟩

/-- **And a rule is one of its own fresh copies.** -/
theorem subset_renClosureInj : R ⊆ renClosureInj R := fun q hq =>
  ⟨q.lhs, q.rhs, Term.idSubst, by simpa using hq, isRen_idSubst,
    injOnVars_idSubst q.lhs, by simp, by simp⟩

/-- **The closure is closed under injective renaming**, which is what lets a rule be renamed twice
— once off the system's variables, once off another's. -/
theorem mem_renClosureInj_subst {τ : S.Srt} {a b : Term S α τ}
    (hq : (⟨τ, a, b⟩ : Rule S α) ∈ renClosureInj R) {ρ' : Subst S α α} (hρ' : IsRen ρ')
    (hinj' : InjOnVars ρ' a) :
    (⟨τ, a.subst ρ', b.subst ρ'⟩ : Rule S α) ∈ renClosureInj R := by
  obtain ⟨l, r, ρ, hR, hren, hinj, rfl, rfl⟩ := mem_renClosureInj_iff.mp hq
  refine ⟨l, r, Subst.comp ρ ρ', hR, hren.comp hρ', ?_,
    (Term.subst_comp l ρ ρ').symm, (Term.subst_comp r ρ ρ').symm⟩
  intro υ x y hx hy h
  obtain ⟨x', hx'⟩ := hren υ x
  obtain ⟨y', hy'⟩ := hren υ y
  simp only [Subst.comp] at h
  rw [hx', hy', Term.subst_var, Term.subst_var] at h
  have hmem : ∀ (z : α υ) (z' : α υ), (⟨υ, z⟩ : Sigma α) ∈ l.varFinset → ρ υ z = Term.var z' →
      (⟨υ, z'⟩ : Sigma α) ∈ (l.subst ρ).varFinset := by
    intro z z' hz hzz
    rw [Term.varFinset_subst]
    exact Finset.mem_biUnion.mpr ⟨⟨υ, z⟩, hz, by rw [hzz]; simp⟩
  have : x' = y' := hinj' υ x' y' (hmem x x' hx hx') (hmem y y' hy hy') h
  refine hinj υ x y hx hy ?_
  rw [hx', hy', this]

/-! ### It changes no rewriting either -/

theorem step_renClosureInj_iff {τ : S.Srt} {t u : Term S α τ} :
    Step (renClosureInj R) t u ↔ Step R t u :=
  ⟨fun h => step_renClosure_iff.mp (Step.mono renClosureInj_subset_renClosure h),
    Step.mono subset_renClosureInj⟩

theorem step_renClosureInj (τ : S.Srt) :
    (Step (renClosureInj R) (τ := τ)) = (Step R (τ := τ)) := by
  funext t u
  exact propext step_renClosureInj_iff

theorem normal_renClosureInj_iff {τ : S.Srt} {t : Term S α τ} :
    Normal (renClosureInj R) t ↔ Normal R t := by
  simp only [Normal, step_renClosureInj]

theorem terminating_renClosureInj_iff : Terminating (renClosureInj R) ↔ Terminating R := by
  simp only [Terminating, step_renClosureInj]

theorem confluent_renClosureInj_iff : Confluent (renClosureInj R) ↔ Confluent R := by
  simp only [Confluent, step_renClosureInj]

theorem convergent_renClosureInj_iff : Convergent (renClosureInj R) ↔ Convergent R := by
  rw [Convergent, Convergent, confluent_renClosureInj_iff, terminating_renClosureInj_iff]

theorem conv_renClosureInj_iff {τ : S.Srt} {t u : Term S α τ} :
    Conv (renClosureInj R) t u ↔ Conv R t u := by
  simp only [Conv, step_renClosureInj]

/-! ### And every condition on the rules restricts to it -/

theorem occurs_of_mem_renClosureInj {q : Rule S α} (hq : q ∈ renClosureInj R) {f : S.Op}
    (hf : Occurs f q.lhs ∨ Occurs f q.rhs) :
    ∃ p ∈ R, Occurs f p.lhs ∨ Occurs f p.rhs :=
  occurs_of_mem_renClosure (renClosureInj_subset_renClosure hq) hf

theorem conv_of_mem_renClosureInj {E : Rules S α} (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) :
    ∀ p ∈ renClosureInj R, Conv E p.lhs p.rhs := fun p hp =>
  conv_of_mem_renClosure hRE p (renClosureInj_subset_renClosure hp)

theorem subtermProperty_renClosureInj (hsub : SubtermProperty R) :
    SubtermProperty (renClosureInj R) := fun q hq =>
  subtermProperty_renClosure hsub q (renClosureInj_subset_renClosure hq)

theorem lhs_ne_var_renClosureInj
    (h : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y) :
    ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ renClosureInj R →
      ∀ y : α υ, l' ≠ Term.var y := fun υ l' r' hp =>
  lhs_ne_var_renClosure h υ l' r' (renClosureInj_subset_renClosure hp)

theorem rhsVars_renClosureInj
    (hrhs : ∀ p ∈ R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset) :
    ∀ p ∈ renClosureInj R, (↑p.rhs.varFinset : Set (Sigma α)) ⊆ ↑p.lhs.varFinset := fun p hp =>
  rhsVars_renClosure hrhs p (renClosureInj_subset_renClosure hp)

end Injective

end Preliminaires
