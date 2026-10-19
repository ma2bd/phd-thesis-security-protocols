import Preliminaires.Position
import Preliminaires.SubtermConvergent

/-!
# Where two redexes sit: the overlap analysis

Stage B of deciding `Confluent ℛ` (`PLAN-CH4.md`, findings 186–187). `Preliminaires/Position.lean`
says every step is a rule fired under a substitution inside a one-hole context; this file asks where
two such steps out of **one** term sit relative to each other, which is what the critical pair
lemma is about.

The analysis funnels through one lemma, `Step.subst_cases`: a step out of an *instance* `lσ` either

* fires a rule at a **non-variable subterm of `l`** — a context `D` of `l` whose filling is not a
  variable — which is a *proper* overlap and the place critical pairs come from; or
* happens **inside the substitution**, and then the whole peak can be closed: there is a `σ'` with
  the step's result rewriting to `lσ'` and `σ` rewriting pointwise to `σ'`.

The second case is stated with a `→*` and not an equality, and that is the heart of the matter
rather than a convenience. A step below a variable `x` of `l` replaces **one** occurrence of `σ x`;
`lσ'` has them **all** replaced, so the two are equal only when `x` occurs once. Closing the gap is
what the other occurrences' steps are for, and it is the reason the critical pair lemma yields local
confluence and not the diamond property.

`Step.subst_cases` needs no hypothesis on the rules — in particular not that no left-hand side is a
variable. A rule firing at the root of `σ x` is a step *inside the substitution*, which the second
case covers, so the degenerate rule is not an exception to be excluded but an instance of the
general case.
-/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-! ## Updating a substitution at one variable

`Preliminaires.Term.substVar` sends one variable to a term and every *other* variable to itself;
what the overlap analysis needs is the same change made to a substitution already in hand, which is
introduced here because this is the only place that wants it.
-/

/-- **`σ` with `x` sent to `t` instead.** -/
def Subst.updAt [DecidableEq (Sigma α)] {υ₀ : S.Srt} (σ : Subst S α α) (x : α υ₀)
    (t : Term S α υ₀) : Subst S α α := fun υ w =>
  if h : (⟨υ, w⟩ : Sigma α) = ⟨υ₀, x⟩ then
    cast (congrArg (Term S α) (congrArg Sigma.fst h).symm) t
  else σ υ w

@[simp] theorem Subst.updAt_self [DecidableEq (Sigma α)] {υ₀ : S.Srt} (σ : Subst S α α)
    (x : α υ₀) (t : Term S α υ₀) : σ.updAt x t υ₀ x = t := by
  simp [Subst.updAt]

theorem Subst.updAt_of_ne [DecidableEq (Sigma α)] {υ₀ υ : S.Srt} (σ : Subst S α α) {x : α υ₀}
    {w : α υ} {t : Term S α υ₀} (h : (⟨υ, w⟩ : Sigma α) ≠ ⟨υ₀, x⟩) :
    σ.updAt x t υ w = σ υ w := by
  simp [Subst.updAt, h]

/-! ## Contexts under a substitution, and composed -/

/-- **A substitution applied to a context**: the hole is untouched, everything around it is
substituted. -/
def Ctx1.subst {υ : S.Srt} : ∀ {τ : S.Srt}, Ctx1 S α υ τ → Subst S α α → Ctx1 S α υ τ
  | _, .here, _ => .here
  | _, .app f hf i ts C, σ => .app f hf i (fun j => (ts j).subst σ) (C.subst σ)

@[simp] theorem Ctx1.subst_here {υ : S.Srt} (σ : Subst S α α) :
    (Ctx1.here : Ctx1 S α υ υ).subst σ = .here := rfl

@[simp] theorem Ctx1.subst_app {υ τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    (i : Fin (S.arity f)) (ts : (j : Fin (S.arity f)) → Term S α (S.argSort f j))
    (C : Ctx1 S α υ (S.argSort f i)) (σ : Subst S α α) :
    (Ctx1.app f hf i ts C).subst σ = .app f hf i (fun j => (ts j).subst σ) (C.subst σ) := rfl

/-- **Substitution commutes with filling.** -/
theorem Ctx1.fill_subst {υ τ : S.Srt} (C : Ctx1 S α υ τ) (t : Term S α υ) (σ : Subst S α α) :
    (C.fill t).subst σ = (C.subst σ).fill (t.subst σ) := by
  induction C with
  | here => rfl
  | app f hf i ts C ih =>
    simp only [Ctx1.fill_app, Ctx1.subst_app, Term.subst_app]
    refine congrArg _ (funext fun j => ?_)
    by_cases hji : j = i
    · subst hji; simpa using ih
    · simp [Function.update_of_ne hji]

/-- **Composing contexts**, the hole of the first filled by the second. -/
def Ctx1.comp {υ ν : S.Srt} : ∀ {τ : S.Srt}, Ctx1 S α ν τ → Ctx1 S α υ ν → Ctx1 S α υ τ
  | _, .here, D => D
  | _, .app f hf i ts C, D => .app f hf i ts (C.comp D)

/-- And filling a composite is filling twice. -/
theorem Ctx1.fill_comp {υ ν τ : S.Srt} (C : Ctx1 S α ν τ) (D : Ctx1 S α υ ν) (t : Term S α υ) :
    (C.comp D).fill t = C.fill (D.fill t) := by
  induction C with
  | here => rfl
  | app f hf i ts C ih => simp only [Ctx1.comp, Ctx1.fill_app, ih]

/-! ## A step out of an instance -/

/-- **The overlap dichotomy.** A step out of `lσ` either fires a rule at a non-variable subterm of
`l` — the proper overlap, where critical pairs live — or happens inside the substitution, and then
its result rewrites to `lσ'` for a `σ'` that `σ` rewrites to pointwise.

The induction is on the **step**, with the equation `s = lσ` carried along, because casing on a
`Step` whose source is a compound term is what that equation is for; `l` is then taken apart inside
each case. -/
theorem Step.subst_cases_aux {R : Rules S α} {τ : S.Srt}
    {s v : Term S α τ} (h : Step R s v) :
    ∀ (l : Term S α τ) (σ : Subst S α α), s = l.subst σ →
      (∃ (ν : S.Srt) (D : Ctx1 S α ν τ) (p : Term S α ν) (l₂ r₂ : Term S α ν)
          (σ₂ : Subst S α α),
          l = D.fill p ∧ (∀ y : α ν, p ≠ Term.var y) ∧ (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R ∧
            p.subst σ = l₂.subst σ₂ ∧ v = (D.subst σ).fill (r₂.subst σ₂))
      ∨ (∃ σ' : Subst S α α, Relation.ReflTransGen (Step R) v (l.subst σ') ∧
          ∀ (υ : S.Srt) (y : α υ), Relation.ReflTransGen (Step R) (σ υ y) (σ' υ y)) := by
  -- the update of a substitution at one variable is the only thing that wants a decidable
  -- equality, and it is wanted inside the proof and not in the statement
  classical
  induction h with
  | @rule υ l₂ r₂ σ₂ hR =>
    intro l σ hl
    cases l with
    | var x =>
      -- the rule fires at the root of `σ x`: a step inside the substitution
      refine Or.inr ⟨σ.updAt x (r₂.subst σ₂), ?_, fun ν y => ?_⟩
      · simp only [Term.subst_var, Subst.updAt_self]
        exact .refl
      · by_cases hy : (⟨ν, y⟩ : Sigma α) = ⟨υ, x⟩
        · cases hy
          rw [Subst.updAt_self]
          have hstep := Step.rule (R := R) σ₂ hR
          rw [hl] at hstep
          exact .single hstep
        · rw [Subst.updAt_of_ne σ hy]
    | app f hf ts =>
      exact Or.inl ⟨_, .here, .app f hf ts, l₂, r₂, σ₂, rfl, fun y => by simp, hR,
        hl.symm, rfl⟩
  | @congr τ f hf ts us i hstep hj ih =>
    intro l σ hl
    cases l with
    | var x =>
      refine Or.inr ⟨σ.updAt x (Term.app f hf us), ?_, fun ν y => ?_⟩
      · simp only [Term.subst_var, Subst.updAt_self]
        exact .refl
      · by_cases hy : (⟨ν, y⟩ : Sigma α) = ⟨τ, x⟩
        · cases hy
          rw [Subst.updAt_self]
          have hc := Step.congr (R := R) (hf := hf) (ts := ts) (us := us) i hstep hj
          rw [hl] at hc
          exact .single hc
        · rw [Subst.updAt_of_ne σ hy]
    | app g hg ls =>
      -- `subst hg` removes the sort index, after which `cases hl` does the whole dependent
      -- inversion at once: it identifies the two symbols *and* the two argument families, so the
      -- `congr` step is already a step out of `(ls i).subst σ`
      subst hg
      rw [Term.subst_app] at hl
      cases hl
      rcases ih (ls i) σ rfl with
        ⟨ν, D, p, l₂, r₂, σ₂, hlsi, hpvar, hR, hpσ, husi⟩ | ⟨σ', hv, hpt⟩
      · -- a proper overlap one argument down, lifted by one `Ctx1.app`
        refine Or.inl ⟨ν, .app f hf i ls D, p, l₂, r₂, σ₂, ?_, hpvar, hR, hpσ, ?_⟩
        · rw [Ctx1.fill_app, ← hlsi, Function.update_eq_self]
        · rw [Ctx1.subst_app, Ctx1.fill_app, ← husi]
          refine congrArg _ (funext fun j => ?_)
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, ← hj j hji]
      · -- the step was inside the substitution: the other arguments follow it there
        refine Or.inr ⟨σ', ?_, hpt⟩
        rw [Term.subst_app]
        refine Step.reflTransGen_app hf fun j => ?_
        by_cases hji : j = i
        · subst hji; exact hv
        · rw [← hj j hji]
          exact Term.reflTransGen_subst_pointwise hpt (ls j)

/-- The dichotomy, read at a step out of the instance itself. -/
theorem Step.subst_cases {R : Rules S α} {τ : S.Srt}
    (l : Term S α τ) {σ : Subst S α α} {v : Term S α τ} (h : Step R (l.subst σ) v) :
    (∃ (ν : S.Srt) (D : Ctx1 S α ν τ) (p : Term S α ν) (l₂ r₂ : Term S α ν)
        (σ₂ : Subst S α α),
        l = D.fill p ∧ (∀ y : α ν, p ≠ Term.var y) ∧ (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R ∧
          p.subst σ = l₂.subst σ₂ ∧ v = (D.subst σ).fill (r₂.subst σ₂))
    ∨ (∃ σ' : Subst S α α, Relation.ReflTransGen (Step R) v (l.subst σ') ∧
        ∀ (υ : S.Srt) (y : α υ), Relation.ReflTransGen (Step R) (σ υ y) (σ' υ y)) :=
  h.subst_cases_aux l σ rfl

/-! ## The variable overlap closes, always

This is the half of the critical pair lemma that needs no hypothesis: when one step of a peak is a
rule at the root and the other happens inside the substitution, the two **always** rejoin, at the
rule's right-hand side read under the stepped substitution. Nothing about the rules is used — which
is why critical pairs are only ever about *proper* overlaps.
-/

/-- **A peak whose other step is inside the substitution closes.** -/
theorem Joinable.of_subst_overlap {R : Rules S α} {τ : S.Srt} {l r : Term S α τ}
    (hR : (⟨τ, l, r⟩ : Rule S α) ∈ R) {σ σ' : Subst S α α} {v : Term S α τ}
    (hv : Relation.ReflTransGen (Step R) v (l.subst σ'))
    (hpt : ∀ (υ : S.Srt) (y : α υ), Relation.ReflTransGen (Step R) (σ υ y) (σ' υ y)) :
    ARS.Joinable (Step R) (r.subst σ) v :=
  ⟨r.subst σ', Term.reflTransGen_subst_pointwise hpt r, hv.tail (Step.rule σ' hR)⟩

/-! ## What is left to ask of the rules

With the variable overlap closed unconditionally, local confluence reduces to the peaks a **proper**
overlap produces: a non-variable subterm `p` of one left-hand side, sitting at a context `D` of it,
whose instance is also an instance of another left-hand side. `CriticalPairsJoinable` is that
condition stated semantically — over *all* common instances. Stage C replaces the quantifier by the
finitely many most general ones, which is what makes it a test: a common instance factors through
the mgu of `p` and `l₂`, so joinability at the mgu gives joinability at every instance.
-/

/-- **The peaks a proper overlap produces are joinable.** -/
def CriticalPairsJoinable (R : Rules S α) : Prop :=
  ∀ (ν τ : S.Srt) (D : Ctx1 S α ν τ) (p : Term S α ν) (l₁ r₁ : Term S α τ)
    (l₂ r₂ : Term S α ν) (σ σ₂ : Subst S α α),
    (⟨τ, l₁, r₁⟩ : Rule S α) ∈ R → (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R →
    l₁ = D.fill p → (∀ y : α ν, p ≠ Term.var y) → p.subst σ = l₂.subst σ₂ →
    ARS.Joinable (Step R) (r₁.subst σ) ((D.subst σ).fill (r₂.subst σ₂))

/-- **A peak whose first step is a rule at the root is joinable**, given the critical pairs: the
dichotomy sends the other step either to a proper overlap, where the hypothesis applies, or inside
the substitution, where it closes by itself. -/
theorem Joinable.of_root {R : Rules S α}
    (hcp : CriticalPairsJoinable R) {τ : S.Srt} {l r : Term S α τ}
    (hR : (⟨τ, l, r⟩ : Rule S α) ∈ R) {σ : Subst S α α} {v : Term S α τ}
    (h : Step R (l.subst σ) v) : ARS.Joinable (Step R) (r.subst σ) v := by
  rcases h.subst_cases l with
    ⟨ν, D, p, l₂, r₂, σ₂, hl, hpvar, hR₂, hpσ, hv⟩ | ⟨σ', hv, hpt⟩
  · exact hv ▸ hcp ν τ D p l r l₂ r₂ σ σ₂ hR hR₂ hl hpvar hpσ
  · exact Joinable.of_subst_overlap hR hv hpt

/-! ## Local confluence

`Joinable.of_root` closes a peak one of whose steps is a rule at the root; local confluence asks it
of two steps **anywhere**. The gap is a double induction over the two steps, and the four cases are
the trichotomy the whole file is named after: a root step on either side is `Joinable.of_root`, two
steps in the *same* argument are the induction hypothesis, and two steps in *different* arguments
are disjoint and commute — each one still available after the other, so the peak closes in one step
on each side.

Both inductions carry an equation between the two sources, for the reason the dichotomy did: casing
on a `Step` out of a compound term is what the equation is for.
-/

/-- **The peak with its second step taken apart**, the first being a step in one argument. The
hypothesis `ihj` is the outer induction's, read at that argument. -/
theorem Joinable.of_congr_aux {R : Rules S α} (hcp : CriticalPairsJoinable R) :
    ∀ {τ : S.Srt} {a c : Term S α τ}, Step R a c →
      ∀ {f : S.Op} (hf : S.resSort f = τ)
        {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} (i : Fin (S.arity f)),
        Step R (ts i) (us i) → (∀ j, j ≠ i → ts j = us j) →
        (∀ w, Step R (ts i) w → ARS.Joinable (Step R) (us i) w) →
        a = Term.app f hf ts → ARS.Joinable (Step R) (Term.app f hf us) c := by
  intro τ a c h₂
  induction h₂ with
  | @rule υ l₂ r₂ σ₂ hR₂ =>
    -- the other step is a rule at the root, so this peak is `Joinable.of_root`'s, reversed
    intro f hf ts us i hstep hj _ihj heq
    have hs : Step R (l₂.subst σ₂) (Term.app f hf us) := by
      rw [heq]; exact Step.congr i hstep hj
    exact (Joinable.of_root hcp hR₂ hs).symm
  | @congr υ g hg ts₂ us₂ j h₂' hj₂ _ih₂ =>
    intro f hf ts us i hstep hj ihj heq
    cases heq
    by_cases hji : j = i
    · -- the same argument: the outer induction hypothesis joins them there
      subst hji
      obtain ⟨w, hw₁, hw₂⟩ := ihj _ h₂'
      have hus : us = Function.update ts₂ j (us j) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj, hj k hkj]
      have hus₂ : us₂ = Function.update ts₂ j (us₂ j) := by
        funext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj, hj₂ k hkj]
      refine ⟨Term.app g hg (Function.update ts₂ j w), ?_, ?_⟩
      · rw [hus]; exact Step.reflTransGen_congr_update hg ts₂ j hw₁
      · rw [hus₂]; exact Step.reflTransGen_congr_update hg ts₂ j hw₂
    · -- different arguments: the two steps are disjoint and each survives the other
      refine ⟨Term.app g hg (Function.update us j (us₂ j)), .single ?_, .single ?_⟩
      · refine Step.congr (hf := hg) (ts := us) j ?_ fun k hkj => ?_
        · rw [Function.update_self, ← hj j hji]
          exact h₂'
        · rw [Function.update_of_ne hkj]
      · refine Step.congr (hf := hg) (ts := us₂) i ?_ fun k hki => ?_
        · rw [Function.update_of_ne (Ne.symm hji), ← hj₂ i (Ne.symm hji)]
          exact hstep
        · by_cases hkj : k = j
          · subst hkj; rw [Function.update_self]
          · rw [Function.update_of_ne hkj, ← hj₂ k hkj, hj k hki]

/-- **The critical pair lemma, local-confluence half**: a system whose proper overlaps join is
locally confluent. With `Preliminaires.newman` and the subterm property — Proposition 2.8, which
gives termination — this is confluence. -/
theorem locallyConfluent_of_criticalPairsJoinable {R : Rules S α}
    (hcp : CriticalPairsJoinable R) : LocallyConfluent R := by
  intro τ a b c h₁
  revert c
  induction h₁ with
  | rule σ₁ hR₁ => exact fun c h₂ => Joinable.of_root hcp hR₁ h₂
  | @congr υ f hf ts us i hstep hj ih =>
    exact fun c h₂ => Joinable.of_congr_aux hcp h₂ hf i hstep hj ih rfl

/-! ## The condition is exact, and with Proposition 2.8 it decides convergence

The converse costs nothing and is what makes `CriticalPairsJoinable` the *right* condition rather
than merely a sufficient one: both terms of a critical peak are reducts of `l₁σ` in one step, so a
confluent system has them joinable. Together with the half above, a system with the subterm property
is convergent **iff** its proper overlaps join — which is what stage C turns into a decision, the
quantifier over all common instances collapsing to the finitely many most general ones.
-/

/-- **A critical peak is a peak**: both sides are one step from `l₁σ`. -/
theorem Joinable.criticalPeak {R : Rules S α} {ν τ : S.Srt} (D : Ctx1 S α ν τ)
    {p : Term S α ν} {l₁ r₁ : Term S α τ} {l₂ r₂ : Term S α ν} {σ σ₂ : Subst S α α}
    (hR₁ : (⟨τ, l₁, r₁⟩ : Rule S α) ∈ R) (hR₂ : (⟨ν, l₂, r₂⟩ : Rule S α) ∈ R)
    (hl₁ : l₁ = D.fill p) (hpσ : p.subst σ = l₂.subst σ₂) :
    Step R (l₁.subst σ) (r₁.subst σ) ∧
      Step R (l₁.subst σ) ((D.subst σ).fill (r₂.subst σ₂)) := by
  refine ⟨Step.rule σ hR₁, ?_⟩
  rw [hl₁, Ctx1.fill_subst, hpσ]
  exact Step.of_ctx _ hR₂ σ₂

/-- **And so a confluent system's proper overlaps join.** -/
theorem criticalPairsJoinable_of_confluent {R : Rules S α} (hconf : Confluent R) :
    CriticalPairsJoinable R := by
  intro ν τ D p l₁ r₁ l₂ r₂ σ σ₂ hR₁ hR₂ hl₁ _hpvar hpσ
  obtain ⟨h₁, h₂⟩ := Joinable.criticalPeak D hR₁ hR₂ hl₁ hpσ
  exact hconf τ _ _ _ (.single h₁) (.single h₂)

/-- **Confluence, decided by the proper overlaps** — the critical pair lemma at a system with the
subterm property, where Proposition 2.8 supplies the termination Newman's lemma asks for. -/
theorem confluent_iff_criticalPairsJoinable {R : Rules S α} (hsub : SubtermProperty R) :
    Confluent R ↔ CriticalPairsJoinable R :=
  ⟨criticalPairsJoinable_of_confluent,
    fun hcp => (convergent_of_locallyConfluent hsub
      (locallyConfluent_of_criticalPairsJoinable hcp)).2⟩

/-- And the convergence that goes with it. -/
theorem convergent_of_criticalPairsJoinable {R : Rules S α} (hsub : SubtermProperty R)
    (hcp : CriticalPairsJoinable R) : Convergent R :=
  convergent_of_locallyConfluent hsub (locallyConfluent_of_criticalPairsJoinable hcp)

end Preliminaires
