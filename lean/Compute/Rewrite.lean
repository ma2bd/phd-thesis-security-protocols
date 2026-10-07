import Compute.Match

/-!
# The equality oracle

Layer 1 of `PLAN-TOOL.md`. Every rule of the procedure that compares two values compares them
**modulo `E`**: `XResolved`'s disequality clause, the normality side conditions, `Fail`, and the
test the inclusion criterion runs. The chapter grants itself "un oracle pour le problème du mot",
and assumes `ℛ` convergent; under that assumption the oracle is normalisation, and this file builds
it from the matcher of `Compute/Match.lean`.

Three steps, each with the statement that ties it to `Preliminaires.Step`:

* `rootStep?` applies the first rule of the list that matches at the root;
* `step?` rewrites innermost-first — an argument if one can be rewritten, the root otherwise — and
  returns `none` exactly on the terms the relation calls `Normal`;
* `normalise` iterates `step?` on a fuel, and `conv_iff_normalise_eq` reads two normal forms as a
  decision of `Conv`.

The fuel is unavoidable here, and is the honest form of the chapter's hypothesis: a system that
does not terminate has no normalisation function, so what is proved is that *termination supplies
the fuel* (`exists_normalise`), not that some fixed number does.
-/

namespace Compute

open Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- **A rewriting system as data.** The chapter's `ℛ` is a `Set` of rules; a tool is handed a list
of them. (The type is the one `Eqns` already has: a rule and an equation are the same datum, read
with a direction or without one.) -/
abbrev RuleList (S : Signature) (α : S.Srt → Type) : Type := List (Rule S α)

/-- **The system a list denotes.** -/
def RuleList.toRules (R : RuleList S α) : Rules S α := {p | p ∈ R}

@[simp] theorem RuleList.mem_toRules {R : RuleList S α} {p : Rule S α} :
    p ∈ R.toRules ↔ p ∈ R := Iff.rfl

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-! ## A step at the root -/

/-- **Applying one rule at the root.** The sorts have to agree — a rule is a sort together with two
terms of it — and then the rule's left side is matched against the term. -/
def ruleStep? (p : Rule S α) {τ : S.Srt} (t : Term S α τ) : Option (Term S α τ) :=
  if h : p.1 = τ then
    (matchTerm (cast (congrArg (Term S α) h) p.2.1) t).map fun σ =>
      (cast (congrArg (Term S α) h) p.2.2).subst (Assoc.toSubst σ)
  else none

/-- At a rule of the term's own sort the cast disappears, and this is the only form the proofs
need: a step is given by a rule at the sort of the term it rewrites. -/
@[simp] theorem ruleStep?_mk {τ : S.Srt} (l r t : Term S α τ) :
    ruleStep? (⟨τ, l, r⟩ : Rule S α) t
      = (matchTerm l t).map fun σ => r.subst (Assoc.toSubst σ) := by
  simp [ruleStep?]

theorem ruleStep?_of_ne {p : Rule S α} {τ : S.Srt} (t : Term S α τ) (h : p.1 ≠ τ) :
    ruleStep? p t = none := by
  simp [ruleStep?, h]

/-- **A step at the root**: the first rule of the list that applies. -/
def rootStep? (R : RuleList S α) {τ : S.Srt} (t : Term S α τ) : Option (Term S α τ) :=
  R.findSome? fun p => ruleStep? p t

/-- **What it returns is a step.** -/
theorem rootStep?_sound {R : RuleList S α} {τ : S.Srt} {t u : Term S α τ}
    (h : rootStep? R t = some u) : Step R.toRules t u := by
  obtain ⟨p, hp, hpu⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨υ, l, r⟩ := p
  by_cases hτ : υ = τ
  · subst hτ
    rw [ruleStep?_mk, Option.map_eq_some_iff] at hpu
    obtain ⟨σ, hσ, rfl⟩ := hpu
    rw [← matchTerm_sound hσ]
    exact Step.rule _ hp
  · rw [ruleStep?_of_ne t hτ] at hpu
    exact absurd hpu (by simp)

/-- **And nothing is missed**: if it returns nothing then no rule of the list has an instance of its
left side equal to the term. -/
theorem rootStep?_eq_none {R : RuleList S α} {τ : S.Srt} {t : Term S α τ}
    (h : rootStep? R t = none) {l r : Term S α τ} (hp : (⟨τ, l, r⟩ : Rule S α) ∈ R)
    (σ : Subst S α α) : l.subst σ ≠ t := by
  intro hlt
  have := List.findSome?_eq_none_iff.mp h _ hp
  rw [ruleStep?_mk, Option.map_eq_none_iff] at this
  obtain ⟨_, hσ⟩ := matchTerm_isSome hlt
  exact absurd (this.symm.trans hσ) (by simp)

/-! ## A step anywhere

Innermost-first, which is what makes `step? = none` the same thing as normality: the root is tried
only once no argument can be rewritten, so the inversion lemma
`Preliminaires.exists_rule_of_not_normal` — the one the two `Context` rules are read from — applies
exactly in the situation the recursion leaves.
-/

/-- **One rewrite step.** -/
def step? (R : RuleList S α) : ∀ {τ : S.Srt}, Term S α τ → Option (Term S α τ)
  | _, .var x => rootStep? R (Term.var x)
  | _, .app f hf ts =>
    match (List.finRange (S.arity f)).findSome? fun i =>
        (step? R (ts i)).map (Function.update ts i) with
    | some us => some (.app f hf us)
    | none => rootStep? R (.app f hf ts)

theorem step?_var {R : RuleList S α} {τ : S.Srt} (x : α τ) :
    step? R (Term.var x) = rootStep? R (Term.var x) := rfl

theorem step?_app_of_arg {R : RuleList S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {ts us : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ((List.finRange (S.arity f)).findSome? fun i =>
      (step? R (ts i)).map (Function.update ts i)) = some us) :
    step? R (Term.app f hf ts) = some (.app f hf us) := by
  rw [step?, h]

theorem step?_app_of_normal {R : RuleList S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ((List.finRange (S.arity f)).findSome? fun i =>
      (step? R (ts i)).map (Function.update ts i)) = none) :
    step? R (Term.app f hf ts) = rootStep? R (Term.app f hf ts) := by
  rw [step?, h]

/-- **What it returns is a step.** -/
theorem step?_sound {R : RuleList S α} : ∀ {τ : S.Srt} {t u : Term S α τ},
    step? R t = some u → Step R.toRules t u := by
  intro τ t
  induction t with
  | var x => intro u h; exact rootStep?_sound (by rw [← step?_var x]; exact h)
  | app f hf ts ih =>
    intro u h
    cases hfs : (List.finRange (S.arity f)).findSome? fun i =>
        (step? R (ts i)).map (Function.update ts i) with
    | some us =>
      rw [step?_app_of_arg hf hfs, Option.some.injEq] at h
      obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hfs
      rw [Option.map_eq_some_iff] at hi
      obtain ⟨v, hv, rfl⟩ := hi
      subst h
      simpa using Step.congr_update hf ts i (ih i hv)
    | none =>
      rw [step?_app_of_normal hf hfs] at h
      exact rootStep?_sound h

/-- **And nothing is missed**: a term it cannot rewrite is in normal form. -/
theorem step?_eq_none {R : RuleList S α} : ∀ {τ : S.Srt} {t : Term S α τ},
    step? R t = none → Normal R.toRules t := by
  intro τ t
  induction t with
  | var x =>
    intro h u hstep
    obtain ⟨υ, l, r, hR, w, hw, σ, hwσ⟩ := hstep.exists_rule
    cases hw with
    | refl _ => exact rootStep?_eq_none (by rw [← step?_var x]; exact h) hR σ hwσ.symm
    | proper hsub => cases hsub
  | app f hf ts ih =>
    intro h
    have hfs : ((List.finRange (S.arity f)).findSome? fun i =>
        (step? R (ts i)).map (Function.update ts i)) = none := by
      cases hc : (List.finRange (S.arity f)).findSome? fun i =>
          (step? R (ts i)).map (Function.update ts i) with
      | some us => rw [step?_app_of_arg hf hc] at h; exact absurd h (by simp)
      | none => rfl
    have hargs : ∀ i, Normal R.toRules (ts i) := by
      intro i
      refine ih i ?_
      cases hi : step? R (ts i) with
      | none => rfl
      | some v =>
        exact absurd (List.findSome?_eq_none_iff.mp hfs i (List.mem_finRange i))
          (by rw [hi]; simp)
    intro u hstep
    obtain ⟨l, r, σ, hR, hlσ⟩ :=
      exists_rule_of_not_normal hargs (fun hc => hc u hstep)
    exact rootStep?_eq_none (by rw [← step?_app_of_normal hf hfs]; exact h) hR σ hlσ

/-! ## Normalisation -/

/-- **Normalisation with fuel**: `none` when the fuel runs out. -/
def normalise (R : RuleList S α) : Nat → ∀ {τ : S.Srt}, Term S α τ → Option (Term S α τ)
  | 0, _, _ => none
  | n + 1, _, t =>
    match step? R t with
    | some u => normalise R n u
    | none => some t

@[simp] theorem normalise_zero {R : RuleList S α} {τ : S.Srt} (t : Term S α τ) :
    normalise R 0 t = none := rfl

theorem normalise_of_step {R : RuleList S α} {n : Nat} {τ : S.Srt} {t v : Term S α τ}
    (h : step? R t = some v) : normalise R (n + 1) t = normalise R n v := by
  rw [normalise, h]

theorem normalise_of_normal {R : RuleList S α} {n : Nat} {τ : S.Srt} {t : Term S α τ}
    (h : step? R t = none) : normalise R (n + 1) t = some t := by
  rw [normalise, h]

/-- **What it returns is a normal form of the term it was given.** -/
theorem normalise_normalFormOf {R : RuleList S α} : ∀ (n : Nat) {τ : S.Srt}
    {t u : Term S α τ}, normalise R n t = some u → NormalFormOf R.toRules t u
  | 0, _, _, _, h => by simp at h
  | n + 1, τ, t, u, h => by
    cases hs : step? R t with
    | some v =>
      rw [normalise_of_step hs] at h
      obtain ⟨hred, hnorm⟩ := normalise_normalFormOf n h
      exact ⟨.head (step?_sound hs) hred, hnorm⟩
    | none =>
      rw [normalise_of_normal hs, Option.some.injEq] at h
      subst h
      exact ⟨.refl, step?_eq_none hs⟩

/-- **More fuel gives the same answer.** -/
theorem normalise_mono {R : RuleList S α} : ∀ (n m : Nat) {τ : S.Srt} {t u : Term S α τ},
    normalise R n t = some u → n ≤ m → normalise R m t = some u
  | 0, _, _, _, _, h, _ => by simp at h
  | _ + 1, 0, _, _, _, _, hnm => by omega
  | n + 1, m + 1, τ, t, u, h, hnm => by
    cases hs : step? R t with
    | some v =>
      rw [normalise_of_step (n := n) hs] at h
      rw [normalise_of_step (n := m) hs]
      exact normalise_mono n m h (by omega)
    | none =>
      rw [normalise_of_normal (n := n) hs] at h
      rw [normalise_of_normal (n := m) hs]
      exact h

/-- **Termination supplies the fuel.** This is the exact content of the chapter's hypothesis: the
tool's fuel is not a fudge but the number of steps the system's termination guarantees exists. -/
theorem exists_normalise {R : RuleList S α} (hterm : Terminating R.toRules) {τ : S.Srt}
    (t : Term S α τ) : ∃ (n : Nat) (u : Term S α τ), normalise R n t = some u := by
  refine (hterm τ).induction
    (C := fun t => ∃ (n : Nat) (u : Term S α τ), normalise R n t = some u) t ?_
  clear t
  intro a ih
  cases hs : step? R a with
  | some v =>
    obtain ⟨n, u, hu⟩ := ih v (step?_sound hs)
    exact ⟨n + 1, u, by rw [normalise_of_step hs]; exact hu⟩
  | none => exact ⟨1, a, normalise_of_normal hs⟩

/-! ## The oracle

Two normal forms decide the word problem. The statement is the one the procedure uses: under
confluence — half of the chapter's `Convergent ℛ` — `=_ℛ` is equality of normal forms.
-/

/-- **Normalisation decides conversion.** -/
theorem conv_iff_normalise_eq {R : RuleList S α} (hconf : Confluent R.toRules) {n m : Nat}
    {τ : S.Srt} {u v u' v' : Term S α τ} (hu : normalise R n u = some u')
    (hv : normalise R m v = some v') : Conv R.toRules u v ↔ u' = v' := by
  obtain ⟨hur, hun⟩ := normalise_normalFormOf n hu
  obtain ⟨hvr, hvn⟩ := normalise_normalFormOf m hv
  constructor
  · intro h
    refine ARS.eq_of_eqvGen_of_normal (hconf τ) hun hvn ?_
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (ARS.eqvGen_of_reflTransGen hur))
      (Relation.EqvGen.trans _ _ _ h (ARS.eqvGen_of_reflTransGen hvr))
  · intro he
    subst he
    exact Relation.EqvGen.trans _ _ _ (ARS.eqvGen_of_reflTransGen hur)
      (Relation.EqvGen.symm _ _ (ARS.eqvGen_of_reflTransGen hvr))

/-- **The decision, as a function**: `none` when the fuel runs out. -/
def convDec (R : RuleList S α) (n : Nat) {τ : S.Srt} (u v : Term S α τ) : Option Bool :=
  match normalise R n u, normalise R n v with
  | some u', some v' => some (decide (u' = v'))
  | _, _ => none

theorem convDec_eq {R : RuleList S α} {n : Nat} {τ : S.Srt} {u v u' v' : Term S α τ}
    (hu : normalise R n u = some u') (hv : normalise R n v = some v') :
    convDec R n u v = some (decide (u' = v')) := by
  rw [convDec, hu, hv]

/-- **And its answer is the right one.** -/
theorem convDec_sound {R : RuleList S α} (hconf : Confluent R.toRules) {n : Nat} {τ : S.Srt}
    {u v : Term S α τ} {b : Bool} (h : convDec R n u v = some b) :
    b = true ↔ Conv R.toRules u v := by
  cases hu : normalise R n u with
  | none => rw [convDec, hu] at h; exact absurd h (by simp)
  | some u' =>
    cases hv : normalise R n v with
    | none => rw [convDec, hu, hv] at h; exact absurd h (by simp)
    | some v' =>
      rw [convDec_eq hu hv, Option.some.injEq] at h
      subst h
      rw [decide_eq_true_iff]
      exact (conv_iff_normalise_eq hconf hu hv).symm


/-- **And so does the decision it makes**: more fuel does not change an answer, only supply one. -/
theorem convDec_mono {R : RuleList S α} {n m : Nat} {τ : S.Srt} {u v : Term S α τ} {b : Bool}
    (hnm : n ≤ m) (h : convDec R n u v = some b) : convDec R m u v = some b := by
  cases hu : normalise R n u with
  | none => rw [convDec, hu] at h; exact absurd h (by simp)
  | some u' =>
    cases hv : normalise R n v with
    | none => rw [convDec, hu, hv] at h; exact absurd h (by simp)
    | some v' =>
      rw [convDec_eq hu hv] at h
      rw [convDec_eq (normalise_mono n m hu hnm) (normalise_mono n m hv hnm)]
      exact h

/-- **A terminating system makes it total.** -/
theorem exists_convDec {R : RuleList S α} (hterm : Terminating R.toRules) {τ : S.Srt}
    (u v : Term S α τ) : ∃ (n : Nat) (b : Bool), convDec R n u v = some b := by
  obtain ⟨n, u', hu⟩ := exists_normalise hterm u
  obtain ⟨m, v', hv⟩ := exists_normalise hterm v
  exact ⟨n + m, _, convDec_eq (normalise_mono n (n + m) hu (by omega))
    (normalise_mono m (n + m) hv (by omega))⟩

end Compute
