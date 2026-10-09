import Compute.Match
import Preliminaires.Unification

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
    (matchTerm? (cast (congrArg (Term S α) h) p.2.1) t).map fun σ =>
      (cast (congrArg (Term S α) h) p.2.2).subst (Assoc.toSubst σ)
  else none

/-- At a rule of the term's own sort the cast disappears, and this is the only form the proofs
need: a step is given by a rule at the sort of the term it rewrites. -/
@[simp] theorem ruleStep?_mk {τ : S.Srt} (l r t : Term S α τ) :
    ruleStep? (⟨τ, l, r⟩ : Rule S α) t
      = (matchTerm? l t).map fun σ => r.subst (Assoc.toSubst σ) := by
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
    rw [← matchTerm?_sound hσ]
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
  obtain ⟨_, hσ⟩ := matchTerm?_isSome hlt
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
def convDec? (R : RuleList S α) (n : Nat) {τ : S.Srt} (u v : Term S α τ) : Option Bool :=
  match normalise R n u, normalise R n v with
  | some u', some v' => some (decide (u' = v'))
  | _, _ => none

theorem convDec?_eq {R : RuleList S α} {n : Nat} {τ : S.Srt} {u v u' v' : Term S α τ}
    (hu : normalise R n u = some u') (hv : normalise R n v = some v') :
    convDec? R n u v = some (decide (u' = v')) := by
  rw [convDec?, hu, hv]

/-- **And its answer is the right one.** -/
theorem convDec?_sound {R : RuleList S α} (hconf : Confluent R.toRules) {n : Nat} {τ : S.Srt}
    {u v : Term S α τ} {b : Bool} (h : convDec? R n u v = some b) :
    b = true ↔ Conv R.toRules u v := by
  cases hu : normalise R n u with
  | none => rw [convDec?, hu] at h; exact absurd h (by simp)
  | some u' =>
    cases hv : normalise R n v with
    | none => rw [convDec?, hu, hv] at h; exact absurd h (by simp)
    | some v' =>
      rw [convDec?_eq hu hv, Option.some.injEq] at h
      subst h
      rw [decide_eq_true_iff]
      exact (conv_iff_normalise_eq hconf hu hv).symm


/-- **And so does the decision it makes**: more fuel does not change an answer, only supply one. -/
theorem convDec?_mono {R : RuleList S α} {n m : Nat} {τ : S.Srt} {u v : Term S α τ} {b : Bool}
    (hnm : n ≤ m) (h : convDec? R n u v = some b) : convDec? R m u v = some b := by
  cases hu : normalise R n u with
  | none => rw [convDec?, hu] at h; exact absurd h (by simp)
  | some u' =>
    cases hv : normalise R n v with
    | none => rw [convDec?, hu, hv] at h; exact absurd h (by simp)
    | some v' =>
      rw [convDec?_eq hu hv] at h
      rw [convDec?_eq (normalise_mono n m hu hnm) (normalise_mono n m hv hnm)]
      exact h

/-- **A terminating system makes it total.** -/
theorem exists_convDec {R : RuleList S α} (hterm : Terminating R.toRules) {τ : S.Srt}
    (u v : Term S α τ) : ∃ (n : Nat) (b : Bool), convDec? R n u v = some b := by
  obtain ⟨n, u', hu⟩ := exists_normalise hterm u
  obtain ⟨m, v', hv⟩ := exists_normalise hterm v
  exact ⟨n + m, _, convDec?_eq (normalise_mono n (n + m) hu (by omega))
    (normalise_mono m (n + m) hv (by omega))⟩


/-! ## The oracle under a renaming of the variables

The search enumerates a derivation **up to a renaming** — a rule's fresh copy is minted from the
deterministic supply, not from the one the derivation chose — so the verdict's test is read at a
*renamed* resolved system, and at the fuel the enumerators run on. That costs nothing: the oracle
commutes with an invertible renaming of the variables, step for step, so it gives the same answer at
the renamed term and needs no more fuel there than at the term.

The one condition is on the rules, and it is the usual one: a rule's right side may mention no
variable its left side does not. The thesis never states it, and the reason is that a rule breaking
it is not **terminating** — instantiate the extra variable with the left side's own instance and the
rewrite repeats inside its own result — so `Terminating ℛ`, which the chapter assumes throughout,
already rules such a rule out. That implication is not formalised here: what is asked is the
syntactic form of the condition, which a tool can check and which the chapter's own `ℛ` has.
-/

section Renaming

/-- Scanning a list for the first answer commutes with reading the answers through a function. -/
theorem findSome?_map {β γ δ : Type} (g : γ → δ) (f : β → Option γ) :
    ∀ l : List β, (l.findSome? fun p => (f p).map g) = (l.findSome? f).map g
  | [] => rfl
  | p :: rest => by
    rw [List.findSome?_cons, List.findSome?_cons]
    cases f p with
    | none => simpa using findSome?_map g f rest
    | some u => simp

/-- And it reads the list only at its own entries. -/
theorem findSome?_congr {β γ : Type} {f g : β → Option γ} :
    ∀ {l : List β}, (∀ p ∈ l, f p = g p) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | p :: rest, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h p (List.mem_cons_self ..),
      findSome?_congr fun q hq => h q (List.mem_cons_of_mem _ hq)]

variable {ρ σ : ∀ τ : S.Srt, α τ → α τ}

/-- **One rule's step at the root commutes with a renaming**, which is where the condition on the
rules is spent: the matcher is determined at the left side's variables, so the two instances of the
right side agree only if the right side mentions no others. -/
theorem ruleStep?_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {p : Rule S α}
    (hvars : p.rhs.varFinset ⊆ p.lhs.varFinset) {τ : S.Srt} (t : Term S α τ) :
    ruleStep? p (t.subst fun υ y => Term.var (ρ υ y))
      = (ruleStep? p t).map fun u => u.subst fun υ y => Term.var (ρ υ y) := by
  obtain ⟨υ, l, r⟩ := p
  by_cases hτ : υ = τ
  · subst hτ
    simp only [Rule.lhs, Rule.rhs] at hvars
    rw [ruleStep?_mk, ruleStep?_mk]
    cases hm : matchTerm? l t with
    | none =>
      simp only [Option.map_none]
      refine Option.map_eq_none_iff.mpr ?_
      cases hm' : matchTerm? l (t.subst fun υ y => Term.var (ρ υ y)) with
      | none => rfl
      | some a' =>
        refine absurd ?_ (by rw [hm]; simp : ¬ ∃ a : Assoc S α, matchTerm? l t = some a)
        refine matchTerm?_isSome (θ := fun υ y =>
          (Assoc.toSubst a' υ y).subst fun υ y => Term.var (σ υ y)) ?_
        rw [← Term.subst_subst, matchTerm?_sound hm', Term.subst_ren_inv hinv]
    | some a =>
      have heq : l.subst (fun υ y => (Assoc.toSubst a υ y).subst
          fun υ y => Term.var (ρ υ y)) = t.subst fun υ y => Term.var (ρ υ y) := by
        rw [← Term.subst_subst, matchTerm?_sound hm]
      obtain ⟨a', ha'⟩ := matchTerm?_isSome heq
      rw [ha']
      simp only [Option.map_some]
      refine congrArg some ?_
      rw [Term.subst_subst]
      exact Term.subst_congr fun q hq =>
        Term.eq_of_subst_eq ((matchTerm?_sound ha').trans heq.symm) q (hvars hq)
  · rw [ruleStep?_of_ne _ hτ, ruleStep?_of_ne _ hτ, Option.map_none]

/-- **And so does the step the list makes**, the same rule being the first to match. -/
theorem rootStep?_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : RuleList S α}
    (hvars : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) {τ : S.Srt} (t : Term S α τ) :
    rootStep? R (t.subst fun υ y => Term.var (ρ υ y))
      = (rootStep? R t).map fun u => u.subst fun υ y => Term.var (ρ υ y) := by
  rw [rootStep?, rootStep?, ← findSome?_map]
  exact findSome?_congr fun p hp => ruleStep?_ren hinv (hvars p hp) t

/-- **And so does a step anywhere**: the recursion looks at the same argument, the renaming moving
no symbol and so no redex. -/
theorem step?_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : RuleList S α}
    (hvars : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) :
    ∀ {τ : S.Srt} (t : Term S α τ),
      step? R (t.subst fun υ y => Term.var (ρ υ y))
        = (step? R t).map fun u => u.subst fun υ y => Term.var (ρ υ y) := by
  intro τ t
  induction t with
  | var x => rw [Term.subst_var, step?_var, step?_var, ← rootStep?_ren hinv hvars, Term.subst_var]
  | app f hf ts ih =>
    have hupd : ∀ (i : Fin (S.arity f)) (u : Term S α (S.argSort f i)),
        Function.update (fun j => (ts j).subst fun υ y => Term.var (ρ υ y)) i
            (u.subst fun υ y => Term.var (ρ υ y))
          = fun j => (Function.update ts i u j).subst fun υ y => Term.var (ρ υ y) := by
      intro i u
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj]
    have hinner : ((List.finRange (S.arity f)).findSome? fun i =>
          (step? R ((ts i).subst fun υ y => Term.var (ρ υ y))).map
            (Function.update (fun j => (ts j).subst fun υ y => Term.var (ρ υ y)) i))
        = (((List.finRange (S.arity f)).findSome? fun i =>
            (step? R (ts i)).map (Function.update ts i)).map
          fun us j => (us j).subst fun υ y => Term.var (ρ υ y)) := by
      rw [← findSome?_map]
      refine findSome?_congr fun i _ => ?_
      rw [ih i, Option.map_map, Option.map_map]
      congr 1
      funext u
      simpa [Function.comp] using hupd i u
    rw [Term.subst_app]
    cases hfs : (List.finRange (S.arity f)).findSome? fun i =>
        (step? R (ts i)).map (Function.update ts i) with
    | some us =>
      have hinner' : ((List.finRange (S.arity f)).findSome? fun i =>
            (step? R ((ts i).subst fun υ y => Term.var (ρ υ y))).map
              (Function.update (fun j => (ts j).subst fun υ y => Term.var (ρ υ y)) i))
          = some fun j => (us j).subst fun υ y => Term.var (ρ υ y) := by
        rw [hinner, hfs, Option.map_some]
      rw [step?_app_of_arg hf hinner', step?_app_of_arg hf hfs, Option.map_some, Term.subst_app]
    | none =>
      have hinner' : ((List.finRange (S.arity f)).findSome? fun i =>
            (step? R ((ts i).subst fun υ y => Term.var (ρ υ y))).map
              (Function.update (fun j => (ts j).subst fun υ y => Term.var (ρ υ y)) i))
          = none := by
        rw [hinner, hfs, Option.map_none]
      rw [step?_app_of_normal hf hinner', step?_app_of_normal hf hfs, ← Term.subst_app,
        rootStep?_ren hinv hvars]

/-- **Normalisation commutes with a renaming**, at the same fuel: the two runs take the same steps.
This is what lets the verdict's test be read at a renamed system without more fuel than at the
system — the search enumerating a derivation only up to a renaming. -/
theorem normalise_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : RuleList S α}
    (hvars : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) :
    ∀ (n : Nat) {τ : S.Srt} (t : Term S α τ),
      normalise R n (t.subst fun υ y => Term.var (ρ υ y))
        = (normalise R n t).map fun u => u.subst fun υ y => Term.var (ρ υ y)
  | 0, _, _ => by simp
  | n + 1, _, t => by
    cases hs : step? R t with
    | some v =>
      have hs' : step? R (t.subst fun υ y => Term.var (ρ υ y))
          = some (v.subst fun υ y => Term.var (ρ υ y)) := by
        rw [step?_ren hinv hvars t, hs, Option.map_some]
      rw [normalise_of_step hs', normalise_of_step hs, normalise_ren hinv hvars n v]
    | none =>
      have hs' : step? R (t.subst fun υ y => Term.var (ρ υ y)) = none := by
        rw [step?_ren hinv hvars t, hs, Option.map_none]
      rw [normalise_of_normal hs', normalise_of_normal hs, Option.map_some]

/-- **And so does the decision**, the comparison of normal forms being a comparison of terms a
renaming is injective on. -/
theorem convDec?_ren (hinv : ∀ (τ : S.Srt) (x : α τ), σ τ (ρ τ x) = x) {R : RuleList S α}
    (hvars : ∀ p ∈ R, p.rhs.varFinset ⊆ p.lhs.varFinset) {n : Nat} {τ : S.Srt}
    (u v : Term S α τ) :
    convDec? R n (u.subst fun υ y => Term.var (ρ υ y)) (v.subst fun υ y => Term.var (ρ υ y))
      = convDec? R n u v := by
  cases hu : normalise R n u with
  | none => rw [convDec?, convDec?, hu, normalise_ren hinv hvars n u, hu]; simp
  | some u' =>
    cases hv : normalise R n v with
    | none =>
      rw [convDec?, convDec?, hu, hv, normalise_ren hinv hvars n u, normalise_ren hinv hvars n v,
        hu, hv]
      simp
    | some v' =>
      have hu' : normalise R n (u.subst fun υ y => Term.var (ρ υ y))
          = some (u'.subst fun υ y => Term.var (ρ υ y)) := by
        rw [normalise_ren hinv hvars n u, hu, Option.map_some]
      have hv' : normalise R n (v.subst fun υ y => Term.var (ρ υ y))
          = some (v'.subst fun υ y => Term.var (ρ υ y)) := by
        rw [normalise_ren hinv hvars n v, hv, Option.map_some]
      rw [convDec?_eq hu' hv', convDec?_eq hu hv]
      exact congrArg some (decide_eq_decide.mpr
        ⟨fun h => Term.subst_ren_injective hinv h, fun h => by rw [h]⟩)

end Renaming

end Compute
