import Compute.Steps
import Compute.Narrow
import Compute.Context
import Procedure.PreTerm
import Procedure.Vnps

/-!
# Resolvedness, tested

Layer 4 of `PLAN-TOOL.md` begins here: the search's **stopping condition**. Definition 4.4's
`XResolved` has four clauses, and they divide as every rule's premises have: two are finite checks
on the list — the right-hand sides of the constraints are variables, pairwise disjoint in what they
cover, and no equality constraint is left — and two are the **oracles** of layer 1, the normality
conditions being `step? = none` and the disequalities being a comparison of normal forms.

So this is where the fuel of layer 1 shows up in the procedure, and where the answer has to be
three-valued again: a disequality the fuel cannot settle leaves the verdict open, and saying
otherwise would be a lie about `Conv`.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- **Resolvedness is not affected by closing the rules under renaming**, either closure rewriting
exactly as the rules do. -/
theorem xResolved_renClosure [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
    {Γ : XSystem S α ι} (h : XResolved E R Γ) :
    XResolved E (renClosure R) Γ :=
  ⟨h.pre, h.noEq, h.neq, fun hit i u hu => h.norm hit i u (step_renClosure_iff.mp hu)⟩

theorem xResolved_renClosureInj [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
    {Γ : XSystem S α ι} (h : XResolved E R Γ) :
    XResolved E (renClosureInj R) Γ :=
  ⟨h.pre, h.noEq, h.neq, fun hit i u hu => h.norm hit i u (step_renClosureInj_iff.mp hu)⟩

/-- **And the other way round**: the normality clause is the only one that reads the rules, and a
system normalises under the closure exactly when it normalises under the rules. -/
theorem xResolved_of_renClosureInj [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}
    {Γ : XSystem S α ι} (h : XResolved E (renClosureInj R) Γ) :
    XResolved E R Γ :=
  ⟨h.pre, h.noEq, h.neq, fun hit i u hu => h.norm hit i u (step_renClosureInj_iff.mpr hu)⟩

/-- Whether an item is an equality constraint, which a resolved system has none of. -/
def isEqTest : XItem S α ι → Bool
  | .eq _ _ => true
  | _ => false

theorem not_isEq_of_isEqTest {it : XItem S α ι} (h : isEqTest it = false) : ¬ XItem.IsEq it := by
  cases it <;> simp [isEqTest, XItem.IsEq] at h ⊢

variable [Inhabited ι]

/-! ## The finite clauses, item by item -/

/-- Whether an item's right-hand side is a variable. -/
def varRhsTest : XItem S α ι → Bool
  | .ded _ t => !isApp (t default)
  | _ => true

theorem varRhs_of_varRhsTest [Subsingleton ι] {it : XItem S α ι} (h : varRhsTest it = true) :
    XItem.VarRhs it := by
  cases it with
  | ded X t =>
    cases hd : t default with
    | var x => exact ⟨x, by rw [val_eq_diag t default, hd]⟩
    | app f hf ts =>
      rw [varRhsTest, hd] at h
      simp at h
  | _ => trivial

/-- **And the test is complete**: an item whose right-hand side is a variable passes it. -/
theorem varRhsTest_of_varRhs [Subsingleton ι] {it : XItem S α ι} (h : XItem.VarRhs it) :
    varRhsTest it = true := by
  cases it with
  | ded X t =>
    obtain ⟨x, hx⟩ := h
    rw [varRhsTest, hx]
    simp
  | _ => rfl

/-! ## Pre-resolved

The disjointness clause reads *every pair of positions*, so it is the one test that looks at the
list twice over — `splits` inside `splits`, which is exactly how `Coalesce` reads a system.
-/

section PreResolved

variable [DecidableEq (Sigma α)] [Fintype ι]

/-- Whether what two positions cover is disjoint, at every pair of positions. -/
def coveredDisjTest (Γ : XSystem S α ι) : Bool :=
  (splits Γ).all fun s => (splits s.2.2).all fun s' =>
    decide (Disjoint (XItem.coveredFinset s.2.1) (XItem.coveredFinset s'.2.1))

/-- **Whether the system is pre-resolved** (Definition 4.4). -/
def preResolvedTest (Γ : XSystem S α ι) : Bool :=
  Γ.all varRhsTest && coveredDisjTest Γ

theorem preResolved_of_test [Subsingleton ι] {Γ : XSystem S α ι}
    (h : preResolvedTest Γ = true) : XPreResolved Γ := by
  rw [preResolvedTest, Bool.and_eq_true] at h
  refine ⟨fun it hit => varRhs_of_varRhsTest (List.all_eq_true.mp h.1 it hit), ?_⟩
  intro Γ₁ Γ₂ Γ₃ it it' heq
  subst heq
  have h1 := List.all_eq_true.mp h.2 _ (mem_splits_of_eq Γ₁ it (Γ₂ ++ it' :: Γ₃))
  have h2 := List.all_eq_true.mp h1 _ (mem_splits_of_eq Γ₂ it' Γ₃)
  rw [decide_eq_true_eq] at h2
  rw [Set.disjoint_left]
  intro p hp hp'
  exact Finset.disjoint_left.mp h2 (mem_XItem_coveredFinset.mpr hp)
    (mem_XItem_coveredFinset.mpr hp')


/-- **And the test is complete too**: a pre-resolved system passes it, each clause being the
reading the test makes of it. -/
theorem test_of_preResolved [Subsingleton ι] {Γ : XSystem S α ι} (h : XPreResolved Γ) :
    preResolvedTest Γ = true := by
  rw [preResolvedTest, Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun it hit => varRhsTest_of_varRhs (h.varRhs it hit), ?_⟩
  refine List.all_eq_true.mpr fun s hs => List.all_eq_true.mpr fun s' hs' => ?_
  rw [decide_eq_true_eq]
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  have hrest : s.2.2 = s'.1 ++ s'.2.1 :: s'.2.2 := eq_of_mem_splits hs'
  have hdisj := h.disj s.1 s'.1 s'.2.2 s.2.1 s'.2.1 (by rw [hΓ, hrest])
  rw [Finset.disjoint_left]
  intro p hp hp'
  rw [Set.disjoint_left] at hdisj
  exact hdisj (mem_XItem_coveredFinset.mp hp) (mem_XItem_coveredFinset.mp hp')

end PreResolved

/-! ## The two oracles -/

section Oracles

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- Whether the normality conditions hold: the first of the two oracles. -/
def normTest (R : RuleList S α) (Γ : XSystem S α ι) : Bool :=
  Γ.all fun it =>
    match it with
    | .norm t => (step? R (t default)).isNone
    | _ => true

theorem norm_of_normTest [Subsingleton ι] {R : RuleList S α} {Γ : XSystem S α ι}
    (h : normTest R Γ = true) {τ : S.Srt} {t : Val S α ι τ} (ht : XItem.norm t ∈ Γ) (i : ι) :
    Normal R.toRules (t i) := by
  have hnone : (step? R (t default)).isNone = true := List.all_eq_true.mp h _ ht
  rw [val_apply_eq t i default]
  exact step?_eq_none (Option.isNone_iff_eq_none.mp hnone)

/-- Whether the disequalities hold: the second oracle, and the one that can run out of fuel. -/
def neqTest? (fuel : Nat) (E : RuleList S α) : XSystem S α ι → Option Bool
  | [] => some true
  | it :: rest =>
    match it with
    | .neq u v =>
      match convDec? E fuel (u default) (v default) with
      | some true => some false
      | some false => neqTest? fuel E rest
      | none => none
    | _ => neqTest? fuel E rest

theorem neqv_of_neqTest [Subsingleton ι] {fuel : Nat} {E : RuleList S α}
    (hconf : Confluent E.toRules) :
    ∀ {Γ : XSystem S α ι}, neqTest? fuel E Γ = some true →
      ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ → Val.Neqv E.toRules u v
  | [], _, _, _, _, hit => by simp at hit
  | it :: rest, h, τ, u, v, hit => by
    rcases List.mem_cons.mp hit with rfl | hit'  -- a fresh name: `cases it` below reinstates the
    -- original hypothesis, which would otherwise shadow the narrowed one
    · have h' : (match convDec? E fuel (u default) (v default) with
          | some true => some false
          | some false => neqTest? fuel E rest
          | none => none) = some true := h
      cases hc : convDec? E fuel (u default) (v default) with
      | none => rw [hc] at h'; exact absurd h' (by simp)
      | some b =>
        cases b with
        | true => rw [hc] at h'; exact absurd h' (by simp)
        | false =>
          intro i
          rw [val_apply_eq u i default, val_apply_eq v i default]
          intro hconv
          exact absurd ((convDec?_sound hconf hc).mpr hconv) (by simp)
    · cases it with
      | neq u' v' =>
        have h' : (match convDec? E fuel (u' default) (v' default) with
            | some true => some false
            | some false => neqTest? fuel E rest
            | none => none) = some true := h
        cases hc : convDec? E fuel (u' default) (v' default) with
        | none => rw [hc] at h'; exact absurd h' (by simp)
        | some b =>
          cases b with
          | true => rw [hc] at h'; exact absurd h' (by simp)
          | false =>
            rw [hc] at h'
            exact neqv_of_neqTest hconf h' hit' 
      | _ =>
        have h₂ : neqTest? fuel E rest = some true := h
        exact neqv_of_neqTest hconf h₂ hit' 

end Oracles

/-! ## The verdict -/

section Verdict

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-- **Whether the system is resolved**, with the fuel the oracles need: `none` when a disequality
is left unsettled. -/
def resolvedTest? (fuel : Nat) (E R : RuleList S α) (Γ : XSystem S α ι) : Option Bool :=
  if preResolvedTest Γ && Γ.all (fun it => !isEqTest it) && normTest R Γ then
    neqTest? fuel E Γ
  else some false

theorem resolved_of_test [Subsingleton ι] {fuel : Nat} {E R : RuleList S α}
    (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    (h : resolvedTest? fuel E R Γ = some true) : XResolved E.toRules R.toRules Γ := by
  rw [resolvedTest?] at h
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue htests =>
    rw [Bool.and_eq_true, Bool.and_eq_true] at htests
    obtain ⟨⟨hpre, hnoeq⟩, hnorm⟩ := htests
    refine ⟨preResolved_of_test hpre, fun it hit hc => ?_, fun hit => neqv_of_neqTest hconf h hit,
      fun hit i => norm_of_normTest hnorm hit i⟩
    have hb := List.all_eq_true.mp hnoeq it hit
    rw [Bool.not_eq_true'] at hb
    exact not_isEq_of_isEqTest hb hc


/-! ### And the verdict's completeness

A resolved system passes the test, *given enough fuel* — which is where the chapter's hypotheses on
`ℛ` are spent: the disequalities are decided by normal forms, so the oracle has to terminate, and
`exists_convDec` is the statement that termination supplies the fuel. The other three clauses are
finite readings and need none.
-/

end Verdict

section VerdictComplete

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]

/-- The normality clause is a finite reading: a normal value passes it. -/
theorem normTest_of_norm [Subsingleton ι] {R : RuleList S α} {Γ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (t : Val S α ι τ), XItem.norm t ∈ Γ → ∀ i : ι, Normal R.toRules (t i)) :
    normTest R Γ = true := by
  refine List.all_eq_true.mpr fun it hit => ?_
  cases it with
  | norm t =>
    rw [Option.isNone_iff_eq_none]
    cases hs : step? R (t default) with
    | none => rfl
    | some u => exact absurd (step?_sound hs) (h _ t hit default u)
  | _ => rfl

/-- The oracle's answer does not change with more fuel. -/
theorem neqTest?_mono {E : RuleList S α} {n m : Nat} (hnm : n ≤ m) :
    ∀ (Γ : XSystem S α ι), neqTest? n E Γ = some true → neqTest? m E Γ = some true
  | [], _ => rfl
  | it :: rest, h => by
    cases it with
    | @neq τ u v =>
      have h' : (match convDec? E n (u (default : ι)) (v (default : ι)) with
          | some true => some false
          | some false => neqTest? n E rest
          | none => none) = some true := h
      cases hc : convDec? E n (u (default : ι)) (v (default : ι)) with
      | none => rw [hc] at h'; exact absurd h' (by simp)
      | some b =>
        cases b with
        | true => rw [hc] at h'; exact absurd h' (by simp)
        | false =>
          rw [hc] at h'
          change (match convDec? E m (u (default : ι)) (v (default : ι)) with
            | some true => some false
            | some false => neqTest? m E rest
            | none => none) = some true
          rw [convDec?_mono hnm hc]
          exact neqTest?_mono hnm rest h'
    | _ =>
      have h₂ : neqTest? n E rest = some true := h
      exact neqTest?_mono hnm rest h₂

/-- **And the disequality oracle answers `true` at a system whose disequalities hold**, at a fuel
each of them terminates under. -/
theorem exists_neqTest [Subsingleton ι] {E : RuleList S α} (hterm : Terminating E.toRules)
    (hconf : Confluent E.toRules) :
    ∀ {Γ : XSystem S α ι}, (∀ (τ : S.Srt) (u v : Val S α ι τ), XItem.neq u v ∈ Γ →
      Val.Neqv E.toRules u v) → ∃ fuel, neqTest? fuel E Γ = some true
  | [], _ => ⟨0, rfl⟩
  | it :: rest, h => by
    obtain ⟨fuel₀, hrest⟩ := exists_neqTest hterm hconf (Γ := rest)
      fun τ u v hit => h τ u v (List.mem_cons_of_mem _ hit)
    cases it with
    | @neq τ u v =>
      obtain ⟨n, b, hb⟩ := exists_convDec hterm (u (default : ι)) (v (default : ι))
      obtain rfl : b = false := by
        cases b with
        | false => rfl
        | true =>
          exact absurd ((convDec?_sound hconf hb).mp rfl)
            (h τ u v (List.mem_cons_self ..) (default : ι))
      refine ⟨max n fuel₀, ?_⟩
      have hb' : convDec? E (max n fuel₀) (u (default : ι)) (v (default : ι)) = some false :=
        convDec?_mono (Nat.le_max_left n fuel₀) hb
      change (match convDec? E (max n fuel₀) (u (default : ι)) (v (default : ι)) with
        | some true => some false
        | some false => neqTest? (max n fuel₀) E rest
        | none => none) = some true
      rw [hb']
      exact neqTest?_mono (Nat.le_max_right n fuel₀) rest hrest
    | _ => exact ⟨fuel₀, hrest⟩


/-- **More fuel does not lose the verdict.** The three finite clauses do not read the fuel and the
disequalities' oracle does not change its answer with more of it, so a fuel that settles the test
settles it for good — which is what reconciles the fuel the test needs with the one the enumerators
run on: take the larger. -/
theorem resolvedTest?_mono [Subsingleton ι] [Fintype ι] {n m : Nat} {E R : RuleList S α}
    (hnm : n ≤ m) {Γ : XSystem S α ι} (h : resolvedTest? n E R Γ = some true) :
    resolvedTest? m E R Γ = some true := by
  rw [resolvedTest?] at h ⊢
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hc =>
    split
    case isFalse hc' => exact absurd hc hc'
    case isTrue => exact neqTest?_mono hnm Γ h

/-- **A resolved system passes the test**, at a fuel its disequalities terminate under. The three
finite clauses need none; the disequalities are where the chapter's hypotheses on `ℛ` are spent. -/
theorem exists_resolvedTest [Subsingleton ι] [Fintype ι] {E R : RuleList S α}
    (hterm : Terminating E.toRules) (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    (h : XResolved E.toRules R.toRules Γ) :
    ∃ fuel, resolvedTest? fuel E R Γ = some true := by
  obtain ⟨fuel, hneq⟩ := exists_neqTest hterm hconf (Γ := Γ) fun τ u v hit => h.neq hit
  refine ⟨fuel, ?_⟩
  rw [resolvedTest?]
  split
  · exact hneq
  · next hc =>
    refine absurd ?_ hc
    rw [Bool.and_eq_true, Bool.and_eq_true]
    refine ⟨⟨test_of_preResolved h.pre, List.all_eq_true.mpr fun it hit => ?_⟩,
      normTest_of_norm fun τ t ht i => h.norm ht i⟩
    rw [Bool.not_eq_true']
    cases it with
    | eq u v => exact absurd (by trivial : XItem.IsEq (XItem.eq u v)) (h.noEq _ hit)
    | _ => rfl

end VerdictComplete

/-! ## The search

§4.4.3's standard derivation is a sequence of **phases**, and `XStdStar` says what one is: the
priority rules run before the first main rule — from an initial system that is `Discard` alone — and
then each phase is a main rule on a pre-resolved system, the pre-resolution rules to saturation, and
`Discard` to the end. The search is that shape read as a list: at each stage it collects the
systems reachable, and the verdict is whether any of them is resolved.

Two things it is **not**. It is not complete: the two `Context` rules are not among the main steps
it takes, so a system that needs one is not found — and `Fail`, which answers `none`, is a verdict
of its own rather than a step, so the search does not use it either. And its depth is a parameter:
the chapter's termination bounds the *length* of a standard derivation, but what bounds the search
is this argument, so `false` means "not found within these bounds", never "unsatisfiable".
-/

section MainStepsDef

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]
  [Kinds S] [Fresh S α] [DecidablePred (Kinds.Pub (S := S))]

/-- **The main steps the search takes: all six.** `Discard` is the one with a priority of its own,
so it is taken by `discardReach` rather than here. -/
def mainSteps (fuel : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain fuel Γ ++ stepNarrow fuel R₀ Γ ++ stepRelate Γ ++
    stepContext₁ fuel R₀ Γ ++ stepContext₂ fuel R₀ Γ

/-- **And each of the five is one of its rules.** -/
theorem mem_mainSteps_of_constrain {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain fuel Γ) : Δ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem mem_mainSteps_of_narrow {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepNarrow fuel R₀ Γ) : Δ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

theorem mem_mainSteps_of_relate {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepRelate Γ) : Δ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem mem_mainSteps_of_context₁ {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₁ fuel R₀ Γ) : Δ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inr h)

theorem mem_mainSteps_of_context₂ {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) : Δ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inr h

/-- **The four main rules that add no environment rule**, `Context-1` being enumerated apart with
the data its reading needs (`stepContext₁Data`): the decision (`Compute/Decide.lean`) tests the
stopping condition at the pre-resolved system alone for these, and at the cut as well for
`Context-1`, whose `Discard` run it also orders. -/
def mainSteps₄ (fuel : Nat) (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain fuel Γ ++ stepNarrow fuel R₀ Γ ++ stepRelate Γ ++ stepContext₂ fuel R₀ Γ

theorem mem_mainSteps₄_of_constrain {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain fuel Γ) : Δ ∈ mainSteps₄ fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl h))

theorem mem_mainSteps₄_of_narrow {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepNarrow fuel R₀ Γ) : Δ ∈ mainSteps₄ fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem mem_mainSteps₄_of_relate {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepRelate Γ) : Δ ∈ mainSteps₄ fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inr h)

theorem mem_mainSteps₄_of_context₂ {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) : Δ ∈ mainSteps₄ fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inr h

/-- **And each of the four is one of the five.** -/
theorem mem_mainSteps_of_mainSteps₄ {fuel : Nat} {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainSteps₄ fuel R₀ Γ) : Θ ∈ mainSteps fuel R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact mem_mainSteps_of_constrain h
  · exact mem_mainSteps_of_narrow h
  · exact mem_mainSteps_of_relate h
  · exact mem_mainSteps_of_context₂ h

end MainStepsDef

section Search

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]
  [Kinds S] [Subsingleton ι]

section Main

variable [Fresh S α] [DecidablePred (Kinds.Pub (S := S))]

theorem mainSteps_sound {fuel : Nat} {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ mainSteps fuel R₀ Γ) : XMainStep (renClosureInj R₀.toRules) Γ Δ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact stepConstrain_sound h
  · exact stepNarrow_sound h
  · exact stepRelate_sound h
  · exact stepContext₁_sound h
  · exact stepContext₂_sound h

end Main

section Discarding

variable [DecidablePred (Kinds.Pub (S := S))]

/-- The systems a run of at most `n` `Discard` steps reaches. -/
def discardReach : Nat → XSystem S α ι → List (XSystem S α ι)
  | 0, Γ => [Γ]
  | n + 1, Γ => Γ :: (stepDiscard Γ).flatMap (discardReach n)

theorem discardReach_sound : ∀ (n : Nat) (Γ Λ : XSystem S α ι),
    Λ ∈ discardReach n Γ → XDiscardStar Γ Λ
  | 0, Γ, Λ, h => by
    rw [discardReach, List.mem_singleton] at h
    exact h ▸ XDiscardStar.refl Γ
  | n + 1, Γ, Λ, h => by
    rw [discardReach, List.mem_cons] at h
    rcases h with rfl | h
    · exact XDiscardStar.refl _
    · rw [List.mem_flatMap] at h
      obtain ⟨Θ, hΘ, h⟩ := h
      exact XDiscardStar.head (stepDiscard_discardStep hΘ) (discardReach_sound n _ _ h)

end Discarding

section Reach

variable [DecidablePred (Kinds.Pub (S := S))] [Fresh S α]

/-- The systems one pre-resolution step reaches. -/
def preSteps (fuel : Nat) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepCoalesce Γ ++ stepImitate Γ ++ stepProject fuel Γ

theorem preSteps_sound {fuel : Nat} {Γ Δ : XSystem S α ι} (h : Δ ∈ preSteps fuel Γ) :
    XStep Γ (some Δ) := by
  rw [preSteps, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact stepCoalesce_sound h
  · exact stepImitate_sound h
  · exact stepProject_sound h

/-- The systems a run of at most `n` pre-resolution steps reaches. -/
def preReach (fuel : Nat) : Nat → XSystem S α ι → List (XSystem S α ι)
  | 0, Γ => [Γ]
  | n + 1, Γ => Γ :: (preSteps fuel Γ).flatMap (preReach fuel n)

theorem preReach_sound {fuel : Nat} : ∀ (n : Nat) (Γ Λ : XSystem S α ι),
    Λ ∈ preReach fuel n Γ → XPreStar Γ Λ
  | 0, Γ, Λ, h => by
    rw [preReach, List.mem_singleton] at h
    exact h ▸ XPreStar.refl Γ
  | n + 1, Γ, Λ, h => by
    rw [preReach, List.mem_cons] at h
    rcases h with rfl | h
    · exact XPreStar.refl _
    · rw [List.mem_flatMap] at h
      obtain ⟨Θ, hΘ, h⟩ := h
      exact XPreStar.head (preSteps_sound hΘ) (preReach_sound n _ _ h)

/-- **One phase**: a main rule on a pre-resolved system, the pre-resolution rules to a pre-resolved
system, and `Discard` to the end.

The guard is pre-resolvedness **alone**, and that is a finding rather than an omission: `Fail`
cannot fire here. The rule asks a constraint's right-hand side to be an application with a private
head, and pre-resolvedness asks every right-hand side to be a variable, so a pre-resolved system
has saturated `Fail` along with the other three (`stepFail_eq_false_of_preResolved`). The search did
test for it here, and the test was dead code: removing it prunes exactly as much and drops the
obligation that the pruning discard nothing a derivation passes through.

Where `Fail` *could* prune is inside the pre-resolution run, at a system that is not pre-resolved.
There the price is the other way round: the prune is **sound** — a system `Fail` fires at has no
solution (`comp_fail` contrapositive, through `stepFail_sound`), and the rules take a solution of a
conclusion to one of a premise — but its **completeness** needs a strong solution at every system
of the run, which `XPreStar` does not carry and only §4.5's own dispatch supplies. -/
def phaseReach (fuel depth : Nat) (R₀ : RuleList S α) (Δ : XSystem S α ι) :
    List (XSystem S α ι) :=
  if preResolvedTest Δ then
    (mainSteps fuel R₀ Δ).flatMap fun Θ =>
      (preReach fuel depth Θ).flatMap fun Λ₁ =>
        if preResolvedTest Λ₁ then discardReach depth Λ₁ else []
  else []

theorem phaseReach_sound {fuel depth : Nat} {R₀ : RuleList S α} {Γ Δ Λ : XSystem S α ι}
    (hstd : XStdStar (renClosureInj R₀.toRules) Γ Δ) (h : Λ ∈ phaseReach fuel depth R₀ Δ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ := by
  rw [phaseReach] at h
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hpre =>
    rw [List.mem_flatMap] at h
    obtain ⟨Θ, hΘ, h⟩ := h
    rw [List.mem_flatMap] at h
    obtain ⟨Λ₁, hΛ₁, h⟩ := h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hpre₁ =>
      exact XStdStar.phase hstd (preResolved_of_test hpre) (mainSteps_sound hΘ)
        (preReach_sound depth _ _ hΛ₁) (preResolved_of_test hpre₁)
        (discardReach_sound depth _ _ h)

/-- **The systems a standard derivation of at most `n` phases reaches.** -/
def stdReach (fuel depth : Nat) (R₀ : RuleList S α) :
    Nat → XSystem S α ι → List (XSystem S α ι)
  | 0, Γ => discardReach depth Γ
  | n + 1, Γ =>
    (stdReach fuel depth R₀ n Γ).flatMap fun Δ => Δ :: phaseReach fuel depth R₀ Δ

theorem stdReach_sound {fuel depth : Nat} {R₀ : RuleList S α} : ∀ (n : Nat)
    (Γ Λ : XSystem S α ι), Λ ∈ stdReach fuel depth R₀ n Γ →
      XStdStar (renClosureInj R₀.toRules) Γ Λ
  | 0, Γ, Λ, h => XStdStar.start (discardReach_sound depth _ _ h)
  | n + 1, Γ, Λ, h => by
    rw [stdReach, List.mem_flatMap] at h
    obtain ⟨Δ, hΔ, h⟩ := h
    rcases List.mem_cons.mp h with rfl | h
    · exact stdReach_sound n _ _ hΔ
    · exact phaseReach_sound (stdReach_sound n _ _ hΔ) h

/-- **The search**: does some standard derivation of at most `phases` phases reach a resolved
system? -/
def search (fuel depth phases : Nat) (E R₀ : RuleList S α) (Γ : XSystem S α ι) : Bool :=
  (stdReach fuel depth R₀ phases Γ).any fun Λ => resolvedTest? fuel E R₀ Λ == some true

/-- **The resolved system the search finds**, which is what a tool prints: the solved form. -/
def searchFind? (fuel depth phases : Nat) (E R₀ : RuleList S α) (Γ : XSystem S α ι) :
    Option (XSystem S α ι) :=
  (stdReach fuel depth R₀ phases Γ).find? fun Λ => resolvedTest? fuel E R₀ Λ == some true

theorem searchFind?_sound {fuel depth phases : Nat} {E R₀ : RuleList S α}
    (hconf : Confluent E.toRules) {Γ Λ : XSystem S α ι}
    (h : searchFind? fuel depth phases E R₀ Γ = some Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  rw [searchFind?] at h
  refine ⟨stdReach_sound phases _ _ (List.mem_of_find?_eq_some h), ?_⟩
  have hres := List.find?_some h
  rw [beq_iff_eq] at hres
  exact xResolved_renClosureInj (resolved_of_test hconf hres)

/-- **Soundness**: a positive answer exhibits a standard derivation to a resolved system, which is
the right-hand side of `sol_iff_exists_resolved` — so by that biconditional the system it was
started from is satisfiable. -/
theorem search_sound {fuel depth phases : Nat} {E R₀ : RuleList S α}
    (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    (h : search fuel depth phases E R₀ Γ = true) :
    ∃ Λ : XSystem S α ι, XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  rw [search, List.any_eq_true] at h
  obtain ⟨Λ, hΛ, hres⟩ := h
  rw [beq_iff_eq] at hres
  exact ⟨Λ, stdReach_sound phases _ _ hΛ, xResolved_renClosureInj (resolved_of_test hconf hres)⟩



end Reach

end Search

/-! ## The same search, with an answer rather than a list

`stdReach` **builds** the systems a standard derivation reaches and `search` scans the list
afterwards, so a problem whose answer sits on the first branch pays for every other branch too —
Lean's lists being strict, and the expensive part being the two `Context` rules' enumeration at
every node. The functions here are the same recursions with the test threaded through, stopping at
the first system that passes it, and the saving is the last level: a phase is expanded only when the
levels before it have produced nothing.

`stdReach` stays, because it is what the soundness statement is about. Each `Find` function is tied
back to it by a membership lemma, so `searchFirst?_sound` is the old proof with one more step.
-/

section FindDiscard

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))]

/-- `Discard` to the end, stopping at the first system the test passes. -/
def discardFind? (p : XSystem S α ι → Bool) : Nat → XSystem S α ι → Option (XSystem S α ι)
  | 0, Γ => if p Γ then some Γ else none
  | n + 1, Γ => if p Γ then some Γ else (stepDiscard Γ).findSome? (discardFind? p n)

theorem discardFind?_mem {p : XSystem S α ι → Bool} : ∀ (n : Nat) (Γ Λ : XSystem S α ι),
    discardFind? p n Γ = some Λ → Λ ∈ discardReach n Γ ∧ p Λ = true
  | 0, Γ, Λ, h => by
    rw [discardFind?] at h
    split at h
    case isTrue hp =>
      obtain rfl : Λ = Γ := (Option.some_inj.mp h).symm
      exact ⟨List.mem_singleton_self Λ, hp⟩
    case isFalse => exact absurd h (by simp)
  | n + 1, Γ, Λ, h => by
    rw [discardFind?] at h
    split at h
    case isTrue hp =>
      obtain rfl : Λ = Γ := (Option.some_inj.mp h).symm
      exact ⟨List.mem_cons_self .., hp⟩
    case isFalse =>
      obtain ⟨Θ, hΘ, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨hmem, hp⟩ := discardFind?_mem n Θ Λ h
      exact ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Θ, hΘ, hmem⟩), hp⟩

end FindDiscard

section FindPhase

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))] [Fresh S α]

/-- **One phase**, stopping at the first system the test passes. -/
def phaseFind? (fuel depth : Nat) (R₀ : RuleList S α) (p : XSystem S α ι → Bool)
    (Δ : XSystem S α ι) : Option (XSystem S α ι) :=
  if preResolvedTest Δ then
    (mainSteps fuel R₀ Δ).findSome? fun Θ =>
      (preReach fuel depth Θ).findSome? fun Λ₁ =>
        if preResolvedTest Λ₁ then discardFind? p depth Λ₁ else none
  else none

theorem phaseFind?_mem {fuel depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool}
    {Δ Λ : XSystem S α ι} (h : phaseFind? fuel depth R₀ p Δ = some Λ) :
    Λ ∈ phaseReach fuel depth R₀ Δ ∧ p Λ = true := by
  rw [phaseFind?] at h
  split at h
  case isFalse => exact absurd h (by simp)
  case isTrue hok =>
    obtain ⟨Θ, hΘ, h⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨Λ₁, hΛ₁, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue hpre₁ =>
      obtain ⟨hmem, hp⟩ := discardFind?_mem depth Λ₁ Λ h
      refine ⟨?_, hp⟩
      rw [phaseReach]
      split
      case isFalse hc => exact absurd hok hc
      case isTrue =>
        rw [List.mem_flatMap]
        refine ⟨Θ, hΘ, List.mem_flatMap.mpr ⟨Λ₁, hΛ₁, ?_⟩⟩
        split
        case isFalse hc => exact absurd hpre₁ hc
        case isTrue => exact hmem

/-- **A level of the search is contained in the next**, each system it reaches heading its own
group in the level above. -/
theorem stdReach_mono {fuel depth : Nat} {R₀ : RuleList S α} (n : Nat) (Γ : XSystem S α ι)
    {Λ : XSystem S α ι} (h : Λ ∈ stdReach fuel depth R₀ n Γ) :
    Λ ∈ stdReach fuel depth R₀ (n + 1) Γ := by
  rw [stdReach, List.mem_flatMap]
  exact ⟨Λ, h, List.mem_cons_self ..⟩

/-- **The search, stopping at the first answer.** -/
def stdFind? (fuel depth : Nat) (R₀ : RuleList S α) (p : XSystem S α ι → Bool) :
    Nat → XSystem S α ι → Option (XSystem S α ι)
  | 0, Γ => discardFind? p depth Γ
  | n + 1, Γ =>
    match stdFind? fuel depth R₀ p n Γ with
    | some Λ => some Λ
    | none => (stdReach fuel depth R₀ n Γ).findSome? fun Δ =>
        if p Δ then some Δ else phaseFind? fuel depth R₀ p Δ

theorem stdFind?_mem {fuel depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool} :
    ∀ (n : Nat) (Γ Λ : XSystem S α ι), stdFind? fuel depth R₀ p n Γ = some Λ →
      Λ ∈ stdReach fuel depth R₀ n Γ ∧ p Λ = true
  | 0, Γ, Λ, h => discardFind?_mem depth Γ Λ h
  | n + 1, Γ, Λ, h => by
    rw [stdFind?] at h
    cases hrec : stdFind? fuel depth R₀ p n Γ with
    | some Λ' =>
      rw [hrec, Option.some_inj] at h
      subst h
      obtain ⟨hmem, hp⟩ := stdFind?_mem n Γ _ hrec
      exact ⟨stdReach_mono n Γ hmem, hp⟩
    | none =>
      rw [hrec] at h
      obtain ⟨Δ, hΔ, h⟩ := List.exists_of_findSome?_eq_some h
      split at h
      case isTrue hp =>
        rw [Option.some_inj] at h
        subst h
        exact ⟨List.mem_flatMap.mpr ⟨Δ, hΔ, List.mem_cons_self ..⟩, hp⟩
      case isFalse =>
        obtain ⟨hmem, hp⟩ := phaseFind?_mem h
        exact ⟨List.mem_flatMap.mpr ⟨Δ, hΔ, List.mem_cons_of_mem _ hmem⟩, hp⟩

/-- **The first resolved system the search reaches**, which is what the tool asks for. -/
def searchFirst? (fuel depth phases : Nat) (E R₀ : RuleList S α) (Γ : XSystem S α ι) :
    Option (XSystem S α ι) :=
  stdFind? fuel depth R₀ (fun Λ => resolvedTest? fuel E R₀ Λ == some true) phases Γ

end FindPhase

section FindSound

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Subsingleton ι]

/-- **And it is sound in the same way** `searchFind?` is: what it returns is a system the search
reaches, and the test it passed is Definition 4.4's. -/
theorem searchFirst?_sound {fuel depth phases : Nat} {E R₀ : RuleList S α}
    (hconf : Confluent E.toRules) {Γ Λ : XSystem S α ι}
    (h : searchFirst? fuel depth phases E R₀ Γ = some Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  obtain ⟨hmem, hres⟩ := stdFind?_mem phases Γ Λ h
  rw [beq_iff_eq] at hres
  exact ⟨stdReach_sound phases _ _ hmem, xResolved_renClosureInj (resolved_of_test hconf hres)⟩

end FindSound

/-! ## And the two searches answer alike

`stdReach` is what the soundness statement is about and `stdFind?` is what runs, so completeness has
to cross the same bridge soundness does — in the other direction. Each `Find` function returning
`none` says that *nothing it reached* passes the test, which is the contrapositive of the membership
lemmas above, and the three compose into `searchFirst?_isSome`: where `search` answers `true`,
`searchFirst?` returns a system.
-/

section FindComplete

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))]

/-- Finding nothing in a `Discard` run means nothing the run reaches passes the test. -/
theorem discardFind?_eq_none {p : XSystem S α ι → Bool} :
    ∀ (n : Nat) (Γ : XSystem S α ι), discardFind? p n Γ = none →
      ∀ Λ ∈ discardReach n Γ, p Λ = false
  | 0, Γ, h, Λ, hmem => by
    rw [discardFind?] at h
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse hc =>
      rw [discardReach, List.mem_singleton] at hmem
      subst hmem
      exact Bool.eq_false_iff.mpr hc
  | n + 1, Γ, h, Λ, hmem => by
    rw [discardFind?] at h
    split at h
    case isTrue => exact absurd h (by simp)
    case isFalse hc =>
      rw [discardReach, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact Bool.eq_false_iff.mpr hc
      · obtain ⟨Θ, hΘ, hmem⟩ := List.mem_flatMap.mp hmem
        exact discardFind?_eq_none n Θ (List.findSome?_eq_none_iff.mp h Θ hΘ) Λ hmem

section FindCompletePhase

variable [Fresh S α]

/-- And the same of a phase. -/
theorem phaseFind?_eq_none {fuel depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool}
    {Δ : XSystem S α ι} (h : phaseFind? fuel depth R₀ p Δ = none) :
    ∀ Λ ∈ phaseReach fuel depth R₀ Δ, p Λ = false := by
  intro Λ hmem
  rw [phaseFind?] at h
  rw [phaseReach] at hmem
  split at h
  case isFalse hc =>
    split at hmem
    case isTrue hok => exact absurd hok hc
    case isFalse => exact absurd hmem (by simp)
  case isTrue hok =>
    split at hmem
    case isFalse hc => exact absurd hok hc
    case isTrue =>
      obtain ⟨Θ, hΘ, hmem⟩ := List.mem_flatMap.mp hmem
      obtain ⟨Λ₁, hΛ₁, hmem⟩ := List.mem_flatMap.mp hmem
      have hfind := List.findSome?_eq_none_iff.mp
        (List.findSome?_eq_none_iff.mp h Θ hΘ) Λ₁ hΛ₁
      split at hfind
      case isFalse hc =>
        split at hmem
        case isTrue hc' => exact absurd hc' hc
        case isFalse => exact absurd hmem (by simp)
      case isTrue hpre₁ =>
        split at hmem
        case isFalse hc => exact absurd hpre₁ hc
        case isTrue => exact discardFind?_eq_none depth Λ₁ hfind Λ hmem

/-- And of the search as a whole. -/
theorem stdFind?_eq_none {fuel depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool} :
    ∀ (n : Nat) (Γ : XSystem S α ι), stdFind? fuel depth R₀ p n Γ = none →
      ∀ Λ ∈ stdReach fuel depth R₀ n Γ, p Λ = false
  | 0, Γ, h, Λ, hmem => by
    rw [stdFind?] at h
    rw [stdReach] at hmem
    exact discardFind?_eq_none depth Γ h Λ hmem
  | n + 1, Γ, h, Λ, hmem => by
    rw [stdFind?] at h
    cases hrec : stdFind? fuel depth R₀ p n Γ with
    | some Λ' => rw [hrec] at h; exact absurd h (by simp)
    | none =>
      rw [hrec] at h
      rw [stdReach] at hmem
      obtain ⟨Δ, hΔ, hmem⟩ := List.mem_flatMap.mp hmem
      have hfind := List.findSome?_eq_none_iff.mp h Δ hΔ
      split at hfind
      case isTrue => exact absurd hfind (by simp)
      case isFalse hc =>
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact Bool.eq_false_iff.mpr hc
        · exact phaseFind?_eq_none hfind Λ hmem

/-- **So where the search answers `true`, the one that runs returns a system.** The two are the
same recursion and the same test, so this is the bridge the soundness statement crosses, read the
other way. -/
theorem searchFirst?_isSome {fuel depth phases : Nat} {E R₀ : RuleList S α} {Γ : XSystem S α ι}
    (h : search fuel depth phases E R₀ Γ = true) :
    ∃ Λ : XSystem S α ι, searchFirst? fuel depth phases E R₀ Γ = some Λ := by
  rw [search, List.any_eq_true] at h
  obtain ⟨Λ, hmem, hres⟩ := h
  cases hf : searchFirst? fuel depth phases E R₀ Γ with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    rw [searchFirst?] at hf
    exact absurd (stdFind?_eq_none phases Γ hf Λ hmem) (by rw [hres]; simp)

end FindCompletePhase

end FindComplete

end Compute
