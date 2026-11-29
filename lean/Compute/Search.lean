import Compute.Steps
import Compute.Narrow
import Compute.Context
import Procedure.PreTerm
import Procedure.Vnps

/-!
# Resolvedness, tested

Layer 4 of `PLAN-TOOL.md` begins here: the search's **stopping condition**.
`def:syst_particuliers`'s `XResolved` has four clauses, and they divide as every rule's premises
have: two are finite checks on the list — the right-hand sides of the constraints are variables,
pairwise disjoint in what they cover, and no equality constraint is left — and two are the
**oracles** of layer 1, the normality conditions being `step? = none` and the disequalities being a
comparison of normal forms.

Both oracles are total — normalisation is a well-founded recursion under the subterm property,
which the test carries as a hypothesis — so the verdict is a `Bool`, and under confluence it is
exact: `resolvedTest` answers `true` at a system if and only if the system is resolved
(`resolved_of_test`, `test_of_resolved`).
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

/-- **Whether the system is pre-resolved** (`def:syst_particuliers`). -/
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

/-- Whether the disequalities hold: the second oracle, a comparison of normal forms under the
subterm property. -/
def neqTest (E : RuleList S α) (hsub : SubtermProperty E.toRules) : XSystem S α ι → Bool
  | [] => true
  | it :: rest =>
    match it with
    | .neq u v => !convDec E hsub (u default) (v default) && neqTest E hsub rest
    | _ => neqTest E hsub rest

theorem neqv_of_neqTest [Subsingleton ι] {E : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hconf : Confluent E.toRules) :
    ∀ {Γ : XSystem S α ι}, neqTest E hsub Γ = true →
      ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ → Val.Neqv E.toRules u v
  | [], _, _, _, _, hit => by simp at hit
  | it :: rest, h, τ, u, v, hit => by
    rcases List.mem_cons.mp hit with rfl | hit'
    · have h' : (!convDec E hsub (u default) (v default) && neqTest E hsub rest) = true := h
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h'
      intro i
      rw [val_apply_eq u i default, val_apply_eq v i default]
      exact (convDec_eq_false hconf).mp h'.1
    · cases it with
      | neq u' v' =>
        have h' : (!convDec E hsub (u' default) (v' default) && neqTest E hsub rest) = true := h
        rw [Bool.and_eq_true] at h'
        exact neqv_of_neqTest hconf h'.2 hit'
      | _ =>
        have h₂ : neqTest E hsub rest = true := h
        exact neqv_of_neqTest hconf h₂ hit'

/-- Whether a term contains no variables (avoids building a `Finset`). -/
def termIsClosed : {τ : S.Srt} → Term S α τ → Bool
  | _, .var _ => false
  | _, .app f _ args => (List.finRange (S.arity f)).all fun i => termIsClosed (args i)

omit [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] in
theorem subst_eq_self_of_termIsClosed (σ : Subst S α α) :
    ∀ {τ : S.Srt} (t : Term S α τ), termIsClosed t = true → t.subst σ = t
  | _, .var _, h => Bool.noConfusion h
  | _, .app f hf args, h => by
    rw [termIsClosed, List.all_eq_true] at h
    rw [Term.subst_app]
    congr 1
    funext i
    exact subst_eq_self_of_termIsClosed σ (args i) (h i (List.mem_finRange i))

omit [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] in
theorem conv_subst {R : Rules S α} {τ : S.Srt} {s t : Term S α τ} (h : Conv R s t)
    (σ : Subst S α α) : Conv R (s.subst σ) (t.subst σ) := by
  induction h with
  | rel _ _ hs => exact .rel _ _ (hs.subst σ)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Whether an operator is a constructor of `E` (never the root of any rule's left-hand side). -/
def isCtorOp (E : RuleList S α) (f : S.Op) : Bool :=
  E.all fun p => match p.2.1 with
    | .app g _ _ => decide (g ≠ f)
    | .var _ => false

/-- Necessary condition for two terms to be `E`-convertible under some substitution: constructor
root symbols must match recursively. -/
def ctorCompat (E : RuleList S α) : {τ : S.Srt} → Term S α τ → Term S α τ → Bool
  | _, .app f _ args₁, .app g _ args₂ =>
    if isCtorOp E f && isCtorOp E g then
      if hfg : f = g then
        let args₂' : (i : Fin (S.arity f)) → Term S α (S.argSort f i) := hfg ▸ args₂
        (List.finRange (S.arity f)).all fun i => ctorCompat E (args₁ i) (args₂' i)
      else false
    else true
  | _, _, _ => true

/-- Necessary condition for `Conv E (t₁.subst σ) (t₂.subst σ)`: constructor compatibility plus
direct `E`-convertibility when both terms are closed. -/
def pairEqTest (E : RuleList S α) (hsub : SubtermProperty E.toRules) {τ : S.Srt}
    (t₁ t₂ : Term S α τ) : Bool :=
  ctorCompat E t₁ t₂ &&
    if termIsClosed t₁ && termIsClosed t₂ then convDec E hsub t₁ t₂ else true

/-- Variable-to-term bindings extracted from a single equality item (both orientations if both
sides are variables). -/
def eqVarBindings : XItem S α ι → List ((τ : S.Srt) × α τ × Term S α τ)
  | .eq u v =>
    match u default, v default with
    | .var x, .var y => [⟨_, x, .var y⟩, ⟨_, y, .var x⟩]
    | .var x, t => [⟨_, x, t⟩]
    | t, .var x => [⟨_, x, t⟩]
    | _, _ => []
  | _ => []

/-- Early consistency test on equality constraints of `Γ`: short-circuits immediately when `Γ` has
no `.eq` items; otherwise checks constructor compatibility and closed `E`-convertibility directly,
pairwise across variables equated to two terms, and against disequalities on equated variables. -/
def eqTest (E : RuleList S α) (hsub : SubtermProperty E.toRules) (Γ : XSystem S α ι) : Bool :=
  if Γ.all (fun it => !isEqTest it) then true
  else
    let direct := Γ.all fun it => match it with
      | .eq u v => pairEqTest E hsub (u default) (v default)
      | _ => true
    if !direct then false
    else
      let binds := Γ.flatMap eqVarBindings
      binds.all (fun b₁ =>
        binds.all fun b₂ =>
          if hτ : b₁.1 = b₂.1 then
            let x₂ : α b₁.1 := hτ ▸ b₂.2.1
            let t₂ : Term S α b₁.1 := hτ ▸ b₂.2.2
            if (⟨b₁.1, b₁.2.1⟩ : Sigma α) = ⟨b₁.1, x₂⟩ then
              pairEqTest E hsub b₁.2.2 t₂
            else true
          else true) &&
      binds.all fun b =>
        Γ.all fun it => match it with
          | @XItem.neq _ _ _ τ u v =>
            if hτ : b.1 = τ then
              let x : α τ := hτ ▸ b.2.1
              let t : Term S α τ := hτ ▸ b.2.2
              (match u default with
               | .var y =>
                 if (⟨τ, y⟩ : Sigma α) = ⟨τ, x⟩ then !convDec E hsub t (v default) else true
               | _ => true) &&
              (match v default with
               | .var y =>
                 if (⟨τ, y⟩ : Sigma α) = ⟨τ, x⟩ then !convDec E hsub t (u default) else true
               | _ => true)
            else true
          | _ => true

omit [DecidableEq S.Srt] [DecidableEq (Sigma α)] [Inhabited ι] in
theorem step_app_of_isCtorOp {E : RuleList S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {args : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {t : Term S α τ}
    (hctor : isCtorOp E f = true) (h : Step E.toRules (.app f hf args) t) :
    ∃ args' : (i : Fin (S.arity f)) → Term S α (S.argSort f i),
      t = .app f hf args' ∧ ∀ i, Relation.ReflTransGen (Step E.toRules) (args i) (args' i) := by
  generalize heq : Term.app f hf args = s at h
  cases h with
  | @rule _ l r σ hmem =>
    have h1 := List.all_eq_true.mp hctor ⟨τ, l, r⟩ hmem
    cases l with
    | var x => exact Bool.noConfusion h1
    | app g hg as =>
      rw [Term.subst_app] at heq
      have hfg : g = f := by cases heq; rfl
      simp only [hfg, ne_eq, not_true_eq_false, decide_false] at h1
      exact Bool.noConfusion h1
  | @congr _ g hg ts us j hstep hj =>
    cases heq
    refine ⟨us, rfl, fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; exact .single hstep
    · rw [hj i hij]

omit [DecidableEq S.Srt] [DecidableEq (Sigma α)] [Inhabited ι] in
theorem reduces_app_of_isCtorOp {E : RuleList S α} {τ : S.Srt} {f : S.Op} (hf : S.resSort f = τ)
    {args : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {t : Term S α τ}
    (hctor : isCtorOp E f = true)
    (h : Relation.ReflTransGen (Step E.toRules) (.app f hf args) t) :
    ∃ args' : (i : Fin (S.arity f)) → Term S α (S.argSort f i),
      t = .app f hf args' ∧ ∀ i, Relation.ReflTransGen (Step E.toRules) (args i) (args' i) := by
  generalize heq : Term.app f hf args = s at h
  induction h generalizing args with
  | refl => exact ⟨args, heq.symm, fun _ => .refl⟩
  | tail _ hstep ih =>
    obtain ⟨mid, rfl, h1⟩ := ih heq
    obtain ⟨us, rfl, h2⟩ := step_app_of_isCtorOp hf hctor hstep
    exact ⟨us, rfl, fun i => (h1 i).trans (h2 i)⟩

omit [DecidableEq S.Srt] [DecidableEq (Sigma α)] [Inhabited ι] in
theorem ctorCompat_of_conv {E : RuleList S α} (hconf : Confluent E.toRules) (σ : Subst S α α) :
    ∀ {τ : S.Srt} (t₁ t₂ : Term S α τ),
      Conv E.toRules (t₁.subst σ) (t₂.subst σ) → ctorCompat E t₁ t₂ = true
  | _, .var _, _ => fun _ => rfl
  | _, .app _ _ _, .var _ => fun _ => rfl
  | _, .app f hf args₁, .app g hg args₂ => fun hconv => by
    simp only [ctorCompat]
    split
    · rename_i hct
      rw [Bool.and_eq_true] at hct
      rw [Term.subst_app, Term.subst_app] at hconv
      obtain ⟨w, hw₁, hw₂⟩ := ARS.joinable_of_eqvGen (hconf _) hconv
      obtain ⟨ws₁, rfl, h1⟩ := reduces_app_of_isCtorOp hf hct.1 hw₁
      obtain ⟨ws₂, hw2, h2⟩ := reduces_app_of_isCtorOp hg hct.2 hw₂
      have hfg : f = g := by cases hw2; rfl
      subst hfg
      have hws : ws₁ = ws₂ := by cases hw2; rfl
      subst hws
      simp only [↓reduceDIte, List.all_eq_true]
      intro i _
      exact ctorCompat_of_conv hconf σ (args₁ i) (args₂ i)
        (Relation.EqvGen.trans _ _ _ (ARS.eqvGen_of_reflTransGen (h1 i))
          (Relation.EqvGen.symm _ _ (ARS.eqvGen_of_reflTransGen (h2 i))))
    · rfl

omit [Inhabited ι] in
theorem pairEqTest_of_conv {E : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hconf : Confluent E.toRules) (σ : Subst S α α) {τ : S.Srt} {t₁ t₂ : Term S α τ}
    (hconv : Conv E.toRules (t₁.subst σ) (t₂.subst σ)) :
    pairEqTest E hsub t₁ t₂ = true := by
  rw [pairEqTest, Bool.and_eq_true]
  refine ⟨ctorCompat_of_conv hconf σ t₁ t₂ hconv, ?_⟩
  split
  · rename_i hcl
    rw [Bool.and_eq_true] at hcl
    rw [subst_eq_self_of_termIsClosed σ t₁ hcl.1,
      subst_eq_self_of_termIsClosed σ t₂ hcl.2] at hconv
    exact (convDec_eq_true hconf).mpr hconv
  · rfl

omit [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] in
theorem eqVarBindings_conv {E : RuleList S α} {Γ : XSystem S α ι}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hlveq : ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.eq u v ∈ Γ →
      Val.Eqv E.toRules (Val.isubst lv u) (Val.isubst lv v))
    {it : XItem S α ι} (hit : it ∈ Γ) {b : (τ : S.Srt) × α τ × Term S α τ}
    (hb : b ∈ eqVarBindings it) :
    Conv E.toRules (lv b.1 b.2.1 default) (b.2.2.subst fun υ z => lv υ z default) := by
  cases it with
  | eq u v =>
    have heqv := hlveq hit default
    change Conv E.toRules ((u default).subst fun υ z => lv υ z default)
      ((v default).subst fun υ z => lv υ z default) at heqv
    simp only [eqVarBindings] at hb
    cases hu : u default with
    | var x =>
      rw [hu] at heqv hb
      cases hv : v default with
      | var y =>
        rw [hv] at heqv hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact heqv
        · exact Relation.EqvGen.symm _ _ heqv
      | app f hf args =>
        rw [hv] at heqv hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact heqv
    | app f hf args =>
      rw [hu] at heqv hb
      cases hv : v default with
      | var y =>
        rw [hv] at heqv hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact Relation.EqvGen.symm _ _ heqv
      | app g hg args' =>
        rw [hv] at hb
        exact absurd hb List.not_mem_nil
  | _ => exact absurd hb List.not_mem_nil

/-- **Every system with an `E`-satisfying assignment passes `eqTest`.** -/
theorem eqTest_of_eqSat {E : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hlveq : ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.eq u v ∈ Γ →
      Val.Eqv E.toRules (Val.isubst lv u) (Val.isubst lv v))
    (hlvneq : ∀ {τ : S.Srt} {u v : Val S α ι τ}, XItem.neq u v ∈ Γ →
      Val.Neqv E.toRules (Val.isubst lv u) (Val.isubst lv v)) :
    eqTest E hsub Γ = true := by
  let σ : Subst S α α := fun υ z => lv υ z default
  have hdirect : (Γ.all fun it => match it with
      | .eq u v => pairEqTest E hsub (u default) (v default)
      | _ => true) = true := by
    refine List.all_eq_true.mpr fun it hit => ?_
    cases it with
    | eq u v => exact pairEqTest_of_conv hconf σ (hlveq hit default)
    | _ => rfl
  unfold eqTest
  split
  · rfl
  · simp only [hdirect, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true]
    refine ⟨fun b₁ hb₁ b₂ hb₂ => ?_, fun b hb it hit => ?_⟩
    · obtain ⟨it₁, hit₁, hb₁⟩ := List.mem_flatMap.mp hb₁
      obtain ⟨it₂, hit₂, hb₂⟩ := List.mem_flatMap.mp hb₂
      have hc₁ := eqVarBindings_conv hlveq hit₁ hb₁
      have hc₂ := eqVarBindings_conv hlveq hit₂ hb₂
      obtain ⟨τ₁, x₁, t₁⟩ := b₁
      obtain ⟨τ₂, x₂, t₂⟩ := b₂
      dsimp only
      split
      · rename_i hτ
        subst hτ
        dsimp only
        split
        · rename_i hxeq
          have hx : x₁ = x₂ := eq_of_heq (Sigma.mk.injEq .. ▸ hxeq).2
          subst hx
          exact pairEqTest_of_conv hconf σ
            (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hc₁) hc₂)
        · rfl
      · rfl
    · obtain ⟨it₁, hit₁, hb₁⟩ := List.mem_flatMap.mp hb
      have hc₁ := eqVarBindings_conv hlveq hit₁ hb₁
      obtain ⟨τ₁, x₁, t₁⟩ := b
      cases it with
      | @neq τ u v =>
        dsimp only
        split
        · rename_i hτ
          subst hτ
          dsimp only
          have hneq := hlvneq hit default
          change ¬ Conv E.toRules ((u default).subst σ) ((v default).subst σ) at hneq
          rw [Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · cases hu : u default with
            | var y =>
              dsimp only
              split
              · rename_i hyeq
                have hy : y = x₁ := eq_of_heq (Sigma.mk.injEq .. ▸ hyeq).2
                subst hy
                rw [hu, Term.subst_var] at hneq
                rw [Bool.not_eq_true']
                exact (convDec_eq_false hconf).mpr fun hc =>
                  hneq (Relation.EqvGen.trans _ _ _ hc₁ (conv_subst hc σ))
              · rfl
            | app _ _ _ => rfl
          · cases hv : v default with
            | var y =>
              dsimp only
              split
              · rename_i hyeq
                have hy : y = x₁ := eq_of_heq (Sigma.mk.injEq .. ▸ hyeq).2
                subst hy
                rw [hv, Term.subst_var] at hneq
                rw [Bool.not_eq_true']
                exact (convDec_eq_false hconf).mpr fun hc =>
                  hneq (Relation.EqvGen.symm _ _
                    (Relation.EqvGen.trans _ _ _ hc₁ (conv_subst hc σ)))
              · rfl
            | app _ _ _ => rfl
        · rfl
      | _ => rfl

end Oracles

/-! ## The verdict -/

section Verdict

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]

/-- **Whether the system is resolved.** -/
def resolvedTest (E R : RuleList S α) (hsub : SubtermProperty E.toRules) (Γ : XSystem S α ι) :
    Bool :=
  preResolvedTest Γ && Γ.all (fun it => !isEqTest it) && normTest R Γ && neqTest E hsub Γ

theorem resolved_of_test [Subsingleton ι] {E R : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hconf : Confluent E.toRules) {Γ : XSystem S α ι} (h : resolvedTest E R hsub Γ = true) :
    XResolved E.toRules R.toRules Γ := by
  rw [resolvedTest, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hpre, hnoeq⟩, hnorm⟩, hneq⟩ := h
  refine ⟨preResolved_of_test hpre, fun it hit hc => ?_, fun hit => neqv_of_neqTest hconf hneq hit,
    fun hit i => norm_of_normTest hnorm hit i⟩
  have hb := List.all_eq_true.mp hnoeq it hit
  rw [Bool.not_eq_true'] at hb
  exact not_isEq_of_isEqTest hb hc


/-! ### And the verdict's completeness

A resolved system passes the test, and this is where the chapter's hypothesis on `ℛ` is spent: the
disequalities are decided by normal forms, which is a decision of `Conv` under confluence. The other
three clauses are finite readings and need nothing.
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

/-- **And the disequality oracle answers `true` at a system whose disequalities hold.** -/
theorem neqTest_of_neqv [Subsingleton ι] {E : RuleList S α} {hsub : SubtermProperty E.toRules}
    (hconf : Confluent E.toRules) :
    ∀ {Γ : XSystem S α ι}, (∀ (τ : S.Srt) (u v : Val S α ι τ), XItem.neq u v ∈ Γ →
      Val.Neqv E.toRules u v) → neqTest E hsub Γ = true
  | [], _ => rfl
  | it :: rest, h => by
    have hrest : neqTest E hsub rest = true :=
      neqTest_of_neqv hconf fun τ u v hit => h τ u v (List.mem_cons_of_mem _ hit)
    cases it with
    | @neq τ u v =>
      change (!convDec E hsub (u default) (v default) && neqTest E hsub rest) = true
      rw [Bool.and_eq_true, Bool.not_eq_true', hrest]
      exact ⟨(convDec_eq_false hconf).mpr (h τ u v (List.mem_cons_self ..) default), rfl⟩
    | _ => exact hrest

/-- **A resolved system passes the test.** The three finite clauses hold of it as they stand; the
disequalities are where confluence is spent. -/
theorem test_of_resolved [Subsingleton ι] [Fintype ι] {E R : RuleList S α}
    {hsub : SubtermProperty E.toRules} (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    (h : XResolved E.toRules R.toRules Γ) : resolvedTest E R hsub Γ = true := by
  rw [resolvedTest, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨test_of_preResolved h.pre, List.all_eq_true.mpr fun it hit => ?_⟩,
    normTest_of_norm fun τ t ht i => h.norm ht i⟩,
    neqTest_of_neqv hconf fun τ u v hit => h.neq hit⟩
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
def mainSteps (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain Γ ++ stepNarrow R₀ Γ ++ stepRelate Γ ++
    stepContext₁ R₀ Γ ++ stepContext₂ R₀ Γ

/-- **And each of the five is one of its rules.** -/
theorem mem_mainSteps_of_constrain {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain Γ) : Δ ∈ mainSteps R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl h)))

theorem mem_mainSteps_of_narrow {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepNarrow R₀ Γ) : Δ ∈ mainSteps R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

theorem mem_mainSteps_of_relate {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepRelate Γ) : Δ ∈ mainSteps R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem mem_mainSteps_of_context₁ {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₁ R₀ Γ) : Δ ∈ mainSteps R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inr h)

theorem mem_mainSteps_of_context₂ {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ R₀ Γ) : Δ ∈ mainSteps R₀ Γ := by
  rw [mainSteps, List.mem_append, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inr h

/-- **The four main rules that add no environment rule**, `Context-1` being enumerated apart with
the data its reading needs (`stepContext₁Data`): the decision (`Compute/Decide.lean`) tests the
stopping condition at the pre-resolved system alone for these, and at the cut as well for
`Context-1`, whose `Discard` run it also orders. -/
def mainSteps₄ (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain Γ ++ stepNarrow R₀ Γ ++ stepRelate Γ ++ stepContext₂ R₀ Γ

theorem mem_mainSteps₄_of_constrain {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain Γ) : Δ ∈ mainSteps₄ R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inl h))

theorem mem_mainSteps₄_of_narrow {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepNarrow R₀ Γ) : Δ ∈ mainSteps₄ R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inl (Or.inr h))

theorem mem_mainSteps₄_of_relate {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepRelate Γ) : Δ ∈ mainSteps₄ R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inl (Or.inr h)

theorem mem_mainSteps₄_of_context₂ {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ R₀ Γ) : Δ ∈ mainSteps₄ R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append]
  exact Or.inr h

/-- **And each of the four is one of the five.** -/
theorem mem_mainSteps_of_mainSteps₄ {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainSteps₄ R₀ Γ) : Θ ∈ mainSteps R₀ Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact mem_mainSteps_of_constrain h
  · exact mem_mainSteps_of_narrow h
  · exact mem_mainSteps_of_relate h
  · exact mem_mainSteps_of_context₂ h

/-- **The two main rules that add no environment rule and are needed for satisfiability**:
`Constrain` and `Narrowing` (`Procedure/SatComplete.lean`). `Relate` and `Context-2` are
omitted because satisfiability drops `XLinkStep` / `Ψ`. -/
def mainStepsSat (R₀ : RuleList S α) (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepConstrain Γ ++ stepNarrow R₀ Γ

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
theorem mem_mainStepsSat_of_constrain {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain Γ) : Δ ∈ mainStepsSat R₀ Γ :=
  List.mem_append_left _ h

omit [Kinds S] [DecidablePred (Kinds.Pub (S := S))] in
theorem mem_mainStepsSat_of_narrow {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepNarrow R₀ Γ) : Δ ∈ mainStepsSat R₀ Γ :=
  List.mem_append_right _ h

theorem mem_mainSteps₄_of_mainStepsSat {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainStepsSat R₀ Γ) : Θ ∈ mainSteps₄ R₀ Γ := by
  rw [mainStepsSat, List.mem_append] at h
  rcases h with h | h
  · exact mem_mainSteps₄_of_constrain h
  · exact mem_mainSteps₄_of_narrow h

theorem mem_mainSteps_of_mainStepsSat {R₀ : RuleList S α} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainStepsSat R₀ Γ) : Θ ∈ mainSteps R₀ Γ :=
  mem_mainSteps_of_mainSteps₄ (mem_mainSteps₄_of_mainStepsSat h)

end MainStepsDef

section Search

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι]
  [Kinds S] [Subsingleton ι]

section Main

variable [Fresh S α] [DecidablePred (Kinds.Pub (S := S))]

theorem mainSteps_sound {R₀ : RuleList S α} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ mainSteps R₀ Γ) : XMainStep (renClosureInj R₀.toRules) Γ Δ := by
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
def preSteps (Γ : XSystem S α ι) : List (XSystem S α ι) :=
  stepCoalesce Γ ++ stepImitate Γ ++ stepProject Γ

theorem preSteps_sound {Γ Δ : XSystem S α ι} (h : Δ ∈ preSteps Γ) :
    XStep Γ (some Δ) := by
  rw [preSteps, List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h
  · exact stepCoalesce_sound h
  · exact stepImitate_sound h
  · exact stepProject_sound h

/-- The systems a run of at most `n` pre-resolution steps reaches. -/
def preReach : Nat → XSystem S α ι → List (XSystem S α ι)
  | 0, Γ => [Γ]
  | n + 1, Γ => Γ :: (preSteps Γ).flatMap (preReach n)

theorem preReach_sound : ∀ (n : Nat) (Γ Λ : XSystem S α ι),
    Λ ∈ preReach n Γ → XPreStar Γ Λ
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
def phaseReach (depth : Nat) (R₀ : RuleList S α) (Δ : XSystem S α ι) :
    List (XSystem S α ι) :=
  if preResolvedTest Δ then
    (mainSteps R₀ Δ).flatMap fun Θ =>
      (preReach depth Θ).flatMap fun Λ₁ =>
        if preResolvedTest Λ₁ then discardReach depth Λ₁ else []
  else []

theorem phaseReach_sound {depth : Nat} {R₀ : RuleList S α} {Γ Δ Λ : XSystem S α ι}
    (hstd : XStdStar (renClosureInj R₀.toRules) Γ Δ) (h : Λ ∈ phaseReach depth R₀ Δ) :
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
def stdReach (depth : Nat) (R₀ : RuleList S α) :
    Nat → XSystem S α ι → List (XSystem S α ι)
  | 0, Γ => discardReach depth Γ
  | n + 1, Γ =>
    (stdReach depth R₀ n Γ).flatMap fun Δ => Δ :: phaseReach depth R₀ Δ

theorem stdReach_sound {depth : Nat} {R₀ : RuleList S α} : ∀ (n : Nat)
    (Γ Λ : XSystem S α ι), Λ ∈ stdReach depth R₀ n Γ →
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
def search (depth phases : Nat) (E R₀ : RuleList S α) (hsub : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Bool :=
  (stdReach depth R₀ phases Γ).any fun Λ => resolvedTest E R₀ hsub Λ

/-- **The resolved system the search finds**, which is what a tool prints: the solved form. -/
def searchFind? (depth phases : Nat) (E R₀ : RuleList S α) (hsub : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Option (XSystem S α ι) :=
  (stdReach depth R₀ phases Γ).find? fun Λ => resolvedTest E R₀ hsub Λ

theorem searchFind?_sound {depth phases : Nat} {E R₀ : RuleList S α}
    {hsub : SubtermProperty E.toRules} (hconf : Confluent E.toRules) {Γ Λ : XSystem S α ι}
    (h : searchFind? depth phases E R₀ hsub Γ = some Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  rw [searchFind?] at h
  refine ⟨stdReach_sound phases _ _ (List.mem_of_find?_eq_some h), ?_⟩
  exact xResolved_renClosureInj (resolved_of_test hconf (List.find?_some h))

/-- **Soundness**: a positive answer exhibits a standard derivation to a resolved system, which is
the right-hand side of `sol_iff_exists_resolved` — so by that biconditional the system it was
started from is satisfiable. -/
theorem search_sound {depth phases : Nat} {E R₀ : RuleList S α}
    {hsub : SubtermProperty E.toRules} (hconf : Confluent E.toRules) {Γ : XSystem S α ι}
    (h : search depth phases E R₀ hsub Γ = true) :
    ∃ Λ : XSystem S α ι, XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  rw [search, List.any_eq_true] at h
  obtain ⟨Λ, hΛ, hres⟩ := h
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
def phaseFind? (depth : Nat) (R₀ : RuleList S α) (p : XSystem S α ι → Bool)
    (Δ : XSystem S α ι) : Option (XSystem S α ι) :=
  if preResolvedTest Δ then
    (mainSteps R₀ Δ).findSome? fun Θ =>
      (preReach depth Θ).findSome? fun Λ₁ =>
        if preResolvedTest Λ₁ then discardFind? p depth Λ₁ else none
  else none

theorem phaseFind?_mem {depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool}
    {Δ Λ : XSystem S α ι} (h : phaseFind? depth R₀ p Δ = some Λ) :
    Λ ∈ phaseReach depth R₀ Δ ∧ p Λ = true := by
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
theorem stdReach_mono {depth : Nat} {R₀ : RuleList S α} (n : Nat) (Γ : XSystem S α ι)
    {Λ : XSystem S α ι} (h : Λ ∈ stdReach depth R₀ n Γ) :
    Λ ∈ stdReach depth R₀ (n + 1) Γ := by
  rw [stdReach, List.mem_flatMap]
  exact ⟨Λ, h, List.mem_cons_self ..⟩

/-- **The search, stopping at the first answer.** -/
def stdFind? (depth : Nat) (R₀ : RuleList S α) (p : XSystem S α ι → Bool) :
    Nat → XSystem S α ι → Option (XSystem S α ι)
  | 0, Γ => discardFind? p depth Γ
  | n + 1, Γ =>
    match stdFind? depth R₀ p n Γ with
    | some Λ => some Λ
    | none => (stdReach depth R₀ n Γ).findSome? fun Δ =>
        if p Δ then some Δ else phaseFind? depth R₀ p Δ

theorem stdFind?_mem {depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool} :
    ∀ (n : Nat) (Γ Λ : XSystem S α ι), stdFind? depth R₀ p n Γ = some Λ →
      Λ ∈ stdReach depth R₀ n Γ ∧ p Λ = true
  | 0, Γ, Λ, h => discardFind?_mem depth Γ Λ h
  | n + 1, Γ, Λ, h => by
    rw [stdFind?] at h
    cases hrec : stdFind? depth R₀ p n Γ with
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
def searchFirst? (depth phases : Nat) (E R₀ : RuleList S α) (hsub : SubtermProperty E.toRules)
    (Γ : XSystem S α ι) : Option (XSystem S α ι) :=
  stdFind? depth R₀ (fun Λ => resolvedTest E R₀ hsub Λ) phases Γ

end FindPhase

section FindSound

variable [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fintype ι] [Kinds S]
  [DecidablePred (Kinds.Pub (S := S))] [Fresh S α] [Subsingleton ι]

/-- **And it is sound in the same way** `searchFind?` is: what it returns is a system the search
reaches, and the test it passed is `def:syst_particuliers`'s. -/
theorem searchFirst?_sound {depth phases : Nat} {E R₀ : RuleList S α}
    {hsub : SubtermProperty E.toRules} (hconf : Confluent E.toRules) {Γ Λ : XSystem S α ι}
    (h : searchFirst? depth phases E R₀ hsub Γ = some Λ) :
    XStdStar (renClosureInj R₀.toRules) Γ Λ ∧
      XResolved E.toRules (renClosureInj R₀.toRules) Λ := by
  obtain ⟨hmem, hres⟩ := stdFind?_mem phases Γ Λ h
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
theorem phaseFind?_eq_none {depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool}
    {Δ : XSystem S α ι} (h : phaseFind? depth R₀ p Δ = none) :
    ∀ Λ ∈ phaseReach depth R₀ Δ, p Λ = false := by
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
theorem stdFind?_eq_none {depth : Nat} {R₀ : RuleList S α} {p : XSystem S α ι → Bool} :
    ∀ (n : Nat) (Γ : XSystem S α ι), stdFind? depth R₀ p n Γ = none →
      ∀ Λ ∈ stdReach depth R₀ n Γ, p Λ = false
  | 0, Γ, h, Λ, hmem => by
    rw [stdFind?] at h
    rw [stdReach] at hmem
    exact discardFind?_eq_none depth Γ h Λ hmem
  | n + 1, Γ, h, Λ, hmem => by
    rw [stdFind?] at h
    cases hrec : stdFind? depth R₀ p n Γ with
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
theorem searchFirst?_isSome {depth phases : Nat} {E R₀ : RuleList S α}
    {hsub : SubtermProperty E.toRules} {Γ : XSystem S α ι}
    (h : search depth phases E R₀ hsub Γ = true) :
    ∃ Λ : XSystem S α ι, searchFirst? depth phases E R₀ hsub Γ = some Λ := by
  rw [search, List.any_eq_true] at h
  obtain ⟨Λ, hmem, hres⟩ := h
  cases hf : searchFirst? depth phases E R₀ hsub Γ with
  | some Λ' => exact ⟨Λ', rfl⟩
  | none =>
    rw [searchFirst?] at hf
    exact absurd (stdFind?_eq_none phases Γ hf Λ hmem) (by rw [hres]; simp)

end FindCompletePhase

end FindComplete

end Compute
