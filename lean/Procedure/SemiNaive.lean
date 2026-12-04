import Procedure.Progress

/-!
# The main rules, semi-naive: what each step is guessed from

Plan item 3's restriction, explored on 22 October 2026: run the main rules under datalog's
semi-naive discipline — a step may fire only if it reads an item the procedure has not yet
*retired* — and prove it complete. Completeness of such a restriction is a **strengthened
progression lemma**: at every pre-resolved satisfied system that is not resolved, the step
`lem:comp_prio` chooses reads a fresh item. That holds under one invariant, *no step the proof needs
reads only retired items*, and the invariant survives a step when neededness is **stable** — a step
needed after another step that left its read set untouched was needed before it. Stability is a
property of what each rule is guessed from, and this file says what that is, rule by rule, from the
hypotheses the per-rule lemmas of §4.4 actually take.

* `Narrowing` is guessed from **one item**: a non-variable subterm of one of its values whose
  instance is an innermost redex (`NarrowNeeded`, which is exactly what
  `exists_narrowing_of_redex` asks beyond the invariants).
* The `Context` rules are guessed from **a constraint and the rules its recipe stands over**: the
  constraint's value still reduces, its recipe is a public context over environment rules whose
  values are normal (`ContextNeeded`). `lem:comp_prio`'s dispatch chooses the constraint by
  minimality over the whole system, but that minimality serves one purpose only — the normality of
  those rules' values, `lem:comp_context`'s "the `tᵢλ` are reduced" — and
  `exists_context_data_of_ctx` takes the normality itself. The read set is `ctxReads`.
* `Relate` is guessed from a fact *and a second derivation of its value* (`rSet`), which the rule
  does not mention; `Constrain` from the whole system (`tMulti = 0`); `Discard` is a priority
  rule. Those three stay unrestricted in the first version, which is why they have no predicate
  here.

Section `Fire` holds the local halves of the strengthened lemma: a needed `Narrowing` fires at its
item and a needed `Context` step at its constraint, each keeping the solution and lowering the
measure, with **no minimality hypothesis** — which is what lets the sweep fire the needed step that
reads the item in hand rather than the one the dispatch would choose. `SemiInv` is the invariant;
section `Dispatch` shows that under it `lem:comp_prio`'s third case always lands on a fresh read,
the free-variable move included; and section `Cases` states the lemma itself,
`exists_semi_main_of_not_resolved`, whose extra conclusion `SemiReads` names the read. The
stability of the two predicates under the rules is what is owed next.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

section Needed

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Narrowing` the proof needs, read on one item**: one of the item's values has a non-variable
subterm `f(ws)` whose instance under the assignment is a redex with normal arguments. These are
`exists_narrowing_of_redex`'s `hq`, `hoccur`, `hargs` and `hred`, and nothing of the system
beyond the item enters. -/
def NarrowNeeded (R : Rules S α) (lv : Subst S α α) (it : XItem S α) : Prop :=
  ∃ (υ₀ : S.Srt) (w : Term S α υ₀) (f : S.Op)
    (ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
    (⟨υ₀, w⟩ : (τ : S.Srt) × Term S α τ) ∈ XItem.measVals it ∧
      (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ w.subterms ∧
      (∀ i, Normal R ((ws i).subst lv)) ∧
      ¬ Normal R ((Term.app f rfl ws).subst lv)

/-- **A `Context` step the proof needs, read on a constraint and the rules its recipe stands over.**
The constraint `X₀ ▷? x₀` is in the system and its value still reduces; its recipe is a public
context `C` over environment rules — `C`'s variables name the holes, fresh for the system, `rcp`
the recipes in them and `vv` their values — and those values are normal. The last field is what
`lem:comp_prio`'s minimality is for, taken as the hypothesis it is. -/
structure ContextNeeded (R : Rules S α) (rc : Subst S α α) (lv : Subst S α α)
    (Γ : XSystem S α) {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀)
    (rcp : Subst S α α) (vv : Subst S α α) : Prop where
  /-- The constraint is in the system. -/
  mem : XItem.ded X₀ (Term.var x₀) ∈ Γ
  /-- And its value still reduces. -/
  red : ¬ Normal R (lv τ₀ x₀)
  /-- The context is public. -/
  pub : PubTerm C
  /-- Its hole variables are fresh for the system. -/
  fresh : ∀ p ∈ C.varFinset, p ∉ xVars Γ
  /-- It computes the constraint's recipe. -/
  recipe : (C.subst rcp).subst rc = rc τ₀ X₀
  /-- And its value. -/
  val : (C.subst vv).subst lv = lv τ₀ x₀
  /-- Each hole holds an environment rule of the system. -/
  rules : ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2)
  /-- Whose value is normal. -/
  norm : ∀ p ∈ C.varFinset, Normal R ((vv p.1 p.2).subst lv)

/-- **What a needed `Context` step reads**: the constraint, and the rules in the context's holes. -/
def ctxReads {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
    (vv : Subst S α α) : Set (XItem S α) :=
  insert (XItem.ded X₀ (Term.var x₀))
    {it | ∃ p ∈ C.varFinset, it = XItem.know (rcp p.1 p.2) (vv p.1 p.2)}

/-- **The semi-naive invariant**, on a system and the set `F` of its items not yet retired: every
`Narrowing` the proof needs reads a fresh item, every `Context` step it needs reads one, and the
assignment is normal on the free variables — those no constraint asks for — so that the moves of
`comp_norm_free_vars`, which are not steps, have all been taken. -/
structure SemiInv (R : Rules S α) (rc : Subst S α α) (lv : Subst S α α)
    (Γ : XSystem S α) (F : Set (XItem S α)) : Prop where
  /-- A needed `Narrowing` reads a fresh item. -/
  narrow : ∀ it ∈ Γ, NarrowNeeded R lv it → it ∈ F
  /-- A needed `Context` step reads a fresh item. -/
  context : ∀ {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
    (vv : Subst S α α), ContextNeeded R rc lv Γ X₀ x₀ C rcp vv →
    ∃ it ∈ ctxReads X₀ x₀ C rcp vv, it ∈ F
  /-- The assignment is normal on the free variables. -/
  free : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ∈ xValVars Γ →
    (∀ X : α τ, XItem.ded X (Term.var y) ∉ Γ) → Normal R (lv τ y)

end Needed

section Fire

variable [Kinds S] [DecidableEq (Sigma α)]
  {E R : Rules S α} {rc : Subst S α α} {lv : Subst S α α}

/-- **A needed `Narrowing` fires at its item**, keeping the solution and lowering the measure: this
is `exists_narrowing_of_redex` with the redex read off `NarrowNeeded`, and it asks no minimality of
the item among the system's terms — any item the predicate holds of will do. -/
theorem exists_narrowing_of_narrowNeeded {Γ : XSystem S α} {it : XItem S α}
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hit : it ∈ Γ) (hneed : NarrowNeeded R lv it) :
    ∃ (Γ' : XSystem S α) (lv' : Subst S α α),
      XNarrowStep R Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        ∀ Ψ : XSystem S α,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅ := by
  obtain ⟨υ₀, w, f, ws, hq, hoccur, hargs, hred⟩ := hneed
  exact exists_narrowing_of_redex hsub hRE hRvar hfresh hwf hstrat htot hres hrc hnps hlevel
    hsat hsep hit hq hoccur hargs hred

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **A needed `Context` step fires at its constraint**, keeping the solution and lowering the
measure: `exists_context_data_of_ctx` cuts the redex and the rule's decomposition out of the context
`ContextNeeded` holds, and `exists_context_step_of_data` does the rest. Again no minimality over
the system is asked — the dispatch's `hmin` and `hsame` are not here — which is the point: the
step is justified by its own read set. The unifier and the coverings are the caller's, quantified
over the decomposition since that is now found inside. -/
theorem exists_context_of_contextNeeded {Γ : XSystem S α}
    (hsubp : SubtermProperty R) (hterm : Terminating R)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (htot : XTotStratSys Γ)
    (hsig : XSigmaOk Γ)
    (hrc : RcOk rc Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Term S α τ), XItem.solFo x t ∈ Γ →
      Normal R (t.subst lv))
    (htoteqn : XTotStratEqns Γ)
    (hempty : ∀ q : SVal S α, Normal R q.2 → rSet Γ rc lv q.2 = ∅)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} {C : Term S α τ₀} {rcp : Subst S α α}
    {vv : Subst S α α} (hneed : ContextNeeded R rc lv Γ X₀ x₀ C rcp vv)
    (Q : (∀ τ : S.Srt, Term S α τ → Term S α τ) → Subst S α α → List (Sigma α) → Prop)
    (hunifier : ∀ {υ₁ : S.Srt} {l : Term S α υ₁} (d : Decomp l)
      {tv' : ∀ τ : S.Srt, Term S α τ → Term S α τ}
      {lv' : Subst S α α},
      (∀ q ∈ d.ls, (tv' q.1 q.2).subst lv' = (q.2).subst lv') →
      (∀ q ∈ d.ls, ∀ p ∈ (↑(tv' q.1 q.2).varFinset : Set (Sigma α)) ∪ ↑(q.2).varFinset,
        p ∉ xIntro Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ (tv' q.1 q.2).varFinset, p ∈ xVars Γ) →
      ∃ (μ' : Subst S α α) (xs' : List (Sigma α)), Q tv' μ' xs' ∧
        (∀ q ∈ d.ls, (tv' q.1 q.2).subst μ' = (q.2).subst μ') ∧
        (∀ p : Sigma α, p ∉ xs' → μ' p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs', ∃ q ∈ d.ls, p ∈ ↑(tv' q.1 q.2).varFinset ∪ ↑(q.2).varFinset) ∧ xs'.Nodup ∧
        (∀ p ∈ xs', p ∉ xIntro Γ) ∧
        (∀ p ∈ xs', ∀ q ∈ (μ' p.1 p.2).varFinset, q ∉ xs' ∧ q ∉ xSolved Γ) ∧
        (∀ p ∈ xs', ∀ w ∈ (μ' p.1 p.2).varFinset,
          ∃ q ∈ d.ls, w ∈ ↑(tv' q.1 q.2).varFinset ∪ ↑(q.2).varFinset) ∧
        (∀ lv₂ : Subst S α α,
          (∀ q ∈ d.ls, (tv' q.1 q.2).subst lv₂ = (q.2).subst lv₂) →
            compFo μ' lv₂ = lv₂) ∧
        Mgu μ' (d.ls.map fun q => (⟨q.1, tv' q.1 q.2, q.2⟩ : Rule S α)) ∧
        ((∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv' q.1 q.2) →
          ∀ p ∈ xVars Γ, μ' p.1 p.2 = Term.var p.2))
    (Cov₂ Cov₁ : XSystem S α → XSystem S α → XSystem S α → Prop)
    (hcov₂ : ∀ {υ₁ : S.Srt} {l r : Term S α υ₁} (d : Decomp l) {Γ₁' Γ₂' : XSystem S α}
      {ctx₀ : Term S (Hole S α) υ₁}
      {rcp₀ : Subst S (Hole S α) α} {tv' : ∀ τ : S.Srt, Term S α τ → Term S α τ}
      {Ys' : (q : Sigma (Hole S α)) → α q.1} {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₂Prem R Γ₁' Γ₂' (r := r) d ctx₀ rcp₀ tv' Ys' μ' xs' →
      Cov₂ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₂ Ys' rcp₀ ctx₀ ++ Γ₂') ++ xRecordsFo xs' μ'))
    (hcov₁ : ∀ {υ₁ : S.Srt} {l r : Term S α υ₁} (d : Decomp l) {Γ₁' Γ₂' : XSystem S α}
      {rcp₀ rcp₁ : Subst S (Hole S α) α} {zc₀ : Subst S α α}
      {tv' : ∀ τ : S.Srt, Term S α τ → Term S α τ} {Ys' : (q : Sigma (Hole S α)) → α q.1}
      {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₁Prem R Γ₁' Γ₂' (r := r) d rcp₀ rcp₁ zc₀ tv' Ys' μ' xs' →
      Cov₁ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₁ Ys' rcp₀ rcp₁ r ++ Γ₂') ++ xRecordsFo xs' μ')) :
    ∃ (Δ : XSystem S α) (rc' : Subst S α α) (lv' : Subst S α α),
      ((XContext₂Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            (∀ Ψ : XSystem S α, (∀ it ∈ Ψ, it ∈ Γ) →
              (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                (XItem.eqn Zs A B : XItem S α) ∈ Ψ → XTotStratEqn Γ Zs A B) →
              ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                rStar Δ rc' lv' (xFactsBelow Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))) Ψ u = ∅) ∧
            ∃ Γ₁ Γ₂ : XSystem S α, Γ = Γ₁ ++ Γ₂ ∧ Cov₂ Γ₁ Γ₂ Δ) ∨
          (XContext₁Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            (∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
              XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              ∀ Ψ : XSystem S α, (∀ it ∈ Ψ, it ∈ Γ) →
                (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                  (XItem.eqn Zs A B : XItem S α) ∈ Ψ → XTotStratEqn Γ Zs A B) →
                ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                  rStar Δ rc' lv' (xFactsAway Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))
                    (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅) ∧
            ∃ Γ₁ Γ₂ : XSystem S α, Γ = Γ₁ ++ Γ₂ ∧ Cov₁ Γ₁ Γ₂ Δ)) ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  obtain ⟨υ₁, f, hf, Cs, l, r, σ, d, hmemC, hCspub, hCsred, hCsargs, hR, hproper, hmatch,
    hlfresh, hrvars, hls, hnormpars, hholes⟩ :=
    exists_context_data_of_ctx hRvar hfresh hneed.red hneed.pub hneed.val hneed.norm
  exact exists_context_step_of_data hsubp hterm hcst hwf hstrat hres htot hsig hrc hlevel hoff
    hsat hRE hsep hsolnorm htoteqn hempty hneed.mem hneed.red hf d hneed.pub hneed.fresh
    hneed.recipe hneed.val hneed.rules hmemC hCspub hCsred hCsargs hR hproper hmatch hlfresh hrvars
    hls hnormpars hholes Q (hunifier d) Cov₂ Cov₁ (hcov₂ (r := r) d) (hcov₁ (r := r) d)

/-- **The plain form of the previous theorem**: the unifier is the one `exists_unifier_context_fix`
builds, nothing is asked of the coverings, and the normality of the solved variables' values comes
from `normal_of_mem_solFo` — exactly how `exists_context_step` instantiates
`exists_context_step_of_data`, so its conclusion is `exists_context_step`'s, word for word. -/
theorem exists_context_step_of_contextNeeded {Γ : XSystem S α}
    (hsubp : SubtermProperty R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (htot : XTotStratSys Γ)
    (hsig : XSigmaOk Γ)
    (hrc : RcOk rc Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (hnps : XNpsOk Γ)
    (htoteqn : XTotStratEqns Γ)
    (hempty : ∀ q : SVal S α, Normal R q.2 → rSet Γ rc lv q.2 = ∅)
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} {C : Term S α τ₀} {rcp : Subst S α α}
    {vv : Subst S α α} (hneed : ContextNeeded R rc lv Γ X₀ x₀ C rcp vv) :
    ∃ (Δ : XSystem S α) (rc' : Subst S α α) (lv' : Subst S α α),
      ((XContext₂Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            ∀ Ψ : XSystem S α, (∀ it ∈ Ψ, it ∈ Γ) →
              (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                (XItem.eqn Zs A B : XItem S α) ∈ Ψ → XTotStratEqn Γ Zs A B) →
              ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                rStar Δ rc' lv' (xFactsBelow Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))) Ψ u = ∅) ∨
          (XContext₁Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            ∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
              XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              ∀ Ψ : XSystem S α, (∀ it ∈ Ψ, it ∈ Γ) →
                (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                  (XItem.eqn Zs A B : XItem S α) ∈ Ψ → XTotStratEqn Γ Zs A B) →
                ∀ (υ : S.Srt) (u : Term S α υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                  rStar Δ rc' lv' (xFactsAway Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))
                    (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅)) ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  classical
  obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
    exists_context_of_contextNeeded hsubp hterm hcst hwf hstrat hres htot hsig hrc hlevel hoff
      hsat hRE hsep
      (fun _ _ _ hit' => normal_of_mem_solFo hsat hnps hit')
      htoteqn hempty hRvar hfresh hneed (Q := fun _ _ _ => True)
      (by
        intro _ _ d _ _ h₁ h₂ h₃ h₄
        obtain ⟨μ', xs', h⟩ := exists_unifier_context_fix (Γ₁ := Γ) (Γ₂ := []) d h₁
          (by simpa using h₂) (by simpa using h₃) (by simpa using h₄)
        exact ⟨μ', xs', trivial, by simpa using h⟩)
      (Cov₂ := fun _ _ _ => True) (Cov₁ := fun _ _ _ => True) (by intros; trivial)
      (by intros; trivial)
  refine ⟨Δ, rc', lv', ?_, hrc', hsat', hlt, hlink⟩
  rcases hstep with ⟨h₁, h₂, h₃, h₄, h₅, -⟩ | ⟨h₁, h₂, h₃, h₄, h₅, -⟩
  · exact Or.inl ⟨h₁, h₂, h₃, h₄, h₅⟩
  · exact Or.inr ⟨h₁, h₂, h₃, h₄, h₅⟩

end Fire

/-! ## The dispatch, read through the invariant

`lem:comp_prio`'s third case chooses a term whose instance still reduces and is minimal, and
reads the rule off its shape (`exists_mem_xSt_min_cases`). Under `SemiInv` each of its three
branches lands on a fresh read: a non-variable term is a `NarrowNeeded` item, which the invariant
says is fresh; a variable a constraint asks for is a `ContextNeeded` constraint — the minimality
becoming the normality of the rules' values, as in `exists_context_data` — whose read set the
invariant says meets `F`; and a variable no constraint asks for *cannot reduce*, since the
invariant's third clause says the moves of `comp_norm_free_vars` have all been taken. So under the
invariant the progression lemma never needs the move the thesis allows the system not to make. -/

section Dispatch

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]
  {E R : Rules S α} {rc : Subst S α α} {lv : Subst S α α}

/-- **The constraint the dispatch chooses is a needed `Context` step**: its derivation read as a
public context (`exists_pub_ctx_of_xDed`), with the minimality `hmin`/`hsame` it was chosen with
turned into the normality of the rules' values in the context's holes. This is the first half of
`exists_context_data`, on its own: a rule's value is a term of the system, not a variable
(`hrulesnv`), and equal to or a proper subterm of the constraint's value, so one of the two
minimality clauses makes it normal. -/
theorem exists_contextNeeded_of_min {Γ : XSystem S α} (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Term S α υ), XRule Γ M t →
      ∀ y : α υ, t ≠ Term.var y)
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} (hit : XItem.ded X₀ (Term.var x₀) ∈ Γ)
    (hnn : ¬ Normal R (lv τ₀ x₀))
    (hmin : ∀ w ∈ xSt Γ, IsProperSubterm (w.2.subst lv) (lv τ₀ x₀) →
      Normal R (w.2.subst lv))
    (hsame : ∀ w ∈ xSt Γ, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst lv⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀⟩ →
      Normal R (w.2.subst lv)) :
    ∃ (C : Term S α τ₀) (rcp : Subst S α α) (vv : Subst S α α),
      ContextNeeded R rc lv Γ X₀ x₀ C rcp vv := by
  classical
  obtain ⟨C, rcp, vv, hC, hCfresh, hCrec, hCval, hrules⟩ :=
    exists_pub_ctx_of_xDed hrc (xDed_of_xSatBy hsat hit) (xVars Γ) (xVars_finite Γ)
  have hinst : C.subst (fun υ y => (vv υ y).subst lv) = lv τ₀ x₀ := by
    rwa [← Term.subst_subst]
  refine ⟨C, rcp, vv, hit, hnn, hC, hCfresh, hCrec, hCval, hrules, ?_⟩
  intro p hp
  have hrule := hrules p hp
  have hst : (⟨p.1, vv p.1 p.2⟩ : STerm S α) ∈ xSt Γ :=
    mem_xSt_of_mem_measVals hrule (by rw [XItem.measVals]; exact List.mem_singleton_self _)
  have hnv : ∀ y : α p.1, vv p.1 p.2 ≠ Term.var y := hrulesnv p.1 _ _ hrule
  have hsub : (⟨p.1, (vv p.1 p.2).subst lv⟩ : STerm S α) ∈ (lv τ₀ x₀).subterms := by
    rw [← hinst]
    exact mem_subterms_of_mem_varFinset hp
  rcases eq_or_isProperSubterm_of_mem_subterms hsub with heq | hlt
  · exact hsame _ hst hnv heq
  · exact hmin _ hst hlt

/-- **Under the invariant, the third case's step reads a fresh item.** A system some of whose
terms still reduce has a `NarrowNeeded` item in `F`, or a `ContextNeeded` constraint whose read
set meets `F`; the free-variable branch of `exists_progress_of_tMulti_ne_zero` is closed by the
invariant's third clause. -/
theorem exists_needed_of_tMulti_ne_zero {Γ : XSystem S α} {F : Set (XItem S α)}
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Term S α υ), XRule Γ M t →
      ∀ y : α υ, t ≠ Term.var y)
    (hinv : SemiInv R rc lv Γ F) (hne : tMulti R lv Γ ≠ 0) :
    (∃ it ∈ Γ, it ∈ F ∧ NarrowNeeded R lv it) ∨
      ∃ (τ₀ : S.Srt) (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
        (vv : Subst S α α),
        ContextNeeded R rc lv Γ X₀ x₀ C rcp vv ∧ ∃ it ∈ ctxReads X₀ x₀ C rcp vv, it ∈ F := by
  classical
  rcases exists_mem_xSt_min_cases hne with ⟨f, ws, hst, hred, hminw⟩ | hvar
  · -- a non-variable term: the item carrying it is a needed `Narrowing`, hence fresh
    obtain ⟨q, hq, hoccur⟩ := Set.mem_iUnion₂.mp hst
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
    have hargs : ∀ i, Normal R ((ws i).subst lv) := by
      intro i
      refine hminw ⟨S.argSort f i, ws i⟩ ?_ ?_
      · exact mem_xSt_of_mem_subterms hst (by
          rw [Term.subterms_app]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩))
      · change IsProperSubterm ((ws i).subst lv) ((Term.app f rfl ws).subst lv)
        rw [Term.subst_app]
        exact IsProperSubterm.direct rfl (fun j => (ws j).subst lv) i
    have hneed : NarrowNeeded R lv it := ⟨q.1, q.2, f, ws, hqit, hoccur, hargs, hred⟩
    exact Or.inl ⟨it, hit, hinv.narrow it hit hneed, hneed⟩
  obtain ⟨τ₀, x₀, hst, hnn, hminw, hsame⟩ := hvar
  by_cases hded : ∃ X₀ : α τ₀, XItem.ded X₀ (Term.var x₀) ∈ Γ
  · -- a variable a constraint asks for: a needed `Context` step, whose read set meets `F`
    obtain ⟨X₀, hit⟩ := hded
    obtain ⟨C, rcp, vv, hneed⟩ :=
      exists_contextNeeded_of_min hrc hsat hrulesnv hit hnn hminw hsame
    exact Or.inr ⟨τ₀, X₀, x₀, C, rcp, vv, hneed, hinv.context X₀ x₀ C rcp vv hneed⟩
  · -- a variable no constraint asks for: the invariant says its value is already normal
    exfalso
    refine hnn (hinv.free τ₀ x₀ ?_ (fun X hX => hded ⟨X, hX⟩))
    exact mem_xValVars_of_mem_varFinset_xSt hst
      (by rw [Term.varFinset_var]; exact Finset.mem_singleton_self _)

end Dispatch

/-! ## The strengthened progression lemma

`exists_main_of_not_resolved` with one hypothesis more, the invariant, and one conclusion more, the
**read** that justifies the step. The three cases are the same; what changes is that the third
case goes through `exists_needed_of_tMulti_ne_zero` and the two firing lemmas instead of the
dispatch, so the step fires at a fresh item, and that the move without a step — `Δ = Γ`, the
assignment alone normalising a free variable — no longer occurs, the invariant having taken it. -/

section Cases

variable [Kinds S] [DecidableEq (Sigma α)]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : Subst S α α}

/-- **What a step of the restricted procedure is justified by**: a value missing an equation
(`Relate`, unrestricted), a reduced system (`Constrain`, unrestricted), a needed `Narrowing` at an
item of `F`, or a needed `Context` step whose read set meets `F`. The `Narrowing` clause says the
step *is* a `Narrowing` and that a fresh item needs one; that the step's redex is the one the item
carries is not yet recorded, `XNarrowStep` packing the replacement existentially — owed with the
driver. -/
def SemiReads (R : Rules S α) (rc : Subst S α α) (lv : Subst S α α)
    (F : Set (XItem S α)) (Γ Δ : XSystem S α) : Prop :=
  (∃ q : SVal S α, Normal R q.2 ∧ (rSet Γ rc lv q.2).Nonempty) ∨
    tMulti R lv Γ = 0 ∨
    (∃ it ∈ F, it ∈ Γ ∧ NarrowNeeded R lv it ∧ XNarrowStep R Γ Δ) ∨
    ∃ (τ₀ : S.Srt) (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
      (vv : Subst S α α),
      ContextNeeded R rc lv Γ X₀ x₀ C rcp vv ∧ (∃ it ∈ ctxReads X₀ x₀ C rcp vv, it ∈ F) ∧
        (XContext₂Step R Γ Δ ∨ XContext₁Step R Γ Δ)

/-- **The strengthened progression lemma.** A satisfied, pre-resolved system that is not resolved
and satisfies the semi-naive invariant admits a main step that keeps the solution, lowers the
measure, and is justified by a fresh read (`SemiReads`). Its hypotheses are
`exists_main_of_not_resolved`'s and the invariant; its conclusion drops the `Δ = Γ` alternative. -/
theorem exists_semi_main_of_not_resolved {Γ : XSystem S α} {F : Set (XItem S α)}
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p) (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsig : XSigmaOk Γ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Term S α υ), XRule Γ M t →
      ∀ y : α υ, t ≠ Term.var y)
    (htoteqn : XTotStratEqns Γ) (hinv : SemiInv R rc lv Γ F) (hnotres : ¬ XResolved E R Γ) :
    ∃ (Δ : XSystem S α) (rc' : Subst S α α) (lv' : Subst S α α),
      XMainStep R Γ Δ ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        (MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ) ∨
          MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ)) ∧ XLinkStep rc Γ rc' Δ ∧
        SemiReads R rc lv F Γ Δ := by
  classical
  by_cases hmiss : ∃ q : SVal S α, Normal R q.2 ∧ (rSet Γ rc lv q.2).Nonempty
  · -- **case 1**: a reduced value misses an equation, and `Relate` retires the quadruple it misses
    obtain ⟨υ, X₀, M₀, t₀, rc', hstep, hrc', hsat', hlt, -, hX₀, hrcne, -, -⟩ :=
      exists_relate_of_rSet_nonempty hwf hrc htot hsat hmiss
    exact ⟨_, rc', lv, hstep, hrc', hsat', Or.inl hlt, xLinkStep_relate hX₀ hrcne, Or.inl hmiss⟩
  have hempty : ∀ q : SVal S α, Normal R q.2 → rSet Γ rc lv q.2 = ∅ := by
    intro q hq
    by_contra hc
    exact hmiss ⟨q, hq, Set.nonempty_iff_ne_empty.mpr hc⟩
  by_cases hz : tMulti R lv Γ = 0
  · -- **case 2**: everything is reduced, so what is left is an equality constraint
    obtain ⟨Γ₁, Γ₂, υ, w₁, w₂, μ, zs, rfl, -, -, -, -, -, -, -, -, -, hstep, hrc', hsat',
        hlt, -⟩ :=
      exists_constrain_of_not_resolved hER hconf hwf hrc htot hsep hsat hres hnotres hz
    exact ⟨_, rc, lv, hstep, hrc', hsat', Or.inl hlt, xLinkStep_constrain, Or.inr (Or.inl hz)⟩
  · -- **case 3**: some term still reduces, and the invariant names a fresh read
    rcases exists_needed_of_tMulti_ne_zero hrc hsat hrulesnv hinv hz with
      ⟨it, hit, hF, hneed⟩ | ⟨τ₀, X₀, x₀, C, rcp, vv, hneed, hread⟩
    · obtain ⟨Δ, lv', hstep, hrc', hsat', hlt, -⟩ :=
        exists_narrowing_of_narrowNeeded hsub hRE hRvar hfresh hwf hstrat htot hres hrc hnps
          hlevel hsat hsep hit hneed
      exact ⟨Δ, rc, lv', hstep.toMainStep, hrc', hsat', Or.inr hlt, hstep.linkStep,
        Or.inr (Or.inr (Or.inl ⟨it, hF, hit, hneed, hstep⟩))⟩
    · obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
        exists_context_step_of_contextNeeded hsub hterm hRvar hfresh hcst hwf hstrat hres htot
          hsig hrc hlevel hoff hsat hRE hsep hnps htoteqn hempty hneed
      exact ⟨Δ, rc', lv', hstep.elim (·.1.toMainStep) (·.1.toMainStep), hrc', hsat', Or.inr hlt,
        hlink, Or.inr (Or.inr (Or.inr ⟨τ₀, X₀, x₀, C, rcp, vv, hneed, hread,
          hstep.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩))⟩

end Cases

end Procedure
