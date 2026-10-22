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

The two theorems are the local halves of the strengthened lemma: a needed `Narrowing` fires at its
item and a needed `Context` step at its constraint, each keeping the solution and lowering the
measure, with **no minimality hypothesis** — which is what lets the sweep fire the needed step that
reads the item in hand rather than the one the dispatch would choose. `SemiInv` is the invariant.
The lemma itself, and the stability of the two predicates under the rules, are what is owed next.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Needed

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Narrowing` the proof needs, read on one item**: one of the item's values has a non-variable
subterm `f(ws)` whose instance under the assignment is a redex with normal arguments. These are
`exists_narrowing_of_redex`'s `hq`, `hoccur`, `hargs` and `hred`, and nothing of the system
beyond the item enters. -/
def NarrowNeeded (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (i₀ : ι)
    (it : XItem S α ι) : Prop :=
  ∃ (υ₀ : S.Srt) (w : Val S α ι υ₀) (f : S.Op)
    (ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)),
    (⟨υ₀, w⟩ : (τ : S.Srt) × Val S α ι τ) ∈ XItem.measVals it ∧
      (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ (w i₀).subterms ∧
      (∀ i, Normal R ((ws i).subst fun υ y => lv υ y i₀)) ∧
      ¬ Normal R ((Term.app f rfl ws).subst fun υ y => lv υ y i₀)

/-- **A `Context` step the proof needs, read on a constraint and the rules its recipe stands over.**
The constraint `X₀ ▷? x₀` is in the system and its value still reduces; its recipe is a public
context `C` over environment rules — `C`'s variables name the holes, fresh for the system, `rcp`
the recipes in them and `vv` their values — and those values are normal. The last field is what
`lem:comp_prio`'s minimality is for, taken as the hypothesis it is. -/
structure ContextNeeded (R : Rules S α) (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (i₀ : ι) (Γ : XSystem S α ι) {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀)
    (rcp : Subst S α α) (vv : ∀ υ : S.Srt, α υ → Val S α ι υ) : Prop where
  /-- The constraint is in the system. -/
  mem : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ
  /-- And its value still reduces. -/
  red : ¬ Normal R (lv τ₀ x₀ i₀)
  /-- The context is public. -/
  pub : PubTerm C
  /-- Its hole variables are fresh for the system. -/
  fresh : ∀ p ∈ C.varFinset, p ∉ xVars Γ
  /-- It computes the constraint's recipe. -/
  recipe : (C.subst rcp).subst rc = rc τ₀ X₀
  /-- And its value. -/
  val : Val.isubst lv (dsubst vv C) = lv τ₀ x₀
  /-- Each hole holds an environment rule of the system. -/
  rules : ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2)
  /-- Whose value is normal. -/
  norm : ∀ p ∈ C.varFinset, Normal R (Val.isubst lv (vv p.1 p.2) i₀)

/-- **What a needed `Context` step reads**: the constraint, and the rules in the context's holes. -/
def ctxReads {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
    (vv : ∀ υ : S.Srt, α υ → Val S α ι υ) : Set (XItem S α ι) :=
  insert (XItem.ded X₀ fun _ => Term.var x₀)
    {it | ∃ p ∈ C.varFinset, it = XItem.know (rcp p.1 p.2) (vv p.1 p.2)}

/-- **The semi-naive invariant**, on a system and the set `F` of its items not yet retired: every
`Narrowing` the proof needs reads a fresh item, every `Context` step it needs reads one, and the
assignment is normal on the free variables — those no constraint asks for — so that the moves of
`comp_norm_free_vars`, which are not steps, have all been taken. -/
structure SemiInv (R : Rules S α) (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (i₀ : ι) (Γ : XSystem S α ι) (F : Set (XItem S α ι)) : Prop where
  /-- A needed `Narrowing` reads a fresh item. -/
  narrow : ∀ it ∈ Γ, NarrowNeeded R lv i₀ it → it ∈ F
  /-- A needed `Context` step reads a fresh item. -/
  context : ∀ {τ₀ : S.Srt} (X₀ x₀ : α τ₀) (C : Term S α τ₀) (rcp : Subst S α α)
    (vv : ∀ υ : S.Srt, α υ → Val S α ι υ), ContextNeeded R rc lv i₀ Γ X₀ x₀ C rcp vv →
    ∃ it ∈ ctxReads X₀ x₀ C rcp vv, it ∈ F
  /-- The assignment is normal on the free variables. -/
  free : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ∈ xValVars Γ →
    (∀ X : α τ, XItem.ded X (fun _ => Term.var y) ∉ Γ) → ∀ i : ι, Normal R (lv τ y i)

end Needed

section Fire

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A needed `Narrowing` fires at its item**, keeping the solution and lowering the measure: this
is `exists_narrowing_of_redex` with the redex read off `NarrowNeeded`, and it asks no minimality of
the item among the system's terms — any item the predicate holds of will do. -/
theorem exists_narrowing_of_narrowNeeded {Γ : XSystem S α ι} {it : XItem S α ι} (i₀ : ι)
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
    (hit : it ∈ Γ) (hneed : NarrowNeeded R lv i₀ it) :
    ∃ (Γ' : XSystem S α ι) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XNarrowStep R Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        ∀ Ψ : XSystem S α ι,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅ := by
  obtain ⟨υ₀, w, f, ws, hq, hoccur, hargs, hred⟩ := hneed
  exact exists_narrowing_of_redex i₀ hsub hRE hRvar hfresh hwf hstrat htot hres hrc hnps hlevel
    hsat hsep hit hq hoccur hargs hred

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **A needed `Context` step fires at its constraint**, keeping the solution and lowering the
measure: `exists_context_data_of_ctx` cuts the redex and the rule's decomposition out of the context
`ContextNeeded` holds, and `exists_context_step_of_data` does the rest. Again no minimality over
the system is asked — the dispatch's `hmin` and `hsame` are not here — which is the point: the
step is justified by its own read set. The unifier and the coverings are the caller's, quantified
over the decomposition since that is now found inside. -/
theorem exists_context_of_contextNeeded {Γ : XSystem S α ι} (i₀ : ι)
    (hsubp : SubtermProperty R) (hterm : Terminating R)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (htot : XTotStratSys Γ)
    (hsig : XSigmaOk Γ)
    (hrc : RcOk rc Γ) (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hoff : XRcOff Γ rc)
    (hsat : XSatBy E R false rc lv Γ) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (htoteqn : XTotStratEqns Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} {C : Term S α τ₀} {rcp : Subst S α α}
    {vv : ∀ υ : S.Srt, α υ → Val S α ι υ} (hneed : ContextNeeded R rc lv i₀ Γ X₀ x₀ C rcp vv)
    (Q : (∀ τ : S.Srt, Term S α τ → Val S α ι τ) → Subst S α α → List (Sigma α) → Prop)
    (hunifier : ∀ {υ₁ : S.Srt} {l : Term S α υ₁} (d : Decomp l)
      {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {lv' : ∀ τ : S.Srt, α τ → Val S α ι τ},
      (∀ q ∈ d.ls, Val.isubst lv' (tv' q.1 q.2) = Val.isubst lv' (fun _ => q.2)) →
      (∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv' q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
        p ∉ xIntro Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ) →
      (∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv' q.1 q.2), p ∈ xVars Γ) →
      ∃ (μ' : Subst S α α) (xs' : List (Sigma α)), Q tv' μ' xs' ∧
        (∀ q ∈ d.ls, Val.isubst (diag μ') (tv' q.1 q.2)
          = Val.isubst (diag μ') (fun _ => q.2)) ∧
        (∀ p : Sigma α, p ∉ xs' → μ' p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs', ∃ q ∈ d.ls, p ∈ Val.vars (tv' q.1 q.2) ∪ ↑(q.2).varFinset) ∧ xs'.Nodup ∧
        (∀ p ∈ xs', p ∉ xIntro Γ) ∧
        (∀ p ∈ xs', ∀ q ∈ (μ' p.1 p.2).varFinset, q ∉ xs' ∧ q ∉ xSolved Γ) ∧
        (∀ p ∈ xs', ∀ w ∈ (μ' p.1 p.2).varFinset,
          ∃ q ∈ d.ls, w ∈ Val.vars (tv' q.1 q.2) ∪ ↑(q.2).varFinset) ∧
        (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
          (∀ q ∈ d.ls, Val.isubst lv₂ (tv' q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
            compFo μ' lv₂ = lv₂) ∧
        (∀ i : ι, Mgu μ' (d.ls.map fun q => (⟨q.1, tv' q.1 q.2 i, q.2⟩ : Rule S α))) ∧
        ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv' q.1 q.2 i) →
          ∀ p ∈ xVars Γ, μ' p.1 p.2 = Term.var p.2)
    (Cov₂ Cov₁ : XSystem S α ι → XSystem S α ι → XSystem S α ι → Prop)
    (hcov₂ : ∀ {υ₁ : S.Srt} {l r : Term S α υ₁} (d : Decomp l) {Γ₁' Γ₂' : XSystem S α ι}
      {ctx₀ : Term S (Hole S α) υ₁}
      {rcp₀ : Subst S (Hole S α) α} {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {Ys' : (q : Sigma (Hole S α)) → α q.1} {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₂Prem R Γ₁' Γ₂' (r := r) d ctx₀ rcp₀ tv' Ys' μ' xs' →
      Cov₂ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₂ Ys' rcp₀ ctx₀ ++ Γ₂') ++ xRecordsFo xs' μ'))
    (hcov₁ : ∀ {υ₁ : S.Srt} {l r : Term S α υ₁} (d : Decomp l) {Γ₁' Γ₂' : XSystem S α ι}
      {rcp₀ rcp₁ : Subst S (Hole S α) α} {zc₀ : Subst S α α}
      {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys' : (q : Sigma (Hole S α)) → α q.1}
      {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₁Prem R Γ₁' Γ₂' (r := r) d rcp₀ rcp₁ zc₀ tv' Ys' μ' xs' →
      Cov₁ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₁ Ys' rcp₀ rcp₁ r ++ Γ₂') ++ xRecordsFo xs' μ')) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      ((XContext₂Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            (∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
              (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
              ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                rStar Δ rc' lv' (xFactsBelow Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))) Ψ u = ∅) ∧
            ∃ Γ₁ Γ₂ : XSystem S α ι, Γ = Γ₁ ++ Γ₂ ∧ Cov₂ Γ₁ Γ₂ Δ) ∨
          (XContext₁Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            (∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
              XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              ∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
                (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                  (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
                ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                  rStar Δ rc' lv' (xFactsAway Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))
                    (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅) ∧
            ∃ Γ₁ Γ₂ : XSystem S α ι, Γ = Γ₁ ++ Γ₂ ∧ Cov₁ Γ₁ Γ₂ Δ)) ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  obtain ⟨υ₁, f, hf, Cs, l, r, σ, d, hmemC, hCspub, hCsred, hCsargs, hR, hproper, hmatch,
    hlfresh, hrvars, hls, hnormpars, hholes⟩ :=
    exists_context_data_of_ctx i₀ hRvar hfresh hneed.red hneed.pub hneed.val hneed.norm
  exact exists_context_step_of_data i₀ hsubp hterm hcst hwf hstrat hres htot hsig hrc hlevel hoff
    hsat hRE hsep hsolnorm htoteqn hempty hneed.mem hneed.red hf d hneed.pub hneed.fresh
    hneed.recipe hneed.val hneed.rules hmemC hCspub hCsred hCsargs hR hproper hmatch hlfresh hrvars
    hls hnormpars hholes Q (hunifier d) Cov₂ Cov₁ (hcov₂ (r := r) d) (hcov₁ (r := r) d)

end Fire

end Procedure
