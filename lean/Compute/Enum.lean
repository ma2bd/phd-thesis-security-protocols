import Compute.Complete
import Procedure.Complete
import Procedure.SatComplete
import Procedure.ContextMove
import Procedure.Resume

/-!
# The construction, making the enumerators' choices

`Compute/Complete.lean` proves the ten coverings and reduces the search's completeness to one
statement: that a standard derivation to a resolved system can be replaced by one **the enumerators
make** (`XStdEnum`). That is not a consequence of the coverings, because two of the things a rule
leaves free are fixed by an enumerator and no renaming relates two of its readings:

* the **record list** every rule that unifies keeps — the thesis writes `supp(σ)σ`, a set;
* the **order** a decomposition lists each group of holes in, for the two `Context` rules.

Both are choices the *construction* is free to make, since §4.4's lemmas read them at an arbitrary
datum. So the obligation is discharged by re-running §4.4 at the enumerators' data, and this file is
that re-run, one rule at a time. Nothing here is a new fact about the world: each lemma is the
chapter's own case with its free choice instantiated.

A third stood with them, the **cut** a `Context` block goes at, and it is gone the other way round:
it was not slack at all, and the enumerators now range over the cuts. The *orientation* of the
`Context` rules' problem needed the same kind of correction.

**Where the re-run stands.** All five of `lem:comp_prio`'s main steps are done, each stated in the
shape §4.4's own lemma has — the per-rule statements below, which say that the enumerator does not
miss the step the chapter takes. What the recursion then reads is the same facts in the shape it
consumes, the bundle's clauses (`xStdSpec_enum`), so the two are two readings of one re-run and not
two proofs of two facts:
`exists_constrain_covered_of_not_resolved`, `exists_narrowing_covered_of_redex`,
`mainCovered_relate_of_xRule` (`Relate` needs nothing, inventing no list) and, for the two `Context`
rules, `exists_context_step_covered`. The last took three moves on the chapter's side: the case was
split at the data §4.4's own lemma hands over (`exists_context_step_of_data`), the rules' premises
were named (`XContext₂Prem`, `XContext₁Prem`), and the case was parametrised over the unifier it
records and over what it reports of the datum — so the chapter's statements keep naming no algorithm
while a caller that needs the step covered passes §2.2's.

The **pre-resolution run** between two main steps is covered too. What a step reports travels
through the whole dispatch as one bundle (`PreCovSpec`), the chapter's own callers pass the trivial
reading (`preCovSpec_trivial`) so §4.4's statements are as they were, and `preCovSpec_enum` is the
bundle at the enumerators' data: `Coalesce` needs only the two names being distinct, `Imitate` the
family it mints being fresh and injective, and `Project` the unifier §2.2's algorithm computes
(`exists_project_covered`, over `project_data_of_unifier`). So **every one of the six rules that
unify records §2.2's own answer**, and `Discard` is enumerated on the nose.

**And the assembly is done.** §4.4's phase recursion is parametrised over what it reports exactly as
the pre-resolution lemmas are, the eight parameters its five cases share travelling as one bundle
(`XStdSpec`); `xStdSpec_enum` is that bundle at the enumerators' data, over `XPreEnum`, `XStdEnum`
and `MainCovered₄` and their closure facts. The
one case a bundle cannot carry is the two `Context` rules, whose choices are made at a decomposition
the caller lists: that branch is a hypothesis of `exists_phase_of_cases_cov` and
`exists_resolved_of_cases_cov`, and `xContextPhase_covered` discharges it. The conclusion is
`exists_resolved_enum`, and with it `Tool/Encode.lean`'s `henum` is gone.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Relate

Nothing to re-run: the rule invents one name for the constraint it adds and records no list, so the
construction's step is already one the enumerator makes, up to the transposition of the two names.
`XRule` is by definition the membership the covering reads.
-/

section Relate

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **`Relate`'s case is covered as it stands.** -/
theorem mainCovered_relate_of_xRule {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {υ : S.Srt} {X₀ : α υ} {M₀ : Term S α υ} {t₀ : Val S α ι υ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    MainCovered₄ R₀ Γ
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) :=
  mainCovered_relate hrule hX₀

end Relate

/-! ## Constrain

The first case, and the easiest, the rule's only free choice being the record list. §2.2's algorithm
answers with a unifier of its own (`exists_unify_of_isubst_eq`), the case reads at it
(`exists_constrain_of_unifier`), and the covering is then an equality rather than a renaming
(`mainCovered_constrain`).
-/

section Constrain

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The second case of the progression lemma, at the record list the enumerator makes.** Exactly
`exists_constrain_of_not_resolved`'s conclusion, with the unifier §2.2's algorithm computes in place
of the abstract one — and so with the step's covering. -/
theorem exists_constrain_covered_of_not_resolved {R₀ : RuleList S α} {Γ : XSystem S α ι}
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hwf : XSysWF Γ)
    (hrc : RcOk rc Γ) (hstrat : XTotStratSys Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (i₀ : ι)
    (hsat : XSatBy E R false rc lv Γ) (hpre : XPreResolved Γ) (hres : ¬ XResolved E R Γ)
    (hnorm : tMulti R lv Γ = 0) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ) (μ : Subst S α α)
      (xs : List (Sigma α)), Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧
      Val.isubst (diag μ) u = Val.isubst (diag μ) v ∧
      FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v) ∧
      (∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) ∧
      XMainStep R Γ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      RcOk rc (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      XSatBy E R false rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) ∧
      MeasLt R (measOf R rc lv (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
        (measOf R rc lv Γ) ∧
      rFun (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc lv ≤ rFun Γ rc lv ∧
      MainCovered₄ R₀ Γ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  classical
  obtain ⟨Γ₁, Γ₂, τ, u, v, rfl, hnoEq, hnu, heq⟩ :=
    exists_eq_isubst_of_not_resolved hER hconf hsat hpre hres hnorm
  -- the unifier the enumerator computes
  obtain ⟨σ, hans, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
    exists_unify_of_isubst_eq heq
  obtain ⟨hfo, hfresh, hμimg, hstep, hrc', hsat', hlt, hle⟩ :=
    exists_constrain_of_unifier hwf hrc hstrat hsep i₀ hsat hnu hunif hsupp hxs hnd himg hvars
      hlv hmgu
  refine ⟨Γ₁, Γ₂, τ, u, v, Assoc.toSubst σ, Assoc.dom σ, rfl, hunif, hfo, hsupp, hxs, hnd,
    hfresh, hμimg, hvars, hmgu, hstep, hrc', hsat', hlt, hle, ?_⟩
  exact mainCovered_constrain hnoEq hans (unify_spec hans).1 hsupp himg
    hfresh (fun p hp q hq => (hμimg p hp q hq).2) hfo

end Constrain

/-! ## Narrowing

The second case. Two things are free here and the enumerator fixes both: the **copy** of the rule
the redex matches — which the covering absorbs, the two copies differing by a renaming the system
fixes (`exists_renInv_copies`) — and the **record list**, which layer 2 computes. So all the
construction has to do is take layer 2's answer, `exists_narrowing_of_unifier` doing the rest; the
replacement itself is not a choice, `XItem.Narrows` determining it (`eq_narrowSys_of_forall₂`).

`R` is left abstract and asked only to lie inside the closure the enumerator narrows with, which is
what the covering reads the matched rule at.
-/

section Narrow

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The third case of the progression lemma, at the record list the enumerator makes.** Exactly
`exists_narrowing_of_redex`'s conclusion, with the unifier §2.2's algorithm computes in place of the
abstract one — and so with the step's covering. -/
theorem exists_narrowing_covered_of_redex {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {it : XItem S α ι} (i₀ : ι) {f : S.Op}
    {ws : (i : Fin (S.arity f)) → Term S α (S.argSort f i)} {υ₀ : S.Srt} {w : Val S α ι υ₀}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hRsub : ∀ p ∈ R, p ∈ renClosureInj R₀.toRules)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hit : it ∈ Γ) (hq : (⟨υ₀, w⟩ : (τ : S.Srt) × Val S α ι τ) ∈ XItem.measVals it)
    (hoccur : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ (w i₀).subterms)
    (hargs : ∀ i, Normal R ((ws i).subst fun υ y => lv υ y i₀))
    (hred : ¬ Normal R ((Term.app f rfl ws).subst fun υ y => lv υ y i₀)) :
    ∃ (Γ' : XSystem S α ι) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XNarrowStep R Γ Γ' ∧ RcOk rc Γ' ∧ XSatBy E R false rc lv' Γ' ∧
        MultiLt R (tMulti R lv' Γ') (tMulti R lv Γ) ∧
        (∀ Ψ : XSystem S α ι,
          (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
            (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ →
            (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) →
          ¬ XPreResolved Γ' →
          ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
            rStar Γ' rc lv' (xFactsBelow Γ' ((xVnps Γ').sup (dedLevel Γ')))
              (Γ'.filter XItem.isEqn) u = ∅) ∧
        MainCovered₄ R₀ Γ Γ' := by
  classical
  have hst : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ i₀ :=
    Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) hoccur
  obtain ⟨l, r, lv₀, hR, hlfresh, hrvarsS, hoff, hmatch⟩ :=
    exists_fresh_match i₀ hfresh hst hargs hred
  -- the unifier the enumerator computes
  have heqv : Val.isubst lv₀ (fun _ => Term.app f rfl ws : Val S α ι (S.resSort f))
      = Val.isubst lv₀ (fun _ => l) := funext fun i => hmatch i
  obtain ⟨σ, hans, -, hsupp, hxsv, hnd, himg, hvarsv, -, hmguv⟩ :=
    exists_unify_of_isubst_eq heqv
  have hV : ∀ p : Sigma α,
      p ∈ Val.vars (fun _ => Term.app f rfl ws : Val S α ι (S.resSort f))
          ∪ Val.vars (fun _ => l : Val S α ι (S.resSort f)) →
        p ∈ (Term.app f rfl ws).varFinset ∪ l.varFinset := by
    intro p hp
    rw [vars_eq_varFinset _ i₀, vars_eq_varFinset _ i₀] at hp
    exact Finset.mem_union.mpr hp
  obtain ⟨Γ'', Γ', lv', hnar, hΓ', hprem, hstep, hrc', hsat', hlt, htr⟩ :=
    exists_narrowing_of_unifier (ρ := ⟨f, ws, r⟩) i₀ hsub hRE hRvar hwf hstrat htot hres hrc hnps
      hlevel hsat hsep hit hq hoccur hargs hred hR hlfresh hrvarsS hoff hmatch hsupp
      (fun p hp => hV p (hxsv p hp)) hnd himg (fun p hp q hqq => hV q (hvarsv p hp q hqq))
      (hmguv i₀)
  -- the replacement is the computed one, so the covering reads at the step itself
  obtain rfl : Γ'' = narrowSys (⟨f, ws, r⟩ : ElemRepl S α) Γ := eq_narrowSys_of_forall₂ hnar
  refine ⟨Γ', lv', hstep, hrc', hsat', hlt, htr, ?_⟩
  subst hΓ'
  exact mainCovered_narrow hvarsR (hRsub _ hR) (hRvar _ l r hR) hans
    (unify_spec hans).1 hsupp himg hprem.hnorm hprem.hvfo
    (fun p hp => mem_xPhiVars_of_mem_varFinset_xSt hst hp) hprem.hxsfresh
    (fun p hp q hq => (hprem.hμimg p hp q hq).2) hlfresh hprem.hμ
    (by rw [Subsingleton.elim (default : ι) i₀]; exact hst)

end Narrow

/-! ## The two Context rules' unifier

Those two rules make two choices the enumerators fix, and this is the first of them: the record
list. It costs more than `Constrain`'s and `Narrowing`'s because the rules carry a premise no other
does — `hμfix`, that the unifier move no variable of the system as soon as the problem has a common
matcher — and that premise is about the *orientation* of the problem §2.2's algorithm is run on.
With the hole's term on the left the computed answer meets it (`toSubst_eq_var_of_match`), so the
construction can record §2.2's own answer here too.
-/

section ContextUnifier

variable [Kinds S] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι] [Subsingleton ι]

/-- **What a `Context` step has to report of its unifier**: that it is the answer §2.2's algorithm
gives on the matching problem. -/
def ContextQ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (μ : Subst S α α)
    (xs : List (Sigma α)) : Prop :=
  ∃ σ : Assoc S α,
    unify (d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α)) []
      = .success σ ∧ μ = Assoc.toSubst σ ∧ xs = Assoc.dom σ

/-- **The unifier the two `Context` rules record is one layer 2 computes.** `exists_unify_eqs`'s
reading of `exists_unifier_context_fix`: the same list of side conditions, at the substitution and
the record list `unify` answers with on the *matching* problem — and `hμfix` with them. -/
theorem exists_unify_context_fix {Γ : XSystem S α ι} {τ₀ : S.Srt} {l : Term S α τ₀}
    (d : Decomp l) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (heq : ∀ q ∈ d.ls, Val.isubst lv (tv q.1 q.2) = Val.isubst lv (fun _ => q.2))
    (hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro Γ)
    (hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ)
    (htvΓ : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), p ∈ xVars Γ) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)), ContextQ d tv μ xs ∧
      (∀ q ∈ d.ls, Val.isubst (diag (μ)) (tv q.1 q.2)
        = Val.isubst (diag (μ)) (fun _ => q.2)) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧ (xs).Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro Γ) ∧
      (∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
        w ∉ xs ∧ w ∉ xSolved Γ) ∧
      (∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
        ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ q ∈ d.ls, Val.isubst lv₂ (tv q.1 q.2) = Val.isubst lv₂ (fun _ => q.2)) →
          compFo (μ) lv₂ = lv₂) ∧
      (∀ i : ι, Mgu (μ)
        (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) ∧
      ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
        ∀ p ∈ xVars Γ, μ p.1 p.2 = Term.var p.2 := by
  classical
  -- the pairs, with the hole's term on the left
  set es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ) :=
    d.ls.map (fun q => ⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩) with hesdef
  have hmemes : ∀ e ∈ es, ∃ q ∈ d.ls,
      e = (⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩ :
        (τ : S.Srt) × Val S α ι τ × Val S α ι τ) := by
    intro e he
    rw [hesdef] at he
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
    exact ⟨q, hq, rfl⟩
  have hesmem : ∀ q ∈ d.ls, (⟨q.1, (fun _ => q.2 : Val S α ι q.1), tv q.1 q.2⟩ :
      (τ : S.Srt) × Val S α ι τ × Val S α ι τ) ∈ es := by
    intro q hq
    rw [hesdef]
    exact List.mem_map_of_mem hq
  -- the problem is the one the enumerator poses
  have hprob : (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α))
      = d.ls.map fun q => (⟨q.1, q.2, tv q.1 q.2 (default : ι)⟩ : Rule S α) := by
    rw [hesdef, List.map_map]
    rfl
  -- the pairs' variables, read back at the holes
  have hvars : ∀ (e : (τ : S.Srt) × Val S α ι τ × Val S α ι τ) (p : Sigma α), e ∈ es →
      p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 →
      ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro e p he hp
    obtain ⟨q, hq, rfl⟩ := hmemes e he
    refine ⟨q, hq, ?_⟩
    rcases hp with hp | hp
    · exact Or.inr (by rw [vars_eq_varFinset (fun _ => q.2) (default : ι)] at hp; exact hp)
    · exact Or.inl hp
  obtain ⟨σ, hansE, hunif, hsupp, hxs, hnd, himg, himgvars, habs, hmgu⟩ :=
    exists_unify_of_isubst_eqs es (fun e he => by
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact (heq q hq).symm)
  have hxs' : ∀ p ∈ Assoc.dom σ, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := hxs p hp
    exact hvars e p he hpe
  have himgvars' : ∀ p ∈ Assoc.dom σ, ∀ w ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset := by
    intro p hp w hw
    obtain ⟨e, he, hwe⟩ := himgvars p hp w hw
    exact hvars e w he hwe
  have hmgu' : ∀ i : ι, Mgu (Assoc.toSubst σ)
      (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)) := by
    intro i
    have h1 : (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))
        = (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)).map
          fun e => (⟨e.1, e.2.2, e.2.1⟩ : Rule S α) := by
      rw [hesdef, List.map_map, List.map_map]
      rfl
    rw [h1]
    exact (hmgu i).swap
  refine ⟨Assoc.toSubst σ, Assoc.dom σ,
    ⟨σ, by rw [← hprob]; exact hansE, rfl, rfl⟩,
    fun q hq => (hunif _ (hesmem q hq)).symm, hsupp, hxs', hnd,
    fun p hp => ?_, fun p hp w hw => ⟨himg p hp w hw, ?_⟩, himgvars',
    fun lv₂ h₂ => habs lv₂ (fun e he => by
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact (h₂ q hq).symm), hmgu', fun i hm p hp => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := hxs' p hp
    exact hintro q hq p hpq
  · obtain ⟨q, hq, hwq⟩ := himgvars' p hp w hw
    exact fun hc => hintro q hq w hwq (xSolved_subset_xIntro _ hc)
  · refine toSubst_eq_var_of_match es hansE (fun e he r hr => ?_)
      (fun e he r hr => ?_) ?_ p hp
    · obtain ⟨q, hq, rfl⟩ := hmemes e he
      rw [vars_eq_varFinset (fun _ => q.2) (default : ι)] at hr
      exact hlsfresh q hq r hr
    · obtain ⟨q, hq, rfl⟩ := hmemes e he
      exact htvΓ q hq r hr
    · obtain ⟨ν, hν⟩ := hm
      refine ⟨ν, fun e he => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hmemes e he
      dsimp only
      rw [val_apply_eq (tv q.1 q.2) (default : ι) i]
      exact hν q hq

end ContextUnifier

/-! ## The two Context rules' decomposition

And the second of their choices: the order a decomposition lists each group of holes in. The
`Decomp` structure's fields pin which holes go in which group and not the order
(`Decomp.mem_ls_iff` and its siblings), and every clause of §4.4's data lemma reads the three lists
by membership — so the lemma may be read at `Decomp.canon`, the listing the enumeration makes, and
then `mem_decompList` puts it in the enumerator's list.
-/

section ContextDecomp

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **§4.4's `Context` data, at the decomposition the enumeration lists.** Exactly
`exists_context_data`'s conclusion, with the three groups listed as `lsOf`, `ysOf` and `zsOf` list
them — which is what `mem_decompList` asks of a decomposition the enumerator produces. -/
theorem exists_context_data_canon [Subsingleton ι] {Γ : XSystem S α ι} (i₀ : ι) {τ₀ : S.Srt}
    {X₀ x₀ : α τ₀} (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ)
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ y : α υ, t ≠ fun _ => Term.var y)
    (hit : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ) (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    (hmin : ∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
      Normal R (w.2.subst fun υ y => lv υ y i₀))
    (hsame : ∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) :
    ∃ (C : Term S α τ₀) (rcp : Subst S α α) (vv : ∀ υ : S.Srt, α υ → Val S α ι υ)
      (υ₁ : S.Srt) (f : S.Op) (hf : S.resSort f = υ₁)
      (Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i))
      (l r : Term S α υ₁) (σ : Subst S α α) (d : Decomp l),
      PubTerm C ∧ (∀ p ∈ C.varFinset, p ∉ xVars Γ) ∧
        (C.subst rcp).subst rc = rc τ₀ X₀ ∧ Val.isubst lv (dsubst vv C) = lv τ₀ x₀ ∧
        (∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2)) ∧
        (∀ p ∈ C.varFinset, Normal R (Val.isubst lv (vv p.1 p.2) i₀)) ∧
        (⟨υ₁, Term.app f hf Cs⟩ : (ν : S.Srt) × Term S α ν) ∈ C.subterms ∧
        PubTerm (Term.app f hf Cs) ∧
        ¬ Normal R ((Term.app f hf Cs).subst fun υ y => Val.isubst lv (vv υ y) i₀) ∧
        (∀ i, Normal R ((Cs i).subst fun υ y => Val.isubst lv (vv υ y) i₀)) ∧
        (⟨υ₁, l, r⟩ : Rule S α) ∈ R ∧ d.Proper ∧
        l.subst σ = (Term.app f hf Cs).subst (fun υ y => Val.isubst lv (vv υ y) i₀) ∧
        (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧ ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) ∧
        (∀ q ∈ d.ls, ∃ w : α q.1, (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f hf Cs).varFinset ∧
          Val.isubst lv (vv q.1 w) i₀ = (q.2).subst σ) ∧
        (∀ q ∈ d.pars, Normal R ((q.2).subst σ)) ∧
        (∀ q : Sigma (Hole S α), HoleIn q d.ctx →
          ∃ c : Term S α q.1, PubTerm c ∧
            ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
            (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
            c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
            (q ∈ d.ls → ∃ w : α q.1, c = Term.var w)) ∧
        d.ls = lsOf d.ctx ∧ d.ys = ysOf d.ctx ∧ d.zs = zsOf d.ctx := by
  obtain ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d, hC, hCfresh, hCrec, hCval, hrules, hnormvv,
    hmemC, hCspub, hCsred, hCsargs, hR, hproper, hmatch, hlfresh, hrvars, hls, hnormpars,
    hholes⟩ :=
    exists_context_data i₀ hrc hsat hRvar hfresh hrulesnv hit hnn hmin hsame
  refine ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d.canon, hC, hCfresh, hCrec, hCval, hrules, hnormvv,
    hmemC, hCspub, hCsred, hCsargs, hR, d.canon_proper hproper, hmatch, hlfresh, hrvars,
    fun q hq => hls q (d.mem_canon_ls_iff.mp hq),
    fun q hq => hnormpars q (d.mem_canon_pars_iff.mp hq), fun q hq => ?_, rfl, rfl, rfl⟩
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := hholes q hq
  exact ⟨c, h₁, h₂, h₃, h₄, fun hc => h₅ (d.mem_canon_ls_iff.mp hc)⟩

end ContextDecomp

/-! ## The two Context rules' case, covered

Three pieces instantiate the `Context` case's three parameters. `ContextQ` is what the construction
has to report of the unifier it recorded — that it is §2.2's answer — and
`exists_unify_context_fix` establishes it. `ContextCov₂` and `ContextCov₁` are what the caller gets
back, and the two `contextCov` lemmas turn the rule's premises, now named (`XContext₂Prem`,
`XContext₁Prem`), into the step's covering through `mainCovered_context₂` and
`mainCovered_context₁` — the latter carrying the cut the block went at.

The only glue is `FoOk`: the rule asks the unifier to fix what the system *with the block* has
resolved and the covering asks it of the system without, and a block resolves nothing
(`xSolved_middle`, `solvedVar_block₂`).
-/

section ContextCovered

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]

/-- **What a `Context` step's premises buy**: the step's covering — for `Context-2` among the four
rules the search runs with no condition on the `Discard` run. -/
def ContextCov₂ (R₀ : RuleList S α) (Γ₁ Γ₂ Δ : XSystem S α ι) : Prop :=
  MainCovered₄ R₀ (Γ₁ ++ Γ₂) Δ

/-- For `Context-1`, the covering carries the cut the block went at, counted among the frame
items: the position clause (3) orders the phase's `Discard` run by. -/
def ContextCov₁ (R₀ : RuleList S α) (Γ₁ Γ₂ Δ : XSystem S α ι) : Prop :=
  MainCovered₁ R₀ (xFrameList Γ₁).length (Γ₁ ++ Γ₂) Δ

/-- **`Context-2`'s premises, at the enumerators' data, cover the step.** -/
theorem contextCov₂_of_prem {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {ctx' : Term S (Hole S α) τ₀}
    {rcp : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hdls : d.ls = lsOf d.ctx) (hdys : d.ys = ysOf d.ctx) (hdzs : d.zs = zsOf d.ctx)
    (hQ : ContextQ d tv μ xs)
    (hprem : XContext₂Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d ctx' rcp tv Ys μ xs)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    ContextCov₂ R₀ Γ₁ Γ₂
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  obtain ⟨σ, hans, rfl, rfl⟩ := hQ
  refine mainCovered_context₂ hvarsR hzone hprem.hR hprem.hproper hprem.hpub' hprem.hinst'
    hprem.hvars' hprem.hrules hprem.hfresh hans hprem.hmgu hprem.hsupp ?_ hprem.hxs
    hprem.hleg
    hprem.hcovls hprem.hYnew hprem.hYinj hprem.hxsfresh hprem.hμimg hprem.hqfo hprem.hqfresh
    hprem.hμvars hprem.hμfix hdls hdys hdzs
  intro p hp
  refine hprem.hμ p ?_
  rw [xSolved_middle (solvedVar_block₂ d Ys rcp ctx')]
  exact hp

/-- **And `Context-1`'s.** -/
theorem contextCov₁_of_prem {R₀ : RuleList S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hdls : d.ls = lsOf d.ctx) (hdys : d.ys = ysOf d.ctx) (hdzs : d.zs = zsOf d.ctx)
    (hQ : ContextQ d tv μ xs)
    (hprem : XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    ContextCov₁ R₀ Γ₁ Γ₂
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  obtain ⟨σ, hans, rfl, rfl⟩ := hQ
  refine mainCovered_context₁ hvarsR hzone hprem.hR hprem.hproper hprem.hr hprem.hsame hprem.hzpub
    hprem.hrules hprem.hfresh hans hprem.hmgu hprem.hsupp ?_ hprem.hxs hprem.hleg
    hprem.hcovls hprem.hYnew hprem.hYinj hprem.hxsfresh hprem.hμimg hprem.hqfo hprem.hqfresh
    hprem.hμvars hprem.hμfix hdls hdys hdzs
  intro p hp
  refine hprem.hμ p ?_
  rw [xSolved_middle (solvedVar_block₁ d Ys rcp rcp' r)]
  exact hp

end ContextCovered

/-! ## The two Context rules' case, assembled

The case with both choices made the enumerators' way.
-/

section ContextCase

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι] [Inhabited ι]
  [∀ τ : S.Srt, Infinite (α τ)] [Fresh S α] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`lem:comp_prio`'s third case, covered.** The same case with the decomposition listed the way
the enumeration lists it (`exists_context_data_canon`), the unifier §2.2's algorithm computes
(`exists_unify_context_fix`), and the block at the **end of the constraint's arity zone**, where the
enumerator takes its cuts: the construction's step, which puts the block immediately before the
constraint it works at, is moved there with everything it proves of its target (`XContext₂Prem.move`
and the readings that move with the block). Together these are the three choices those rules leave
free — so the step is one the enumerator makes. -/
theorem exists_context_step_covered {R₀ : RuleList S α} {Γ : XSystem S α ι} (i₀ : ι)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hRR₀ : R = renClosureInj R₀.toRules)
    (hsubp : SubtermProperty R)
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
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hsolnorm : ∀ (τ : S.Srt) (x : α τ) (t : Val S α ι τ), XItem.solFo x t ∈ Γ →
      ∀ i : ι, Normal R (Val.isubst lv t i))
    (htoteqn : XTotStratEqns Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅)
    (hrulesnv : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ y : α υ, t ≠ fun _ => Term.var y)
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} (hit : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ)
    (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    (hmin : ∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
      Normal R (w.2.subst fun υ y => lv υ y i₀))
    (hsame : ∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
      (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
      Normal R (w.2.subst fun υ y => lv υ y i₀)) :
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
            MainCovered₄ R₀ Γ Δ) ∨
          (XContext₁Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            ∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
              XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              (∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
                (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                  (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
                ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                  rStar Δ rc' lv' (xFactsAway Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))
                    (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅) ∧
              ∃ k : ℕ, MainCovered₁ R₀ k Γ Δ ∧ XCtxOwed₁ R₀.toRules k Γ Δ)) ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  subst hRR₀
  obtain ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d, hC, hCfresh, hCrec, hCval, hrules, -,
    hmemC, hCspub, hCsred, hCsargs, hR, hproper, hmatch, hlfresh, hrvars, hls, hnormpars, hholes,
    hdls, hdys, hdzs⟩ :=
    exists_context_data_canon i₀ hrc hsat hRvar hfresh hrulesnv hit hnn hmin hsame
  obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
    exists_context_step_of_data i₀ hsubp (terminating_of_subtermProperty hsubp) hcst hwf hstrat hres
      htot hsig hrc hlevel hoff
      hsat hRE hsep hsolnorm htoteqn hempty hit hnn hf d hC hCfresh hCrec hCval hrules hmemC
      hCspub hCsred hCsargs hR hproper hmatch hlfresh hrvars hls hnormpars hholes
      (Q := ContextQ d) (fun h₁ h₂ h₃ h₄ => exists_unify_context_fix d h₁ h₂ h₃ h₄)
      (Cov₂ := fun Γ₁ Γ₂ Θ => ∃ (ctx' : Term S (Hole S α) υ₁) (rp : Subst S (Hole S α) α)
        (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
        (μ : Subst S α α) (xs : List (Sigma α)), ContextQ d tv μ xs ∧
          XContext₂Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d ctx' rp tv Ys μ xs ∧
          Θ = xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      (Cov₁ := fun Γ₁ Γ₂ Θ => ∃ (rp rp' : Subst S (Hole S α) α) (zc : Subst S α α)
        (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
        (μ : Subst S α α) (xs : List (Sigma α)), ContextQ d tv μ xs ∧
          XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d rp rp' zc tv Ys μ xs ∧
          Θ = xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (fun hQ hprem => ⟨_, _, _, _, _, _, hQ, hprem, rfl⟩)
      (fun hQ hprem => ⟨_, _, _, _, _, _, _, hQ, hprem, rfl⟩)
  rcases hstep with ⟨-, hlevels, havoids, harity, htr, Γ₁, Γ₂, hcut, ctx', rp, tv, Ys, μ, xs,
      hQ, hprem, hΔ⟩ |
    ⟨-, hlevels, havoids, harity, ⟨ν₀, M₀, hbut, haway, htr⟩, Γ₁, Γ₂, hcut, rp, rp', zc, tv, Ys,
      μ, xs, hQ, hprem, hΔ⟩
  · -- `Context-2`: the block moves to the end of the zone
    subst hcut hΔ
    obtain ⟨Cz, Bz, hCB, hCpar, hzone, hprem'⟩ := hprem.move hwf
    subst hCB
    have hbpar : ∀ it ∈ xSubstFo μ (d.block₂ (ι := ι) Ys rp ctx'), XItem.par it = none := by
      intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact par_eq_none_of_mem_block₂ d jt hjt
    have hzpar : ∀ it ∈ xSubstFo μ Cz, XItem.par it = none := by
      intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact hCpar jt hjt
    have hold : xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ (Cz ++ Bz)) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ (d.block₂ Ys rp ctx') ++ xSubstFo μ Cz ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hnew : xSubstFo μ (Γ₁ ++ Cz ++ d.block₂ Ys rp ctx' ++ Bz) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ Cz ++ xSubstFo μ (d.block₂ Ys rp ctx') ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hperm : (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ (Cz ++ Bz)) ++ xRecordsFo xs μ).Perm
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₂ Ys rp ctx' ++ Bz) ++ xRecordsFo xs μ) := by
      rw [hold, hnew]
      exact perm_move_block _ _ _ _
    have hpar : ∀ q, parLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₂ Ys rp ctx' ++ Bz) ++
        xRecordsFo xs μ) q = parLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]
      exact parLevel_move_block hbpar hzpar
    have hded : ∀ q, dedLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₂ Ys rp ctx' ++ Bz) ++
        xRecordsFo xs μ) q = dedLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]
      exact dedLevel_move_block hbpar hzpar
    have hmaxpar : ∀ {τ : S.Srt} (M : Term S α τ),
        maxpar (xSubstFo μ (Γ₁ ++ Cz ++ d.block₂ Ys rp ctx' ++ Bz) ++ xRecordsFo xs μ) M =
          maxpar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx' ++ (Cz ++ Bz)) ++ xRecordsFo xs μ) M := by
      intro τ M
      rw [hold, hnew]
      exact maxpar_move_block hbpar hzpar M
    have hstep' := hprem'.toStep
    rw [List.append_assoc] at hstep'
    refine ⟨_, rc', lv', Or.inl ⟨hstep', ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hlink.perm hperm⟩
    · intro p hp
      rw [← xDed_perm hperm] at hp
      rw [hmaxpar, hded]
      exact hlevels p hp
    · exact fun Zs υ A B hmem => havoids Zs υ A B (hperm.mem_iff.mpr hmem)
    · intro p hp
      rw [← xVnps_perm hperm] at hp
      rw [hded]
      exact harity p hp
    · intro Ψ hΨΓ htoteq ν w hempty
      have h := htr Ψ hΨΓ htoteq ν w hempty
      rw [hold] at h
      rw [hnew, rStar_move_block hbpar hzpar, xFactsBelow_move_block hbpar hzpar]
      exact h
    · have h := contextCov₂_of_prem hvarsR hdls hdys hdzs hQ hprem' hzone
      unfold ContextCov₂ at h
      rwa [List.append_assoc] at h
    · intro p hp
      rw [← xPars_perm hperm] at hp
      exact hrc' p hp
    · rw [hold] at hsat'
      rw [hnew]
      exact xSatBy_move_block hbpar hsat'
    · rw [← tMulti_perm hperm]
      exact hlt
  · -- `Context-1`: the same, with the rule the step adds in the block
    subst hcut hΔ
    obtain ⟨Cz, Bz, hCB, hCpar, hzone, hprem'⟩ := hprem.move hwf
    subst hCB
    have hbpar : ∀ it ∈ xSubstFo μ (d.block₁ (ι := ι) Ys rp rp' r), XItem.par it = none := by
      intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact par_eq_none_of_mem_block₁ d jt hjt
    have hzpar : ∀ it ∈ xSubstFo μ Cz, XItem.par it = none := by
      intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact hCpar jt hjt
    have hold : xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ (d.block₁ Ys rp rp' r) ++ xSubstFo μ Cz ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hnew : xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ Cz ++ xSubstFo μ (d.block₁ Ys rp rp' r) ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hperm : (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++ xRecordsFo xs μ).Perm
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) := by
      rw [hold, hnew]
      exact perm_move_block _ _ _ _
    have hpar : ∀ q, parLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) q = parLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]
      exact parLevel_move_block hbpar hzpar
    have hded : ∀ q, dedLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) q = dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]
      exact dedLevel_move_block hbpar hzpar
    have hmaxpar : ∀ {τ : S.Srt} (M : Term S α τ),
        maxpar (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) M =
          maxpar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
            xRecordsFo xs μ) M := by
      intro τ M
      rw [hold, hnew]
      exact maxpar_move_block hbpar hzpar M
    have hstep' := hprem'.toStep
    rw [List.append_assoc] at hstep'
    refine ⟨_, rc', lv', Or.inr ⟨hstep', ?_, ?_, ?_, ν₀, M₀, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
      hlink.perm hperm⟩
    · intro p hp
      rw [← xDed_perm hperm] at hp
      rw [hmaxpar, hded]
      exact hlevels p hp
    · exact fun Zs υ A B hmem => havoids Zs υ A B (hperm.mem_iff.mpr hmem)
    · intro p hp
      rw [← xVnps_perm hperm] at hp
      rw [hded]
      exact harity p hp
    · exact xTotStratBut_congr_of_levels hperm hpar hded hbut
    · exact xAwayOk_congr_of_levels hperm hpar hded haway
    · intro Ψ hΨΓ htoteq ν w hempty
      have h := htr Ψ hΨΓ htoteq ν w hempty
      rw [hold] at h
      rw [hnew, rStar_move_block hbpar hzpar, xFactsAway_move_block hbpar hzpar]
      exact h
    · have h := contextCov₁_of_prem hvarsR hdls hdys hdzs hQ hprem' hzone
      unfold ContextCov₁ at h
      refine ⟨(xFrameList (Γ₁ ++ Cz)).length, ?_, ?_⟩
      · rwa [List.append_assoc] at h
      · exact ⟨Γ₁ ++ Cz, Bz, _, _, _, d, _, _, _, _, _, _, _, (List.append_assoc _ _ _).symm, rfl,
          rfl, hzone, hprem'⟩
    · intro p hp
      rw [← xPars_perm hperm] at hp
      exact hrc' p hp
    · rw [hold] at hsat'
      rw [hnew]
      exact xSatBy_move_block hbpar hsat'
    · rw [← tMulti_perm hperm]
      exact hlt

end ContextCase

/-! ## Project

The pre-resolution side's one rule that unifies, and the same move as `Constrain`'s: §4.4's data
lemma is split at its unifier (`project_data_of_unifier`) and re-run at the one §2.2's algorithm
computes, so the step is one the enumerator makes.
-/

section Project

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`Project`'s data at the record list the enumerator makes.** Exactly `exists_project_data`'s
conclusion, with the unifier §2.2's algorithm computes — and so with the step's covering. -/
theorem exists_project_covered {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ t : Val S α ι τ}
    {M : Term S α τ} (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hstrat : XStrat (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hrc : RcOk rc (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsat : XSatBy E R false rc lv (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hsep : ∀ p ∈ xValVars (Γ₁ ++ XItem.ded X t₀ :: Γ₂), p ∉ xIntro (Γ₁ ++ XItem.ded X t₀ :: Γ₂))
    (hrule : XRule (Γ₁ ++ XItem.ded X t₀ :: Γ₂) M t)
    (htotM : XTotStrat (Γ₁ ++ XItem.ded X t₀ :: Γ₂) M) (hXrc : rc τ X = M.subst rc)
    (heq : Val.isubst lv t = Val.isubst lv t₀)
    (happ : isApp (t₀ (default : ι)) = true) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      XRecipeOpen Γ₁ M ∧ (⟨τ, X⟩ : Sigma α) ∉ M.varFinset ∧ Val.vars t ⊆ xCovered Γ₁ ∧
      Val.isubst (diag μ) t = Val.isubst (diag μ) t₀ ∧
      FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars t₀) ∧ xs.Nodup ∧
      (∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
        q ∉ xs ∧ q ∉ xSolved (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars t ∪ Val.vars t₀) ∧
      compFo μ lv = lv ∧ (∀ i : ι, Mgu μ [(⟨τ, t i, t₀ i⟩ : Rule S α)]) ∧
      PreCovered (Γ₁ ++ XItem.ded X t₀ :: Γ₂)
        (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ) := by
  obtain ⟨σ, hans, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
    exists_unify_of_isubst_eq heq
  obtain ⟨hleg, hXM, hcovt, hfo, hfresh, himgsol⟩ :=
    project_data_of_unifier hwf hstrat hrc hsat hsep hrule htotM hXrc hsupp hxs himg hvars
  refine ⟨Assoc.toSubst σ, Assoc.dom σ, hleg, hXM, hcovt, hunif, hfo, hsupp, hxs, hnd,
    hfresh, himgsol, hvars, hlv, hmgu, ?_⟩
  exact preCovered_project hans
    (hmgu (default : ι)) hsupp himg hrule happ hleg hXM
    hcovt hfresh (fun p hp q hq => (himgsol p hp q hq).2) hfo

end Project

/-! ## The pre-resolution run, covered

The dispatch carries a bundle of what each step reports (`PreCovSpec`); this is that bundle at the
enumerators' data, and the two closure facts the run is built from.
-/

section PreRun

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **What the enumerator asks of `Project`'s record list**: that it is §2.2's answer. -/
def PreQ {τ : S.Srt} (t t₀ : Val S α ι τ) (μ : Subst S α α) (xs : List (Sigma α)) : Prop :=
  ∃ σ : Assoc S α, unify (eqnOf t t₀) [] = .success σ ∧ μ = Assoc.toSubst σ ∧ xs = Assoc.dom σ

section Spec

variable [Subsingleton ι]

/-- **The bundle at the enumerators' data.** The three rules' coverings, read at what the
construction has: `Coalesce`'s needs only the two names being distinct, `Imitate`'s the family it
mints being fresh and injective, and `Project`'s the unifier §2.2's algorithm computes. -/
theorem preCovSpec_enum (Γ : XSystem S α ι) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    PreCovSpec Γ lv PreQ PreCovered where
  unifier heq := by
    obtain ⟨σ, hans, h⟩ := exists_unify_of_isubst_eq heq
    exact ⟨Assoc.toSubst σ, Assoc.dom σ, ⟨σ, hans, rfl, rfl⟩, h⟩
  project := by
    rintro τ X Γ₁ Γ₂ t₀ t M μ xs rfl ⟨f, hf, ts, rfl⟩ ⟨σ, hans, rfl, rfl⟩ hrule hleg hX
      hcovt hsupp himg hintro himgsol hμ
    exact preCovered_project hans
      (unify_spec hans).1 hsupp himg hrule rfl hleg hX hcovt hintro himgsol hμ
  imitate := by
    rintro τ X Γ₁ Γ₂ f hf ts Xs rfl hpub hXs hXsnd
    exact preCovered_imitate hpub hXs hXsnd
  coalesce := by
    rintro τ X₁ X₂ Γ₁ Γ₂ Γ₃ t rfl hne
    exact preCovered_coalesce hne

/-- **The pending-set sweep bundle at the enumerators' data**: every step acts on the leftmost
pending constraint via `pendStepsAt` and updates `P` via `pendNext`. -/
theorem preSweepSpec_enum (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    PreSweepSpec lv PreQ PendCovered pendNext XPendEnum where
  unifier heq := by
    obtain ⟨σ, hans, h⟩ := exists_unify_of_isubst_eq heq
    exact ⟨Assoc.toSubst σ, Assoc.dom σ, ⟨σ, hans, rfl, rfl⟩, h⟩
  next P _ := xPendNext_pendNext _ _ P
  done := XPendEnum.done
  drop := XPendEnum.drop
  head := XPendEnum.head
  coalLeft hfp hpart := pendCovered_coalLeft hfp hpart
  coalRight hfp hpart := pendCovered_coalRight hfp hpart
  atApp hfp hno :=
    { unifier := fun heq => by
        obtain ⟨σ, hans, h⟩ := exists_unify_of_isubst_eq heq
        exact ⟨Assoc.toSubst σ, Assoc.dom σ, ⟨σ, hans, rfl, rfl⟩, h⟩
      project := by
        rintro t M μ xs ⟨σ, hans, rfl, rfl⟩ hrule hleg hX hcovt hsupp himg hintro himgsol hμ
        obtain ⟨rfl, -, -⟩ := findPending_eq_some hfp
        exact pendCovered_project hfp hno hans (unify_spec hans).1 hsupp himg
          hrule hleg hX hcovt hintro himgsol hμ
      imitate := by
        rintro Xs hpub hXs hXsnd
        obtain ⟨rfl, -, -⟩ := findPending_eq_some hfp
        exact pendCovered_imitate hfp hno hpub hXs hXsnd }

end Spec

end PreRun

/-! ## The derivation, covered

A phase is a main step and then a pre-resolution run, and a standard derivation a run of `Discard`
and then phases. Both sides are now covered, so the vocabulary the assembly needs is one predicate
and three closure facts: the empty derivation, a phase appended, and two derivations composed.
-/

section StdRun

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

variable {E : Rules S α}

/-- **The bundle at the enumerators' data.** The five main rules' clauses read at what the
construction has, and the closure facts of `XPendEnum` and `XStdEnum` — so a phase built from
this bundle is one the enumerators make, with pre-resolution running the pending-set sweep. The
two `Context` rules are *not* here:
their choices are made at a decomposition the caller lists, which no clause of a bundle can carry,
so that branch is `exists_context_step_covered`'s business and the lemma below's hypothesis. -/
theorem xStdSpec_enum [Subsingleton ι] {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) :
    XStdSpec (ι := ι) E (renClosureInj R₀.toRules) PreQ PendCovered pendNext (MainCovered₄ R₀)
      XPendEnum (XStdEnum E R₀) where
  preSweep lv₂ := preSweepSpec_enum lv₂
  stdRefl Θ := XStdEnum.start (.refl Θ)
  stdTrans h h' := h.trans h'
  stdStart := XStdEnum.start
  stdPhase hopen hstep _ hcov hrun hres hdisc :=
    XStdEnum.phase (XStdEnum.start (.refl _)) hopen hstep hcov hrun hres hdisc
  covRelate hrule hX := mainCovered_relate hrule hX
  covConstrain := by
    rintro Γ₁ Γ₂ υ w₁ w₂ μ zs hnoEq ⟨σ, hans, rfl, rfl⟩ hmgu hsupp himg hintro himgsol hfo
    exact mainCovered_constrain hnoEq hans (hmgu default) hsupp himg hintro himgsol hfo
  covNarrow := by
    rintro Θ ρ l μ xs Δ ⟨σ, hans, rfl, rfl⟩ hprem
    obtain ⟨i, hst⟩ := hprem.ht₀st
    obtain rfl : Δ = narrowSys ρ Θ := eq_narrowSys_of_forall₂ hprem.hnar
    exact mainCovered_narrow hvarsR hprem.hR hprem.hl hans
      hprem.hmgu hprem.hsupp (fun p hp q hq => (hprem.hμimg p hp q hq).1) hprem.hnorm hprem.hvfo
      hprem.ht₀vars hprem.hxsfresh (fun p hp q hq => (hprem.hμimg p hp q hq).2) hprem.hlfresh
      hprem.hμ (by rw [Subsingleton.elim (default : ι) i]; exact hst)

end StdRun

/-! ## The `Context` branch, covered

§4.4's `Context` branch is the one case the bundle cannot carry: what those two rules leave free is
settled at a **decomposition** the caller lists and a unifier read at it, so the clause would have
to quantify over data the bundle has no name for. The branch is therefore a hypothesis of
`exists_phase_of_cases_cov` and `exists_resolved_of_cases_cov`, and this is the hypothesis
discharged at the enumerators' data: `exists_context_step_covered` makes both choices their way,
and the two phase lemmas report the step through the bundle's pre-resolution half.
-/

section ContextPhase

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι] [Inhabited ι]
  [∀ τ : S.Srt, Infinite (α τ)] [Fresh S α] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And the `Context` branch is covered too** — `xContextPhase_of_data`'s twin, with the step the
enumerator makes in place of the abstract one. The assignment is trimmed as it is there
(`exists_rcOff_of_satBy`), which changes neither the solution nor the arity bound nor the measure,
and the covering is read at the system itself, the trimming touching only the recipes. -/
theorem xContextPhase_covered {R₀ : RuleList S α} {Γ : XSystem S α ι} (i₀ : ι)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hRR₀ : R = renClosureInj R₀.toRules)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh R Γ) (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XPhaseOk Γ rc) (hpre : XPrioResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc lv q.2 = ∅) :
    XContextPhase E R i₀ Γ rc lv (XStdEnum E R₀) := by
  intro hopen τ₀ X₀ x₀ hit hnn hmin hsame
  -- the assignment trimmed to where the system reads it, which the `Context` rules need
  obtain ⟨rc₀, hagree, hrc₀, hsat₀, hoff⟩ :=
    exists_rcOff_of_satBy hinv.wf hrc hsat hinv.avoids
  have hFvars : ∀ q ∈ xFactsStrat Γ, (↑(q.2.1).varFinset : Set (Sigma α)) ⊆ xPars Γ ∪ xDed Γ :=
    fun q hq => varFinset_subset_of_mem_xFactsStrat hinv.wf hq
  have hmeas : measOf R rc₀ lv Γ = measOf R rc lv Γ := measOf_congr_rc hFvars hagree
  have hinv₀ : XPhaseOk Γ rc₀ :=
    ⟨⟨hinv.wf, hinv.strat, hinv.sep, hinv.nps, hinv.vals,
      fun p hp => by rw [hagree p (mem_xRcDom_of_mem_xDed hp)]; exact hinv.levels p hp,
      fun Zs υ A B hmem => soAvoids_of_rcOff hoff fun p hpZ => Or.inr ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩⟩,
      hinv.tot, hinv.toteqn⟩
  have hempty₀ : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) → rSet Γ rc₀ lv q.2 = ∅ :=
    fun q hq => by rw [rSet_congr_rc hFvars hagree]; exact hempty q hq
  -- the trimming keeps the link: the assignment moves only where the system does not read it
  have hlink₀ : XLinkStep rc Γ rc₀ Γ :=
    xLinkStep_of_agree hagree (fun _ _ _ _ h => List.mem_map.mpr ⟨_, h, rfl⟩) fun _ hp => hp
  obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
    exists_context_step_covered i₀ hvarsR hRR₀ hsub hRvar hfresh hcst hinv.wf hinv.strat
      hpre.pre hinv.tot hinv.sigma hrc₀ hinv₀.levels hoff hsat₀ hRE hinv.sep
      (fun υ y t hit' i => normal_of_mem_solFo hsat₀ hinv.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hit' i)
      hinv.toteqn hempty₀ hpre.rules hit hnn hmin hsame
  rw [← hmeas]
  subst hRR₀
  rcases hstep with ⟨hstep₂, hlevels, havoids, harity, htr, hcov⟩ |
    ⟨hstep₁, hlevels, havoids, harity, ν₀, M₀, hbut, haway, htr, k, hcov⟩
  · obtain ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hl⟩ :=
      exists_phase_of_context₂ i₀ hinv₀ hpre hopen hstep₂ hlevels havoids harity htr hrc' hsat'
        hlink hlt hempty₀ (MCov := MainCovered₄ R₀) hcov preSweepSpec_enum
        (fun hpre' hstep' _ hcov' hrun' hres' hdisc' =>
          XStdEnum.phase (XStdEnum.start (.refl _)) hpre' hstep' hcov' hrun' hres' hdisc')
    exact ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hlink₀.trans hl⟩
  · obtain ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hl⟩ :=
      exists_phase_of_context₁ i₀ hinv₀ hpre hopen hstep₁ hlevels havoids harity hbut haway htr
        hrc' hsat' hlink hlt hempty₀
        (MCov₁ := fun k Δ' Θ' => MainCovered₁ R₀ k Δ' Θ' ∧ XCtxOwed₁ R₀.toRules k Δ' Θ')
        hcov preSweepSpec_enum
        (fun hpre' hstep' _ hcov' hrun' hres' hdisc' =>
          XStdEnum.phaseCtx₁ (XStdEnum.start (.refl _)) hpre' hstep' hcov'.1 hcov'.2 hrun' hres'
            hdisc')
    exact ⟨Λ, rc₂, lv₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hlink₀.trans hl⟩

end ContextPhase

/-! ## `prop:completude` at the enumerators' data

The re-run's conclusion: an initial system with a solution admits a **resolved** system reachable
from it by a standard derivation **the enumerators make**. Every
choice the ten rules leave free is settled the enumeration's way — the record list each of the six
rules that unify keeps is §2.2's own answer, the decomposition the two `Context` rules read is the
one `decompList` lists, and the cut their block goes at is one of `cuts` — so no renaming and no
re-derivation stands between the chapter's derivation and the search's.
-/

section Enumerable

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι] [Inhabited ι]
  [∀ τ : S.Srt, Infinite (α τ)] [Fresh S α] {E : Rules S α} {θ : Subst S α α}

/-- **`prop:completude` with the derivation enumerable**: the same statement as
`exists_resolved_of_initial_renClosureInj`, with `XStdEnum` beside `XStdStar` — the derivation is
one the enumerators produce. The `Context` branch is `xContextPhase_covered` and everything else
`xStdSpec_enum`. -/
theorem exists_resolved_enum {R₀ : RuleList S α} (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdEnum E R₀ (ofCSystemW W Γ₀) Λ ∧ XResolved E (renClosureInj R₀.toRules) Λ ∧
      RcOk rc' Λ ∧ XSatBy E (renClosureInj R₀.toRules) false rc' lv' Λ ∧
      XLinkStep (rcW W (rcOfSol Γ₀ θ)) (ofCSystemW W Γ₀) rc' Λ ∧ XPhaseOk Λ rc' := by
  obtain ⟨Λ, rc', lv', -, hstd, hres, hrc', hsat', hlink, hinvΛ⟩ :=
    exists_resolved_of_initial_renClosureInj_cov i₀ hsub hRE hER hconf
      (terminating_of_subtermProperty hsub) hRvar hW hwf hsol
      (xStdSpec_enum hvarsR)
      (fun _ _ Θ _ hinvΘ hpreΘ hrcΘ hsatΘ hemptyΘ =>
        xContextPhase_covered i₀ hvarsR rfl (subtermProperty_renClosureInj hsub)
          (conv_of_mem_renClosureInj hRE)
          (lhs_ne_var_renClosureInj hRvar)
          (xRulesFresh_renClosureInj_of_subtermProperty hsub Θ) hcst hinvΘ hpreΘ hrcΘ hsatΘ
          hemptyΘ)
  exact ⟨Λ, rc', lv', hstd, hres, hrc', hsat', hlink, hinvΛ⟩

/-- **And the leaf is one the input's own solution solves** (`def:solutions_sce`, clause (vi)
included): the solution's recipes, read at the encoded system's two names, solve the resolved leaf
the enumerators reach, on every second-order variable the encoded system introduces. This is the
form the inclusion verdict of §4.4's equivalence criterion reads completeness in. -/
theorem exists_resolved_enum_sol {R₀ : RuleList S α} (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ Λ : XSystem S α ι, XStdEnum E R₀ (ofCSystemW W Γ₀) Λ ∧
      XResolved E (renClosureInj R₀.toRules) Λ ∧
      XSol E (renClosureInj R₀.toRules) false (xSoDom (ofCSystemW W Γ₀))
        (rcW W (rcOfSol Γ₀ θ)) Λ := by
  obtain ⟨Λ, rc', lv', hstd, hres, hrc', hsat', hlink, -⟩ :=
    exists_resolved_enum i₀ hvarsR hsub hRE hER hconf hRvar hcst hW hwf hsol
  exact ⟨Λ, hstd, hres, hlink.xSol (fun _ hp => hp) (xLinked_self _ _ _) hrc' hsat'⟩

end Enumerable

/-! ## Three-rule satisfiability completeness at the enumerators' data

Mirror of the section above for satisfiability alone (`Procedure/SatComplete.lean`): `Relate` and
`Context-2` drop out, leaving only `Constrain`, `Narrowing` (`mainStepsSat`), and `Context-1`. -/

section SatEnumerable

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι] [Inhabited ι]
  [∀ τ : S.Srt, Infinite (α τ)] [Fresh S α] {E : Rules S α}

omit [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **The 3-rule reporting bundle at the enumerators' data** (`Constrain`, `Narrowing`, and
pending-set pre-resolution; no `Relate`). -/
theorem xSatSpec_enum {R₀ : RuleList S α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) :
    XSatSpec (ι := ι) E (renClosureInj R₀.toRules) PreQ PendCovered pendNext (MainCoveredSat R₀)
      XPendEnum (XStdSatEnum E R₀) where
  preSweep lv₂ := preSweepSpec_enum lv₂
  stdRefl Θ := XStdSatEnum.start (.refl Θ)
  stdTrans h h' := h.trans h'
  stdStart := XStdSatEnum.start
  stdPhase hopen hstep _ hcov hrun hres hdisc :=
    XStdSatEnum.phase (XStdSatEnum.start (.refl _)) hopen hstep hcov hrun hres hdisc
  covConstrain := by
    rintro Γ₁ Γ₂ υ w₁ w₂ μ zs hnoEq ⟨σ, hans, rfl, rfl⟩ hmgu hsupp himg hintro himgsol hfo
    exact mainCoveredSat_constrain hnoEq hans (hmgu default) hsupp himg hintro himgsol hfo
  covNarrow := by
    rintro Θ ρ l μ xs Δ ⟨σ, hans, rfl, rfl⟩ hprem
    obtain ⟨i, hst⟩ := hprem.ht₀st
    obtain rfl : Δ = narrowSys ρ Θ := eq_narrowSys_of_forall₂ hprem.hnar
    exact mainCoveredSat_narrow hvarsR hprem.hR hprem.hl hans
      hprem.hmgu hprem.hsupp (fun p hp q hq => (hprem.hμimg p hp q hq).1) hprem.hnorm hprem.hvfo
      hprem.ht₀vars hprem.hxsfresh (fun p hp q hq => (hprem.hμimg p hp q hq).2) hprem.hlfresh
      hprem.hμ (by rw [Subsingleton.elim (default : ι) i]; exact hst)

/-- **The `Context` branch for 3-rule satisfiability at the enumerators' data**: `Context-2` is
discharged as a zero-step semantic move on the unchanged system, while `Context-1` moves its block
to the end of the arity zone and runs a covered `Context-1` phase. -/
theorem xSatContextPhase_covered {R₀ : RuleList S α} {Γ : XSystem S α ι} (i₀ : ι)
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty (renClosureInj R₀.toRules))
    (hRE : ∀ p ∈ renClosureInj R₀.toRules, Conv E p.lhs p.rhs)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ),
      (⟨υ, l', r'⟩ : Rule S α) ∈ renClosureInj R₀.toRules → ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : XRulesFresh (renClosureInj R₀.toRules) Γ)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hinv : XSatOk Γ rc) (htot : XTotStratSys Γ) (hpre : XPrioResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E (renClosureInj R₀.toRules) false rc lv Γ) :
    XSatContextPhase E (renClosureInj R₀.toRules) i₀ Γ lv (XStdSatEnum E R₀) := by
  intro hopen τ₀ X₀ x₀ hit hnn hmin hsame
  obtain ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d, hC, -, hCrec, hCval, hrules, -,
    hmemC, -, -, -, hR, hproper, hmatch, hlfresh, hrvars, -, hnormpars, hholes,
    hdls, hdys, hdzs⟩ :=
    exists_context_data_canon i₀ hrc hsat hRvar hfresh hpre.rules hit hnn hmin hsame
  rcases exists_sat_context_of_data i₀ hsub (terminating_of_subtermProperty hsub) hcst hinv hpre.pre
      htot hrc hsat hRE
      (fun υ y t hit' i => normal_of_mem_solFo hsat hinv.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hit' i)
      hit hnn hf d hC hCrec hCval hrules hmemC hR hproper hmatch hlfresh hrvars hnormpars hholes
      (Q := ContextQ d) (fun h₁ h₂ h₃ h₄ => exists_unify_context_fix d h₁ h₂ h₃ h₄)
      (Cov₁ := fun Γ₁ Γ₂ Θ => ∃ (rp rp' : Subst S (Hole S α) α) (zc : Subst S α α)
        (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
        (μ : Subst S α α) (xs : List (Sigma α)), ContextQ d tv μ xs ∧
          XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d rp rp' zc tv Ys μ xs ∧
          Θ = xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (fun hQ hprem => ⟨_, _, _, _, _, _, _, hQ, hprem, rfl⟩) with
    ⟨rc', lv', hinv', hrc', hsat', hlt⟩ |
    ⟨Δ, rc', lv', -, hinvΔ, hrc', hsat', hlt, ⟨ν₀, M₀, hdata⟩, Γ₁, Γ₂, hcut, rp, rp', zc, tv, Ys,
      μ, xs, hQ, hprem, hΔ⟩
  · exact ⟨Γ, rc', lv', .refl Γ, XStdSatEnum.start (.refl Γ), hinv', htot, hpre, hrc', hsat',
      Or.inl hlt⟩
  · subst hcut hΔ
    obtain ⟨Cz, Bz, hCB, hCpar, hzone, hprem'⟩ := hprem.move hinv.wf
    subst hCB
    have hbpar : ∀ it ∈ xSubstFo μ (d.block₁ (ι := ι) Ys rp rp' r), XItem.par it = none := by
      intro it hit'
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
      rw [XItem.par_substFo]
      exact par_eq_none_of_mem_block₁ d jt hjt
    have hzpar : ∀ it ∈ xSubstFo μ Cz, XItem.par it = none := by
      intro it hit'
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
      rw [XItem.par_substFo]
      exact hCpar jt hjt
    have hold : xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ (d.block₁ Ys rp rp' r) ++ xSubstFo μ Cz ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hnew : xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ
        = xSubstFo μ Γ₁ ++ xSubstFo μ Cz ++ xSubstFo μ (d.block₁ Ys rp rp' r) ++
          (xSubstFo μ Bz ++ xRecordsFo xs μ) := by
      simp only [xSubstFo, List.map_append, List.append_assoc]
    have hperm : (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++ xRecordsFo xs μ).Perm
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) := by
      rw [hold, hnew]
      exact perm_move_block _ _ _ _
    have hpar : ∀ q, parLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) q = parLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]; exact parLevel_move_block hbpar hzpar
    have hded : ∀ q, dedLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) q = dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
          xRecordsFo xs μ) q := by
      rw [hold, hnew]; exact dedLevel_move_block hbpar hzpar
    have hmaxpar : ∀ {τ : S.Srt} (M : Term S α τ),
        maxpar (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) M =
          maxpar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++ (Cz ++ Bz)) ++
            xRecordsFo xs μ) M := by
      intro τ M; rw [hold, hnew]; exact maxpar_move_block hbpar hzpar M
    have hstep' := hprem'.toStep
    rw [List.append_assoc] at hstep'
    have hlevels' : ∀ p ∈ xDed (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ),
        maxpar (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ)
          (rc' p.1 p.2) ≤
        dedLevel (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) p := by
      intro p hp
      rw [← xDed_perm hperm] at hp
      rw [hmaxpar, hded]
      exact hinvΔ.levels p hp
    have hinvΔ' : XSatOk (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) rc' :=
      hinv.context₁ hstep' hlevels'
    have hrc'' : RcOk rc' (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++
        xRecordsFo xs μ) := fun p hp => hrc' p ((xPars_perm hperm).symm ▸ hp)
    have hsat'' : XSatBy E (renClosureInj R₀.toRules) false rc' lv'
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) := by
      rw [hold] at hsat'; rw [hnew]; exact xSatBy_move_block hbpar hsat'
    have hdata' : XSatPreData (dedLevel (Γ₁ ++ (Cz ++ Bz)) ⟨τ₀, X₀⟩) (some ⟨ν₀, M₀⟩)
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) :=
      ⟨xTotStratBut_congr_of_levels hperm hpar hded hdata.tot,
        xAwayOk_congr_of_levels hperm hpar hded hdata.away,
        fun p hp => by rw [hded]; exact hdata.arity p ((xVnps_perm hperm).symm ▸ hp)⟩
    have hcov := contextCov₁_of_prem hvarsR hdls hdys hdzs hQ hprem' hzone
    unfold ContextCov₁ at hcov
    have hcov' : MainCovered₁ R₀ (xFrameList (Γ₁ ++ Cz)).length (Γ₁ ++ (Cz ++ Bz))
        (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) ∧
        XCtxOwed₁ R₀.toRules (xFrameList (Γ₁ ++ Cz)).length (Γ₁ ++ (Cz ++ Bz))
          (xSubstFo μ (Γ₁ ++ Cz ++ d.block₁ Ys rp rp' r ++ Bz) ++ xRecordsFo xs μ) :=
      ⟨by rwa [List.append_assoc] at hcov,
        ⟨Γ₁ ++ Cz, Bz, _, _, _, d, _, _, _, _, _, _, _, (List.append_assoc _ _ _).symm, rfl, rfl,
          hzone, hprem'⟩⟩
    exact exists_satPhase_of_context₁ hinv htot hpre hopen hstep' hinvΔ' hrc'' hsat''
      (by rw [← tMulti_perm hperm]; exact hlt) hdata'
      (MCov₁ := fun k Δ' Θ' => MainCovered₁ R₀ k Δ' Θ' ∧ XCtxOwed₁ R₀.toRules k Δ' Θ')
      hcov' preSweepSpec_enum
      (fun hopen' hstep'' _ hcov'' hrun' hres' hdisc' =>
        XStdSatEnum.phaseCtx₁ (XStdSatEnum.start (.refl _)) hopen' hstep'' hcov''.1 hcov''.2
          hrun' hres' hdisc')

/-- **3-rule satisfiability completeness at the enumerators' data**: a satisfiable initial system
reaches a resolved system by `XStdSatEnum` (only `Constrain`, `Narrowing`, `Context-1`, pending-set
pre-resolution, and `Discard`). -/
theorem exists_resolved_sat_enum {R₀ : RuleList S α} (i₀ : ι) {Γ₀ : CSystem S α ι}
    {W : ∀ τ : S.Srt, α τ → α τ} {θ : Subst S α α}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hW : WFresh W Γ₀) (hwf : SysWF Γ₀) (hsol : Sol E Γ₀ θ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdSatEnum E R₀ (ofCSystemW W Γ₀) Λ ∧ XResolved E (renClosureInj R₀.toRules) Λ ∧
      RcOk rc' Λ ∧ XSatBy E (renClosureInj R₀.toRules) false rc' lv' Λ := by
  obtain ⟨Λ, rc', lv', -, hstd, hres, hrc', hsat'⟩ :=
    exists_satResolved_of_initial_renClosureInj_cov i₀ hsub hRE hER hconf
      (terminating_of_subtermProperty hsub) hRvar hW hwf hsol
      (xSatSpec_enum hvarsR)
      (fun _ _ Θ _ hinvΘ htotΘ hpreΘ hrcΘ hsatΘ =>
        xSatContextPhase_covered i₀ hvarsR (subtermProperty_renClosureInj hsub)
          (conv_of_mem_renClosureInj hRE) (lhs_ne_var_renClosureInj hRvar)
          (xRulesFresh_renClosureInj_of_subtermProperty hsub Θ) hcst hinvΘ htotΘ hpreΘ hrcΘ hsatΘ)
  exact ⟨Λ, rc', lv', hstd, hres, hrc', hsat'⟩

/-- **3-rule satisfiability completeness from any well-formed pre-resolved system with a strong
solution**: only `Constrain`, `Narrowing`, `Context-1`, pending-set pre-resolution, and `Discard`
fire. Used to justify early 3-rule pruning inside the 5-rule equivalence search. -/
theorem exists_resolved_sat_enum_of_satBy {R₀ : RuleList S α} (i₀ : ι) {Γ : XSystem S α ι}
    {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsub : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    (hok : XSysOk Γ) (hvals : XValsOk Γ) (htot : XTotStratSys Γ) (hpre : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E (renClosureInj R₀.toRules) false rc lv Γ) :
    ∃ Λ : XSystem S α ι,
      XStdSatEnum E R₀ Γ Λ ∧ XResolved E (renClosureInj R₀.toRules) Λ := by
  have hsatOk : XSatOk Γ rc :=
    ⟨hok.wf, hok.strat, hok.sep, hok.nps, hvals,
      fun _ hp => maxpar_le_dedLevel_of_xSatBy hok.wf hsat hp⟩
  obtain ⟨Λ₀, rc₀, hdisc, hres₀, hinv₀, htot₀, hrc₀, hsat₀', -, -⟩ :=
    exists_satDiscarded Γ rc hsatOk htot hpre hrc hsat
  obtain ⟨Λ, -, -, -, hstd, hresΛ, -, -⟩ :=
    exists_satResolved_of_cases_cov i₀ (subtermProperty_renClosureInj hsub)
      (conv_of_mem_renClosureInj hRE) (fun p hp => conv_renClosureInj_iff.mpr (hER p hp))
      (confluent_renClosureInj_iff.mpr hconf)
      (terminating_renClosureInj_iff.mpr (terminating_of_subtermProperty hsub))
      (lhs_ne_var_renClosureInj hRvar)
      (fun Θ _ => xRulesFresh_renClosureInj_of_subtermProperty hsub Θ)
      hinv₀ htot₀ hres₀ hrc₀ hsat₀' (xSatSpec_enum hvarsR)
      (fun _ _ Θ _ hinvΘ htotΘ hpreΘ hrcΘ hsatΘ =>
        xSatContextPhase_covered i₀ hvarsR (subtermProperty_renClosureInj hsub)
          (conv_of_mem_renClosureInj hRE) (lhs_ne_var_renClosureInj hRvar)
          (xRulesFresh_renClosureInj_of_subtermProperty hsub Θ) hcst hinvΘ htotΘ hpreΘ hrcΘ hsatΘ)
  exact ⟨Λ, (xSatSpec_enum hvarsR).stdTrans ((xSatSpec_enum hvarsR).stdStart hdisc) hstd, hresΛ⟩

end SatEnumerable

end Compute
