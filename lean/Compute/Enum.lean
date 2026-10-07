import Compute.Complete
import Procedure.Progress

/-!
# The construction, making the enumerators' choices

`Compute/Complete.lean` proves the ten coverings and reduces the search's completeness to one
statement: that a standard derivation to a resolved system can be replaced by one **the enumerators
make** (`XStdEnum`). That is not a consequence of the coverings, because three of the things a rule
leaves free are fixed by an enumerator and no renaming relates two of its readings (finding 140):

* the **record list** every rule that unifies keeps — the thesis writes `supp(σ)σ`, a set;
* the **order** a decomposition lists each group of holes in, for the two `Context` rules;
* the **cut** a `Context` block goes at, which the thesis' `k ∈ {0,…,k₀}` leaves open.

All three are choices the *construction* is free to make, since §4.4's lemmas read them at an
arbitrary datum. So the obligation is discharged by re-running §4.4 at the enumerators' data, and
this file is that re-run, one rule at a time. Nothing here is a new fact about the world: each
lemma is the chapter's own case with its free choice instantiated.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Constrain

The first case, and the easiest, the rule's only free choice being the record list. §2.2's algorithm
answers with a unifier of its own (`exists_unify_of_isubst_eq`), the case reads at it
(`exists_constrain_of_unifier`), and the covering is then an equality rather than a renaming
(`mainCovered_constrain`).

The fuel is a bound: `unify_mono` makes the answer the same from any larger supply, so the covering
holds at every fuel above the one §2.2's termination gives.
-/

section Constrain

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Subsingleton ι] [Fresh S α]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The second case of the progression lemma, at the record list the enumerator makes.** Exactly
`exists_constrain_of_not_resolved`'s conclusion, with the unifier §2.2's algorithm computes in place
of the abstract one — and so with the step's covering, from some fuel on. -/
theorem exists_constrain_covered_of_not_resolved {R₀ : RuleList S α} {Γ : XSystem S α ι}
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hwf : XSysWF Γ)
    (hrc : RcOk rc Γ) (hstrat : XTotStratSys Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ) (i₀ : ι)
    (hsat : XSatBy E R false rc lv Γ) (hpre : XPreResolved Γ) (hres : ¬ XResolved E R Γ)
    (hnorm : tMulti R lv Γ = 0) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ) (μ : Subst S α α)
      (xs : List (Sigma α)) (N : Nat), Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧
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
      ∀ fuel, N ≤ fuel → MainCovered fuel R₀ Γ
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  classical
  obtain ⟨Γ₁, Γ₂, τ, u, v, rfl, hnu, heq⟩ :=
    exists_eq_isubst_of_not_resolved hER hconf hsat hpre hres hnorm
  -- the unifier the enumerator computes, and the fuel from which it computes it
  obtain ⟨N, σ, hans, hunif, hsupp, hxs, hnd, himg, hvars, hlv, hmgu⟩ :=
    exists_unify_of_isubst_eq heq
  obtain ⟨hfo, hfresh, hμimg, hstep, hrc', hsat', hlt, hle⟩ :=
    exists_constrain_of_unifier hwf hrc hstrat hsep i₀ hsat hnu hunif hsupp hxs hnd himg hvars
      hlv hmgu
  refine ⟨Γ₁, Γ₂, τ, u, v, Assoc.toSubst σ, Assoc.dom σ, N, rfl, hunif, hfo, hsupp, hxs, hnd,
    hfresh, hμimg, hvars, hmgu, hstep, hrc', hsat', hlt, hle, fun fuel hfuel => ?_⟩
  exact mainCovered_constrain (hans fuel hfuel) (unify_spec (hans fuel hfuel)).1 hsupp himg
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
abstract one — and so with the step's covering, from some fuel on. -/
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
    ∃ (N : Nat) (Γ' : XSystem S α ι) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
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
        ∀ fuel, N ≤ fuel → MainCovered fuel R₀ Γ Γ' := by
  classical
  have hst : (⟨S.resSort f, Term.app f rfl ws⟩ : STerm S α) ∈ xSt Γ i₀ :=
    Set.mem_biUnion (List.mem_flatMap.mpr ⟨it, hit, hq⟩) hoccur
  obtain ⟨l, r, lv₀, hR, hlfresh, hrvarsS, hoff, hmatch⟩ :=
    exists_fresh_match i₀ hfresh hst hargs hred
  -- the unifier the enumerator computes, and the fuel from which it computes it
  have heqv : Val.isubst lv₀ (fun _ => Term.app f rfl ws : Val S α ι (S.resSort f))
      = Val.isubst lv₀ (fun _ => l) := funext fun i => hmatch i
  obtain ⟨N, σ, hans, -, hsupp, hxsv, hnd, himg, hvarsv, -, hmguv⟩ :=
    exists_unify_of_isubst_eq heqv
  have hV : ∀ p : Sigma α,
      p ∈ Val.vars (fun _ => Term.app f rfl ws : Val S α ι (S.resSort f))
          ∪ Val.vars (fun _ => l : Val S α ι (S.resSort f)) →
        p ∈ (Term.app f rfl ws).varFinset ∪ l.varFinset := by
    intro p hp
    rw [vars_eq_varFinset _ i₀, vars_eq_varFinset _ i₀] at hp
    exact Finset.mem_union.mpr hp
  obtain ⟨Γ'', Γ', lv', hnar, hΓ', hμfo, hnormN, hvfo, hxsfresh, himgsol, hstep, hrc', hsat',
      hlt, htr⟩ :=
    exists_narrowing_of_unifier (ρ := ⟨f, ws, r⟩) i₀ hsub hRE hRvar hwf hstrat htot hres hrc hnps
      hlevel hsat hsep hit hq hoccur hargs hred hR hlfresh hrvarsS hoff hmatch hsupp
      (fun p hp => hV p (hxsv p hp)) hnd himg (fun p hp q hqq => hV q (hvarsv p hp q hqq))
      (hmguv i₀)
  -- the replacement is the computed one, so the covering reads at the step itself
  obtain rfl : Γ'' = narrowSys (⟨f, ws, r⟩ : ElemRepl S α) Γ := eq_narrowSys_of_forall₂ hnar
  refine ⟨N, Γ', lv', hstep, hrc', hsat', hlt, htr, fun fuel hfuel => ?_⟩
  subst hΓ'
  exact mainCovered_narrow hvarsR (hRsub _ hR) (hRvar _ l r hR) (hans fuel hfuel)
    (unify_spec (hans fuel hfuel)).1 hsupp himg hnormN hvfo
    (fun p hp => mem_xPhiVars_of_mem_varFinset_xSt hst hp) hxsfresh himgsol hlfresh hμfo
    (by rw [Subsingleton.elim (default : ι) i₀]; exact hst)

end Narrow

end Compute
