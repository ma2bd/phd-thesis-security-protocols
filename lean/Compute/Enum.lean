import Compute.Complete
import Procedure.Progress

/-!
# The construction, making the enumerators' choices

`Compute/Complete.lean` proves the ten coverings and reduces the search's completeness to one
statement: that a standard derivation to a resolved system can be replaced by one **the enumerators
make** (`XStdEnum`). That is not a consequence of the coverings, because two of the things a rule
leaves free are fixed by an enumerator and no renaming relates two of its readings (finding 140):

* the **record list** every rule that unifies keeps — the thesis writes `supp(σ)σ`, a set;
* the **order** a decomposition lists each group of holes in, for the two `Context` rules.

Both are choices the *construction* is free to make, since §4.4's lemmas read them at an arbitrary
datum. So the obligation is discharged by re-running §4.4 at the enumerators' data, and this file is
that re-run, one rule at a time. Nothing here is a new fact about the world: each lemma is the
chapter's own case with its free choice instantiated.

A third stood with them, the **cut** a `Context` block goes at, and it is gone the other way round:
it was not slack at all, and the enumerators now range over the cuts (finding 141). Finding 142 is
the same kind of correction at the *orientation* of the `Context` rules' problem.

**Where the re-run stands.** `Constrain`'s case and `Narrowing`'s are done
(`exists_constrain_covered_of_not_resolved`, `exists_narrowing_covered_of_redex`); `Relate`'s needs
nothing, inventing no list (`mainCovered_relate_of_xRule`). For the two `Context` rules both choices
are discharged — the unifier by `exists_unify_context_fix` and the decomposition by
`exists_context_data_canon` — and what is left is signature work rather than mathematics:
`exists_context_step` chooses its decomposition at the top and its unifier in the middle, so it has
to be split at both and made to expose the datum its covering is read at.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Relate

Nothing to re-run: the rule invents one name for the constraint it adds and records no list, so the
construction's step is already one the enumerator makes, up to the transposition of the two names
and at every fuel. `XRule` is by definition the membership the covering reads.
-/

section Relate

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fintype ι] [Inhabited ι] [Fresh S α]

/-- **`Relate`'s case is covered as it stands.** -/
theorem mainCovered_relate_of_xRule {fuel : Nat} {R₀ : RuleList S α} {Γ : XSystem S α ι}
    {υ : S.Srt} {X₀ : α υ} {M₀ : Term S α υ} {t₀ : Val S α ι υ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    MainCovered fuel R₀ Γ
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) :=
  mainCovered_relate hrule hX₀

end Relate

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
    hmemC, hCspub, hCsred, hR, hproper, hmatch, hlfresh, hrvars, hls, hnormpars, hholes⟩ :=
    exists_context_data i₀ hrc hsat hRvar hfresh hrulesnv hit hnn hmin hsame
  refine ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d.canon, hC, hCfresh, hCrec, hCval, hrules, hnormvv,
    hmemC, hCspub, hCsred, hR, d.canon_proper hproper, hmatch, hlfresh, hrvars,
    fun q hq => hls q (d.mem_canon_ls_iff.mp hq),
    fun q hq => hnormpars q (d.mem_canon_pars_iff.mp hq), fun q hq => ?_, rfl, rfl, rfl⟩
  obtain ⟨c, h₁, h₂, h₃, h₄, h₅⟩ := hholes q hq
  exact ⟨c, h₁, h₂, h₃, h₄, fun hc => h₅ (d.mem_canon_ls_iff.mp hc)⟩

end ContextDecomp

end Compute
