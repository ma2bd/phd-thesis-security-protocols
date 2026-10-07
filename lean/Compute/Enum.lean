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

end Compute
