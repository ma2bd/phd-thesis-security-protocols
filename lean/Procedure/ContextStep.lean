import Procedure.Context
import Procedure.FreeVars
import Procedure.LinkStep

/-!
# §4.4.3's case 3(b): the `Context` rules, guessed from the system

`lem:comp_prio`'s third case picks a term of the system whose instance still reduces and is minimal
for the subterm order, and when that term is a *variable a constraint asks for* the rule that fires
is one of the two `Context` rules. This file is that case, end to end: from the constraint and the
minimality it was chosen with, a main step, a pair satisfying the system it produces, and a measure
that drops.

The chain runs like this. The constraint's derivation is read as a public context over the rules it
uses and the redex is cut out of it (`exists_context_data`); the rules the context stands over are
legal at the constraint's own position (`xRecipeOpen_of_pub_ctx`); the hole data is assembled with
the fresh second-order variables (`exists_hole_data`), each carrying the public sub-context Lemma
4.6 left at its hole; the assignment is extended at the rewrite rule's own variables by the matcher
(`exists_lv_match`) and at the hole by the redex's value; the unifier of the matched subterms with
the matched rules' values is taken (`exists_unifier_context`); the fresh variables get the holes'
own contexts for recipes (`exists_rc_fam`); the premise structure is built (`exists_ctxHole`); the
pair the step moves to is built (`exists_xSatBy_context`); the block's own two conditions are
checked (`xItemOk_ded_hole`, `xItemOk_norm_hole`) and glued to the old items' (`xSatBy_block₁`/`₂`);
and the thesis' two lemmas (`comp_context₁`, `comp_context₂`) close it.

Both `Context` rules are here, dispatched on `decomp_rule_cases`: the reduct is a public context
over the decomposition's holes — and then no rule is learnt — or it sits strictly inside one of
them, and the step adds the rule that derives it.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Move

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **A `Context-2` step can be taken at the end of its arity zone**: its block goes after every
constraint of the same arity the system already has, so that `Coalesce` — which keeps the constraint
that comes first — prefers the system's own. The step's premises either speak of the system it
starts from, which the move does not change, or of the prefix standing before the block, where they
are monotone; and the two systems differ by a `pub`-free block's position, which moves no level
(`xLevelsOk_move_block`) and no solution (`xSatBy_move_block`). -/
theorem XContext₂Step.move {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ) (h : XContext₂Step R Γ Δ) :
    ∃ Δ' A C Δ₀ B : XSystem S α ι, XContext₂Step R Γ Δ' ∧
      Δ = A ++ Δ₀ ++ C ++ B ∧ Δ' = A ++ C ++ Δ₀ ++ B ∧
      (∀ it ∈ Δ₀, XItem.par it = none) ∧ (∀ it ∈ C, XItem.par it = none) ∧
      ∀ p ∈ xDed B, nPars (A ++ C) < dedLevel Δ' p := by
  cases h with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs hunif hμ
      hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    obtain ⟨C, B, hCB, hCpar, hnp, hzone⟩ := exists_zone_end (Γ₁ := Γ₁) (Γ₂ := Γ₂) hwf
    subst hCB
    -- the source is the same list, read with the split pushed right
    have hsrc : Γ₁ ++ (C ++ B) = Γ₁ ++ C ++ B := by simp
    rw [hsrc] at hrules hYnew hxsfresh hμimg hqfo hqfresh hμfix ⊢
    have hmvperm : (Γ₁ ++ d.block₂ Ys rcp ctx' ++ (C ++ B)).Perm
        (Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B) := by
      have h1 : Γ₁ ++ d.block₂ Ys rcp ctx' ++ (C ++ B)
          = Γ₁ ++ (d.block₂ Ys rcp ctx' ++ C ++ B) := by simp
      have h2 : Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B
          = Γ₁ ++ (C ++ d.block₂ Ys rcp ctx' ++ B) := by simp
      rw [h1, h2]
      exact (((List.perm_append_comm (l₁ := d.block₂ Ys rcp ctx') (l₂ := C)).append_right
        B)).append_left Γ₁
    refine ⟨xSubstFo μ (Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B) ++ xRecordsFo xs μ,
      xSubstFo μ Γ₁, xSubstFo μ C, xSubstFo μ (d.block₂ Ys rcp ctx'),
      xSubstFo μ B ++ xRecordsFo xs μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact XContext₂Step.mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys
        hrules hfresh hunif
        (by
          intro p hp
          exact hμ p (by rw [xSolved_perm hmvperm]; exact hp))
        hsupp hxs
        (fun q hq => RecipeIn.mono (by
          intro p hp
          rw [xPars_append, xDed_append]
          rcases hp with hp | hp
          exacts [Or.inl (Or.inl hp), Or.inr (Or.inl hp)]) (hleg q hq))
        (fun q hq => by
          refine (hcovls q hq).trans ?_
          rw [xCovered_append]
          exact Set.subset_union_left)
        hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix
    · simp only [xSubstFo, List.map_append, List.append_assoc]
    · simp only [xSubstFo, List.map_append, List.append_assoc]
    · intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact par_eq_none_of_mem_block₂ d jt hjt
    · intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact hCpar jt hjt
    · -- the block's own constraints are fresh, so the zone bound transports through it
      intro p hp
      have hpB : p ∈ xDed B := by
        rw [xDed_append, xDed_substFo] at hp
        rcases hp with hp | hp
        · exact hp
        · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hp
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
          exact absurd hje (by simp [XItem.dedVar])
      have hpvars : p ∈ xVars (Γ₁ ++ C ++ B) :=
        mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (by
          rw [xDed_append]
          exact Or.inr hpB)))
      have hblock : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx',
          XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
        intro jt hjt
        refine ⟨par_eq_none_of_mem_block₂ d jt hjt, fun hc => ?_⟩
        obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hc
        exact hYnew q (List.mem_append_left _ hq) (Or.inl (Or.inl hpvars))
      have hlev : dedLevel (xSubstFo μ (Γ₁ ++ C ++ d.block₂ Ys rcp ctx' ++ B)
          ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ C ++ B) p := by
        rw [dedLevel_substFo_records, dedLevel_insert_block hblock (Γ₁ ++ C) B]
      rw [hlev, nPars_append, nPars_substFo, nPars_substFo, ← nPars_append]
      exact hzone p hpB

/-- **And so can a `Context-1` step**, by the same reading: the rule it adds is part of the block,
and the block declares no parameter either way. -/
theorem XContext₁Step.move {Γ Δ : XSystem S α ι} (hwf : XSysWF Γ) (h : XContext₁Step R Γ Δ) :
    ∃ Δ' A C Δ₀ B : XSystem S α ι, XContext₁Step R Γ Δ' ∧
      Δ = A ++ Δ₀ ++ C ++ B ∧ Δ' = A ++ C ++ Δ₀ ++ B ∧
      (∀ it ∈ Δ₀, XItem.par it = none) ∧ (∀ it ∈ C, XItem.par it = none) ∧
      ∀ p ∈ xDed B, nPars (A ++ C) < dedLevel Δ' p := by
  cases h with
  | @mk Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    obtain ⟨C, B, hCB, hCpar, hnp, hzone⟩ := exists_zone_end (Γ₁ := Γ₁) (Γ₂ := Γ₂) hwf
    subst hCB
    -- the source is the same list, read with the split pushed right
    have hsrc : Γ₁ ++ (C ++ B) = Γ₁ ++ C ++ B := by simp
    rw [hsrc] at hrules hYnew hxsfresh hμimg hqfo hqfresh hμfix ⊢
    have hmvperm : (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ (C ++ B)).Perm
        (Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B) := by
      have h1 : Γ₁ ++ d.block₁ Ys rcp rcp' r ++ (C ++ B)
          = Γ₁ ++ (d.block₁ Ys rcp rcp' r ++ C ++ B) := by simp
      have h2 : Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B
          = Γ₁ ++ (C ++ d.block₁ Ys rcp rcp' r ++ B) := by simp
      rw [h1, h2]
      exact (((List.perm_append_comm (l₁ := d.block₁ Ys rcp rcp' r) (l₂ := C)).append_right
        B)).append_left Γ₁
    refine ⟨xSubstFo μ (Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B) ++ xRecordsFo xs μ,
      xSubstFo μ Γ₁, xSubstFo μ C, xSubstFo μ (d.block₁ Ys rcp rcp' r),
      xSubstFo μ B ++ xRecordsFo xs μ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact XContext₁Step.mk hR d hproper hr rcp rcp' zc Ys
        hrules hfresh hsame hzpub hzc hzfix hunif
        (by
          intro p hp
          exact hμ p (by rw [xSolved_perm hmvperm]; exact hp))
        hsupp hxs
        (fun q hq => RecipeIn.mono (by
          intro p hp
          rw [xPars_append, xDed_append]
          rcases hp with hp | hp
          exacts [Or.inl (Or.inl hp), Or.inr (Or.inl hp)]) (hleg q hq))
        (fun q hq => by
          refine (hcovls q hq).trans ?_
          rw [xCovered_append]
          exact Set.subset_union_left)
        hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix
    · simp only [xSubstFo, List.map_append, List.append_assoc]
    · simp only [xSubstFo, List.map_append, List.append_assoc]
    · intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact par_eq_none_of_mem_block₁ d jt hjt
    · intro it hit
      obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
      rw [XItem.par_substFo]
      exact hCpar jt hjt
    · -- the block's own constraints are fresh, so the zone bound transports through it
      intro p hp
      have hpB : p ∈ xDed B := by
        rw [xDed_append, xDed_substFo] at hp
        rcases hp with hp | hp
        · exact hp
        · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hp
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hjt
          exact absurd hje (by simp [XItem.dedVar])
      have hpvars : p ∈ xVars (Γ₁ ++ C ++ B) :=
        mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ (by
          rw [xDed_append]
          exact Or.inr hpB)))
      have hblock : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r,
          XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
        intro jt hjt
        refine ⟨par_eq_none_of_mem_block₁ d jt hjt, fun hc => ?_⟩
        obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hc
        exact hYnew q (List.mem_append_left _ hq) (Or.inl (Or.inl hpvars))
      have hlev : dedLevel (xSubstFo μ (Γ₁ ++ C ++ d.block₁ Ys rcp rcp' r ++ B)
          ++ xRecordsFo xs μ) p = dedLevel (Γ₁ ++ C ++ B) p := by
        rw [dedLevel_substFo_records, dedLevel_insert_block hblock (Γ₁ ++ C) B]
      rw [hlev, nPars_append, nPars_substFo, nPars_substFo, ← nPars_append]
      exact hzone p hpB

end Move

section Link

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A public context over rules of a totally stratified frame derives its value from the frame's
own facts**, read syntactically: the facts `Φ^S` reads are the rules themselves. -/
theorem xDed_pub_ctx_of_xRules_strat {Γ : XSystem S α ι} (htot : XTotStratSys Γ)
    {ρ : Subst S α α} {vs : ∀ τ : S.Srt, α τ → Val S α ι τ} :
    ∀ {τ : S.Srt} {D : Term S α τ}, PubTerm D →
      (∀ p ∈ D.varFinset, XRule Γ (ρ p.1 p.2) (vs p.1 p.2)) →
      XDed (xFactsStrat Γ) (D.subst ρ) (dsubst vs D)
  | _, .var x, _, hrules => by
    rw [Term.subst_var, dsubst_var]
    exact .fact (mem_xFactsStrat_of_totStratSys htot (hrules ⟨_, x⟩ (by simp))
      (by simp [XItem.fact]))
  | _, .app f hf Ds, hD, hrules => by
    have hval : dsubst vs (Term.app f hf Ds)
        = fun j => Term.app f hf fun i => dsubst vs (Ds i) j := rfl
    rw [Term.subst_app, hval]
    exact .app hf (hD f (Occurs.head hf Ds)) _ _ fun i =>
      xDed_pub_ctx_of_xRules_strat htot (fun g hg => hD g (Occurs.arg Ds i hg)) fun p hp =>
        hrules p (by
          rw [Term.varFinset_app, Finset.mem_biUnion]
          exact ⟨i, Finset.mem_univ i, hp⟩)

/-- **A free variable of an equation is a parameter or a constrained variable**: an equation's
free recipes are legal where it stands, and what it binds is its own. -/
theorem mem_pars_or_ded_of_mem_eqn {Γ : XSystem S α ι} (hwf : XSysWF Γ) {Zs : List (Sigma α)}
    {υ : S.Srt} {A B : Term S α υ} (hit : (XItem.eqn Zs A B : XItem S α ι) ∈ Γ) {p : Sigma α}
    (hp : p ∈ A.varFinset ∪ B.varFinset) (hZ : p ∉ Zs) : p ∈ xPars Γ ∨ p ∈ xDed Γ := by
  obtain ⟨Θ, Θ', hdec⟩ := List.append_of_mem hit
  obtain ⟨-, -, hr⟩ := hwf.at_pos hdec
  have hmem : p ∈ xPars Θ ∪ xDed Θ ∪ {q : Sigma α | q ∈ Zs} := by
    rcases Finset.mem_union.mp hp with h | h
    · exact hr.1.2 (Finset.mem_coe.mpr h)
    · exact hr.2.2 (Finset.mem_coe.mpr h)
  rcases hmem with hmem | hmem
  · rcases hmem with hmem | hmem
    · exact Or.inl (by rw [hdec, xPars_append]; exact Or.inl hmem)
    · exact Or.inr (by rw [hdec, xDed_append]; exact Or.inl hmem)
  · exact absurd hmem hZ

/-- **An identification by equations below a hole survives the replacement at the hole.** The
recipes the replacement moves contain the replaced one, so by the arity bound their constraints'
arities are at least its `maxpar`; an equation whose sides are bounded by that `maxpar` mentions, by
total stratification (Proposition 4.29), only variables of strictly smaller arity, none of which
moved; its binders are their own recipes under both assignments. So the equations of the family
read the same under both, and whatever they identified they still identify in any system carrying
them. This is the thesis' inequality `eq:sigma_tot_strat` in `lem:comp_context`, put to the use the
link needs. -/
theorem xEqv_of_unmoved {Γ Δ Ψ₀ : XSystem S α ι} {rc₁ rc₂ : Subst S α α} {υ₀ : S.Srt}
    {M₀ : Term S α υ₀} (hwf : XSysWF Γ) (htoteqn : XTotStratEqns Γ) (hrc₁ : RcOk rc₁ Γ)
    (hrc₂ : RcOk rc₂ Γ) (hlevel₁ : ∀ p ∈ xDed Γ, maxpar Γ (rc₁ p.1 p.2) ≤ dedLevel Γ p)
    (hΨ₀ : Ψ₀ ⊆ Γ) (hbound : maxparEqns Γ (xSubstSo rc₁ Ψ₀) ≤ maxpar Γ M₀)
    (hsame : ∀ p : Sigma α, (∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γ) →
      (⟨υ₀, M₀⟩ : STerm S α) ∉ (rc₁ p.1 p.2).subterms → rc₂ p.1 p.2 = rc₁ p.1 p.2)
    (hnosol : ∀ p ∈ xPars Γ ∪ xDed Γ, ∀ M : Term S α p.1, XItem.solSo p.2 M ∉ Γ)
    (hbind : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → ∀ p ∈ Zs, rc₂ p.1 p.2 = rc₁ p.1 p.2)
    (hsub : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → (XItem.eqn Zs A B : XItem S α ι) ∈ Δ)
    {τ : S.Srt} {M N : Term S α τ} (h : XEqv (xSubstSo rc₁ Ψ₀) M N) :
    XEqv (xSubstSo rc₂ Δ) M N := by
  refine xEqv_mono_of_agree (fun Zs υ A B hmem => hsub Zs υ A B (hΨ₀ hmem))
    (fun Zs υ A B hmem p hp => ?_) h
  have hmemΓ := hΨ₀ hmem
  by_cases hpZ : p ∈ Zs
  · exact hbind Zs υ A B hmemΓ p hpZ
  rcases mem_pars_or_ded_of_mem_eqn hwf hmemΓ hp hpZ with hpar | hded
  · rw [hrc₁ p hpar, hrc₂ p hpar]
  refine hsame p (hnosol p (Or.inr hded)) fun hc => ?_
  have h1 : maxpar Γ M₀ ≤ maxpar Γ (rc₁ p.1 p.2) :=
    maxpar_le_of_mem_subterms (q := ⟨υ₀, M₀⟩) hc
  have h2 := hlevel₁ p hded
  have h3 : dedLevel Γ p < max (maxpar Γ A) (maxpar Γ B) :=
    (htoteqn _ hmemΓ : XTotStratEqn Γ Zs A B) p hp hpZ
  have h4 : max (maxpar Γ A) (maxpar Γ B)
      ≤ max (maxpar Γ (A.subst rc₁)) (maxpar Γ (B.subst rc₁)) :=
    max_le_max (maxpar_le_maxpar_subst hrc₁ A) (maxpar_le_maxpar_subst hrc₁ B)
  have h5 : max (maxpar Γ (A.subst rc₁)) (maxpar Γ (B.subst rc₁))
      ≤ maxparEqns Γ (xSubstSo rc₁ Ψ₀) :=
    le_maxparEqns_of_mem (Γ := Γ) (Δ := xSubstSo rc₁ Ψ₀)
      (it := XItem.substSo rc₁ (XItem.eqn Zs A B)) (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  exact absurd (lt_of_le_of_lt (le_trans h1 h2)
    (lt_of_lt_of_le h3 (le_trans h4 (le_trans h5 hbound)))) (lt_irrefl _)

end Link

section LinkOff

variable [DecidableEq (Sigma α)]

/-- **The link at a `Context` step, from what its two halves hand over**: the assignment extended at
the fresh variables agrees with the old one on the system, the moved assignment is identified with
it by the new system's equations (`exists_xSatBy_context`), and both the old assignment and the new
one keep clear of the equations' binders. -/
theorem xLinkStep_context_of_rc {Γ₁ Γ₂ B : XSystem S α ι} {μ : Subst S α α}
    {xs : List (Sigma α)} {rc rc₁ rc₂ : Subst S α α}
    (hrc₁Γ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), rc₁ p.1 p.2 = rc p.1 p.2)
    (hrclink : ∀ p : Sigma α,
      XEqv (xSubstSo rc₂ (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ))
        (rc₁ p.1 p.2) (rc₂ p.1 p.2))
    (hoff : XRcOff (Γ₁ ++ Γ₂) rc)
    (hoffΔ : ∀ p : Sigma α,
      (∃ Zs ∈ xBinders (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ), p ∈ Zs) →
      rc₂ p.1 p.2 = Term.var p.2 ∧ ∀ q : Sigma α, q ≠ p → p ∉ (rc₂ q.1 q.2).varFinset) :
    XLinkStep rc (Γ₁ ++ Γ₂) rc₂ (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ) := by
  refine xLinkStep_context
    (fun p hp => by rw [← hrc₁Γ p (mem_xVars_of_mem_xRcDom hp)]; exact hrclink p)
    (fun Zs υ A B hmem => soAvoids_of_rcOff hoff fun p hpZ => Or.inr ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩)
    (fun Zs υ A B hmem => soAvoids_of_rcOff hoffΔ fun p hpZ => ⟨Zs, ⟨υ, A, B,
      List.mem_append_left _ (List.mem_map.mpr ⟨XItem.eqn Zs A B, ?_, rfl⟩)⟩, hpZ⟩)
  rcases List.mem_append.mp hmem with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_right _ h

end LinkOff

section Assemble

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **`lem:comp_prio`'s third case, at the data §4.4's own lemma hands over.** Everything
`exists_context_step` does once the public context the constraint's derivation is, the redex inside
it and the decomposition of the matched rule along it are in hand (`exists_context_data`).

Splitting the case here leaves the **decomposition** to the caller, which is what the search's
completeness needs: the order a decomposition lists each group of holes in is slack the rules leave
open and an enumerator fixes, and every clause below reads the three lists by membership. -/
theorem exists_context_step_of_data {Γ : XSystem S α ι} (i₀ : ι)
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
    {τ₀ : S.Srt} {X₀ x₀ : α τ₀} (hit : XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ)
    (hnn : ¬ Normal R (lv τ₀ x₀ i₀))
    {C : Term S α τ₀} {rcp : Subst S α α} {vv : ∀ υ : S.Srt, α υ → Val S α ι υ}
    {υ₁ : S.Srt} {f : S.Op} (hf : S.resSort f = υ₁)
    {Cs : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    {l r : Term S α υ₁} {σ : Subst S α α} (d : Decomp l)
    (hC : PubTerm C) (hCfresh : ∀ p ∈ C.varFinset, p ∉ xVars Γ)
    (hCrec : (C.subst rcp).subst rc = rc τ₀ X₀) (hCval : Val.isubst lv (dsubst vv C) = lv τ₀ x₀)
    (hrules : ∀ p ∈ C.varFinset, XRule Γ (rcp p.1 p.2) (vv p.1 p.2))
    (hmemC : (⟨υ₁, Term.app f hf Cs⟩ : (ν : S.Srt) × Term S α ν) ∈ C.subterms)
    (hCspub : PubTerm (Term.app f hf Cs))
    (hCsred : ¬ Normal R ((Term.app f hf Cs).subst fun υ y => Val.isubst lv (vv υ y) i₀))
    (hCsargs : ∀ i, Normal R ((Cs i).subst fun υ y => Val.isubst lv (vv υ y) i₀))
    (hR : (⟨υ₁, l, r⟩ : Rule S α) ∈ R) (hproper : d.Proper)
    (hmatch : l.subst σ = (Term.app f hf Cs).subst (fun υ y => Val.isubst lv (vv υ y) i₀))
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (hrvars : ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hls : ∀ q ∈ d.ls, ∃ w : α q.1, (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f hf Cs).varFinset ∧
      Val.isubst lv (vv q.1 w) i₀ = (q.2).subst σ)
    (hnormpars : ∀ q ∈ d.pars, Normal R ((q.2).subst σ))
    (hholes : ∀ q : Sigma (Hole S α), HoleIn q d.ctx →
      ∃ c : Term S α q.1, PubTerm c ∧
        ↑c.varFinset ⊆ (↑(Term.app f hf Cs).varFinset : Set (Sigma α)) ∧
        (⟨q.1, c⟩ : (υ : S.Srt) × Term S α υ) ∈ (Term.app f hf Cs).subterms ∧
        c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
        (q ∈ d.ls → ∃ w : α q.1, c = Term.var w))
    (Q : (∀ τ : S.Srt, Term S α τ → Val S α ι τ) → Subst S α α → List (Sigma α) → Prop)
    (hunifier : ∀ {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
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
    (hcov₂ : ∀ {Γ₁' Γ₂' : XSystem S α ι} {ctx₀ : Term S (Hole S α) υ₁}
      {rcp₀ : Subst S (Hole S α) α} {tv' : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {Ys' : (q : Sigma (Hole S α)) → α q.1} {μ' : Subst S α α} {xs' : List (Sigma α)},
      Q tv' μ' xs' → XContext₂Prem R Γ₁' Γ₂' (r := r) d ctx₀ rcp₀ tv' Ys' μ' xs' →
      Cov₂ Γ₁' Γ₂' (xSubstFo μ' (Γ₁' ++ d.block₂ Ys' rcp₀ ctx₀ ++ Γ₂') ++ xRecordsFo xs' μ'))
    (hcov₁ : ∀ {Γ₁' Γ₂' : XSystem S α ι} {rcp₀ rcp₁ : Subst S (Hole S α) α} {zc₀ : Subst S α α}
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
  classical
  -- the designated constraint's position in the list
  obtain ⟨Γ₁, Γ₂, hsplit⟩ := List.append_of_mem hit
  subst hsplit
  -- the constraint's derivation read as a public context, and Lemma 4.6's cut along it
  subst hf
  -- the rules the context stands over are legal and covered at the insertion point
  have hlegvv : ∀ p ∈ C.varFinset,
      XRecipeOpen Γ₁ (rcp p.1 p.2) ∧ Val.vars (vv p.1 p.2) ⊆ xCovered Γ₁ :=
    fun p hp => xRecipeOpen_of_pub_ctx hwf hstrat htot hrc hsat hCrec hrules hp
  have hvarsC : ∀ p ∈ (Term.app f rfl Cs).varFinset, p ∈ C.varFinset :=
    fun p hp => Term.varFinset_subset_of_mem_subterms hmemC hp
  -- the public context each hole's matched value is computed by
  have htotholes : ∀ q : Sigma (Hole S α), ∃ c : Term S α q.1,
      HoleIn q d.ctx → PubTerm c ∧
        (↑c.varFinset : Set (Sigma α)) ⊆ ↑(Term.app f rfl Cs).varFinset ∧
        (⟨q.1, c⟩ : (ν : S.Srt) × Term S α ν) ∈ (Term.app f rfl Cs).subterms ∧
        c.subst (fun υ y => Val.isubst lv (vv υ y) i₀) = (q.2).subst σ ∧
        (q ∈ d.ls → ∃ w : α q.1, c = Term.var w) := by
    intro q
    by_cases hq : HoleIn q d.ctx
    · obtain ⟨c, h1, h2, h3, h4, h5⟩ := hholes q hq
      exact ⟨c, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨Term.var (Classical.arbitrary (α q.1)), fun hc => absurd hc hq⟩
  choose cf hcf using htotholes
  -- and it is a *proper* sub-context of the redex's, so the recipe it carries is smaller
  have hcfproper : ∀ q ∈ d.pars, IsProperSubterm (cf q) (Term.app f rfl Cs) := by
    intro q hq
    exact isProperSubterm_of_hole_ctx d hproper hmatch hq
      (hcf q (d.holeIn_of_mem_pars hq)).2.2.1 (hcf q (d.holeIn_of_mem_pars hq)).2.2.2.1
  have hlsp : ∀ q ∈ d.ls, q ∈ d.pars := fun q hq => by
    rw [Decomp.pars]
    exact List.mem_append_left _ (List.mem_append_left _ hq)
  have hlsdata : ∀ q ∈ d.ls, ∃ (M : Term S α q.1) (t : Val S α ι q.1),
      XRule (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) M t ∧
        XRecipeOpen Γ₁ M ∧ Val.vars t ⊆ xCovered Γ₁ ∧
        Val.isubst lv t i₀ = (q.2).subst σ ∧
        (fun (q' : Sigma (Hole S α)) (M' : Term S α q'.1) => M' = (cf q').subst rcp) q M := by
    intro q hq
    obtain ⟨w, hcfw⟩ := (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.2 hq
    have hwmem : (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset :=
      Finset.mem_coe.mp ((hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.1 (Finset.mem_coe.mpr (by
        rw [hcfw, Term.varFinset_var]
        exact Finset.mem_singleton_self _)))
    refine ⟨(cf q).subst rcp, dsubst vv (cf q), ?_, ?_, ?_, ?_, rfl⟩
    · rw [hcfw, Term.subst_var, dsubst_var]
      exact hrules _ (hvarsC _ hwmem)
    · rw [hcfw, Term.subst_var]
      exact (hlegvv _ (hvarsC _ hwmem)).1
    · rw [hcfw, dsubst_var]
      exact (hlegvv _ (hvarsC _ hwmem)).2
    · have h1 : Val.isubst lv (dsubst vv (cf q)) i₀
          = (cf q).subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        rw [Val.isubst, dsubst, Term.subst_subst]
        rfl
      rw [h1]
      exact (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.1
  -- the fresh variables stay clear of the system and of the rule's own variables
  have hVfin : (xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
      ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α))).Finite :=
    (xVars_finite _).union
      (Set.Finite.biUnion d.pars.finite_toSet fun q' _ => (q'.2).varFinset.finite_toSet)
  obtain ⟨rp, rp', zc, tv, Ys, hrulesls, hYfresh, hsameH, hzpub, hzc, hzfix, hlegls, hcovls,
    hmatchls, hPls, hYnew, hYinj⟩ :=
    exists_hole_data (P := fun (q' : Sigma (Hole S α)) (M' : Term S α q'.1) =>
        M' = (cf q').subst rcp) i₀ d hcst hlsdata hVfin
  -- the assignment extended at the rewrite rule's own variables by the matcher
  obtain ⟨lv₁, hlv₁Γ, hlv₁V, hlv₁m⟩ := exists_lv_match lv σ l.varFinset hlfresh
  have hholevars : ∀ q ∈ d.pars, (↑(q.2).varFinset : Set (Sigma α)) ⊆ ↑l.varFinset :=
    fun q hq => d.varFinset_subset_of_mem_pars hq
  have htvΓ : ∀ q ∈ d.ls, Val.isubst lv₁ (tv q.1 q.2) = Val.isubst lv (tv q.1 q.2) :=
    fun q hq => isubst_congr_of_vars fun p hp => hlv₁Γ p
      (mem_xVars_of_mem_xCovered (by
        rw [xCovered_append]
        exact Or.inl (hcovls q hq hp)))
  have hunif₀ : ∀ q ∈ d.ls, Val.isubst lv₁ (tv q.1 q.2)
      = Val.isubst lv₁ (fun _ => q.2 : Val S α ι q.1) := by
    intro q hq
    rw [htvΓ q hq, hlv₁m (q.2) (hholevars q (by
      rw [Decomp.pars]
      exact List.mem_append_left _ (List.mem_append_left _ hq)))]
    rw [val_eq_diag (Val.isubst lv (tv q.1 q.2)) i₀, hmatchls q hq]
  -- the problem's variables are outside what the system introduces
  have hintro : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)),
      p ∉ xIntro (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
    intro q hq p hp
    rcases hp with hp | hp
    · exact hsep p (mem_xValVars_of_mem_xCovered (by
        rw [xCovered_append]
        exact Or.inl (hcovls q hq hp)))
    · exact fun hc => hlfresh p (Finset.mem_coe.mp (hholevars q (by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_left _ hq)) hp))
        (mem_xVars_of_mem_xIntro hc)
  -- and the unifier of the matched subterms with the matched rules' values
  -- the rewrite rule's own variables are fresh for the system, and the matched rules' values are
  -- the system's own: what the unifier's choice is read against
  have hlsfresh : ∀ q ∈ d.ls, ∀ p ∈ (q.2).varFinset,
      p ∉ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    fun q hq p hp => hlfresh p (Finset.mem_coe.mp (hholevars q (by
      rw [Decomp.pars]
      exact List.mem_append_left _ (List.mem_append_left _ hq)) (Finset.mem_coe.mpr hp)))
  have htvsys : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2),
      p ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    fun q hq p hp => mem_xVars_of_mem_xCovered (by
      rw [xCovered_append]
      exact Or.inl (hcovls q hq hp))
  obtain ⟨μ, xs, hQ, hunif, hsupp, hxs, hxsnd, hxsfresh, hμimg, hμvars, habs⟩ :=
    hunifier hunif₀ hintro hlsfresh htvsys
  -- the fresh second-order variables are outside the system
  have hYΓ : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α)
      ∉ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    fun q hq hc => hYnew q hq (Or.inl hc)
  -- the recipes the step gives them: those contexts, over the rules' own recipes
  obtain ⟨rc₁, hrc₁, hrc₁off, hrc₁Y⟩ :=
    exists_rc_fam hrc (n := {q : Sigma (Hole S α) // q ∈ d.ys})
      (fun k => k.1.1) (fun k => Ys k.1) (fun k => ((cf k.1).subst rcp).subst rc)
      (fun k k' h => Subtype.ext (hYinj k.1 (List.mem_append_left _ k.2) k'.1
        (List.mem_append_left _ k'.2) h))
      (fun k hc => hYΓ k.1 (List.mem_append_left _ k.2)
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))))
  have hrc₁Γ : ∀ p ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      rc₁ p.1 p.2 = rc p.1 p.2 :=
    fun p hp => hrc₁off p fun k hc => hYΓ k.1 (List.mem_append_left _ k.2) (hc ▸ hp)
  -- the extension is invisible to the old system
  have hdedΓ : ∀ p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      p ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    fun p hp => mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp))
  have hlevel₁ : ∀ p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      maxpar (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rc₁ p.1 p.2)
        ≤ dedLevel (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p := by
    intro p hp
    rw [hrc₁Γ p (hdedΓ p hp)]
    exact hlevel p hp
  have hrecvars : ∀ p ∈ C.varFinset, ∀ q ∈ (rcp p.1 p.2).varFinset,
      q ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
    intro p hp q hq
    rcases (hwf.xRecipeOpen_of_xRule (hrules p hp)).2 (Finset.mem_coe.mpr hq) with hc | hc
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))
    · exact mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc))
  have hCrec₁ : (C.subst rcp).subst rc₁ = rc₁ τ₀ X₀ := by
    rw [hrc₁Γ (⟨τ₀, X₀⟩ : Sigma α) (hdedΓ _ (List.mem_map.mpr ⟨_, hit, rfl⟩)), ← hCrec]
    refine Term.subst_congr fun q hq => ?_
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hq
    obtain ⟨p, hp, hq⟩ := hq
    exact hrc₁Γ q (hrecvars p hp q hq)
  have hsat₁ : XSatBy E R false rc₁ lv
      (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := hsat.congr_rc hrc₁Γ
  -- the two fresh variables the hole is opened at
  obtain ⟨W, hWfresh⟩ := exists_fresh_sigma
    ((xVars_finite (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)).union
      C.varFinset.finite_toSet) (S.resSort f)
  obtain ⟨hh, hhfresh⟩ := exists_fresh_sigma
    ((xVars_finite (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)).union
      l.varFinset.finite_toSet) (S.resSort f)
  obtain ⟨c, hcsub, hcsubVal, hholeocc⟩ :=
    exists_ctxHole (Cs := Cs) (W := W) (h := hh) hwf hstrat hres hrc₁ hlevel₁ hC hCrec₁ hCval
      hrules hmemC (fun hc => hWfresh (Or.inl hc))
      (fun hc => hWfresh (Or.inr (Finset.mem_coe.mpr hc))) (fun hc => hhfresh (Or.inl hc))
  -- the assignment extended once more, at the hole's own value
  have hhne : ∀ p ∈ l.varFinset, p ≠ (⟨S.resSort f, hh⟩ : Sigma α) :=
    fun p hp hc => hhfresh (Or.inr (Finset.mem_coe.mpr (hc ▸ hp)))
  have hlv₂Γ : ∀ p ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      updSubst lv₁ hh c.subVal p.1 p.2 = lv p.1 p.2 := by
    intro p hp
    rw [updSubst_of_ne _ _ _ _ (fun hc => hhfresh (Or.inl (hc ▸ hp)))]
    exact hlv₁Γ p hp
  have hlv₂l : ∀ p ∈ l.varFinset,
      updSubst lv₁ hh c.subVal p.1 p.2 = fun _ => σ p.1 p.2 := by
    intro p hp
    rw [updSubst_of_ne _ _ _ _ (hhne p hp)]
    exact hlv₁V p hp
  have hlv₂m : ∀ {τ : S.Srt} (m : Term S α τ), ↑m.varFinset ⊆ (↑l.varFinset : Set (Sigma α)) →
      Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => m : Val S α ι τ) = fun _ => m.subst σ := by
    intro τ m hm
    funext i
    rw [Val.isubst]
    refine Term.subst_congr fun p hp => ?_
    exact congrFun (hlv₂l p (Finset.mem_coe.mp (hm hp))) i
  have hmonoΓ₁ : xPars Γ₁ ∪ xDed Γ₁
      ⊆ xPars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        ∪ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
    simp only [xPars_append, xDed_append]
    intro p hp
    simp only [Set.mem_union] at hp ⊢
    tauto
  have hnorm₀ : ∀ p ∈ l.varFinset, ∀ i : ι,
      Normal R (updSubst lv₁ hh c.subVal p.1 p.2 i) := by
    intro p hp i
    rw [hlv₂l p hp]
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset (θ := fun _ m => m) d.ctx
      (by rw [d.inst]; exact hp)
    exact normal_of_mem_subterms (hnormpars q (d.mem_pars_of_holeIn hq))
      (q := ⟨p.1, σ p.1 p.2⟩) (mem_subterms_of_mem_varFinset hpq)
  have hkey₀ : ∀ i : ι, Relation.ReflTransGen (Step R)
      (l.subst fun ν z => updSubst lv₁ hh c.subVal ν z i)
      (r.subst fun ν z => updSubst lv₁ hh c.subVal ν z i) := by
    intro i
    have h1 : l.subst (fun ν z => updSubst lv₁ hh c.subVal ν z i) = l.subst σ :=
      congrFun (hlv₂m l (fun p hp => hp)) i
    have h2 : r.subst (fun ν z => updSubst lv₁ hh c.subVal ν z i) = r.subst σ :=
      congrFun (hlv₂m r hrvars) i
    rw [h1, h2]
    exact Relation.ReflTransGen.single (Step.rule σ hR)
  have hyzp : ∀ q ∈ d.ys ++ d.zs, q ∈ d.pars := by
    intro q hq
    rw [Decomp.pars]
    rcases List.mem_append.mp hq with h | h
    · exact List.mem_append_left _ (List.mem_append_right _ h)
    · exact List.mem_append_right _ h
  have hYrc₁ : ∀ q ∈ d.ys, rc₁ q.1 (Ys q) = ((cf q).subst rcp).subst rc₁ := by
    intro q hq
    rw [hrc₁Y ⟨q, hq⟩]
    refine Term.subst_congr fun z hz => ?_
    rw [Term.varFinset_subst, Finset.mem_biUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    exact (hrc₁Γ z (hrecvars p (hvarsC p ((hcf q (d.holeIn_of_mem_pars
      (hyzp q (List.mem_append_left _ hq)))).2.1 (Finset.mem_coe.mpr hp))) z hz)).symm
  have hsubl : ∀ i : ι, c.subVal i = l.subst σ := by
    intro i
    have h1 : c.subVal i
        = (Term.app f rfl Cs).subst (fun υ y => Val.isubst lv (vv υ y) i) := by
      rw [hcsubVal, Val.isubst, dsubst, Term.subst_subst]
      rfl
    rw [h1, Subsingleton.elim i i₀, ← hmatch]
  have hpars' : ∀ q ∈ d.pars, q ∈ d.ls ++ d.ys ++ d.zs := fun q hq => by
    rw [Decomp.pars] at hq; exact hq
  have hunif₂ : ∀ q ∈ d.ls, Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2)
      = Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2 : Val S α ι q.1) := by
    intro q hq
    have h1 : Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2)
        = Val.isubst lv₁ (tv q.1 q.2) :=
      isubst_congr_of_vars fun p hp => updSubst_of_ne _ _ _ _ fun hceq =>
        hhfresh (Or.inl (hceq ▸ mem_xVars_of_mem_xCovered (by
          rw [xCovered_append]
          exact Or.inl (hcovls q hq hp))))
    have h2 : Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2 : Val S α ι q.1)
        = Val.isubst lv₁ (fun _ => q.2) := by
      refine isubst_congr_of_vars fun p hp => ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      exact updSubst_of_ne _ _ _ _ (hhne p (Finset.mem_coe.mp (hholevars q (hlsp q hq)
        (Finset.mem_coe.mpr (by simpa using hi)))))
    rw [h1, h2]
    exact hunif₀ q hq
  have hx₀Γ : (⟨τ₀, x₀⟩ : Sigma α)
      ∈ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    mem_xVars_of_mem_xValVars (Set.mem_biUnion hit (by
      rw [XItem.valVars]
      exact Set.mem_iUnion.mpr ⟨i₀, by
        rw [Finset.mem_coe, Term.varFinset_var]
        exact Finset.mem_singleton_self _⟩))
  have hnosol : ∀ p ∈ xPars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        ∪ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      ∀ M : Term S α p.1,
        XItem.solSo p.2 M ∉ Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂ := by
    intro p hp M hM
    have hsolSo : p ∈ xSolvedSo (Γ₁ ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      List.mem_map.mpr ⟨XItem.solSo p.2 M, hM, rfl⟩
    rcases hp with hc | hc
    · exact hwf.not_mem_xSolvedSo hc hsolSo
    · obtain ⟨it, hit', hdv⟩ := List.mem_map.mp hc
      exact hsig.deds it hit' p hdv hsolSo
  have hparsΓ₁ : xPars Γ₁
      ⊆ xPars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
    rw [xPars_append]
    exact Set.subset_union_left
  have hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
      p ∉ xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
    fun q hq p hp => hlfresh p (Finset.mem_coe.mp (hholevars q hq (Finset.mem_coe.mpr hp)))
  -- a hole's own public sub-context, read over the rules' recipes, is a recipe legal where the
  -- designated constraint stands
  have hcfopen : ∀ q ∈ d.pars, XRecipeOpen Γ₁ ((cf q).subst rcp) := fun q hq =>
    recipeIn_subst (hcf q (d.holeIn_of_mem_pars hq)).1 fun p hp =>
      (hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hq)).2.1 hp))).1
  -- what the fresh variables' recipes are, and where a hole's recipe names the system's variables
  have hYrecipe : ∀ q ∈ d.ys,
      XRecipe (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        (rc₁ q.1 (Ys q)) := by
    intro q hq
    rw [hrc₁Y ⟨q, hq⟩]
    exact xRecipe_subst hrc hsat
      (RecipeIn.mono hmonoΓ₁ (hcfopen q (hyzp q (List.mem_append_left _ hq))))
  have hdisp : ∀ p ∈ xPars (Γ₁
      ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∪ xDed (Γ₁ ++ (XItem.ded X₀
      (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
      p ∈ xDed (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∨ RecipeIn (xPars (Γ₁ ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) (rc₁ p.1 p.2) := by
    intro p hp
    rcases hp with hc | hc
    · refine Or.inr ?_
      rw [hrc₁Γ p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))),
        hrc p hc]
      refine ⟨pubTerm_var _, fun z hz => ?_⟩
      obtain rfl : z = p := by simpa using hz
      exact hc
    · exact Or.inl hc
  have hNvarsOf : ∀ {τ : S.Srt} (D : Term S (Hole S α) τ) (rr : Subst S (Hole S α) α),
      (∀ q : Sigma (Hole S α), HoleIn q D → q ∈ d.pars) →
      (∀ q ∈ d.ls, rr q.1 q.2 = rp q.1 q.2) →
      (∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rr q.1 q.2).varFinset,
        p ∈ xDed (Γ₁
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∨ RecipeIn (xPars (Γ₁ ++
            (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) (rc₁ p.1 p.2)) →
      ∀ p ∈ (D.subst rr).varFinset,
        p ∈ xDed (Γ₁
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∨ RecipeIn (xPars (Γ₁ ++
            (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) (rc₁ p.1 p.2) := by
    intro τ D rr hD hlseq hyzeq p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset D hp
    rcases List.mem_append.mp (hpars' q (hD q hq)) with h | h
    · rcases List.mem_append.mp h with h | h
      · rw [hlseq q h] at hpq
        exact hdisp p (hmonoΓ₁ ((hlegls q h).2 (Finset.mem_coe.mpr hpq)))
      · exact hyzeq q (List.mem_append_left _ h) p hpq
    · exact hyzeq q (List.mem_append_right _ h) p hpq
  have hrp' : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rp' q.1 q.2).varFinset,
      p = (⟨q.1, Ys q⟩ : Sigma α) := by
    intro q hq p hp
    rcases List.mem_append.mp hq with h | h
    · rw [hsameH q (List.mem_append_right _ h), hYfresh q (List.mem_append_left _ h),
        Term.varFinset_var, Finset.mem_singleton] at hp
      exact hp
    · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
      exact absurd hp (Finset.notMem_empty p)
  have hYnotin : ∀ q ∈ d.ys,
      (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ q.1 (Ys q)).subterms := by
    intro q hq
    rw [hcsub, hYrc₁ q hq]
    exact not_mem_subterms_of_isProperSubterm
      (((hcfproper q (hyzp q (List.mem_append_left _ hq))).subst rcp).subst rc₁)
  have hcfnotin : ∀ q ∈ d.pars, ∀ z ∈ ((cf q).subst rcp).varFinset,
      (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ z.1 z.2).subterms := by
    intro q hq z hz
    rw [hcsub]
    exact not_mem_subterms_of_isProperSubterm
      (isProperSubterm_rc_of_hole (hcf q (d.holeIn_of_mem_pars hq)).2.1 hz)
  have hdvΓ : ∀ q ∈ d.pars, ∀ p ∈ Val.vars (dsubst vv (cf q)), p ∈ xVars (Γ₁
      ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
    intro q hq p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    rw [Finset.mem_coe, dsubst, Term.varFinset_subst, Finset.mem_biUnion] at hi
    obtain ⟨z, hz, hi⟩ := hi
    exact mem_xVars_of_mem_xValVars (Set.mem_biUnion
      (hrules z (hvarsC z ((hcf q (d.holeIn_of_mem_pars hq)).2.1 hz)))
      (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hi⟩))
  have hdvσ : ∀ q ∈ d.pars,
      Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q)) = fun _ => (q.2).subst σ := by
    intro q hq
    have h1 : Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))
        = Val.isubst lv (dsubst vv (cf q)) :=
      isubst_congr_of_vars fun p hp => hlv₂Γ p (hdvΓ q hq p hp)
    rw [h1]
    funext i
    have h2 : Val.isubst lv (dsubst vv (cf q)) i
        = (cf q).subst fun υ z => Val.isubst lv (vv υ z) i := by
      rw [Val.isubst, dsubst, Term.subst_subst]
      rfl
    rw [h2, Subsingleton.elim i i₀, (hcf q (d.holeIn_of_mem_pars hq)).2.2.2.1]
  -- at a hole holding one of the matched terms the public part is a bare parameter
  have hPlsw : ∀ q ∈ d.ls, ∃ w : α q.1,
      (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset ∧ rp q.1 q.2 = rcp q.1 w := by
    intro q hq
    obtain ⟨w, hcfw⟩ := (hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.2.2.2 hq
    refine ⟨w, Finset.mem_coe.mp ((hcf q (d.holeIn_of_mem_pars (hlsp q hq))).2.1
      (Finset.mem_coe.mpr (by
        rw [hcfw, Term.varFinset_var]
        exact Finset.mem_singleton_self _))), ?_⟩
    rw [hPls q hq, hcfw, Term.subst_var]
  -- so every hole's recipe, read through an assignment that resolves the fresh variables the way
  -- the step chose, is that hole's own context over the rules' recipes
  -- what the rewrite rule's right-hand side is: a context over the holes, or inside one of them
  rcases decomp_rule_cases hsubp hR d with hctx2 | hrsub
  · -- `Context-2`: the reduct is a public context over the same holes, so no rule is learnt
    obtain ⟨ctx', hctx'pub, hctx'inst, hctx'vars⟩ := hctx2
    have hΓsub : ∀ it ∈ Γ₁
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂, it ∈ Γ₁ ++ d.block₂ Ys rp
        ctx' ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂ := by
      intro it hit'
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    have hlegf : XRulesLegal (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      xRulesLegal_context₂ d hwf hstrat
    have hparsf : xPars (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ⊆ xPars (Γ₁ ++ (XItem.ded X₀
        (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      simp only [xPars_append, Decomp.xPars_block₂]
      intro p hp
      simp only [Set.mem_union, Set.mem_empty_iff_false, or_false] at hp ⊢
      tauto
    have hstratf := xRuleOkOn_context₂ (Γ₁ := Γ₁)
        (Γ₂ := (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rcp := rp) (ctx' := ctx')
      (Ys := Ys) d hstrat
    have hΓext := solSo_not_mem_context₂ (ctx' := ctx') d hctx'vars hYfresh hlegls hYΓ hwf hsig
    -- **The recipe the step offers**: the reduct's own context, each hole carrying its own public
    -- sub-context over the rules' recipes rather than the fresh second-order variable the block
    -- names it by. This is the thesis' `C''` (`procedure.tex:5195`), and the point of reading it
    -- this way is that it mentions no variable the equation the step records **binds**, so the
    -- assignment never has to be extended at one — which is what the invariant's `avoids` asks.
    -- At a hole holding one of the matched terms the two readings agree already (`hPls`), the
    -- public part there being a bare parameter.
    obtain ⟨rpc, hrpc⟩ : ∃ rr : Subst S (Hole S α) α,
        ∀ q : Sigma (Hole S α), rr q.1 q.2 = (cf q).subst rcp :=
      ⟨fun υ m => (cf ⟨υ, m⟩).subst rcp, fun _ => rfl⟩
    have hrpcls : ∀ q ∈ d.ls, rpc q.1 q.2 = rp q.1 q.2 :=
      fun q hq => (hrpc q).trans (hPls q hq).symm
    have hNpub : PubTerm (ctx'.subst rpc) :=
      (recipeIn_subst_holes (V := Set.univ) hctx'pub (allHoles_iff.mpr fun q hq =>
        ⟨by rw [hrpc]; exact (hcfopen q (hctx'vars q hq)).1, fun p _ => Set.mem_univ p⟩)).1
    have hNvars := hNvarsOf ctx' rpc hctx'vars hrpcls (fun q hq p hp => by
      rw [hrpc] at hp
      exact hdisp p (hmonoΓ₁ ((hcfopen q (hyzp q hq)).2 (Finset.mem_coe.mpr hp))))
    have hcmp := not_mem_subterms_and_subset_of_isProperSubterm
      (isProperSubterm_rc_ctx (rr := rpc) (rc' := rc₁) (D := ctx') d hctx'vars
        (fun q hq => by rw [hrpcls q hq]; exact hPlsw q hq)
        (fun q hq p hp => by
          rw [hrpc] at hp
          exact isProperSubterm_rc_of_hole
            (hcf q (d.holeIn_of_mem_pars (hyzp q hq))).2.1 hp))
    have hMN : ∀ p ∈ (ctx'.subst rpc).varFinset,
        (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms := by
      intro p hp
      rw [hcsub]
      exact hcmp.1 p hp
    have hmaxN : ∀ {ι' : Type} {Δ : XSystem S α ι'},
        maxpar Δ ((ctx'.subst rpc).subst rc₁) ≤ maxpar Δ (c.sub.subst rc₁) := by
      intro ι' Δ
      rw [hcsub, maxpar, maxpar]
      exact Finset.sup_mono hcmp.2
    -- which derives the reduct, hole by hole
    have hNded : ∀ (rc'' : Subst S α α) (lv'' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        RcOk rc'' (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        (∀ p : Sigma α,
          (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms →
            rc'' p.1 p.2 = rc₁ p.1 p.2) →
        XDed (xFacts rc'' lv'' (Γ₁ ++ d.block₂ Ys rp ctx'
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂))
          ((ctx'.subst rpc).subst rc'')
          (Val.isubst lv'' (dsubstH (fun q => dsubst vv (cf q)) ctx')) := by
      intro rc'' lv'' hrc'' _
      rw [Term.subst_subst, isubst_dsubstH]
      refine xDed_subst_holes_of_pub hctx'pub (allHoles_iff.mpr fun q hq => ?_)
      have hqp := hctx'vars q hq
      rw [hrpc q]
      refine xDed_pub_ctx_of_xRules (hcf q (d.holeIn_of_mem_pars hqp)).1 (fun p hp => ?_) rc''
        lv'' (RcOk.mono hparsf hrc'')
      exact hΓsub _ (hrules p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hqp)).2.1 hp)))
    -- and the redex reduces to it
    have huvσ : Val.isubst (updSubst lv₁ hh c.subVal)
        (dsubstH (fun q => dsubst vv (cf q)) ctx') = fun _ => r.subst σ := by
      rw [isubst_dsubstH]
      funext i
      have h1 : dsubstH
            (fun q => Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))) ctx' i
          = ctx'.subst fun υ m =>
              Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf ⟨υ, m⟩)) i := rfl
      have h2 : ctx'.subst (fun υ (m : Hole S α υ) =>
            Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf ⟨υ, m⟩)) i)
          = ctx'.subst fun υ (m : Hole S α υ) => m.subst σ :=
        Term.subst_congr_holes (allHoles_iff.mpr fun q hq =>
          congrFun (hdvσ q (hctx'vars q hq)) i)
      rw [h1, h2, ← hctx'inst, Term.subst_subst]
    have hmove : ∀ i : ι, c.subVal i
        ≠ Val.isubst (updSubst lv₁ hh c.subVal)
            (dsubstH (fun q => dsubst vv (cf q)) ctx') i := by
      intro i hceq
      rw [hsubl i, huvσ] at hceq
      exact (hterm (S.resSort f)).irrefl (hceq ▸ Step.rule σ hR)
    have hredex : ∀ i : ι, Relation.ReflTransGen (Step R) (c.subVal i)
        (Val.isubst (updSubst lv₁ hh c.subVal)
          (dsubstH (fun q => dsubst vv (cf q)) ctx') i) := by
      intro i
      rw [hsubl i, huvσ]
      exact Relation.ReflTransGen.single (Step.rule σ hR)
    obtain ⟨rc₂, lv', hrc₂, hrun', hoff', hred', hrcsame, hrcmove, hrcmax, hstable, hrclink,
      hmoved⟩ :=
      exists_xSatBy_context (Γf := Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        (N := ctx'.subst rpc) (uv := dsubstH (fun q => dsubst vv (cf q)) ctx')
        (pat := l) (tgt := r)
        (lv₁ := updSubst lv₁ hh c.subVal)
        c hwf hstrat hres hrc₁ htot hlevel₁ hΓsub hlegf hparsf hstratf hΓext hsat₁ hRE
        hsolnorm
        (fun hc => hWfresh (Or.inl hc)) (fun hc => hhfresh (Or.inl hc)) hit hNpub hNvars hMN
        hmaxN hNded hredex hterm hholeocc hmove hlv₂Γ
        (updSubst_self lv₁ hh c.subVal) hnorm₀ hkey₀
        (fun p hp => hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp))))
    -- the unifier is well formed for the system the step builds: the block resolves nothing
    have hsolv : ∀ p ∈ xSolved (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
        p ∈ xSolved (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      intro p hp
      obtain ⟨it, hit', hsv⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hit' with h | h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_map.mpr ⟨it, List.mem_append_left _ h, hsv⟩
        · exfalso
          rw [Decomp.block₂] at h
          rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
              exact absurd hsv (by simp [XItem.solvedVar])
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
              exact absurd hsv (by simp [XItem.solvedVar])
          · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) := by
              simpa using h
            exact absurd hsv (by simp [XItem.solvedVar])
      · exact List.mem_map.mpr ⟨it, List.mem_append_right _ h, hsv⟩
    have hμ : FoOk μ (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := fun p hp =>
      hsupp p fun hc => hxsfresh p hc (xSolved_subset_xIntro _ (hsolv p hp))
    -- the moved assignment keeps the matcher at the rule's own variables
    have hlv'l : ∀ p ∈ l.varFinset, lv' p.1 p.2 = fun _ => σ p.1 p.2 := by
      intro p hp
      rw [hoff' p.1 p.2 fun X hX => hlfresh p hp (mem_xVars_of_ded hX)]
      exact hlv₂l p hp
    have hunif' : ∀ q ∈ d.ls, Val.isubst lv' (tv q.1 q.2)
        = Val.isubst lv' (fun _ => q.2 : Val S α ι q.1) := by
      intro q hq
      have hnq : ∀ i : ι, Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) i) := by
        intro i
        rw [hunif₂ q hq, congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]
        exact hnormpars q (hlsp q hq)
      have h1 : Val.isubst lv' (tv q.1 q.2)
          = Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) :=
        isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hnq
      have h2 : Val.isubst lv' (fun _ => q.2 : Val S α ι q.1)
          = Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2) := by
        refine isubst_congr_of_vars fun p hp => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        have hpl : p ∈ l.varFinset :=
          Finset.mem_coe.mp (hholevars q (hlsp q hq) (Finset.mem_coe.mpr (by simpa using hi)))
        rw [hlv'l p hpl, hlv₂l p hpl]
      rw [h1, h2, hunif₂ q hq]
    have hlv'abs : compFo μ lv' = lv' := habs.1 lv' hunif'
    -- the block's normalisation conditions at the moved assignment
    have hysnorm : ∀ q ∈ d.ys, ∀ i : ι, Normal R ((q.2).subst fun ν z => lv' ν z i) := by
      intro q hq i
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      have h1 : (q.2).subst (fun ν z => lv' ν z i) = (q.2).subst σ :=
        Term.subst_congr fun p hp =>
          congrFun (hlv'l p (Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr hp)))) i
      rw [h1]
      exact hnormpars q hqp
    -- and the strict drop at the constraint the step was guessed from
    have hstrict : MultiLt R (tMulti R lv' (Γ₁
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) (tMulti R lv (Γ₁ ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) := by
      obtain ⟨j, hj⟩ := hmoved
      have hcon : tMulti R (updSubst lv₁ hh c.subVal) (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          = tMulti R lv (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
        refine tMulti_congr_lv fun q hq => isubst_congr_of_vars fun p hp => ?_
        obtain ⟨it', hit', hq'⟩ := List.mem_flatMap.mp hq
        exact hlv₂Γ p (mem_xVars_of_mem_xValVars
          (Set.mem_biUnion hit' (vars_subset_valVars_of_mem_measVals hq' hp)))
      rw [← hcon]
      refine multiLt_tMulti_context hred' ⟨j, ?_, ?_⟩
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j]
        exact hj
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j, Subsingleton.elim j i₀]
        exact hnn
    -- the recipes the holes' contexts name have not moved, and neither have the fresh variables'
    have hrcfix : ∀ q ∈ d.ys, ∀ z ∈ ((cf q).subst rcp).varFinset, rc₂ z.1 z.2 = rc₁ z.1 z.2 := by
      intro q hq z hz
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      refine hrcsame z (fun M hM => ?_) (hcfnotin q hqp z hz)
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hz
      obtain ⟨p, hp, hz'⟩ := hz
      refine hnosol z ?_ M hM
      exact hmonoΓ₁
        ((hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hqp)).2.1
          (Finset.mem_coe.mpr hp)))).1.2 (Finset.mem_coe.mpr hz'))
    have hrc₂Y : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = rc₁ q.1 (Ys q) := fun q hq =>
      hrcsame (⟨q.1, Ys q⟩ : Sigma α)
        (fun M hM => hYΓ q (List.mem_append_left _ hq)
          (mem_xVars_of_mem_xIntro (Set.mem_biUnion hM (by simp))))
        (hYnotin q hq)
    have hrcY : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := by
      intro q hq
      rw [hrc₂Y q hq, hYrc₁ q hq]
      exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
    have hrun₁ : XRunsFrom E R false rc₂ lv' (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) [] Γ₁ :=
      (XRunsFrom_append _ _ _ _).mp hrun' |>.1
    -- the block's own two conditions at the moved pair
    have hys : ∀ q ∈ d.ys, XItemOk E R false rc₂ lv'
        (Γ₁ ++ d.block₂ Ys rp ctx' ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        Γ₁ (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι) := by
      intro q hq
      have hqp : q ∈ d.pars := hyzp q (List.mem_append_left _ hq)
      have hcfq := hcf q (d.holeIn_of_mem_pars hqp)
      obtain ⟨y, hy⟩ := d.exists_var_of_mem (List.mem_append_left _ hq)
      have hopen : XRecipeOpen Γ₁ ((cf q).subst rcp) :=
        recipeIn_subst hcfq.1 fun p hp => (hlegvv p (hvarsC p (hcfq.2.1 hp))).1
      have hyl : (⟨q.1, y⟩ : Sigma α) ∈ l.varFinset :=
        Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr (by
          rw [hy, Term.varFinset_var]
          exact Finset.mem_singleton_self _)))
      have hdvold : Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))
          = fun _ => σ q.1 y := by
        rw [hdvσ q hqp, hy, Term.subst_var]
      have hnσ : Normal R (σ q.1 y) := by
        have h4 := hnormpars q hqp
        rwa [hy, Term.subst_var] at h4
      have hval : Val.isubst lv' (dsubst vv (cf q)) = lv' q.1 y := by
        have hn : ∀ i : ι,
            Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q)) i) := by
          intro i
          rw [hdvold]
          exact hnσ
        rw [isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hn, hdvold,
          hlv'l (⟨q.1, y⟩ : Sigma α) hyl]
      rw [hy]
      refine xItemOk_ded_hole (c := cf q) (ρ := rcp) (vs := vv) hcfq.1 (fun p hp => ?_)
        (RcOk.mono hparsf hrc₂) (hrcY q hq) ?_ hval
      · exact hΓsub _ (hrules p (hvarsC p (hcfq.2.1 hp)))
      · rw [hrcY q hq]
        exact xRecipe_subst (RcOk.mono hparsΓ₁ hrc₂) hrun₁ hopen
    have hls : ∀ q ∈ d.ls, XItemOk E R false rc₂ lv'
        (Γ₁ ++ d.block₂ Ys rp ctx' ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        Γ₁ (XItem.norm (fun _ => q.2) : XItem S α ι) := by
      intro q hq
      refine xItemOk_norm_hole (lv := updSubst lv₁ hh c.subVal)
        (fun p _ i => hred' p.1 p.2 i) fun i => ?_
      rw [congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]
      exact hnormpars q (hlsp q hq)
    have hsatnew := xSatBy_block₂ hrun' hys hls
    refine ⟨xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ, rc₂, lv',
        ?_⟩
    have hYnewf : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) := by
      intro q hq hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · exact hYnew q hq (Or.inl hc)
        · obtain ⟨q', hq', hp'⟩ := hxs _ hc
          rcases hp' with hp' | hp'
          · exact hYnew q hq (Or.inl (mem_xVars_of_mem_xCovered (by
              rw [xCovered_append]
              exact Or.inl (hcovls q' hq' hp'))))
          · exact hYnew q hq (Or.inr (Set.mem_biUnion (hlsp q' hq') hp'))
      · exact hYnew q hq (Or.inr hc)
    have hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
        p ∉ xSolved (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      fun q hq p hp hc => hqfresh q hq p hp
        (mem_xVars_of_mem_xIntro (xSolved_subset_xIntro _ hc))
    obtain ⟨-, hrcokf, hsatf, hltf⟩ :=
      comp_context₂ hR d hproper ctx' hctx'pub hctx'inst hctx'vars rp Ys hrulesls hYfresh
        hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hrc₂ (fun _ _ => rfl) hlv'abs hsatnew hysnorm habs.2.1 habs.2.2 hstrict
    -- the assignment the step moves to is the old one on the frame below the designated
    -- constraint's arity: every variable such a rule asks for is one a *lower* constraint
    -- introduces (`dedLevel_lt_of_mem_xFrameVars`), and the block carries no rule of its own
    -- (`xRule_block₂`), so the frame is closed under what the construction of `λ'` reads
    have hagreef : ∀ k ≤ dedLevel (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        (⟨τ₀, X₀⟩ : Sigma α),
        ∀ q ∈ xFactsBelow (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k,
          ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2 := by
      intro k hk q hq
      refine fun p hp => ?_
      · have hclosed := hstable k (xFrameVars (Γ₁
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k)
          fun p' hp' X hitX => by
            have hlt := dedLevel_lt_of_mem_xFrameVars hstrat htot hres hp' hitX
            exact ⟨fun hc => absurd (hc ▸ hlt) (by omega), by omega,
              fun ν M u hrule hle z hz => ⟨ν, M, u, xRule_block₂ d hrule, hle, hz⟩⟩
        have hpv : p ∈ xFrameVars (Γ₁
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k :=
          ⟨q.1, q.2.1, q.2.2, xRule_of_mem_xFactsStrat hq.1, hq.2.1, hp⟩
        rw [hclosed p hpv]
        exact hlv₂Γ p (mem_xVars_of_mem_xValVars (xFrameVars_subset_xValVars hpv))
    -- the block introduces only fresh constraints, so the levels are the old ones
    have hfrΓ : ∀ jt ∈ d.block₂ (ι := ι) Ys rp ctx', ∀ p : Sigma α,
        XItem.dedVar jt = some p →
        p ∉ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      intro jt hjt p hp
      rw [Decomp.block₂] at hjt
      rcases List.mem_append.mp hjt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · rw [Decomp.constraints] at hj
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
          obtain rfl : (⟨q.1, Ys q⟩ : Sigma α) = p := by simpa [XItem.dedVar] using hp
          exact fun hc => hYnewf q (List.mem_append_left _ hq) (Or.inl (Or.inl
            (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))))
        · rw [Decomp.norms] at hj
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
          exact absurd hp (by simp [XItem.dedVar])
      · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) := by
          simpa using hj
        exact absurd hp (by simp [XItem.dedVar])
    have hX₀d : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      List.mem_map.mpr ⟨_, hit, rfl⟩
    -- the system the step produces is well formed, which the two conditions on the pair read
    have hYnew'f : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnewf q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnewf q hq (Or.inl (Or.inr hc))
    have hwfΔ := xSysWF_context₂ (μ := μ) (xs := xs) (d := d) hwf hctx'pub hctx'vars hYfresh
      hlegls hYnew'f hYinj hxsnd hxsfresh
    -- the constraints and the records of the old system survive, and no parameter is published
    have hdedmono : ∀ p : Sigma α,
        p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro p hp
      rw [xDed_append, xDed_substFo]
      obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
      exact Or.inl (List.mem_map.mpr ⟨it, hΓsub it hit', hd⟩)
    have hsolmono : ∀ p : Sigma α,
        p ∈ xSolvedSo (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        p ∈ xSolvedSo (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro p hp
      obtain ⟨it, hit', hs⟩ := List.mem_map.mp hp
      refine List.mem_map.mpr ⟨XItem.substFo μ it, List.mem_append_left _
        (List.mem_map.mpr ⟨it, hΓsub it hit', rfl⟩), ?_⟩
      rw [show XItem.solvedSo (XItem.substFo μ it) = XItem.solvedSo it from by
        cases it <;> rfl]
      exact hs
    have hparsΔ : ∀ p : Sigma α,
        p ∈ xPars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) →
        p ∈ xPars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      intro p hp
      rwa [xPars_insert_substFo (par_eq_none_of_mem_block₂ d)] at hp
    -- away from the constraints and the records the assignment has not moved at all
    have hdedY : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro q hq
      rw [xDed_append, xDed_substFo]
      refine Or.inl (List.mem_map.mpr ⟨XItem.ded (Ys q) (fun _ => q.2), ?_, rfl⟩)
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [Decomp.block₂]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hfix₂ : ∀ q : Sigma α,
        q ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) →
        q ∉ xSolvedSo (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        rc₂ q.1 q.2 = rc q.1 q.2 := by
      intro q hqd hqs
      have hqΓ : q ∉ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
        fun hc => hqd (hdedmono q hc)
      have h₁ : rc₂ q.1 q.2 = rc₁ q.1 q.2 := by
        by_contra hne
        rcases hrcmove q (fun M hM => hqs (List.mem_map.mpr ⟨_, hM, rfl⟩)) hne with heq | hgt
        · exact hqΓ (heq ▸ hX₀d)
        · rw [dedLevel_eq_zero_of_not_mem hqΓ] at hgt
          omega
      rw [h₁]
      exact hrc₁off q fun k hc => hqd (hc ▸ hdedY k.1 k.2)
    have hdedinv : ∀ p : Sigma α, p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) →
        p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∨
          ∃ q ∈ d.ys, p = (⟨q.1, Ys q⟩ : Sigma α) := by
      intro p hp
      rw [xDed_append, xDed_substFo] at hp
      rcases hp with hp | hp
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hit' with hj | hj
        · rcases List.mem_append.mp hj with hj | hj
          · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hj, hd⟩)
          · refine Or.inr ?_
            rw [Decomp.block₂] at hj
            rcases List.mem_append.mp hj with hk | hk
            · rcases List.mem_append.mp hk with hk | hk
              · rw [Decomp.constraints] at hk
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hk
                exact ⟨q, hq, by simpa [XItem.dedVar] using hd.symm⟩
              · rw [Decomp.norms] at hk
                obtain ⟨q, -, rfl⟩ := List.mem_map.mp hk
                exact absurd hd (by simp [XItem.dedVar])
            · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) := by
                simpa using hk
              exact absurd hd (by simp [XItem.dedVar])
        · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hj, hd⟩)
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit'
        exact absurd hd (by simp [XItem.dedVar])
    -- and every variable an equation of the new system binds is one it keeps clear of
    have hbind : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ →
        ∀ p ∈ Zs, XRcAway (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p := by
      intro Zs υ A B hmem p hpZ
      rcases List.mem_append.mp hmem with hj | hj
      · rcases List.mem_append.mp (mem_eqn_of_mem_xSubstFo hj) with hk | hk
        · rcases List.mem_append.mp hk with hk | hk
          · exact Or.inr ⟨Zs, ⟨υ, A, B, List.mem_append_left _ hk⟩, hpZ⟩
          · -- in the block: its constraints and normalisation conditions are not equations
            rw [Decomp.block₂] at hk
            rcases List.mem_append.mp hk with hk | hk
            · rcases List.mem_append.mp hk with hk | hk
              · rw [Decomp.constraints] at hk
                obtain ⟨q, -, heq⟩ := List.mem_map.mp hk
                exact absurd heq (by simp)
              · rw [Decomp.norms] at hk
                obtain ⟨q, -, heq⟩ := List.mem_map.mp hk
                exact absurd heq (by simp)
            · obtain ⟨rfl, -, -, -⟩ := XItem.eqn.injEq .. ▸ (show
                (XItem.eqn Zs A B : XItem S α ι)
                  = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) by simpa using hk)
              have hpZ' : p ∈ d.zs.map (fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)) := hpZ
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpZ'
              exact Or.inl (hYΓ q (List.mem_append_right _ hq))
        · exact Or.inr ⟨Zs, ⟨υ, A, B, List.mem_append_right _ hk⟩, hpZ⟩
      · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
        exact absurd heq (by simp)
    -- so it keeps clear of what it kept clear of, which is what the equations ask
    have hoffΔ : ∀ p : Sigma α,
        (∃ Zs ∈ xBinders (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ++ xRecordsFo xs μ), p ∈ Zs) →
        rc₂ p.1 p.2 = Term.var p.2 ∧
          ∀ q : Sigma α, q ≠ p → p ∉ (rc₂ q.1 q.2).varFinset := by
      intro p hp
      obtain ⟨hppar, hpded, -⟩ := not_mem_of_rcAway hwfΔ (Or.inr hp)
      obtain ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩ := hp
      have hpΓ : XRcAway (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p :=
        hbind Zs υ A B hmem p hpZ
      have hpsolΓ := (not_mem_of_rcAway hwf hpΓ).2.2
      refine ⟨by rw [hfix₂ p hpded hpsolΓ]; exact (hoff p hpΓ).1, fun q hqne hq => ?_⟩
      by_cases hqd : q ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ)
      · exact hppar ((recipeIn_of_xSatBy hsatf hqd).2 (Finset.mem_coe.mpr hq))
      by_cases hqs : q ∈ xSolvedSo (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
      · exact hppar ((recipeIn_of_mem_xSolvedSo hwfΔ hsatf hrcokf (hsolmono q hqs)).2
          (Finset.mem_coe.mpr hq))
      · rw [hfix₂ q hqd hqs] at hq
        exact (hoff p hpΓ).2 q hqne hq
    -- each recipe of the new system needs no parameter published after its own constraint: the
    -- old ones by the old reading, the block's because what it offers at a hole is legal at the
    -- position the block is inserted at
    have hlevel₂ : ∀ p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
        maxpar (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rc₂ p.1 p.2)
          ≤ dedLevel (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p :=
      fun p hp => by
        refine le_trans (hrcmax p fun M hM => not_mem_xSolvedSo_of_mem_xDed hwf hp
          (List.mem_map.mpr ⟨_, hM, rfl⟩)) ?_
        rw [hrc₁Γ p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp)))]
        exact hlevel p hp
    have hboundY : ∀ q ∈ d.ys,
        maxpar (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          (rc₂ q.1 (Ys q)) ≤ nPars Γ₁ := by
      intro q hq
      rw [hrcY q hq, maxpar_subst]
      refine Finset.sup_le fun z hz => ?_
      rcases (hcfopen q (hyzp q (List.mem_append_left _ hq))).2 (Finset.mem_coe.mpr hz) with h | h
      · rw [hrc₂ z (hparsΓ₁ h), maxpar_var, parLevel_append_of_mem Γ₁ _ z h]
        exact parLevel_le_nPars Γ₁ z
      · refine le_trans (hlevel₂ z ?_) ?_
        · rw [xDed_append]
          exact Or.inl h
        · rw [dedLevel_append_of_mem Γ₁ _ z h]
          exact dedLevel_le_nPars Γ₁ z
    have hlevelsΔ : ∀ p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ),
        maxpar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ++ xRecordsFo xs μ) (rc₂ p.1 p.2)
          ≤ dedLevel (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
            ++ xRecordsFo xs μ) p := by
      intro p hp
      rw [maxpar_insert_substFo (par_eq_none_of_mem_block₂ d)]
      rcases hdedinv p hp with hpΓ | ⟨q, hq, rfl⟩
      · rw [dedLevel_insert_substFo (par_eq_none_of_mem_block₂ d) hfrΓ hpΓ]
        exact hlevel₂ p hpΓ
      · rw [dedLevel_substFo_records, dedLevel_append_block (par_eq_none_of_mem_block₂ d)
          (fun hc => hYΓ q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
            (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc)))))
          (List.mem_map.mpr ⟨XItem.ded (Ys q) (fun _ => q.2), List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), rfl⟩)]
        exact hboundY q hq
    -- **The link.** The hole held the redex's recipe `C[M₁,…,Mₘ]λ` and now holds the reduct's.
    -- The equation the block records identifies the reduct's recipe with the thesis' `C''`, the
    -- decomposition's context over the holes' own recipes; `C''` is identified with `C` argument
    -- by argument through the equations the system already had, the arguments being `R`-reduced
    -- (`Rfun = ∅`, as for `Coalesce`); and those equations mention no variable the replacement
    -- moved, by total stratification, so they read the same under both assignments.
    have hlink : XLinkStep rc (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) rc₂
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      let Γz : XSystem S α ι := Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂
      set Δz : XSystem S α ι := xSubstFo μ (Γ₁ ++ d.block₂ Ys rp ctx'
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ with hΔz
      -- the equations of the system are equations of the system the step builds
      have hΔeqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γz → (XItem.eqn Zs A B : XItem S α ι) ∈ Δz :=
        fun Zs υ A B h => List.mem_append_left _
          (List.mem_map.mpr ⟨XItem.eqn Zs A B, hΓsub _ h, rfl⟩)
      have heqnΔ : (XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp) : XItem S α ι)
          ∈ Δz := by
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rp) (ctx'.subst rp), List.mem_append_left _
            (List.mem_append_right _ ?_), rfl⟩)
        rw [Decomp.block₂]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      -- the decomposition's context applies the redex's symbol
      obtain ⟨Ds, hctx, hDs⟩ : ∃ Ds : (i : Fin (S.arity f)) → Term S (Hole S α) (S.argSort f i),
          d.ctx = Term.app f rfl Ds ∧ ∀ i, ((Ds i).subst fun _ m => m).subst σ
            = (Cs i).subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        rcases hctx : d.ctx with m | ⟨g, hg, Ds⟩
        · exact absurd hctx (hproper m)
        · have hl : l = Term.app g hg fun i => (Ds i).subst fun _ m => m := by
            rw [← d.inst, hctx, Term.subst_app]
          have hm := hmatch
          rw [hl, Term.subst_app, Term.subst_app, Term.app.injEq] at hm
          have hfg := hm.1
          subst hfg
          exact ⟨Ds, rfl, fun i => congrFun (eq_of_heq hm.2) i⟩
      have hDpub : ∀ i, PubTerm (Ds i) := fun i g hg =>
        d.pubCtx g (by rw [hctx]; exact Occurs.arg Ds i hg)
      have hDholes : ∀ i (q : Sigma (Hole S α)), HoleIn q (Ds i) → q ∈ d.pars := fun i q hq =>
        d.mem_pars_of_holeIn (by rw [hctx]; exact ⟨i, hq⟩)
      -- a public context's value, read at the one index
      have hcval : ∀ {τ : S.Srt} (c : Term S α τ), Val.isubst lv (dsubst vv c)
          = fun _ => c.subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        intro τ c
        funext j
        rw [Subsingleton.elim j i₀, Val.isubst, dsubst, Term.subst_subst]
        rfl
      -- `Rfun = ∅` read under the extended assignment, which the frame does not see
      have hFvars : ∀ q ∈ xFactsStrat Γz, (↑(q.2.1).varFinset : Set (Sigma α))
          ⊆ xPars Γz ∪ xDed Γz := fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq
      have hempty₁ : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) →
          rStar Γz rc₁ lv (xFactsStrat Γz) Γz q.2 = ∅ := fun q hq =>
        (rSet_congr_rc hFvars (fun p hp => hrc₁Γ p (mem_xVars_of_mem_xRcDom hp)) q.2).trans
          (hempty q hq)
      -- each argument of the redex and the matching argument of the decomposition's context
      -- derive one `R`-reduced value from the frame, so the system's equations identify them
      have hargEqv : ∀ i, ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Γz ∧
          XEqv (xSubstSo rc₁ Ψ₀) (((Cs i).subst rcp).subst rc₁) (((Ds i).subst rpc).subst rc₁) ∧
          maxparEqns Γz (xSubstSo rc₁ Ψ₀) ≤ max (maxpar Γz (((Cs i).subst rcp).subst rc₁))
            (maxpar Γz (((Ds i).subst rpc).subst rc₁)) := by
        intro i
        have hd₁ : XDed (xFactsStrat Γz) ((Cs i).subst rcp) (dsubst vv (Cs i)) :=
          xDed_pub_ctx_of_xRules_strat htot (fun g hg => hCspub g (Occurs.arg Cs i hg))
            fun p hp => hrules p (hvarsC p (by
              rw [Term.varFinset_app, Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ i, hp⟩))
        have hd₂ : XDed (xFactsStrat Γz) ((Ds i).subst rpc)
            (dsubstH (fun q => dsubst vv (cf q)) (Ds i)) := by
          refine xDed_subst_holes_of_pub (hDpub i) (allHoles_iff.mpr fun q hq => ?_)
          rw [hrpc]
          have hcfq := hcf q (d.holeIn_of_mem_pars (hDholes i q hq))
          exact xDed_pub_ctx_of_xRules_strat htot hcfq.1 fun p hp =>
            hrules p (hvarsC p (hcfq.2.1 (Finset.mem_coe.mpr hp)))
        have hv : Val.isubst lv (dsubst vv (Cs i))
            = Val.isubst lv (dsubstH (fun q => dsubst vv (cf q)) (Ds i)) := by
          rw [hcval, isubst_dsubstH, ← hDs i, Term.subst_subst]
          funext j
          refine Term.subst_congr_holes (allHoles_iff.mpr fun q hq => ?_)
          beta_reduce
          rw [hcval]
          exact ((hcf q (d.holeIn_of_mem_pars (hDholes i q hq))).2.2.2.1).symm
        exact exists_eqns_of_rSet_empty_on (P := fun q : SVal S α ι => ∀ j, Normal R (q.2 j))
          (fun υ g hg us hnorm i j => normal_of_mem_subterms (hnorm j) (by
            rw [Term.subterms_app]
            exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)))
          hempty₁ hd₁ hd₂ hv (fun j => by rw [hcval]; exact hCsargs i)
      -- the recipes the identification reads are below the hole's, whose `maxpar` bounds them
      have hM₀max : ∀ i, max (maxpar Γz (((Cs i).subst rcp).subst rc₁))
          (maxpar Γz (((Ds i).subst rpc).subst rc₁)) ≤ maxpar Γz (c.sub.subst rc₁) := by
        intro i
        rw [hcsub]
        refine max_le ?_ ?_
        · rw [Term.subst_app, Term.subst_app]
          exact maxpar_le_of_mem_subterms (q := ⟨_, ((Cs i).subst rcp).subst rc₁⟩) (by
            rw [Term.subterms_app]
            exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩))
        · rw [Term.subst_subst]
          refine maxpar_subst_le_of_holes (Ds i) fun q hq => ?_
          rw [hrpc]
          exact maxpar_le_of_mem_subterms (q := ⟨q.1, ((cf q).subst rcp).subst rc₁⟩)
            (Term.mem_subterms_subst rc₁ (Term.mem_subterms_subst rcp
              (hcf q (d.holeIn_of_mem_pars (hDholes i q hq))).2.2.1))
      -- an equation's binders are their own recipes under both assignments
      have hbind : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γz → ∀ p ∈ Zs, rc₂ p.1 p.2 = rc₁ p.1 p.2 := by
        intro Zs υ A B hmem p hpZ
        rw [(hoffΔ p ⟨Zs, ⟨υ, A, B, hΔeqn Zs υ A B hmem⟩, hpZ⟩).1,
          hrc₁Γ p (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hmem hpZ)),
          (hoff p (Or.inr ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩)).1]
      -- so the identification survives the replacement
      have hargEqv' : ∀ i, XEqv (xSubstSo rc₂ Δz)
          (((Cs i).subst rcp).subst rc₁) (((Ds i).subst rpc).subst rc₁) := by
        intro i
        obtain ⟨Ψ₀, hΨ₀, heqv, hbound⟩ := hargEqv i
        exact xEqv_of_unmoved hwf htoteqn hrc₁ hrc₂ hlevel₁ hΨ₀ (le_trans hbound (hM₀max i))
          hrcsame hnosol hbind hΔeqn heqv
      have hC'' : XEqv (xSubstSo rc₂ Δz) (c.sub.subst rc₁) ((d.ctx.subst rpc).subst rc₁) := by
        rw [hcsub, hctx]
        simp only [Term.subst_app]
        exact XEqv.app rfl _ _ hargEqv'
      -- the binders, instantiated by the holes' own recipes
      obtain ⟨σb, -, hσid, hσY⟩ := exists_rc_fam (Γ := Γz) (rc := fun _ y => Term.var y)
        (fun _ _ => rfl) (n := {q : Sigma (Hole S α) // q ∈ d.zs}) (fun k => k.1.1)
        (fun k => Ys k.1) (fun k => ((cf k.1).subst rcp).subst rc₁)
        (fun k k' h => Subtype.ext (hYinj k.1 (List.mem_append_right _ k.2) k'.1
          (List.mem_append_right _ k'.2) h))
        (fun k hc => hYΓ k.1 (List.mem_append_right _ k.2)
          (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))))
      have hσ : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ d.binders Ys →
          σb υ y = Term.var y :=
        fun υ y hn => hσid ⟨υ, y⟩ fun k hk => hn (by
          rw [← hk, Decomp.binders]
          exact List.mem_map.mpr ⟨k.1, k.2, rfl⟩)
      -- a hole's own recipe mentions no variable the replacement moved, and no binder
      have hfix : ∀ q ∈ d.pars, (((cf q).subst rcp).subst rc₂).subst σb
          = ((cf q).subst rcp).subst rc₁ := by
        intro q hq
        rw [Term.subst_subst]
        refine Term.subst_congr fun z hz => ?_
        have hzΓ : z ∈ xPars Γz ∪ xDed Γz := by
          have hz' := hz
          rw [Term.varFinset_subst, Finset.mem_biUnion] at hz'
          obtain ⟨p, hp, hz'⟩ := hz'
          exact hmonoΓ₁ ((hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hq)).2.1
            (Finset.mem_coe.mpr hp)))).1.2 (Finset.mem_coe.mpr hz'))
        rw [hrcsame z (hnosol z hzΓ) (hcfnotin q hq z hz)]
        refine Term.subst_eq_self_of_eq_var fun x hx => hσid x fun k hk => ?_
        have hzV : z ∈ xVars Γz := mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
          (hzΓ.elim (fun h => xPars_subset_xBound _ h) fun h => xDed_subset_xBound _ h))
        by_cases hxV : x ∈ xVars Γz
        · exact hYΓ k.1 (List.mem_append_right _ k.2) (hk ▸ hxV)
        · rw [hrc₁Γ z hzV] at hx
          exact (hoff x (Or.inl hxV)).2 z (fun hzx => hxV (hzx ▸ hzV)) hx
      -- at each hole, the equation's recipe read under the new assignment with the binders
      -- instantiated is the hole's own recipe under the old one
      have hhole : ∀ q ∈ d.pars, (rp q.1 q.2).subst (fun υ x => (rc₂ υ x).subst σb)
          = (rpc q.1 q.2).subst rc₁ := by
        intro q hq
        rw [← Term.subst_subst, hrpc]
        rcases List.mem_append.mp (hpars' q hq) with h | h
        · rcases List.mem_append.mp h with h | h
          · rw [hPls q h]
            exact hfix q hq
          · rw [hYfresh q (List.mem_append_left _ h), Term.subst_var, hrcY q h]
            exact hfix q hq
        · rw [hYfresh q (List.mem_append_right _ h), Term.subst_var,
            (hoffΔ ⟨q.1, Ys q⟩ ⟨d.binders Ys, ⟨_, _, _, heqnΔ⟩, by
              rw [Decomp.binders]
              exact List.mem_map.mpr ⟨q, h, rfl⟩⟩).1, Term.subst_var]
          exact hσY ⟨q, h⟩
      have hL : ((d.ctx.subst rp).subst rc₂).subst σb = (d.ctx.subst rpc).subst rc₁ := by
        rw [Term.subst_subst (d.ctx.subst rp) rc₂ σb, Term.subst_subst d.ctx rp,
          Term.subst_subst d.ctx rpc rc₁]
        exact Term.subst_congr_holes
          (allHoles_iff.mpr fun q hq => hhole q (d.mem_pars_of_holeIn hq))
      have hR : ((ctx'.subst rp).subst rc₂).subst σb = (ctx'.subst rpc).subst rc₁ := by
        rw [Term.subst_subst (ctx'.subst rp) rc₂ σb, Term.subst_subst ctx' rp,
          Term.subst_subst ctx' rpc rc₁]
        exact Term.subst_congr_holes (allHoles_iff.mpr fun q hq => hhole q (hctx'vars q hq))
      have hstep : XEqv (xSubstSo rc₂ Δz) ((d.ctx.subst rpc).subst rc₁)
          ((ctx'.subst rpc).subst rc₁) := by
        have h := XEqv.step (Γ := xSubstSo rc₂ Δz) (List.mem_map.mpr ⟨_, heqnΔ, rfl⟩) σb hσ
        rwa [hL, hR] at h
      exact xLinkStep_context_of_rc hrc₁Γ (hrclink (hC''.trans hstep)) hoff hoffΔ
    exact ⟨Or.inl ⟨.mk hR d hproper ctx' hctx'pub hctx'inst hctx'vars rp Ys hrulesls hYfresh
      hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      habs.2.1 habs.2.2,
      hlevelsΔ,
      fun Zs υ A B hmem => soAvoids_of_rcOff hoffΔ
        (fun p hpZ => ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩),
      dedLevel_xVnps_le_context₂ d hres hstrat hwf hrulesls hYfresh hlegls hYΓ hsupp hxs hμvars
        (fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xValVars hc)),
      fun Ψ hΨΓ htoteq ν w hempty => rStar_eq_empty_context₂_of_move d hwf htot hX₀d hΨΓ htoteq
        hfrΓ hrc hlevel hrc₁Γ hrcmax hrcmove hlv'abs
        (fun q hq => hagreef _ le_rfl q hq) hempty,
      Γ₁, _, rfl,
      hcov₂ hQ ⟨hR, hproper, hctx'pub, hctx'inst, hctx'vars, hrulesls, hYfresh, hunif, hμ,
        hsupp, hxs, hlegls, hcovls, hYnewf, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh,
        hμvars, habs.2.1, habs.2.2⟩⟩,
      hrcokf, hsatf, hltf, hlink⟩
  · -- `Context-1`: the step adds the rule that derives the reduct
    have hΓsub : ∀ it ∈ Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂,
        it ∈ Γ₁ ++ d.block₁ Ys rp rp' r ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂ := by
      intro it hit'
      rcases List.mem_append.mp hit' with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_right _ h
    have hlegf : XRulesLegal (Γ₁ ++ d.block₁ Ys rp rp' r ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      xRulesLegal_context₁ d hproper hsameH hYfresh
        (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hlegls hwf hstrat
    have hparsf : xPars (Γ₁ ++ d.block₁ Ys rp rp' r ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        ⊆ xPars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      simp only [xPars_append, Decomp.xPars_block₁]
      intro p hp
      simp only [Set.mem_union, Set.mem_empty_iff_false, or_false] at hp ⊢
      tauto
    have hrcov : ∀ p ∈ r.varFinset,
        p ∉ xCovered (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      fun p hp hc => hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp)))
        (mem_xVars_of_mem_xCovered hc)
    have hstratf := xRuleOkOn_context₁ (Γ₁ := Γ₁)
      (Γ₂ := (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rcp := rp) (rcp' := rp')
      (Ys := Ys) d hproper hrcov hstrat
    have hΓext := solSo_not_mem_context₁ (r := r) d hsameH hYfresh
      (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2) hlegls hYΓ hwf hsig
    -- the reduct's own variables, and the normality the minimal redex leaves below it
    -- the recipe the step offers: public, and over variables the old assignment already resolves
    have hNpub : PubTerm (d.ctx.subst rp') :=
      (recipeIn_ctx (V := Set.univ) d
        (fun q hq => ⟨by rw [hsameH q (List.mem_append_left _ hq)]; exact (hlegls q hq).1,
          fun p _ => Set.mem_univ p⟩)
        (fun q hq => ⟨by
            rw [hsameH q (List.mem_append_right _ hq), hYfresh q (List.mem_append_left _ hq)]
            exact pubTerm_var _,
          fun p _ => Set.mem_univ p⟩)
        (fun q hq => ⟨(hzpub q hq).1, fun p _ => Set.mem_univ p⟩)).1
    have hNvars := hNvarsOf d.ctx rp' (fun q hq => d.mem_pars_of_holeIn hq)
      (fun q hq => hsameH q (List.mem_append_left _ hq)) (fun q hq p hp => by
        rcases List.mem_append.mp hq with h | h
        · obtain rfl := hrp' q hq p hp
          exact Or.inr (hYrecipe q h)
        · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
          exact absurd hp (Finset.notMem_empty p))
    have hPls' : ∀ q ∈ d.ls, ∃ w : α q.1,
        (⟨q.1, w⟩ : Sigma α) ∈ (Term.app f rfl Cs).varFinset ∧ rp' q.1 q.2 = rcp q.1 w := by
      intro q hq
      obtain ⟨w, hw, hrp⟩ := hPlsw q hq
      exact ⟨w, hw, by rw [hsameH q (List.mem_append_left _ hq), hrp]⟩
    have hcmp := not_mem_subterms_and_subset_of_isProperSubterm
      (isProperSubterm_rc_ctx (rr := rp') (rc' := rc₁) (D := d.ctx) d
        (fun q hq => d.mem_pars_of_holeIn hq) hPls' (fun q hq p hp => by
          rcases List.mem_append.mp hq with h | h
          · obtain rfl := hrp' q hq p hp
            rw [hYrc₁ q h]
            exact ((hcfproper q (hyzp q hq)).subst rcp).subst rc₁
          · rw [varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2] at hp
            exact absurd hp (Finset.notMem_empty p)))
    have hMN : ∀ p ∈ (d.ctx.subst rp').varFinset,
        (⟨S.resSort f, c.sub.subst rc₁⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc₁ p.1 p.2).subterms := by
      intro p hp
      rw [hcsub]
      exact hcmp.1 p hp
    have hmaxN : ∀ {ι' : Type} {Δ : XSystem S α ι'},
        maxpar Δ ((d.ctx.subst rp').subst rc₁) ≤ maxpar Δ (c.sub.subst rc₁) := by
      intro ι' Δ
      rw [hcsub, maxpar, maxpar]
      exact Finset.sup_mono hcmp.2
    -- the redex reduces to the reduct the offered recipe derives
    have hredex : ∀ i : ι, Relation.ReflTransGen (Step R) (c.subVal i)
        (Val.isubst (updSubst lv₁ hh c.subVal)
          (fun _ => r : Val S α ι (S.resSort f)) i) := by
      intro i
      have h1 : c.subVal i
          = (Term.app f rfl Cs).subst (fun υ y => Val.isubst lv (vv υ y) i) := by
        rw [hcsubVal, Val.isubst, dsubst, Term.subst_subst]
        rfl
      have h2 : Val.isubst (updSubst lv₁ hh c.subVal)
          (fun _ => r : Val S α ι (S.resSort f)) i = r.subst σ := congrFun (hlv₂m r hrvars) i
      rw [h1, h2, Subsingleton.elim i i₀, ← hmatch]
      exact Relation.ReflTransGen.single (Step.rule σ hR)
    -- and the assignment the step moves to
    have hrnormσ : Normal R (r.subst σ) := normal_subst_of_rsub d hnormpars hrsub
    have hmove : ∀ i : ι, c.subVal i
        ≠ Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => r : Val S α ι (S.resSort f)) i := by
      intro i hceq
      rw [hsubl i, congrFun (hlv₂m r hrvars) i] at hceq
      exact (hterm (S.resSort f)).irrefl (hceq ▸ Step.rule σ hR)
    obtain ⟨rc₂, lv', hrc₂, hrun', hoff', hred', hrcsame, hrcmove, hrcmax, hstable, hrclink,
      hmoved⟩ :=
      exists_xSatBy_context (Γf := Γ₁ ++ d.block₁ Ys rp rp' r ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        (N := d.ctx.subst rp') (uv := fun _ => r) (pat := l) (tgt := r)
        (lv₁ := updSubst lv₁ hh c.subVal)
        c hwf hstrat hres hrc₁ htot hlevel₁ hΓsub hlegf hparsf hstratf hΓext hsat₁ hRE
        hsolnorm
        (fun hc => hWfresh (Or.inl hc)) (fun hc => hhfresh (Or.inl hc)) hit hNpub hNvars hMN
        hmaxN (fun rc'' lv'' _ _ => xDed_offered_context₁ d Ys rp rp' rc'' lv'') hredex hterm
        hholeocc hmove hlv₂Γ
        (updSubst_self lv₁ hh c.subVal) hnorm₀ hkey₀
        (fun p hp => hlfresh p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp))))
    -- the unifier is well formed for the system the step builds: the block resolves nothing
    have hsolv : ∀ p ∈ xSolved (Γ₁ ++ d.block₁ Ys rp rp' r ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
        p ∈ xSolved (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      intro p hp
      obtain ⟨it, hit, hsv⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hit with h | h
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_map.mpr ⟨it, List.mem_append_left _ h, hsv⟩
        · exfalso
          rw [Decomp.block₁] at h
          rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
              exact absurd hsv (by simp [XItem.solvedVar])
            · obtain ⟨q, -, rfl⟩ := List.mem_map.mp h
              exact absurd hsv (by simp [XItem.solvedVar])
          · rcases List.mem_cons.mp h with rfl | h
            · exact absurd hsv (by simp [XItem.solvedVar])
            · obtain rfl : it = XItem.eqn (d.binders Ys) (d.ctx.subst rp) (d.ctx.subst rp') := by
                simpa using h
              exact absurd hsv (by simp [XItem.solvedVar])
      · exact List.mem_map.mpr ⟨it, List.mem_append_right _ h, hsv⟩
    have hμ : FoOk μ (Γ₁ ++ d.block₁ Ys rp rp' r ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := fun p hp =>
      hsupp p fun hc => hxsfresh p hc (xSolved_subset_xIntro _ (hsolv p hp))
    -- the unification equations, read at the assignment the step starts from
    -- the moved assignment keeps the matcher at the rule's own variables
    have hlv'l : ∀ p ∈ l.varFinset, lv' p.1 p.2 = fun _ => σ p.1 p.2 := by
      intro p hp
      rw [hoff' p.1 p.2 fun X hX => hlfresh p hp (mem_xVars_of_ded hX)]
      exact hlv₂l p hp
    have hunif' : ∀ q ∈ d.ls, Val.isubst lv' (tv q.1 q.2)
        = Val.isubst lv' (fun _ => q.2 : Val S α ι q.1) := by
      intro q hq
      have hnq : ∀ i : ι, Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) i) := by
        intro i
        rw [hunif₂ q hq, congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]
        exact hnormpars q (hlsp q hq)
      have h1 : Val.isubst lv' (tv q.1 q.2)
          = Val.isubst (updSubst lv₁ hh c.subVal) (tv q.1 q.2) :=
        isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hnq
      have h2 : Val.isubst lv' (fun _ => q.2 : Val S α ι q.1)
          = Val.isubst (updSubst lv₁ hh c.subVal) (fun _ => q.2) := by
        refine isubst_congr_of_vars fun p hp => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
        have hpl : p ∈ l.varFinset :=
          Finset.mem_coe.mp (hholevars q (hlsp q hq) (Finset.mem_coe.mpr (by simpa using hi)))
        rw [hlv'l p hpl, hlv₂l p hpl]
      rw [h1, h2, hunif₂ q hq]
    have hlv'abs : compFo μ lv' = lv' := habs.1 lv' hunif'
    -- the block's normalisation conditions at the moved assignment
    have hysnorm : ∀ q ∈ d.ys, ∀ i : ι,
        Normal R ((q.2).subst fun ν z => lv' ν z i) := by
      intro q hq i
      have hqp : q ∈ d.pars := by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_right _ hq)
      have h1 : (q.2).subst (fun ν z => lv' ν z i) = (q.2).subst σ :=
        Term.subst_congr fun p hp =>
          congrFun (hlv'l p (Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr hp)))) i
      rw [h1]
      exact hnormpars q hqp
    have hrnorm : ∀ i : ι, Normal R (r.subst fun ν z => lv' ν z i) := by
      intro i
      have h1 : r.subst (fun ν z => lv' ν z i) = r.subst σ :=
        Term.subst_congr fun p hp =>
          congrFun (hlv'l p (Finset.mem_coe.mp (hrvars (Finset.mem_coe.mpr hp)))) i
      rw [h1]
      exact hrnormσ
    -- and the strict drop at the constraint the step was guessed from
    have hstrict : MultiLt R
        (tMulti R lv' (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂))
        (tMulti R lv (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)) := by
      obtain ⟨j, hj⟩ := hmoved
      have hcon : tMulti R (updSubst lv₁ hh c.subVal)
            (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          = tMulti R lv (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
        refine tMulti_congr_lv fun q hq => isubst_congr_of_vars fun p hp => ?_
        obtain ⟨it', hit', hq'⟩ := List.mem_flatMap.mp hq
        exact hlv₂Γ p (mem_xVars_of_mem_xValVars
          (Set.mem_biUnion hit' (vars_subset_valVars_of_mem_measVals hq' hp)))
      rw [← hcon]
      refine multiLt_tMulti_context hred' ⟨j, ?_, ?_⟩
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j]
        exact hj
      · rw [congrFun (hlv₂Γ _ hx₀Γ) j, Subsingleton.elim j i₀]
        exact hnn
    -- nothing the old system resolves is named by a rule's recipe
    -- so the recipes the holes' contexts name have not moved, and neither have the fresh variables'
    have hrcfix : ∀ q ∈ d.ys, ∀ z ∈ ((cf q).subst rcp).varFinset, rc₂ z.1 z.2 = rc₁ z.1 z.2 := by
      intro q hq z hz
      have hqp : q ∈ d.pars := by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_right _ hq)
      refine hrcsame z (fun M hM => ?_) (hcfnotin q hqp z hz)
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hz
      obtain ⟨p, hp, hz'⟩ := hz
      refine hnosol z ?_ M hM
      exact hmonoΓ₁
        ((hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hqp)).2.1
          (Finset.mem_coe.mpr hp)))).1.2 (Finset.mem_coe.mpr hz'))
    have hrc₂Y : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = rc₁ q.1 (Ys q) := by
      intro q hq
      have hqp : q ∈ d.pars := by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_right _ hq)
      exact hrcsame (⟨q.1, Ys q⟩ : Sigma α)
        (fun M hM => hYΓ q (List.mem_append_left _ hq)
          (mem_xVars_of_mem_xIntro (Set.mem_biUnion hM (by simp))))
        (hYnotin q hq)
    -- the prefix the block is inserted at runs under the moved assignment
    have hrun₁ : XRunsFrom E R false rc₂ lv' (Γ₁ ++ d.block₁ Ys rp rp' r ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) [] Γ₁ :=
      (XRunsFrom_append _ _ _ _).mp hrun' |>.1
    -- the block's own two conditions at the moved pair
    have hys : ∀ q ∈ d.ys, XItemOk E R false rc₂ lv'
        (Γ₁ ++ d.block₁ Ys rp rp' r ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        Γ₁ (XItem.ded (Ys q) (fun _ => q.2) : XItem S α ι) := by
      intro q hq
      have hqp : q ∈ d.pars := by
        rw [Decomp.pars]
        exact List.mem_append_left _ (List.mem_append_right _ hq)
      have hcfq := hcf q (d.holeIn_of_mem_pars hqp)
      obtain ⟨y, hy⟩ := d.exists_var_of_mem (List.mem_append_left _ hq)
      have hopen : XRecipeOpen Γ₁ ((cf q).subst rcp) :=
        recipeIn_subst hcfq.1 fun p hp => (hlegvv p (hvarsC p (hcfq.2.1 hp))).1
      have hrcY : rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := by
        rw [hrc₂Y q hq, hYrc₁ q hq]
        exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
      have hyl : (⟨q.1, y⟩ : Sigma α) ∈ l.varFinset :=
        Finset.mem_coe.mp (hholevars q hqp (Finset.mem_coe.mpr (by
          rw [hy, Term.varFinset_var]
          exact Finset.mem_singleton_self _)))
      have hdvold : Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q))
          = fun _ => σ q.1 y := by
        rw [hdvσ q hqp, hy, Term.subst_var]
      have hnσ : Normal R (σ q.1 y) := by
        have h4 := hnormpars q hqp
        rwa [hy, Term.subst_var] at h4
      have hval : Val.isubst lv' (dsubst vv (cf q)) = lv' q.1 y := by
        have hn : ∀ i : ι,
            Normal R (Val.isubst (updSubst lv₁ hh c.subVal) (dsubst vv (cf q)) i) := by
          intro i
          rw [hdvold]
          exact hnσ
        rw [isubst_eq_of_normal (fun p _ i => hred' p.1 p.2 i) hn, hdvold,
          hlv'l (⟨q.1, y⟩ : Sigma α) hyl]
      rw [hy]
      refine xItemOk_ded_hole (c := cf q) (ρ := rcp) (vs := vv) hcfq.1 (fun p hp => ?_)
        (RcOk.mono hparsf hrc₂) hrcY ?_ hval
      · exact hΓsub _ (hrules p (hvarsC p (hcfq.2.1 hp)))
      · rw [hrcY]
        exact xRecipe_subst (RcOk.mono hparsΓ₁ hrc₂) hrun₁ hopen
    have hls : ∀ q ∈ d.ls, XItemOk E R false rc₂ lv'
        (Γ₁ ++ d.block₁ Ys rp rp' r ++
          (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        Γ₁ (XItem.norm (fun _ => q.2) : XItem S α ι) := by
      intro q hq
      refine xItemOk_norm_hole (lv := updSubst lv₁ hh c.subVal)
        (fun p _ i => hred' p.1 p.2 i) fun i => ?_
      rw [congrFun (hlv₂m (q.2) (hholevars q (hlsp q hq))) i]
      exact hnormpars q (hlsp q hq)
    -- the system the step builds is satisfied by the pair it leaves
    have hsatnew := xSatBy_block₁ hrun' hys hls
    -- the holes' variables are fresh for the system, and so are the unifier's
    refine ⟨xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r ++
        (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ,
      rc₂, lv', ?_⟩
    -- the fresh variables avoid the unifier's support too, its variables being the system's or
    -- the holes' own
    have hYnewf : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xVars (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, (↑(q'.2).varFinset : Set (Sigma α)) := by
      intro q hq hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · exact hYnew q hq (Or.inl hc)
        · obtain ⟨q', hq', hp'⟩ := hxs _ hc
          rcases hp' with hp' | hp'
          · exact hYnew q hq (Or.inl (mem_xVars_of_mem_xCovered (by
              rw [xCovered_append]
              exact Or.inl (hcovls q' hq' hp'))))
          · exact hYnew q hq (Or.inr (Set.mem_biUnion (hlsp q' hq') hp'))
      · exact hYnew q hq (Or.inr hc)
    have hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset,
        p ∉ xSolved (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      fun q hq p hp hc => hqfresh q hq p hp
        (mem_xVars_of_mem_xIntro (xSolved_subset_xIntro _ hc))
    obtain ⟨hstepf, hrcokf, hsatf, hltf⟩ :=
      comp_context₁ hR d hproper hrsub rp rp' zc Ys hrulesls hYfresh hsameH hzpub hzc hzfix
        hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hrc₂ (fun _ _ => rfl) hlv'abs hsatnew hysnorm hrnorm habs.2.1 habs.2.2
        hstrict
    -- the assignment the step moves to is the old one on the frame below the designated
    -- constraint's arity. The set it is read over has to be closed under the rules of the system
    -- the step *builds*, and that system has one more rule than the old: the one it publishes,
    -- whose `maxpar` the cut does reach (`maxpar_ctx_subst_le`) and whose value is the rewrite
    -- rule's right-hand side. So the set is enlarged by `var(r)`, which costs nothing — §4.1's
    -- renaming convention makes those variables fresh, so no constraint of the system asks for
    -- one and the two conditions on the set's members hold there vacuously
    have hagreef : ∀ k ≤ dedLevel (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
        (⟨τ₀, X₀⟩ : Sigma α),
        ∀ q ∈ xFactsBelow (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k,
          ∀ p ∈ Val.vars q.2.2, lv' p.1 p.2 = lv p.1 p.2 := by
      intro k hk q hq p hp
      have hclosed := hstable k (xFrameVars (Γ₁
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k
          ∪ (↑r.varFinset : Set (Sigma α)))
        fun p' hp' X hitX => by
          rcases hp' with hp' | hp'
          · have hlt := dedLevel_lt_of_mem_xFrameVars hstrat htot hres hp' hitX
            refine ⟨fun hc => absurd (hc ▸ hlt) (by omega), by omega,
              fun ν M u hrule hle z hz => ?_⟩
            rcases xRule_block₁ d hrule with hold | hpub
            · exact Or.inl ⟨ν, M, u, hold, hle, hz⟩
            · rw [XItem.know.injEq] at hpub
              obtain ⟨rfl, -, hu⟩ := hpub
              rw [eq_of_heq hu] at hz
              obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
              exact Or.inr hi
          · -- a variable of the reduct is fresh for the system, so no constraint asks for it
            exfalso
            refine hlfresh p' (Finset.mem_coe.mp (hrvars hp')) (mem_xVars_of_mem_xValVars ?_)
            refine Set.mem_biUnion hitX (Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, ?_⟩)
            rw [Term.varFinset_var]
            exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
      have hpv : p ∈ xFrameVars (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) k :=
        ⟨q.1, q.2.1, q.2.2, xRule_of_mem_xFactsStrat hq.1, hq.2.1, hp⟩
      rw [hclosed p (Or.inl hpv)]
      exact hlv₂Γ p (mem_xVars_of_mem_xValVars (xFrameVars_subset_xValVars hpv))
    -- the block binds only fresh constraints, so the levels are the old ones
    have hfrΓ : ∀ jt ∈ d.block₁ (ι := ι) Ys rp rp' r, ∀ p : Sigma α,
        XItem.dedVar jt = some p →
        p ∉ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) := by
      intro jt hjt p hp
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
      exact fun hc => hYnewf q (List.mem_append_left _ hq) (Or.inl (Or.inl
        (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))))
    have hX₀d : (⟨τ₀, X₀⟩ : Sigma α) ∈ xDed (Γ₁
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
      List.mem_map.mpr ⟨_, hit, rfl⟩
    have hrvarsls : ∀ p ∈ r.varFinset, ∃ q ∈ d.ls, p ∈ (q.2).varFinset := by
      rcases hrsub with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
      · exact fun p hp => ⟨q, hq, Term.varFinset_subset_of_mem_subterms hsub hp⟩
      · intro p hp
        rw [hcl] at hp
        exact absurd hp (by simp)
    have hYnew'f : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
        xIntro (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ∪ {p : Sigma α | p ∈ xs} := by
      intro q hq hc
      rcases hc with hc | hc
      · exact hYnewf q hq (Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc)))
      · exact hYnewf q hq (Or.inl (Or.inr hc))
    have hwfΔ := xSysWF_context₁ (μ := μ) (xs := xs) (d := d) hwf hrvarsls hsameH hYfresh
      (fun q hq => pubClosed_of_pubCst (hzpub q hq))
      hlegls hunif hcovls hYnew'f hYinj hxsnd hxsfresh
    -- the constraints and the records of the old system survive, and no parameter is published
    have hdedmono : ∀ p : Sigma α,
        p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro p hp
      rw [xDed_append, xDed_substFo]
      obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
      exact Or.inl (List.mem_map.mpr ⟨it, hΓsub it hit', hd⟩)
    have hsolmono : ∀ p : Sigma α,
        p ∈ xSolvedSo (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        p ∈ xSolvedSo (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro p hp
      obtain ⟨it, hit', hs⟩ := List.mem_map.mp hp
      refine List.mem_map.mpr ⟨XItem.substFo μ it, List.mem_append_left _
        (List.mem_map.mpr ⟨it, hΓsub it hit', rfl⟩), ?_⟩
      rw [show XItem.solvedSo (XItem.substFo μ it) = XItem.solvedSo it from by
        cases it <;> rfl]
      exact hs
    have hdedY : ∀ q ∈ d.ys, (⟨q.1, Ys q⟩ : Sigma α) ∈ xDed (xSubstFo μ
        (Γ₁ ++ d.block₁ Ys rp rp' r
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      intro q hq
      rw [xDed_append, xDed_substFo]
      refine Or.inl (List.mem_map.mpr ⟨XItem.ded (Ys q) (fun _ => q.2), ?_, rfl⟩)
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [Decomp.block₁]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    have hfix₂ : ∀ q : Sigma α,
        q ∉ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) →
        q ∉ xSolvedSo (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) →
        rc₂ q.1 q.2 = rc q.1 q.2 := by
      intro q hqd hqs
      have hqΓ : q ∉ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) :=
        fun hc => hqd (hdedmono q hc)
      have h₁ : rc₂ q.1 q.2 = rc₁ q.1 q.2 := by
        by_contra hne
        rcases hrcmove q (fun M hM => hqs (List.mem_map.mpr ⟨_, hM, rfl⟩)) hne with heq | hgt
        · exact hqΓ (heq ▸ hX₀d)
        · rw [dedLevel_eq_zero_of_not_mem hqΓ] at hgt
          omega
      rw [h₁]
      exact hrc₁off q fun k hc => hqd (hc ▸ hdedY k.1 k.2)
    have hdedinv : ∀ p : Sigma α, p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) →
        p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ∨
          ∃ q ∈ d.ys, p = (⟨q.1, Ys q⟩ : Sigma α) := by
      intro p hp
      rw [xDed_append, xDed_substFo] at hp
      rcases hp with hp | hp
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        rcases List.mem_append.mp hit' with hj | hj
        · rcases List.mem_append.mp hj with hj | hj
          · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_left _ hj, hd⟩)
          · exact Or.inr (dedVar_of_mem_block₁ d it hj p hd)
        · exact Or.inl (List.mem_map.mpr ⟨it, List.mem_append_right _ hj, hd⟩)
      · obtain ⟨it, hit', hd⟩ := List.mem_map.mp hp
        obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit'
        exact absurd hd (by simp [XItem.dedVar])
    -- and every variable an equation of the new system binds is one the assignment keeps clear of
    have hbind : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ →
        ∀ p ∈ Zs, XRcAway (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p := by
      intro Zs υ A B hmem p hpZ
      rcases List.mem_append.mp hmem with hj | hj
      · rcases List.mem_append.mp (mem_eqn_of_mem_xSubstFo hj) with hk | hk
        · rcases List.mem_append.mp hk with hk | hk
          · exact Or.inr ⟨Zs, ⟨υ, A, B, List.mem_append_left _ hk⟩, hpZ⟩
          · rw [Decomp.block₁] at hk
            rcases List.mem_append.mp hk with hk | hk
            · rcases List.mem_append.mp hk with hk | hk
              · rw [Decomp.constraints] at hk
                obtain ⟨q, -, heq⟩ := List.mem_map.mp hk
                exact absurd heq (by simp)
              · rw [Decomp.norms] at hk
                obtain ⟨q, -, heq⟩ := List.mem_map.mp hk
                exact absurd heq (by simp)
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
              rcases hk with heq | heq
              · exact absurd heq (by simp)
              · obtain ⟨rfl, -, -, -⟩ := XItem.eqn.injEq .. ▸ heq
                have hpZ' : p ∈ d.zs.map (fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)) := hpZ
                obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpZ'
                exact Or.inl (hYΓ q (List.mem_append_right _ hq))
        · exact Or.inr ⟨Zs, ⟨υ, A, B, List.mem_append_right _ hk⟩, hpZ⟩
      · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
        exact absurd heq (by simp)
    -- so it keeps clear of what it kept clear of, which is what the equations ask
    have hoffΔ : ∀ p : Sigma α,
        (∃ Zs ∈ xBinders (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ++ xRecordsFo xs μ), p ∈ Zs) →
        rc₂ p.1 p.2 = Term.var p.2 ∧
          ∀ q : Sigma α, q ≠ p → p ∉ (rc₂ q.1 q.2).varFinset := by
      intro p hp
      obtain ⟨hppar, hpded, -⟩ := not_mem_of_rcAway hwfΔ (Or.inr hp)
      obtain ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩ := hp
      have hpΓ : XRcAway (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p :=
        hbind Zs υ A B hmem p hpZ
      have hpsolΓ := (not_mem_of_rcAway hwf hpΓ).2.2
      refine ⟨by rw [hfix₂ p hpded hpsolΓ]; exact (hoff p hpΓ).1, fun q hqne hq => ?_⟩
      by_cases hqd : q ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ)
      · exact hppar ((recipeIn_of_xSatBy hsatf hqd).2 (Finset.mem_coe.mpr hq))
      by_cases hqs : q ∈ xSolvedSo (Γ₁
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
      · exact hppar ((recipeIn_of_mem_xSolvedSo hwfΔ hsatf hrcokf (hsolmono q hqs)).2
          (Finset.mem_coe.mpr hq))
      · rw [hfix₂ q hqd hqs] at hq
        exact (hoff p hpΓ).2 q hqne hq
    -- each recipe of the new system needs no parameter published after its own constraint
    have hlevel₂ : ∀ p ∈ xDed (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂),
        maxpar (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) (rc₂ p.1 p.2)
          ≤ dedLevel (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) p :=
      fun p hp => by
        refine le_trans (hrcmax p fun M hM => not_mem_xSolvedSo_of_mem_xDed hwf hp
          (List.mem_map.mpr ⟨_, hM, rfl⟩)) ?_
        rw [hrc₁Γ p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hp)))]
        exact hlevel p hp
    have hrcYo : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := by
      intro q hq
      rw [hrc₂Y q hq, hYrc₁ q hq]
      exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
    have hboundY : ∀ q ∈ d.ys,
        maxpar (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          (rc₂ q.1 (Ys q)) ≤ nPars Γ₁ := by
      intro q hq
      rw [hrcYo q hq, maxpar_subst]
      refine Finset.sup_le fun z hz => ?_
      rcases (hcfopen q (hyzp q (List.mem_append_left _ hq))).2 (Finset.mem_coe.mpr hz) with h | h
      · rw [hrc₂ z (hparsΓ₁ h), maxpar_var, parLevel_append_of_mem Γ₁ _ z h]
        exact parLevel_le_nPars Γ₁ z
      · refine le_trans (hlevel₂ z ?_) ?_
        · rw [xDed_append]
          exact Or.inl h
        · rw [dedLevel_append_of_mem Γ₁ _ z h]
          exact dedLevel_le_nPars Γ₁ z
    have hlevelsΔ : ∀ p ∈ xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ),
        maxpar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
          ++ xRecordsFo xs μ) (rc₂ p.1 p.2)
          ≤ dedLevel (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
            ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂)
            ++ xRecordsFo xs μ) p := by
      intro p hp
      rw [maxpar_insert_substFo (par_eq_none_of_mem_block₁ d)]
      rcases hdedinv p hp with hpΓ | ⟨q, hq, rfl⟩
      · rw [dedLevel_insert_substFo (par_eq_none_of_mem_block₁ d) hfrΓ hpΓ]
        exact hlevel₂ p hpΓ
      · rw [dedLevel_substFo_records, dedLevel_append_block (par_eq_none_of_mem_block₁ d)
          (fun hc => hYΓ q (List.mem_append_left _ hq) (mem_xVars_of_mem_xIntro
            (xBound_subset_xIntro _ (xDed_subset_xBound _ (by rw [xDed_append]; exact Or.inl hc)))))
          (List.mem_map.mpr ⟨XItem.ded (Ys q) (fun _ => q.2), List.mem_append_left _
            (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩)), rfl⟩)]
        exact hboundY q hq
    -- **The link**, as in the `Context-2` branch: the equation the block records now identifies
    -- the decomposition's context over the holes' recipes with the same context over the recipe
    -- the step publishes, which is the reduct's recipe.
    have hlink : XLinkStep rc (Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) rc₂
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
          ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ) := by
      let Γz : XSystem S α ι := Γ₁ ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂
      set Δz : XSystem S α ι := xSubstFo μ (Γ₁ ++ d.block₁ Ys rp rp' r
        ++ (XItem.ded X₀ (fun _ => Term.var x₀) : XItem S α ι) :: Γ₂) ++ xRecordsFo xs μ with hΔz
      obtain ⟨rpc₁, hrpc₁⟩ : ∃ rr : Subst S (Hole S α) α,
          ∀ q : Sigma (Hole S α), rr q.1 q.2 = (cf q).subst rcp :=
        ⟨fun υ m => (cf ⟨υ, m⟩).subst rcp, fun _ => rfl⟩
      have hΔeqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γz → (XItem.eqn Zs A B : XItem S α ι) ∈ Δz :=
        fun Zs υ A B h => List.mem_append_left _
          (List.mem_map.mpr ⟨XItem.eqn Zs A B, hΓsub _ h, rfl⟩)
      have heqnΔ : (XItem.eqn (d.binders Ys) (d.ctx.subst rp) (d.ctx.subst rp') : XItem S α ι)
          ∈ Δz := by
        refine List.mem_append_left _ (List.mem_map.mpr
          ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rp) (d.ctx.subst rp'), List.mem_append_left _
            (List.mem_append_right _ ?_), rfl⟩)
        rw [Decomp.block₁]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      -- the decomposition's context applies the redex's symbol
      obtain ⟨Ds, hctx, hDs⟩ : ∃ Ds : (i : Fin (S.arity f)) → Term S (Hole S α) (S.argSort f i),
          d.ctx = Term.app f rfl Ds ∧ ∀ i, ((Ds i).subst fun _ m => m).subst σ
            = (Cs i).subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        rcases hctx : d.ctx with m | ⟨g, hg, Ds⟩
        · exact absurd hctx (hproper m)
        · have hl : l = Term.app g hg fun i => (Ds i).subst fun _ m => m := by
            rw [← d.inst, hctx, Term.subst_app]
          have hm := hmatch
          rw [hl, Term.subst_app, Term.subst_app, Term.app.injEq] at hm
          have hfg := hm.1
          subst hfg
          exact ⟨Ds, rfl, fun i => congrFun (eq_of_heq hm.2) i⟩
      have hDpub : ∀ i, PubTerm (Ds i) := fun i g hg =>
        d.pubCtx g (by rw [hctx]; exact Occurs.arg Ds i hg)
      have hDholes : ∀ i (q : Sigma (Hole S α)), HoleIn q (Ds i) → q ∈ d.pars := fun i q hq =>
        d.mem_pars_of_holeIn (by rw [hctx]; exact ⟨i, hq⟩)
      -- a public context's value, read at the one index
      have hcval : ∀ {τ : S.Srt} (c : Term S α τ), Val.isubst lv (dsubst vv c)
          = fun _ => c.subst fun υ y => Val.isubst lv (vv υ y) i₀ := by
        intro τ c
        funext j
        rw [Subsingleton.elim j i₀, Val.isubst, dsubst, Term.subst_subst]
        rfl
      -- `Rfun = ∅` read under the extended assignment, which the frame does not see
      have hFvars : ∀ q ∈ xFactsStrat Γz, (↑(q.2.1).varFinset : Set (Sigma α))
          ⊆ xPars Γz ∪ xDed Γz := fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq
      have hempty₁ : ∀ q : SVal S α ι, (∀ i, Normal R (q.2 i)) →
          rStar Γz rc₁ lv (xFactsStrat Γz) Γz q.2 = ∅ := fun q hq =>
        (rSet_congr_rc hFvars (fun p hp => hrc₁Γ p (mem_xVars_of_mem_xRcDom hp)) q.2).trans
          (hempty q hq)
      -- each argument of the redex and the matching argument of the decomposition's context
      -- derive one `R`-reduced value from the frame, so the system's equations identify them
      have hargEqv : ∀ i, ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Γz ∧
          XEqv (xSubstSo rc₁ Ψ₀) (((Cs i).subst rcp).subst rc₁) (((Ds i).subst rpc₁).subst rc₁) ∧
          maxparEqns Γz (xSubstSo rc₁ Ψ₀) ≤ max (maxpar Γz (((Cs i).subst rcp).subst rc₁))
            (maxpar Γz (((Ds i).subst rpc₁).subst rc₁)) := by
        intro i
        have hd₁ : XDed (xFactsStrat Γz) ((Cs i).subst rcp) (dsubst vv (Cs i)) :=
          xDed_pub_ctx_of_xRules_strat htot (fun g hg => hCspub g (Occurs.arg Cs i hg))
            fun p hp => hrules p (hvarsC p (by
              rw [Term.varFinset_app, Finset.mem_biUnion]
              exact ⟨i, Finset.mem_univ i, hp⟩))
        have hd₂ : XDed (xFactsStrat Γz) ((Ds i).subst rpc₁)
            (dsubstH (fun q => dsubst vv (cf q)) (Ds i)) := by
          refine xDed_subst_holes_of_pub (hDpub i) (allHoles_iff.mpr fun q hq => ?_)
          rw [hrpc₁]
          have hcfq := hcf q (d.holeIn_of_mem_pars (hDholes i q hq))
          exact xDed_pub_ctx_of_xRules_strat htot hcfq.1 fun p hp =>
            hrules p (hvarsC p (hcfq.2.1 (Finset.mem_coe.mpr hp)))
        have hv : Val.isubst lv (dsubst vv (Cs i))
            = Val.isubst lv (dsubstH (fun q => dsubst vv (cf q)) (Ds i)) := by
          rw [hcval, isubst_dsubstH, ← hDs i, Term.subst_subst]
          funext j
          refine Term.subst_congr_holes (allHoles_iff.mpr fun q hq => ?_)
          beta_reduce
          rw [hcval]
          exact ((hcf q (d.holeIn_of_mem_pars (hDholes i q hq))).2.2.2.1).symm
        exact exists_eqns_of_rSet_empty_on (P := fun q : SVal S α ι => ∀ j, Normal R (q.2 j))
          (fun υ g hg us hnorm i j => normal_of_mem_subterms (hnorm j) (by
            rw [Term.subterms_app]
            exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)))
          hempty₁ hd₁ hd₂ hv (fun j => by rw [hcval]; exact hCsargs i)
      -- the recipes the identification reads are below the hole's, whose `maxpar` bounds them
      have hM₀max : ∀ i, max (maxpar Γz (((Cs i).subst rcp).subst rc₁))
          (maxpar Γz (((Ds i).subst rpc₁).subst rc₁)) ≤ maxpar Γz (c.sub.subst rc₁) := by
        intro i
        rw [hcsub]
        refine max_le ?_ ?_
        · rw [Term.subst_app, Term.subst_app]
          exact maxpar_le_of_mem_subterms (q := ⟨_, ((Cs i).subst rcp).subst rc₁⟩) (by
            rw [Term.subterms_app]
            exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩))
        · rw [Term.subst_subst]
          refine maxpar_subst_le_of_holes (Ds i) fun q hq => ?_
          rw [hrpc₁]
          exact maxpar_le_of_mem_subterms (q := ⟨q.1, ((cf q).subst rcp).subst rc₁⟩)
            (Term.mem_subterms_subst rc₁ (Term.mem_subterms_subst rcp
              (hcf q (d.holeIn_of_mem_pars (hDholes i q hq))).2.2.1))
      -- an equation's binders are their own recipes under both assignments
      have hbind : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
          (XItem.eqn Zs A B : XItem S α ι) ∈ Γz → ∀ p ∈ Zs, rc₂ p.1 p.2 = rc₁ p.1 p.2 := by
        intro Zs υ A B hmem p hpZ
        rw [(hoffΔ p ⟨Zs, ⟨υ, A, B, hΔeqn Zs υ A B hmem⟩, hpZ⟩).1,
          hrc₁Γ p (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hmem hpZ)),
          (hoff p (Or.inr ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩)).1]
      -- so the identification survives the replacement
      have hargEqv' : ∀ i, XEqv (xSubstSo rc₂ Δz)
          (((Cs i).subst rcp).subst rc₁) (((Ds i).subst rpc₁).subst rc₁) := by
        intro i
        obtain ⟨Ψ₀, hΨ₀, heqv, hbound⟩ := hargEqv i
        exact xEqv_of_unmoved hwf htoteqn hrc₁ hrc₂ hlevel₁ hΨ₀ (le_trans hbound (hM₀max i))
          hrcsame hnosol hbind hΔeqn heqv
      have hC'' : XEqv (xSubstSo rc₂ Δz) (c.sub.subst rc₁) ((d.ctx.subst rpc₁).subst rc₁) := by
        rw [hcsub, hctx]
        simp only [Term.subst_app]
        exact XEqv.app rfl _ _ hargEqv'
      -- the binders, instantiated by the holes' own recipes
      obtain ⟨σb, -, hσid, hσY⟩ := exists_rc_fam (Γ := Γz) (rc := fun _ y => Term.var y)
        (fun _ _ => rfl) (n := {q : Sigma (Hole S α) // q ∈ d.zs}) (fun k => k.1.1)
        (fun k => Ys k.1) (fun k => ((cf k.1).subst rcp).subst rc₁)
        (fun k k' h => Subtype.ext (hYinj k.1 (List.mem_append_right _ k.2) k'.1
          (List.mem_append_right _ k'.2) h))
        (fun k hc => hYΓ k.1 (List.mem_append_right _ k.2)
          (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hc))))
      have hσ : ∀ (υ : S.Srt) (y : α υ), (⟨υ, y⟩ : Sigma α) ∉ d.binders Ys →
          σb υ y = Term.var y :=
        fun υ y hn => hσid ⟨υ, y⟩ fun k hk => hn (by
          rw [← hk, Decomp.binders]
          exact List.mem_map.mpr ⟨k.1, k.2, rfl⟩)
      -- a hole's own recipe mentions no variable the replacement moved, and no binder
      have hfix : ∀ q ∈ d.pars, (((cf q).subst rcp).subst rc₂).subst σb
          = ((cf q).subst rcp).subst rc₁ := by
        intro q hq
        rw [Term.subst_subst]
        refine Term.subst_congr fun z hz => ?_
        have hzΓ : z ∈ xPars Γz ∪ xDed Γz := by
          have hz' := hz
          rw [Term.varFinset_subst, Finset.mem_biUnion] at hz'
          obtain ⟨p, hp, hz'⟩ := hz'
          exact hmonoΓ₁ ((hlegvv p (hvarsC p ((hcf q (d.holeIn_of_mem_pars hq)).2.1
            (Finset.mem_coe.mpr hp)))).1.2 (Finset.mem_coe.mpr hz'))
        rw [hrcsame z (hnosol z hzΓ) (hcfnotin q hq z hz)]
        refine Term.subst_eq_self_of_eq_var fun x hx => hσid x fun k hk => ?_
        have hzV : z ∈ xVars Γz := mem_xVars_of_mem_xIntro (xBound_subset_xIntro _
          (hzΓ.elim (fun h => xPars_subset_xBound _ h) fun h => xDed_subset_xBound _ h))
        by_cases hxV : x ∈ xVars Γz
        · exact hYΓ k.1 (List.mem_append_right _ k.2) (hk ▸ hxV)
        · rw [hrc₁Γ z hzV] at hx
          exact (hoff x (Or.inl hxV)).2 z (fun hzx => hxV (hzx ▸ hzV)) hx
      have hrcY : ∀ q ∈ d.ys, rc₂ q.1 (Ys q) = ((cf q).subst rcp).subst rc₂ := by
        intro q hq
        rw [hrc₂Y q hq, hYrc₁ q hq]
        exact Term.subst_congr fun z hz => (hrcfix q hq z hz).symm
      have hhole : ∀ q ∈ d.pars, (rp q.1 q.2).subst (fun υ x => (rc₂ υ x).subst σb)
          = (rpc₁ q.1 q.2).subst rc₁ := by
        intro q hq
        rw [← Term.subst_subst, hrpc₁]
        rcases List.mem_append.mp (hpars' q hq) with h | h
        · rcases List.mem_append.mp h with h | h
          · rw [hPls q h]
            exact hfix q hq
          · rw [hYfresh q (List.mem_append_left _ h), Term.subst_var, hrcY q h]
            exact hfix q hq
        · rw [hYfresh q (List.mem_append_right _ h), Term.subst_var,
            (hoffΔ ⟨q.1, Ys q⟩ ⟨d.binders Ys, ⟨_, _, _, heqnΔ⟩, by
              rw [Decomp.binders]
              exact List.mem_map.mpr ⟨q, h, rfl⟩⟩).1, Term.subst_var]
          exact hσY ⟨q, h⟩
      -- and the published recipe reads the same under both: its holes' recipes do, and at a
      -- binder it carries a closed constant
      have hhole' : ∀ q ∈ d.pars, (rp' q.1 q.2).subst (fun υ x => (rc₂ υ x).subst σb)
          = (rp' q.1 q.2).subst rc₁ := by
        intro q hq
        rw [← Term.subst_subst]
        rcases List.mem_append.mp (hpars' q hq) with h | h
        · rw [hsameH q h]
          rcases List.mem_append.mp h with h | h
          · rw [hPls q h]
            exact hfix q hq
          · rw [hYfresh q (List.mem_append_left _ h), Term.subst_var, Term.subst_var,
              hYrc₁ q h, hrcY q h]
            exact hfix q hq
        · rw [Term.subst_eq_self_of_closed (varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2),
            Term.subst_eq_self_of_closed (varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2),
            Term.subst_eq_self_of_closed (varFinset_eq_empty_of_eq_cstTerm (hzpub q h).2)]
      have hL : ((d.ctx.subst rp).subst rc₂).subst σb = (d.ctx.subst rpc₁).subst rc₁ := by
        rw [Term.subst_subst (d.ctx.subst rp) rc₂ σb, Term.subst_subst d.ctx rp,
          Term.subst_subst d.ctx rpc₁ rc₁]
        exact Term.subst_congr_holes
          (allHoles_iff.mpr fun q hq => hhole q (d.mem_pars_of_holeIn hq))
      have hR : ((d.ctx.subst rp').subst rc₂).subst σb = (d.ctx.subst rp').subst rc₁ := by
        rw [Term.subst_subst (d.ctx.subst rp') rc₂ σb,
          Term.subst_subst d.ctx rp' (fun υ x => (rc₂ υ x).subst σb),
          Term.subst_subst d.ctx rp' rc₁]
        exact Term.subst_congr_holes
          (allHoles_iff.mpr fun q hq => hhole' q (d.mem_pars_of_holeIn hq))
      have hstep : XEqv (xSubstSo rc₂ Δz) ((d.ctx.subst rpc₁).subst rc₁)
          ((d.ctx.subst rp').subst rc₁) := by
        have h := XEqv.step (Γ := xSubstSo rc₂ Δz) (List.mem_map.mpr ⟨_, heqnΔ, rfl⟩) σb hσ
        rwa [hL, hR] at h
      exact xLinkStep_context_of_rc hrc₁Γ (hrclink (hC''.trans hstep)) hoff hoffΔ
    exact ⟨Or.inr ⟨.mk hR d hproper hrsub rp rp' zc Ys hrulesls hYfresh hsameH hzpub hzc hzfix
      hunif hμ hsupp hxs hlegls hcovls hYnewf hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      habs.2.1 habs.2.2,
      hlevelsΔ,
      fun Zs υ A B hmem => soAvoids_of_rcOff hoffΔ
        (fun p hpZ => ⟨Zs, ⟨υ, A, B, hmem⟩, hpZ⟩),
      dedLevel_xVnps_le_context₁ d hres hstrat hwf hrulesls hsameH hYfresh
        (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
        hlegls hYΓ hsupp hxs hμvars
        (fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xValVars hc)),
      ⟨_, d.ctx.subst rp',
        xTotStratBut_context₁ d hYnew'f hwf hwfΔ htot,
        xAwayOk_context₁ d hproper hres hstrat hfrΓ hrulesls hsameH hYfresh hsupp hxs hμvars
          (fun q hq p hp hc => hqfresh q hq p hp (mem_xVars_of_mem_xValVars hc)),
        fun Ψ hΨΓ htoteq ν w hempty => rStar_eq_empty_context₁_of_move d hwf htot hX₀d hΨΓ
          htoteq hfrΓ hrc hlevel hrc₁Γ hrcmax hrcmove hlv'abs
          (fun q hq => hagreef _ le_rfl q hq) hempty⟩,
      Γ₁, _, rfl,
      hcov₁ hQ ⟨hR, hproper, hrsub, hrulesls, hYfresh, hsameH, hzpub, hzc, hzfix, hunif, hμ,
        hsupp, hxs, hlegls, hcovls, hYnewf, hYinj, hxsnd, hxsfresh, hμimg, hqfo, hqfresh,
        hμvars, habs.2.1, habs.2.2⟩⟩,
      hrcokf, hsatf, hltf, hlink⟩


/-- **`lem:comp_prio`'s third case at a variable a constraint asks for.** The system has a
constraint `X₀ ▷? x₀` whose value still reduces, and no term of the system below it does
(`hmin`, `hsame` are the minimality the dispatch chose it with); then one of the two `Context` rules
applies, the pair it moves to satisfies the system it produces, and the measure drops. -/
theorem exists_context_step {Γ : XSystem S α ι} (i₀ : ι)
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
            ∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
              (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
              ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                rStar Δ rc' lv' (xFactsBelow Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))) Ψ u = ∅) ∨
          (XContext₁Step R Γ Δ ∧
            (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
            (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
              (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
            (∀ p ∈ xVnps Δ, dedLevel Δ p ≤ dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α)) ∧
            ∃ (ν₀ : S.Srt) (M₀ : Term S α ν₀),
              XTotStratBut Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              XAwayOk Δ (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν)) ∧
              ∀ Ψ : XSystem S α ι, (∀ it ∈ Ψ, it ∈ Γ) →
                (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
                  (XItem.eqn Zs A B : XItem S α ι) ∈ Ψ → XTotStratEqn Γ Zs A B) →
                ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
                  rStar Δ rc' lv' (xFactsAway Δ (dedLevel Γ (⟨τ₀, X₀⟩ : Sigma α))
                    (some (⟨ν₀, M₀⟩ : (ν : S.Srt) × Term S α ν))) Ψ u = ∅)) ∧
        RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MultiLt R (tMulti R lv' Δ) (tMulti R lv Γ) ∧ XLinkStep rc Γ rc' Δ := by
  classical
  -- the constraint's derivation read as a public context, and Lemma 4.6's cut along it
  obtain ⟨C, rcp, vv, υ₁, f, hf, Cs, l, r, σ, d, hC, hCfresh, hCrec, hCval, hrules, -,
    hmemC, hCspub, hCsred, hCsargs, hR, hproper, hmatch, hlfresh, hrvars, hls, hnormpars,
    hholes⟩ :=
    exists_context_data i₀ hrc hsat hRvar hfresh hrulesnv hit hnn hmin hsame
  obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt, hlink⟩ :=
    exists_context_step_of_data i₀ hsubp hterm hcst hwf hstrat hres htot hsig hrc hlevel hoff
      hsat hRE hsep hsolnorm htoteqn hempty hit hnn hf d hC hCfresh hCrec hCval hrules hmemC
      hCspub hCsred hCsargs hR hproper hmatch hlfresh hrvars hls hnormpars hholes
      (Q := fun _ _ _ => True)
      (by
        intro _ _ h₁ h₂ h₃ h₄
        obtain ⟨μ', xs', h⟩ := exists_unifier_context_fix (Γ₁ := Γ) (Γ₂ := []) d h₁
          (by simpa using h₂) (by simpa using h₃) (by simpa using h₄)
        exact ⟨μ', xs', trivial, by simpa using h⟩)
      (Cov₂ := fun _ _ _ => True) (Cov₁ := fun _ _ _ => True) (by intros; trivial)
      (by intros; trivial)
  refine ⟨Δ, rc', lv', ?_, hrc', hsat', hlt, hlink⟩
  rcases hstep with ⟨h₁, h₂, h₃, h₄, h₅, -⟩ | ⟨h₁, h₂, h₃, h₄, h₅, -⟩
  · exact Or.inl ⟨h₁, h₂, h₃, h₄, h₅⟩
  · exact Or.inr ⟨h₁, h₂, h₃, h₄, h₅⟩

end Assemble

end Procedure
