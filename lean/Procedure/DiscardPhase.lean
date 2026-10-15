import Procedure.Discardable

/-!
# Clause (3)'s premise at a `Context-1` phase, from the step's premises

`exists_xDiscardable_context₁` (`Procedure/Discardable.lean`) proves the rule a `Context-1` step
adds discardable at the pre-resolved system the phase reaches, from Corollary 4.26's bound at the
step's target, total stratification and the parameter-free invariant at the phase's end, and the
first and third components' equalities. This file reads those off what a phase carries — the step's
premise
bundle (`XContext₁Prem`), the invariants at the source (`XSysOk`, `XPreResolved`, `XTotStratSys`,
`XParFreePub`), the phase and the `Discard` run — so that the search can discharge the hypothesis
`hdisc` of `lem:term_princ`'s `Context-1` case (`measT_lt_context₁_cut_renClosureInj`) where it
used to leave the verdict `stuck`. The equalities the clause is read under are those at the
`Discard` run's end; monotonicity along the pre-run and the run brings them to the pre-resolved
system (`xTermPreStep_of_preStar`, `xTermPreStep_of_prioStar`,
`xLevelSum_le_context₁_renClosureInj`).

Two invariants travel across a phase for this: total stratification, restored at the pre-resolved
system by every main rule (`xTotStratSys_phase`), and the parameter-free invariant
(`XParFreePub.mainStep`, `.preStar`); both hold at an encoded input, whose rules' recipes are
parameters (`xParFreePub_ofCSystemW`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Closure

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **The parameter-free invariant reads normality only**, which the closure of the rules keeps. -/
theorem xParFreePub_renClosureInj_iff {Γ : XSystem S α ι} :
    XParFreePub (renClosureInj R) Γ ↔ XParFreePub R Γ := by
  constructor
  · intro h τ M t hrule hpar
    obtain ⟨hcl, hn⟩ := h τ M t hrule hpar
    exact ⟨hcl, fun i => ⟨(hn i).1, normal_renClosureInj_iff.mp (hn i).2⟩⟩
  · intro h τ M t hrule hpar
    obtain ⟨hcl, hn⟩ := h τ M t hrule hpar
    exact ⟨hcl, fun i => ⟨(hn i).1, normal_renClosureInj_iff.mpr (hn i).2⟩⟩

/-- Fewer rules, fewer closed right-hand sides to be public. -/
theorem PubRhs.anti {R' : Rules S α} (h : R ⊆ R') (hpub : PubRhs R') : PubRhs R :=
  fun p hp hcl => hpub p (h hp) hcl

/-- **An encoded input satisfies the parameter-free invariant**: every rule it offers has a
parameter for its recipe. -/
theorem xParFreePub_ofCSystemW {W : ∀ τ : S.Srt, α τ → α τ} (Γ : CSystem S α ι) :
    XParFreePub R (ofCSystemW W Γ) := by
  intro τ M t hrule hpar
  exfalso
  obtain ⟨it, hit, heq⟩ := List.mem_flatMap.mp hrule
  cases it with
  | pub w t' =>
    have heq' : XItem.know M t = XItem.know (Term.var w) t' := by
      simpa [ofItemW, ofItem] using heq
    rw [XItem.know.injEq] at heq'
    obtain ⟨rfl, hM, -⟩ := heq'
    obtain rfl := eq_of_heq hM
    refine hpar ⟨τ, w⟩ (by simp) ?_
    exact List.mem_map.mpr ⟨XItem.pub w, List.mem_flatMap.mpr ⟨_, hit, by simp [ofItemW, ofItem]⟩,
      rfl⟩
  | _ => exact absurd heq (by simp [ofItemW, ofItem])

end Closure

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {R : Rules S α}

/-- **Total stratification is restored at every phase's end** (Proposition 4.28): the four main
rules that add no rule keep it, and the pre-resolution rules keep it; `Context-1` restores it at the
pre-resolved system (`xTotStratSys_context₁`). -/
theorem xTotStratSys_phase {Γ Θ Δ : XSystem S α ι} (hok : XSysOk Γ) (htot : XTotStratSys Γ)
    (hstep : XMainStep R Γ Θ) (hrun : XPreStar Θ Δ) (hpre : XPreResolved Δ) :
    XTotStratSys Δ := by
  have hokΘ := hok.mainStep hstep
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    exact xTotStratSys_of_preStar hokΘ.wf hokΘ.strat hrun
      (xTotStratSys_narrowing hnar hok.wf hokΘ.wf htot)
  | relate X₀ hrule hX₀ =>
    exact xTotStratSys_of_preStar hokΘ.wf hokΘ.strat hrun
      (xTotStratSys_relate hok.wf hokΘ.wf htot)
  | discard hded hN hprec =>
    exact xTotStratSys_of_preStar hokΘ.wf hokΘ.strat hrun
      (xTotStratSys_discard hok.wf hokΘ.wf htot)
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xTotStratSys_of_preStar hokΘ.wf hokΘ.strat hrun
      (xTotStratSys_constrain hok.wf hokΘ.wf htot)
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    refine xTotStratSys_of_preStar hokΘ.wf hokΘ.strat hrun
      (xTotStratSys_context₂ d (fun q hq hc => hYnew q hq ?_) hok.wf hokΘ.wf htot)
    rcases hc with hc | hc
    · exact Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc))
    · exact Or.inl (Or.inr hc)
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp hxs
      hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    refine xTotStratSys_context₁ d hproper hrules hsame hfresh (fun q hq => ?_) hunif
      (fun q hq hc => hYnew q hq ?_) hok.wf htot hokΘ.wf hokΘ.strat hrun hpre
    · rw [(hzpub q hq).2]
      exact varFinset_cstTerm _
    · rcases hc with hc | hc
      · exact Or.inl (Or.inl (mem_xVars_of_mem_xIntro hc))
      · exact Or.inl (Or.inr hc)

end Phase

section Prem

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **Clause (3)'s premise at the cut, from a `Context-1` step's premises and the phase**: once the
first and third components have not moved across the phase, the rule standing at the block's cut is
the added rule's image, and whatever rule stands at a cut of that length can be discarded
(`exists_xDiscardable_context₁`). The source's invariants are `XSysOk`, pre-resolvedness, total
stratification and the parameter-free invariant; the rules are read at `R`, the step at its
closure. -/
theorem exists_xDiscardable_of_context₁Prem (i : ι) (hR : R.Finite) (hpub : PubRhs R)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l}
    {rcp rcp' : Subst S (Hole S α) α} {zc : Subst S α α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hprem : XContext₁Prem (renClosureInj R) Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hres : XPreResolved (Γ₁ ++ Γ₂)) (htot : XTotStratSys (Γ₁ ++ Γ₂))
    (hpf : XParFreePub R (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hn : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i)
    (hl : xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂)) :
    (∃ (Λ₁ Λ₂ : XSystem S α ι) (ρ ν : Subst S α α),
      Δ = Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂ ∧
      (xFrameList Λ₁).length = (xFrameList Γ₁).length) ∧
    ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
      ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N := by
  have : Finite ι := Finite.of_subsingleton
  have : Nonempty ι := ⟨i⟩
  have hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
      (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r) :=
    hprem.hr.imp id (And.imp id normal_renClosureInj_iff.mp)
  have hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂) :=
    fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc))
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₁ Ys rcp rcp' r) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hprem.hsupp hprem.hxs
    hprem.hunif
  have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hprem.hsupp hprem.hxs
    hprem.hunif
  have hsub := xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm
  have hokΔ := hoktgt.preStar hphase
  -- the first component is constant along the phase, the third too
  have hpreΘ := xTermPreStep_of_preStar i hR hoktgt.wf hoktgt.strat hoktgt.nps hphase
  have hdisΔ := xTermPreStep_of_prioStar i hR hokΔ.wf hokΔ.strat hokΔ.nps hdis.toPrioStar
  have h1 := xNarr_le_of_context₁ d Ys rcp rcp' hr hnorm
  have h2 := hpreΘ.pre.narr
  have h3 := hdisΔ.pre.narr
  have heqs : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ Γ₂) i := by omega
  have heq : xNarr R Δ i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i := by
    omega
  have hnΔ : xNarr R Δ' i = xNarr R Δ i := by omega
  have hl1 := hdisΔ.level hnΔ
  have hl2 := hpreΘ.level heq
  have hl3 := xLevelSum_le_context₁_renClosureInj i hR d hprem.hR hr hprem.hrules hprem.hsame
    hprem.hunif hok.wf (xSysWF_block_cut hoktgt.wf) hok.strat
    (fun q hq hc => hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xDed hc)) hnorm₀
    ((xNarr_blockFree_of_context₁ d Ys rcp rcp' hr).trans heqs)
  have hlev : xLevelSum R Δ = xLevelSum R (Γ₁ ++ Γ₂) := by omega
  -- Corollary 4.26 at the added recipe, and the two invariants at the phase's end
  have haway := xAwayOk_context₁ (r := r) d hprem.hproper hres hok.strat
    (fun jt hjt p hp hc => by
      obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ (r := r) d jt hjt p hp
      exact hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xDed hc))
    hprem.hrules hprem.hsame hprem.hfresh hprem.hsupp hprem.hxs hprem.hμvars
    (fun q hq p hp hc => hprem.hqfresh q hq p hp (Or.inl (Or.inl hc)))
  have htotΔ := xTotStratSys_phase hok htot hprem.toStep.toMainStep hphase hresΔ
  have hpfΔ : XParFreePub R Δ :=
    xParFreePub_renClosureInj_iff.mp (XParFreePub.preStar hoktgt.wf
      (XParFreePub.mainStep (pubRhs_renClosureInj hpub) (xParFreePub_renClosureInj_iff.mpr hpf)
        hprem.toStep.toMainStep) hphase)
  refine ⟨?_, fun Λ₁ Λ₂ τ M t hΔ hlen => ?_⟩
  · obtain ⟨ρ, ν, Λ₁, Λ₂, hΔ, hlen, -, -⟩ :=
      exists_cut_frame_context₁ (R := R) i hR d hoktgt.wf hoktgt.strat hoktgt.nps hphase heq
    exact ⟨Λ₁, Λ₂, ρ, ν, hΔ, hlen⟩
  · exact exists_xDiscardable_context₁ i hR hpub d hprem.hR hr hprem.hrules hprem.hsame hprem.hunif
      hprem.hleg hYnew hsub heqs hok.wf hok.strat hoktgt.wf hoktgt.strat hoktgt.nps haway hphase
      heq hresΔ htotΔ hpfΔ hlev hΔ hlen

end Prem

end Procedure
