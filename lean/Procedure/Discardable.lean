import Procedure.CutReplay
import Procedure.ParFree
import Procedure.TotStrat

/-!
# The rule a `Context-1` step adds is discardable at the phase's end

`lem:term_princ`'s `Context-1` case (procedure.tex:7183–7217) spends clause (3) of the thesis'
standard derivations at the pre-resolved system `Δ` the phase reaches: the rule `A = M'ρ ▷ u` the
step added, standing at the block's cut, must be discardable there once the first three components
of the measure have not moved. The thesis claims this under §4.1's convention on the unifier, which
is not in hand where the claim is spent (`PLAN-CH4.md`, finding 163), and the claim is false as
stated
when a closed right-hand side of `ℛ` carries a private symbol (finding 164). This file proves it
under the explicit hypothesis that every closed right-hand side of `ℛ` is public (`PubRhs`), and
without the convention, by the argument `PLAN-TOOL.md` (layer 6e) records:

* when `M'ρ` mentions no parameter, `u` is a closed public term in normal form (`XParFreePub`), and
  the recipe `u` itself discards `A`;
* when the reduct `r` is closed, `r` is public (`PubRhs`) and discards `A` outright;
* otherwise `u = rμν` sits strictly inside the value of the matched rule's image `Mᵢρ ▷ tᵢμν`, a
  rule of `Δ⁻`, the system without `A`. If `u` is not a secret of `Δ⁻`, clause (iii) of `Secr`
  hands a recipe `N ⪯ Mᵢρ ⪯ M'ρ` deriving `u` there. If it is one, `lem:secrets` from the source
  to `Δ⁻` — along the `A`-free replay `XCutRun` carries — makes it the image of a secret `q₀` of
  the source, the equality of `ℓ` makes the image exact (`xLevel_eq_of_xLevelSum_eq`), `A` itself
  is totally stratified at `Δ` (`XTotStratSys`) so `u` is visible there below `maxpar(M'ρ)`, hence
  `q₀` is visible at the source below it, and the `A`-free replay of that recipe discards `A`.

In every case the recipe found is open at the cut (`xRecipeOpen_cut_of_xPrec`): `⪯ M'ρ` puts its
parameters within those of the prefix and its constraint variables either among `M'ρ`'s or at
arities below.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Terms and derivations -/

section Terms

/-- A proper subterm stays one under substitution. -/
theorem IsProperSubterm.subst (σ : Subst S α α) {τ τ' : S.Srt} {a : Term S α τ}
    {b : Term S α τ'} (h : IsProperSubterm a b) : IsProperSubterm (a.subst σ) (b.subst σ) := by
  induction h with
  | direct hf ts i =>
    rw [Term.subst_app]
    exact IsProperSubterm.direct hf (fun i => (ts i).subst σ) i
  | nested hf ts i _ ih =>
    rw [Term.subst_app]
    exact IsProperSubterm.nested hf (fun i => (ts i).subst σ) i ih

/-- A node of a term other than the term itself is a proper subterm. -/
theorem isProperSubterm_of_mem_subterms_ne {τ : S.Srt} {t : Term S α τ} {q : STerm S α}
    (hq : q ∈ t.subterms) (hne : q ≠ ⟨τ, t⟩) : IsProperSubterm q.2 t := by
  obtain ⟨υ, a⟩ := q
  rcases subOrSelf_of_mem_subterms hq with _ | h
  · exact absurd rfl hne
  · exact h

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A closed public term is a recipe for itself.** -/
theorem xDed_closed_self (F : Set (XFact S α ι)) {τ : S.Srt} {D : Term S α τ} (hD : PubTerm D)
    (hcl : D.varFinset = ∅) : XDed F D (fun _ => D) := by
  induction D with
  | var x => simp at hcl
  | app f hf ts ih =>
    refine XDed.app hf (hD f (Occurs.head hf ts)) ts (fun i _ => ts i) fun i => ?_
    refine ih i (fun g hg => hD g (Occurs.arg ts i hg)) ?_
    rw [Term.varFinset_app] at hcl
    have h := Finset.subset_biUnion_of_mem (fun i => (ts i).varFinset) (Finset.mem_univ i)
    rw [hcl] at h
    exact Finset.subset_empty.mp h

/-- **Every recipe a derivation produces is public**, a well-formed system's rules having public
recipes and a constraint's recipe being a variable. -/
theorem pubTerm_of_xDed {Γ : XSystem S α ι} (hwf : XSysWF Γ) :
    ∀ {τ : S.Srt} {N : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) N t → PubTerm N := by
  intro τ N t h
  induction h with
  | @fact υ M u hmem =>
    rcases mem_xFactsSyn_iff.mp hmem with hr | ⟨X, rfl, -⟩
    · exact (hwf.xRecipeOpen_of_xRule hr).1
    · exact fun _ hocc => absurd hocc Occurs.var_inv
  | @app υ f hf hpub Ms ts _ ih =>
    intro g hocc
    cases hocc with
    | head => exact hpub
    | arg _ i hocc => exact ih i g hocc

end Terms

/-! ## Levels and positions -/

section Positions

variable [DecidableEq (Sigma α)]

/-- **A parameter published after a prefix has its level counted past the prefix's parameters.** -/
theorem parLevel?_append_of_not_mem : ∀ (Γ₁ Γ₂ : XSystem S α ι) (p : Sigma α), p ∉ xPars Γ₁ →
    parLevel? (Γ₁ ++ Γ₂) p = (parLevel? Γ₂ p).map (· + nPars Γ₁)
  | [], Γ₂, p, _ => by
    rw [List.nil_append, nPars_nil]
    cases parLevel? Γ₂ p <;> simp
  | it :: rest, Γ₂, p, h => by
    have hrest : p ∉ xPars rest := fun hc => h (by rw [xPars_cons]; exact Or.inr hc)
    cases hpar : XItem.par it with
    | none =>
      rw [List.cons_append, parLevel?_cons_of_par_none hpar, nPars_cons_of_par_none hpar]
      exact parLevel?_append_of_not_mem rest Γ₂ p hrest
    | some q =>
      cases it with
      | pub w =>
        have hq : (⟨_, w⟩ : Sigma α) ≠ p := fun hc =>
          h (by rw [xPars_cons, xPars_pub, hc]; exact Or.inl rfl)
        rw [List.cons_append, parLevel?_cons_pub_of_ne hq, parLevel?_append_of_not_mem rest Γ₂ p
          hrest, nPars_cons_pub]
        cases parLevel? Γ₂ p with
        | none => rfl
        | some a =>
          simp only [Option.map_some, Option.some.injEq]
          omega
      | _ => exact absurd hpar (by simp [XItem.par])

/-- **A parameter whose level is within a prefix's count is published by the prefix.** -/
theorem mem_xPars_left_of_parLevel_le {Λ₁ Λ₂ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xPars (Λ₁ ++ Λ₂)) (hle : parLevel (Λ₁ ++ Λ₂) p ≤ nPars Λ₁) : p ∈ xPars Λ₁ := by
  by_contra hc
  have h2 : p ∈ xPars Λ₂ := by
    rw [xPars_append] at hp
    exact hp.resolve_left hc
  have hpos := (parLevel_pos_iff Λ₂ p).mpr h2
  rw [parLevel, parLevel?_append_of_not_mem Λ₁ Λ₂ p hc] at hle
  rw [parLevel] at hpos
  rcases hcase : parLevel? Λ₂ p with _ | a
  · rw [hcase] at hpos
    simp at hpos
  · rw [hcase] at hle hpos
    simp only [Option.map_some, Option.getD_some] at hle hpos
    omega

/-- **A constraint variable whose arity is below a prefix's count is introduced by the prefix.** -/
theorem mem_xDed_left_of_dedLevel_lt {Λ₁ Λ₂ : XSystem S α ι} {p : Sigma α}
    (hp : p ∈ xDed (Λ₁ ++ Λ₂)) (hlt : dedLevel (Λ₁ ++ Λ₂) p < nPars Λ₁) : p ∈ xDed Λ₁ := by
  by_contra hc
  have h2 : p ∈ xDed Λ₂ := by
    rw [xDed_append] at hp
    exact hp.resolve_left hc
  obtain ⟨a, ha⟩ := dedLevel?_isSome_of_mem Λ₂ p h2
  rw [dedLevel, dedLevel?_append_of_not_mem Λ₁ Λ₂ p hc, ha] at hlt
  simp only [Option.map_some, Option.getD_some] at hlt
  omega

end Positions

section PositionsWF

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A recipe open at a prefix needs no parameter beyond the prefix's.** -/
theorem maxpar_le_nPars_of_recipeOpen {Λ₁ Λ₂ : XSystem S α ι} (hwf : XSysWF (Λ₁ ++ Λ₂))
    {τ : S.Srt} {M : Term S α τ} (hM : XRecipeOpen Λ₁ M) : maxpar (Λ₁ ++ Λ₂) M ≤ nPars Λ₁ := by
  refine Finset.sup_le fun q hq => ?_
  rcases hM.2 (Finset.mem_coe.mpr hq) with hq' | hq'
  · rw [parLevel_append_of_mem Λ₁ _ q hq']
    exact parLevel_le_nPars Λ₁ q
  · have hnot : q ∉ xPars (Λ₁ ++ Λ₂) := fun hc =>
      hwf.not_mem_xDed hc (by rw [xDed_append]; exact Or.inl hq')
    have h0 : ¬ 0 < parLevel (Λ₁ ++ Λ₂) q := fun hc => hnot ((parLevel_pos_iff _ q).mp hc)
    omega

/-- **A public recipe `⪯` a rule's recipe at a cut is open at the cut**: its parameters lie within
the rule's `maxpar`, which the prefix publishes, and its constraint variables are either the rule's
own — introduced by the prefix, the rule being legal at its position — or of arity below that
`maxpar`, hence introduced by the prefix too. -/
theorem xRecipeOpen_cut_of_xPrec {Λ₁ Λ₂ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} {N : Term S α τ'} (hwf : XSysWF (Λ₁ ++ XItem.know M t :: Λ₂))
    (hpubN : PubTerm N)
    (hN : ↑N.varFinset ⊆ xPars (Λ₁ ++ XItem.know M t :: Λ₂) ∪ xDed (Λ₁ ++ XItem.know M t :: Λ₂))
    (hprec : XPrec (Λ₁ ++ XItem.know M t :: Λ₂) N M) : XRecipeOpen Λ₁ N := by
  have hM : XRecipeOpen Λ₁ M := (hwf.at_pos rfl).2.2
  have hmax := maxpar_le_nPars_of_recipeOpen hwf hM
  refine ⟨hpubN, fun p hp => ?_⟩
  have hp' := Finset.mem_coe.mp hp
  rcases hN hp with hpar | hded
  · exact Or.inl (mem_xPars_left_of_parLevel_le hpar
      (le_trans (parLevel_le_maxpar hp') (le_trans hprec.1 hmax)))
  · refine Or.inr ?_
    rcases hprec.2 p hp' with hpM | hlt
    · rcases hM.2 (Finset.mem_coe.mpr hpM) with h | h
      · exact absurd hded (hwf.not_mem_xDed (by rw [xPars_append]; exact Or.inl h))
      · exact h
    · exact mem_xDed_left_of_dedLevel_lt hded (lt_of_lt_of_le hlt hmax)

end PositionsWF

section PositionsDec

variable [DecidableEq (Sigma α)]

/-- A constraint variable is a variable of the system. -/
theorem mem_xVars_of_mem_xDed {Γ : XSystem S α ι} {p : Sigma α} (hp : p ∈ xDed Γ) :
    p ∈ xVars Γ := by
  obtain ⟨it, hit, hpit⟩ := List.mem_map.mp hp
  refine mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hit ?_)
  cases it with
  | ded X t =>
    rw [XItem.dedVar, Option.some.injEq] at hpit
    subst hpit
    simp
  | _ => cases hpit

/-- **`≺` reads the levels only**, so it is kept by any change that keeps them. -/
theorem xPrecS_congr_of_levels {Γ Γ' : XSystem S α ι}
    (hpar : ∀ q : Sigma α, parLevel Γ' q = parLevel Γ q)
    (hdedl : ∀ q : Sigma α, dedLevel Γ' q = dedLevel Γ q) {M N : STerm S α}
    (h : XPrecS Γ M N) : XPrecS Γ' M N := by
  rw [XPrecS, maxpar_congr_of_parLevel hpar, maxpar_congr_of_parLevel hpar,
    maxar_congr_of_dedLevel hdedl]
  exact h

end PositionsDec

/-! ## The `Context-1` step, read at the block's cut -/

section Context₁Step

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {μ : Subst S α α} {xs : List (Sigma α)}
  {τ₀ : S.Srt} {l r : Term S α τ₀} {Γ₁ Γ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
  {rcp rcp' : Subst S (Hole S α) α}

/-- **The frame list of a `Context-1` step's target with the cut erased** is the source's frame list
substituted by the unifier. -/
theorem eraseIdx_frame_context₁ (d : Decomp l) :
    (xFrameList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)).eraseIdx
        (xFrameList Γ₁).length
      = xSubstFo μ (xFrameList (Γ₁ ++ Γ₂)) := by
  have hlen : (xSubstFo μ (xFrameList Γ₁)).length = (xFrameList Γ₁).length :=
    List.length_map ..
  rw [xFrameList_context₁, List.eraseIdx_append_of_length_le hlen.le, hlen, Nat.sub_self,
    List.eraseIdx_cons_zero, xFrameList_append]
  simp only [xSubstFo, List.map_append]

/-- **And the item at the cut is the rule the step adds.** -/
theorem getElem_frame_context₁ (d : Decomp l) :
    (xFrameList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))[
        (xFrameList Γ₁).length]?
      = some (XItem.know (d.ctx.subst rcp') (Val.isubst (diag μ) (fun _ : ι => r))) := by
  have hlen : (xSubstFo μ (xFrameList Γ₁)).length = (xFrameList Γ₁).length :=
    List.length_map ..
  rw [xFrameList_context₁, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
  rfl

/-- **The rule's recipe is no variable**, the decomposition's context being no bare hole. -/
theorem ctx_subst_ne_var (d : Decomp l) (hproper : d.Proper) (y : α τ₀) :
    d.ctx.subst rcp' ≠ Term.var y := by
  cases hctx : d.ctx with
  | var m => exact absurd hctx (hproper m)
  | app f hf ts => rw [Term.subst_app]; exact fun hc => absurd hc (by simp)

/-- A recipe legal at the source is legal at the step's target. -/
theorem varFinset_subset_context₁ (d : Decomp l) {τ : S.Srt} {A : Term S α τ}
    (hA : ↑A.varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂)) :
    ↑A.varFinset ⊆ xPars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) ∪
      xDed (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  intro p hp
  have h := hA hp
  simp only [xPars_append, xPars_substFo, xDed_append, xDed_substFo, Set.mem_union] at h ⊢
  tauto

/-- **The levels of the source are the target's**: the block publishes nothing and its constraints
are fresh. -/
theorem xLevelsOk_context₁ (d : Decomp l)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂)) :
    XLevelsOk (Γ₁ ++ Γ₂) (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) :=
  xLevelsOk_block (par_eq_none_of_mem_block₁ d) fun jt hjt p hp hc => by
    obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₁ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq) (mem_xVars_of_mem_xDed hc)

/-- **The `A`-free replay across the step itself**, over the norm-based facts: the constraints of
the source travel, substituted, and its rules go to the frame indices other than the cut, their
values staying norm-based. -/
theorem xDedNorm_cut_context₁ (d : Decomp l) {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : XDed (xFactsNorm R (Γ₁ ++ Γ₂)) M t) :
    XDed (xFactsNormCut R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (xFrameList Γ₁).length) M (Val.isubst (diag μ) t) := by
  refine XDed.substFo_of_facts (fun υ N u hF => ?_) h
  have hF' : (∃ X : α υ, N = Term.var X ∧ XItem.ded X u ∈ Γ₁ ++ Γ₂) ∨
      (XRule (Γ₁ ++ Γ₂) N u ∧ XNormBased R (Γ₁ ++ Γ₂) u) := hF
  rcases hF' with ⟨X, rfl, hX⟩ | ⟨hr, hnb⟩
  · exact .fact (Or.inl ⟨X, rfl, mem_substFo_insert hX⟩)
  · refine .fact (Or.inr ⟨?_, hnb.map valImg_xNormVals_block⟩)
    rw [eraseIdx_frame_context₁]
    exact List.mem_map.mpr ⟨_, mem_xFrameList_of_know hr, rfl⟩

/-- The normalisation condition the block adds for a matched `lᵢ`, at the step's target. -/
theorem norm_mem_context₁ (d : Decomp l) {q : Sigma (Hole S α)} (hq : q ∈ d.ls) :
    XItem.norm (Val.isubst (diag μ) (fun _ : ι => q.2)) ∈
      xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ := by
  refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.norm (fun _ : ι => q.2), ?_, rfl⟩)
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [Decomp.block₁]
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  rw [Decomp.norms]
  exact List.mem_map_of_mem hq

end Context₁Step

/-! ## The discardability theorem -/

section Discardable

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] {R : Rules S α}

/-- **The rule a `Context-1` step adds can be discarded at the pre-resolved system the phase
reaches**, once the first component has not moved along the phase and the third has not moved
across it — the thesis' claim at the `Context-1` case of `lem:term_princ`, proved here under
`PubRhs` and without §4.1's convention on the unifier (`PLAN-CH4.md`, findings 163 and 164). The
hypotheses are the step's premises (`XMainStep.context₁`), the invariants at the source and at the
step's target, Corollary 4.26's bound at the target (`XAwayOk`, from `xAwayOk_context₁`), the
phase, and at its end pre-resolvedness, total stratification (`xTotStratSys_context₁`) and the
parameter-free invariant (`XParFreePub.preStar`); the conclusion is clause (3)'s premise at the
cut, for whatever rule stands there. -/
theorem exists_xDiscardable_context₁ (i : ι) (hR : R.Finite) (hpub : PubRhs R)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) {Γ₁ Γ₂ Δ : XSystem S α ι}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2) = Val.isubst (diag μ) (fun _ => q.2))
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ₁ (rcp q.1 q.2))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsub : xNarrSet R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i ⊆
      (fun p : STerm S α => (⟨p.1, p.2.subst μ⟩ : STerm S α)) '' xNarrSet R (Γ₁ ++ Γ₂) i)
    (heqs : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i
      = xNarr R (Γ₁ ++ Γ₂) i)
    (hwf : XSysWF (Γ₁ ++ Γ₂)) (hstrat : XStrat (Γ₁ ++ Γ₂))
    (hwfΘ : XSysWF (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hstratΘ : XStrat (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (hokΘ : XNpsOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
    (haway : XAwayOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (some ⟨τ₀, d.ctx.subst rcp'⟩))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ)
    (heq : xNarr R Δ i
      = xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i)
    (hresΔ : XPreResolved Δ) (htotΔ : XTotStratSys Δ) (hpfΔ : XParFreePub R Δ)
    (hlev : xLevelSum R Δ = xLevelSum R (Γ₁ ++ Γ₂))
    {Λ₁ Λ₂ : XSystem S α ι} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (hΔ : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N := by
  have : Finite ι := Finite.of_subsingleton
  have : Nonempty ι := ⟨i⟩
  -- the run's bundle, read at the block's cut
  obtain ⟨ρ, ν, hcut, hkΔ, -⟩ := exists_cutRun (R := R) i hR hwfΘ hstratΘ hokΘ hphase heq
    (getElem_frame_context₁ d) haway
  have hwfΔ := xSysWF_of_preStar hwfΘ hphase
  subst hΔ
  -- the item at the cut is the added rule's image
  rw [xFrameList_getElem_cut rfl hlen, Option.some.injEq, XItem.know.injEq] at hkΔ
  obtain ⟨rfl, hM, ht⟩ := hkΔ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq ht
  have hval : Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))
      = fun _ : ι => (r.subst μ).subst ν := by
    funext j
    simp only [isubst_diag_apply]
  -- the added rule, legal at its position
  have hruleA : XItem.know ((d.ctx.subst rcp').subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) ∈
      Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hA : XRecipeOpen Λ₁ ((d.ctx.subst rcp').subst ρ) := (hwfΔ.at_pos rfl).2.2
  have hmaxA := maxpar_le_nPars_of_recipeOpen hwfΔ hA
  have hlevΘ := xLevelsOk_context₁ (μ := μ) (xs := xs) (rcp := rcp) (rcp' := rcp') (r := r)
    d hYnew
  have hrecΘ := xRecordOk_idSubst hwf hlevΘ
  -- the reduct is closed: its recipe is itself
  rcases hr with ⟨q, hq, hsubq, hneq⟩ | ⟨hcl, hnf⟩
  swap
  · have hval' : Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r)) = fun _ : ι => r := by
      funext j
      simp only [isubst_diag_apply, Term.subst_eq_self_of_closed hcl]
    have hpubr : PubTerm r := pubRhs_renClosureInj hpub _ hRmem hcl
    refine ⟨r, ?_, ⟨hpubr, by rw [hcl]; simp⟩, ⟨by rw [maxpar, hcl]; simp, fun p hp => ?_⟩⟩
    · rw [hval']
      exact xDed_closed_self _ hpubr hcl
    · rw [hcl] at hp
      exact absurd hp (Finset.notMem_empty p)
  -- the reduct is a proper subterm of the matched `lᵢ`
  have hprop : IsProperSubterm r q.2 := isProperSubterm_of_mem_subterms_ne hsubq hneq
  have hpropμ : IsProperSubterm ((r.subst μ).subst ν) (((q.2).subst μ).subst ν) :=
    (hprop.subst μ).subst ν
  -- the matched rule's image at the phase's end, a rule of the system without the added one
  have hlegS : ↑(rcp q.1 q.2).varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) := by
    intro p hp
    have h := (hleg q hq).2 hp
    simp only [xPars_append, xDed_append, Set.mem_union] at h ⊢
    tauto
  have hlegΘ := varFinset_subset_context₁ (μ := μ) (xs := xs) (Ys := Ys) (rcp := rcp)
    (rcp' := rcp') (r := r) d hlegS
  have hruleΘ : XItem.know (rcp q.1 q.2) (Val.isubst (diag μ) (tv q.1 q.2)) ∈
      (xFrameList (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++
        xRecordsFo xs μ)).eraseIdx (xFrameList Γ₁).length := by
    rw [eraseIdx_frame_context₁]
    exact List.mem_map.mpr ⟨_, mem_xFrameList_of_know (hrules q hq), rfl⟩
  have hruleΔ := mem_eraseIdx_of_frame_eq hcut.frame hruleΘ
  rw [xFrameList_eraseIdx_cut rfl hlen] at hruleΔ
  have hruleΛ : XRule (Λ₁ ++ Λ₂) ((rcp q.1 q.2).subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q.1 q.2))) := xFrameList_subset hruleΔ
  -- its value is normalised at the phase's end
  have hnormΔ := hcut.norm _ (norm_mem_context₁ (rcp := rcp) (rcp' := rcp') (r := r) d hq)
  have hnbΔ : XNormBased R (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q.1 q.2))) := by
    rw [hunif q hq]
    refine Or.inl fun p hp j => ?_
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact mem_termSubs_self hnormΔ j
  have hnbΛ : XNormBased R (Λ₁ ++ Λ₂)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q.1 q.2))) :=
    hnbΔ.mono (le_of_eq (xNormVals_cut rfl))
  -- the reduct's image sits strictly inside that value
  have hnode : IsProperSubterm ((r.subst μ).subst ν)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (tv q.1 q.2)) i) := by
    rw [hunif q hq]
    simpa only [isubst_diag_apply] using hpropμ
  -- the matched recipe's image is `⪯` the added rule's recipe
  have hprecS0 : XPrec (Γ₁ ++ Γ₂) (rcp q.1 q.2) (d.ctx.subst rcp') := by
    refine XPrec.of_mem_subterms (q := ⟨q.1, rcp q.1 q.2⟩) ?_
    rw [← hsame q (List.mem_append_left _ hq)]
    exact mem_subterms_subst_of_holeIn
      (d.holeIn_of_mem_pars (List.mem_append_left _ (List.mem_append_left _ hq)))
  have hprecΘ : XPrec (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      (rcp q.1 q.2) (d.ctx.subst rcp') := by
    have h := xPrec_subst hwfΘ hlevΘ hrecΘ hlegS hprecS0
    rwa [Term.subst_id, Term.subst_id] at h
  have hprecΔ := hcut.prec _ _ hlegΘ hprecΘ
  have hprecΛ : XPrec (Λ₁ ++ Λ₂) ((rcp q.1 q.2).subst ρ) ((d.ctx.subst rcp').subst ρ) :=
    xPrec_congr_of_levels (fun p => (parLevel_insert_know _ _ p).symm)
      (fun p => (dedLevel_insert_know _ _ p).symm) hprecΔ
  -- `lem:secrets` from the source to the system without the added rule, along the `A`-free replay
  have hprecS' : ∀ {υ υ' : S.Srt} (A : Term S α υ) (B : Term S α υ'),
      ↑A.varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) →
      XPrecS (Γ₁ ++ Γ₂) (⟨υ, A⟩ : STerm S α) ⟨υ', B⟩ →
      XPrecS (Λ₁ ++ Λ₂) (⟨υ, A.subst ρ⟩ : STerm S α) ⟨υ', B.subst ρ⟩ := by
    intro υ υ' A B hA h
    have h1 := xPrecS_subst hwfΘ hlevΘ hrecΘ hA h
    simp only [Term.subst_id] at h1
    have h2 := hcut.precS (varFinset_subset_context₁ d hA) h1
    exact xPrecS_congr_of_levels (fun p => (parLevel_insert_know _ _ p).symm)
      (fun p => (dedLevel_insert_know _ _ p).symm) h2
  have hlev' : ∀ {υ υ' : S.Srt} (A : Term S α υ) (B : Term S α υ'),
      ↑A.varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) → XPrec (Γ₁ ++ Γ₂) A B →
      XPrec (Λ₁ ++ Λ₂) (A.subst ρ) (B.subst ρ) := by
    intro υ υ' A B hA h
    have h1 := xPrec_subst hwfΘ hlevΘ hrecΘ hA h
    rw [Term.subst_id, Term.subst_id] at h1
    have h2 := hcut.prec _ _ (varFinset_subset_context₁ d hA) h1
    exact xPrec_congr_of_levels (fun p => (parLevel_insert_know _ _ p).symm)
      (fun p => (dedLevel_insert_know _ _ p).symm) h2
  have hrep' : ∀ {υ : S.Srt} (A : Term S α υ) (u : Val S α ι υ),
      XDed (xFactsNorm R (Γ₁ ++ Γ₂)) A u →
      XDed (xFactsNorm R (Λ₁ ++ Λ₂)) (A.subst ρ) (Val.isubst (diag (compSo μ ν)) u) := by
    intro υ A u h
    rw [isubst_diag_compSo]
    exact (hcut.repNorm (xDedNorm_cut_context₁ d h)).mono (xFactsNormCut_subset_cut rfl hlen)
  have hrules' : ∀ (υ : S.Srt) (A : Term S α υ) (u : Val S α ι υ), XRule (Λ₁ ++ Λ₂) A u →
      XNormBased R (Λ₁ ++ Λ₂) u → ∃ (A₀ : Term S α υ) (u₀ : Val S α ι υ),
        XRule (Γ₁ ++ Γ₂) A₀ u₀ ∧ XNormBased R (Γ₁ ++ Γ₂) u₀ ∧ A = A₀.subst ρ ∧
        u = Val.isubst (diag (compSo μ ν)) u₀ := by
    intro υ A u hA hnb
    -- the rule stands at a frame index other than the cut, so it is the image of a source rule
    have h1 : XItem.know A u ∈ (xFrameList (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)).eraseIdx
        (xFrameList Γ₁).length := by
      rw [xFrameList_eraseIdx_cut rfl hlen]
      exact mem_xFrameList_of_know hA
    obtain ⟨it₀, hit₀, hit⟩ := exists_of_mem_eraseIdx_frame_eq hcut.frame h1
    rw [eraseIdx_frame_context₁] at hit₀
    obtain ⟨it₁, hit₁, rfl⟩ := List.mem_map.mp hit₀
    cases it₁ with
    | know A₀ u₀ =>
      simp only [XItem.substFo, XItem.substSo, XItem.know.injEq] at hit
      obtain ⟨rfl, hA₀, hu₀⟩ := hit
      obtain rfl := eq_of_heq hA₀
      obtain rfl := eq_of_heq hu₀
      have hmem₀ : XItem.know A₀ u₀ ∈ Γ₁ ++ Γ₂ := xFrameList_subset hit₁
      refine ⟨A₀, u₀, hmem₀, ?_, rfl, (isubst_diag_compSo u₀).symm⟩
      have hnbΘ := hcut.normPull A₀ (Val.isubst (diag μ) u₀)
        (mem_substFo_insert (Δ := d.block₁ Ys rcp rcp' r) hmem₀)
        (hnb.mono (le_of_eq (xNormVals_cut (by rfl)).symm))
      exact xNormBased_of_substFo_of_xNarr_eq i hsub heqs
        (mem_xSt_of_mem_measVals hmem₀ (by rw [XItem.measVals]; exact List.mem_singleton_self _) i)
        hnbΘ
    | _ => simp [XItem.substFo, XItem.substSo] at hit
  have hsecrΛ := xSecrSet_subset_image_subst (ρ := ρ) (μ := compSo μ ν) i hwf hstrat hprecS' hlev'
    hrep' hrules'
  -- the added rule adds no secret, its value sitting inside the matched rule's image
  have hsecrΔ : xSecrSet R (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) ⊆
      (fun q : STerm S α => (⟨q.1, q.2.subst (compSo μ ν)⟩ : STerm S α)) ''
        xSecrSet R (Γ₁ ++ Γ₂) := by
    refine (xSecrSet_subset_of_rule_sub i (Or.inl ⟨q.1, _, _, hruleΛ, hnbΛ, ?_, hprecΛ⟩)).trans
      hsecrΛ
    rw [hval]
    exact mem_subterms_of_isProperSubterm hnode
  -- the levels do not rise: visibility travels along the replay
  have hpars : nPars (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) = nPars (Γ₁ ++ Γ₂) := by
    rw [hcut.nPars_eq, nPars_block (par_eq_none_of_mem_block₁ d)]
  have hbounds : ∀ {υ : S.Srt} (N : Term S α υ),
      ↑N.varFinset ⊆ xPars (Γ₁ ++ Γ₂) ∪ xDed (Γ₁ ++ Γ₂) →
      maxar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) N
          ≤ maxar (Γ₁ ++ Γ₂) N ∧
        maxpar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) N
          = maxpar (Γ₁ ++ Γ₂) N := by
    intro υ N hN
    refine ⟨?_, maxpar_congr_of_parLevel hlevΘ.1 N⟩
    have h := maxar_subst_le hwfΘ hlevΘ hrecΘ hN
    rwa [Term.subst_id] at h
  have hvis : ∀ (q₀ : STerm S α) (k : ℕ), XVisibleAt R (Γ₁ ++ Γ₂) q₀ k →
      XVisibleAt R (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
        ⟨q₀.1, q₀.2.subst (compSo μ ν)⟩ k := by
    intro q₀ k ⟨N, hN, har, hpar⟩
    have hNleg := varFinset_subset_of_xDedNorm hwf hN
    obtain ⟨har', hpar'⟩ := hbounds N hNleg
    refine ⟨N.subst ρ, ?_, ?_, ?_⟩
    · have h1 := hrep' N _ hN
      have h2 : Val.isubst (diag (compSo μ ν)) (fun _ : ι => q₀.2)
          = fun _ : ι => q₀.2.subst (compSo μ ν) := by
        funext j
        simp only [isubst_diag_apply]
      rw [h2] at h1
      exact h1.mono (xFactsNorm_insert_know _ _)
    · exact lt_of_le_of_lt (hcut.maxar_le hwfΔ (varFinset_subset_context₁ d hNleg))
        (lt_of_le_of_lt har' har)
    · exact le_trans (hcut.maxpar_le (varFinset_subset_context₁ d hNleg))
        (max_le (hpar' ▸ hpar) (le_trans har' (le_of_lt har)))
  have hlevΔ : ∀ q₀ ∈ xSecrSet R (Γ₁ ++ Γ₂),
      xLevel R (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
        (⟨q₀.1, q₀.2.subst (compSo μ ν)⟩ : STerm S α) ≤ xLevel R (Γ₁ ++ Γ₂) q₀ :=
    fun q₀ _ => xLevel_le_of_visible_mono (le_of_eq hpars) fun k hk => hvis q₀ k hk
  -- the third component not having moved, the image is exact
  obtain ⟨hlevEq, -⟩ := xLevel_eq_of_xLevelSum_eq (μ := compSo μ ν) hR hsecrΔ hlevΔ hlev
  -- a recipe deriving the value, `⪯` the added rule's recipe, discards it
  have hfinish : ∀ N : Term S α τ,
      XDed (xFactsNorm R (Λ₁ ++ Λ₂)) N (fun _ => (r.subst μ).subst ν) →
      XPrec (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) N
        ((d.ctx.subst rcp').subst ρ) →
      ∃ N : Term S α τ, XDiscardable Λ₁ ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) Λ₂ N := by
    intro N hN hprecN
    refine ⟨N, ?_, ?_, hprecN⟩
    · rw [hval]
      exact xDed_of_xDedNorm hN
    · refine xRecipeOpen_cut_of_xPrec hwfΔ ?_ ?_ hprecN
      · exact pubTerm_of_xDed hwfΔ
          ((xDed_of_xDedNorm hN).mono (xFactsC_mono _ _ (subset_cut _ _ _)))
      · exact varFinset_subset_of_xDedNorm hwfΔ (hN.mono (xFactsNorm_insert_know _ _))
  by_cases hK : maxpar (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
      (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
      ((d.ctx.subst rcp').subst ρ) = 0
  · -- parameter-free: the value is a closed public term in normal form, its own recipe
    have hnopar : ∀ p ∈ ((d.ctx.subst rcp').subst ρ).varFinset, p ∉ xPars (Λ₁ ++
        XItem.know ((d.ctx.subst rcp').subst ρ)
          (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) := by
      intro p hp hc
      have h1 := parLevel_le_maxpar (Γ := Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) hp
      have h2 := (parLevel_pos_iff _ p).mpr hc
      omega
    obtain ⟨hcl, hpn⟩ := hpfΔ _ _ _ hruleA hnopar
    have hpubw : PubTerm ((r.subst μ).subst ν) := (hpn i).1
    have hclw : ((r.subst μ).subst ν).varFinset = ∅ := hcl i
    refine ⟨(r.subst μ).subst ν, ?_, ⟨hpubw, by rw [hclw]; simp⟩,
      ⟨by rw [maxpar, hclw]; simp, fun p hp => ?_⟩⟩
    · rw [hval]
      exact xDed_closed_self _ hpubw hclw
    · rw [hclw] at hp
      exact absurd hp (Finset.notMem_empty p)
  -- the recipe needs a parameter
  by_cases hsecr : (⟨τ, (r.subst μ).subst ν⟩ : STerm S α) ∈ xSecrSet R (Λ₁ ++ Λ₂)
  · -- a secret: the image of a secret of the source, visible there below the rule's `maxpar`
    obtain ⟨⟨υ, a⟩, hq₀, hq₀eq⟩ := hsecrΛ hsecr
    dsimp only at hq₀eq
    obtain ⟨rfl, haw⟩ := Sigma.mk.inj_iff.mp hq₀eq
    have haw' : a.subst (compSo μ ν) = (r.subst μ).subst ν := eq_of_heq haw
    -- the added rule itself makes its value visible at its `maxpar`
    have hvisA : XVisibleAt R (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
        (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
        ⟨υ, (r.subst μ).subst ν⟩
        (maxpar (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
          (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂)
          ((d.ctx.subst rcp').subst ρ)) := by
      refine ⟨(d.ctx.subst rcp').subst ρ, ?_, ?_, le_rfl⟩
      · rw [← hval]
        refine xDedNorm_of_xRule hruleA (Or.inl fun p hp j => ?_)
        rw [Set.mem_singleton_iff] at hp
        subst hp
        refine ⟨⟨q.1, Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => q.2))⟩, hnormΔ, j,
          ?_⟩
        simp only [isubst_diag_apply]
        exact mem_subterms_of_isProperSubterm hpropμ
      · rcases htotΔ _ hruleA with hemp | hlt
        · exfalso
          apply hK
          rw [maxpar, hemp]
          simp
        · exact hlt
    have hlevA := xLevel_le_of_visibleAt hvisA
    have hlevq := hlevEq _ hq₀
    dsimp only at hlevq
    rw [haw'] at hlevq
    -- so the secret is visible at the source at a level within the rule's `maxpar`
    have hmem : xLevel R (Γ₁ ++ Γ₂) ⟨υ, a⟩ ∈
        {k | XVisibleAt R (Γ₁ ++ Γ₂) ⟨υ, a⟩ k} ∪ {nPars (Γ₁ ++ Γ₂) + 1} :=
      Nat.sInf_mem ⟨_, Or.inr rfl⟩
    rcases hmem with hvis₀ | hc
    swap
    · exfalso
      rw [Set.mem_singleton_iff] at hc
      have h1 : nPars Λ₁ ≤ nPars (Λ₁ ++ XItem.know ((d.ctx.subst rcp').subst ρ)
          (Val.isubst (diag ν) (Val.isubst (diag μ) (fun _ : ι => r))) :: Λ₂) := by
        rw [nPars_append]
        exact Nat.le_add_right _ _
      omega
    obtain ⟨N₀, hN₀, har₀, hpar₀⟩ := hvis₀
    have hN₀leg := varFinset_subset_of_xDedNorm hwf hN₀
    obtain ⟨har', hpar'⟩ := hbounds N₀ hN₀leg
    refine hfinish (N₀.subst ρ) ?_ ?_
    · have h1 := hrep' N₀ _ hN₀
      have h2 : Val.isubst (diag (compSo μ ν)) (fun _ : ι => a)
          = fun _ : ι => (r.subst μ).subst ν := by
        funext j
        rw [isubst_diag_apply, haw']
      rwa [h2] at h1
    · exact hcut.xPrec_of_bounds hwfΔ (varFinset_subset_context₁ d hN₀leg)
        (by rw [hpar']; omega) (by omega)
  · -- not a secret: clause (iii) of `Secr` at the matched rule's image hands the recipe
    by_cases hex : ∃ N : Term S α τ, XPrec (Λ₁ ++ Λ₂) N ((rcp q.1 q.2).subst ρ) ∧
        XDed (xFactsNorm R (Λ₁ ++ Λ₂)) N (fun _ => (r.subst μ).subst ν)
    · obtain ⟨N, hpN, hN⟩ := hex
      refine hfinish N hN ?_
      exact (xPrec_congr_of_levels (fun p => parLevel_insert_know _ _ p)
        (fun p => dedLevel_insert_know _ _ p) hpN).trans hprecΔ
    · exfalso
      refine hsecr (Or.inr ⟨q.1, _, _, hruleΛ, hnbΛ, ⟨i, hnode⟩, fun υ X s hXs _ j hps => ?_,
        fun N hpN hN => hex ⟨N, hpN, hN⟩⟩)
      obtain ⟨x, rfl⟩ := hresΔ.varRhs _ (subset_cut _ _ _ hXs)
      exact IsProperSubterm.var_inv hps

end Discardable

end Procedure
