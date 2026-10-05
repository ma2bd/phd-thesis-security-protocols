import Procedure.NoUnif

/-!
# `lem:term_princ`, assembled

`lem:term_princ` (procedure.tex:6889–6910) reads the measure across **one phase** of a standard
derivation: a main rule on a priority-saturated system, then the priority rules until the system is
saturated for them again. Its five cases are proved, each at the interface its own argument needs —
`measT_lt_narrowing` and `measT_lt_constrain` drop the measure outright, and
`measT_lt_or_subsumes_relate`, `_context₂` and `_context₁` drop it or else hand back a system the
derivation passes through that the one it started from **subsumes**, which the stopping condition
of a standard derivation forbids.

What is left is the assembly, and this file carries the part of it that is not about one rule: the
bundle of invariants §4.5 reads the measure under (`XSysOk`), which — unlike `XPhaseOkBut` —
mentions no assignment of recipes and so travels along a whole phase with nothing to choose.
-/

open Preliminaires Specification

namespace Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What §4.1's conventions give the phase

Two of §4.5's inputs are not consequences of the rules, and the thesis does not state them as
premises either: they are its conventions. The first is that the unifier a step applies is a *most
general* one, in the only reading that makes `|Σμ|¹_st ≤ |Σ|¹_st` true (finding 89) — Table 4.1
does not say it, and `Procedure/TermStep.lean` records why the obvious reading is false. The second
is "quitte à renommer les variables de la règle": the variables of the rewrite rules are not the
system's. §4.5 needs that of **every** rule of `R`, not only of the one a step fires at, because
its sixth component counts a block's offered recipe at a witness variable per hole, over all the
decompositions of all the rules; the same goes for the witnesses `Z` themselves.

So both travel as hypotheses of the phase, which is what §4.1 makes them. -/

section Conventions

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Γ Δ Λ : XSystem S α ι}

/-- **The variables §4.5's sixth component is read at are reserved**: neither a witness `Z q` nor a
variable of a rewrite rule is a variable of the system. -/
structure XResvd (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (Γ : XSystem S α ι) :
    Prop where
  /-- The witnesses a `Context` block's offered recipe is counted at. -/
  zed : ∀ q : Sigma (Hole S α), (⟨q.1, Z q⟩ : Sigma α) ∉ xVars Γ
  /-- And the variables of the rewrite rules, §4.1's "quitte à renommer". -/
  rules : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, p ∉ xVars Γ

/-- **What a phase carries by convention**: at every system it passes through, the unifier a step
chooses is most general in the sense the measure reads, and the variables the sixth component is
read at are reserved. -/
structure XPhaseConv (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι)
    (Γ : XSystem S α ι) : Prop where
  /-- Every unifier the phase applies is closed in the sense of finding 89. -/
  cl : ∀ Θ₁ Θ₂ : XSystem S α ι, XPrioStar Γ Θ₁ → XPrioStep Θ₁ Θ₂ →
    ∀ (ν : Subst S α α) (L : XSystem S α ι) (ys : List (Sigma α)),
      Θ₂ = xSubstFo ν L ++ xRecordsFo ys ν → XMguClosed Θ₁ i ν
  /-- And every system it reaches keeps the reservations. -/
  resvd : ∀ Θ : XSystem S α ι, XPrioStar Γ Θ → XResvd R Z Θ

/-- The pre-resolution reading of the first condition, which is what the cases ask for when they
run on the phase before `Discard`. -/
theorem XPhaseConv.clpre {i : ι} (h : XPhaseConv R Z i Γ) :
    ∀ Θ₁ Θ₂ : XSystem S α ι, XPreStar Γ Θ₁ → XStep Θ₁ (some Θ₂) →
      ∀ (ν : Subst S α α) (L : XSystem S α ι) (ys : List (Sigma α)),
        Θ₂ = xSubstFo ν L ++ xRecordsFo ys ν → XMguClosed Θ₁ i ν :=
  fun _ _ hrun hstep => h.cl _ _ hrun.toPrioStar (.pre hstep)

end Conventions

/-! ## The cases, assembled

Each case now reads off what a standard derivation carries: the bundle above at the system the step
fired on, the step's own premises, the phase, and the stopping condition. -/

section Cases

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι] [Fintype ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
  {Cst : (τ : S.Srt) → Term S α τ}

/-- **`lem:term_princ`'s `Relate` case, assembled** (procedure.tex:6982–7040): the measure drops
across the step and the phase that follows it. The subsumption the case hands back in its other
branch is at the system the phase first makes pre-resolved, which the derivation passes through, so
the stopping condition rules it out.

What the case asked for item by item is read off three things here: the invariant bundle at the
system the step fired on, which the step carries to its own target (`XSysOk.relate`) and the phase
to the end (`XSysOk.preStar`); §4.1's conventions along the phase (`XPhaseConv`); and the step's two
premises. Nothing else is left. -/
theorem measT_lt_relate (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hok : XSysOk Γ) (hresΓ : XPreResolved Γ)
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hconv : XPhaseConv R Z i (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]))
    (hphase : XPreStar (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ') (hstop : ¬ XSubsumes Γ Δ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  have hokΓ₁ := hok.relate hrule hX₀
  have hokΔ := hokΓ₁.preStar hphase
  exact (measT_lt_or_subsumes_relate i hR hsubt hC hrule hX₀ hok.wf hok.strat hresΓ hokΓ₁.wf
    hokΓ₁.strat hokΓ₁.nps hconv.cl hconv.clpre hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hokΓ₁.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨(hconv.resvd _ (.refl _)).zed q, (hconv.resvd _ hphase.toPrioStar).zed q⟩)
    (fun rule hrl p hp => ⟨(hconv.resvd _ (.refl _)).rules rule hrl p hp,
      (hconv.resvd _ hphase.toPrioStar).rules rule hrl p hp⟩)).resolve_right hstop

/-- **`lem:term_princ`'s `Context-2` case, assembled** (procedure.tex:7346–7352): the measure drops
across the step and the phase that follows it, the subsumption the case hands back in its other
branch being at the system the phase first makes pre-resolved — which the derivation passes through,
so the stopping condition rules it out.

Besides the step's own premises, three things enter: the invariant bundle at the system the step
fired on and at its target (`XSysOk`, which the phase carries to the end), §4.1's conventions along
the phase (`XPhaseConv`), and two readings the step alone does not give — `himg`, which is finding
118's convention on the unifier, and `hzone`, which is finding 111's position for the block. What
the step *does* give is read off here: the unifier's images are marked normal by the block
(`xStNorm_image_of_block`). -/
theorem measT_lt_context₂ (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseConv R Z i (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hstop : ¬ XSubsumes (Γ₁ ++ Γ₂) Δ) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₂ Ys rcp ctx') (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₂ i hR hsubt hC d hrules hunif hsupp hxs hqfresh hYnew
    hresΓ hok.wf hok.strat hoktgt.wf hoktgt.strat hoktgt.nps hconv.cl hconv.clpre hphase hdis
    hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨(hconv.resvd _ (.refl _)).zed q, (hconv.resvd _ hphase.toPrioStar).zed q⟩)
    (fun rule hrl p hp => ⟨(hconv.resvd _ (.refl _)).rules rule hrl p hp,
      (hconv.resvd _ hphase.toPrioStar).rules rule hrl p hp⟩)
    hnorm himg hzone).resolve_right hstop

/-- **`lem:term_princ`'s `Context-1` case, assembled** (procedure.tex:7066–7345): the measure drops
across the step and the phase that follows it, the subsumption the case hands back in its other
branch being at the target of the `Discard` that takes the rule the step added away again — a system
the derivation passes through, so the stopping condition rules it out.

Four of the case's readings are discharged here from the step's own premises: the unifier's images
are marked normal by the block and by the block cut at the rule it adds
(`xStNorm_image_of_block` twice), the narrowable terms the step leaves are the narrowed ones
(`xNarrSet_subset_of_context₁`), the block cut leaves the system well formed (`xSysWF_block_cut`)
and leaves the first component where it is (`xNarr_blockFree_of_context₁`). What is left besides the
step's premises and the three bundles is `himg` (finding 118), `hadded` (the rule the step adds is
gone by the phase's end, or was there already), `hzone` (finding 111) and the position of the
`Discard` the subsumption is built at, which is finding 108's clause (3). -/
theorem measT_lt_context₁ (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
    {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) ∨ (r.varFinset = ∅ ∧ Normal R r))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (himg : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ xNresSet (Γ₁ ++ Γ₂) ∧ μ q.1 q.2 = Term.var q.2)
    (hadded : ∀ ρ₁ ν₁ : Subst S α α,
      XItem.know ((d.ctx.subst rcp').subst ρ₁)
          (Val.isubst (diag ν₁) (Val.isubst (diag μ) (fun _ : ι => r))) ∈ Δ' →
      XItem.know (d.ctx.subst rcp') (Val.isubst (diag μ) (fun _ : ι => r)) ∈ Γ₁ ++ Γ₂)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseConv R Z i (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xDropSlack Λ₁).length = (xDropSlack Γ₁).length)
    (hstop : ¬ XSubsumes (Γ₁ ++ Γ₂) Δ'') :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₁ Ys rcp rcp' r) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₁ i hR hsubt hC d hRmem hr hrules hsame hunif hsupp hxs
    hqfresh hYnew himg hadded hresΓ hok.wf hok.strat hnorm
    (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) (xSysWF_block_cut hoktgt.wf) hnorm₀
    (fun heq => (xNarr_blockFree_of_context₁ d Ys rcp rcp' hr).trans heq)
    hoktgt.wf hoktgt.strat hoktgt.nps hconv.cl hconv.clpre hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨(hconv.resvd _ (.refl _)).zed q, (hconv.resvd _ hphase.toPrioStar).zed q⟩)
    (fun rule hrl p hp => ⟨(hconv.resvd _ (.refl _)).rules rule hrl p hp,
      (hconv.resvd _ hphase.toPrioStar).rules rule hrl p hp⟩)
    hzone hcut hcut' hlen).resolve_right hstop

end Cases

/-! ## The two cases with no subsumption to rule out

`Narrowing` drops the first component and `Constrain` the second, so neither needs the endgame —
and neither reads the sixth, so the reservations do not enter either. -/

section CasesDrop

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Fintype ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **`lem:term_princ`'s `Narrowing` case, assembled** (procedure.tex:6918–6962): the first
component drops at the step, so the measure drops across the step and its phase, with no subsumption
to rule out. Three of the case's hypotheses are side conditions the rule does not state, because
soundness does not need them — that the redex is a narrowable term of `Φ, 𝒞`, that the unifier moves
things only into `st(𝒩₁)`, and that `rμ` lands there too — so they stay here; the rest is the
invariant bundle at the step's target and §4.1's convention on the unifiers along the phase. -/
theorem measT_lt_narrowing_of_phase (i : ι) (hR : R.Finite) {e : ElemRepl S α}
    {Γ Γ₁ Δ Δ' : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i)
    (hrm : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
      ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hconv : XPhaseConv R Z i (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') :
    measT R Z Cst Δ' i < measT R Z Cst Γ i :=
  measT_lt_narrowing i hR hnar ht₀ hsupp hrm hoktgt.wf hoktgt.strat hoktgt.nps hconv.cl
    (hphase.toPrioStar.trans hdis.toPrioStar)

/-- **And the `Constrain` case** (procedure.tex:6963–6981): the step solves an equality constraint,
so the second component drops with the first unmoved, and again there is no subsumption to rule out.
The one hypothesis left over is that the unifier moves things only into `st(𝒩₁)`. -/
theorem measT_lt_constrain_of_phase (i : ι) (hR : R.Finite) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι}
    {τ : S.Srt} {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i)
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hconv : XPhaseConv R Z i (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ XItem.eq u v :: Γ₂) i :=
  measT_lt_constrain i hR hsupp hoktgt.wf hoktgt.strat hoktgt.nps hconv.cl
    (hphase.toPrioStar.trans hdis.toPrioStar)

end CasesDrop

end Procedure
