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

end Cases

end Procedure
