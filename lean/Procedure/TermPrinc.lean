import Mathlib.Data.Set.Finite.List
import Procedure.NoUnif

/-!
# `lem:term_princ`, assembled

`lem:term_princ` (procedure.tex:6889–6910) reads the measure across **one phase** of a standard
derivation: a main rule on a priority-saturated system, then the priority rules until the system is
saturated for them again. Its five cases are proved, each at the interface its own argument needs —
`measT_lt_narrowing` and `measT_lt_constrain` drop the measure outright, and
`measT_lt_or_subsumes_relate`, `_context₂` and `_context₁` drop it or else hand back a system the
derivation passes through that the one it started from **subsumes**, which the stopping condition of
a standard derivation forbids.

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
general* one, in the only reading that makes `|Σμ|¹_st ≤ |Σ|¹_st` true — `tab:proc_rules1` does not
say it, and `Procedure/TermStep.lean` records why the obvious reading is false. The second is the
rules' premise "fresh rule drawn from `R`": the variables of the rewrite rules are not the system's.
§4.5 needs that of **every** rule of `R`, not only of the one a step fires at, because its sixth
component counts a block's offered recipe at a witness variable per hole, over all the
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

/-- **What a phase carries by convention**: at the step's target and at every system of the phase's
own two runs — the pre-resolution run to a pre-resolved system and the `Discard` run that closes it
— the variables the sixth component is read at are reserved, and *only* that.

Not at every system the priority rules *could* reach from the target. `Imitate` may draw its fresh
family from any name outside the system, a reserved one included, so a convention quantified over
every priority run from the target is unsatisfiable wherever an `Imitate` is reachable, which is
almost everywhere; and what §4.5 spends is the reservation at the
systems the derivation actually passes through — the target and the pre-resolved system in the
measure's drop, every system of the two runs in the branching covers.

It used to carry a second clause, that every unifier the phase applies has its images' nodes among
the problem's, read off a decomposition `Θ₂ = Lν ++ σ(ν)` of the step's target. That clause is gone,
and with it some twenty threaded hypotheses: the priority rules' only unifier is `Project`'s, the
pair it unifies is two of the system's own terms, and the rule now records that its unifier is most
general — so `xMguClosed_of_project` *proves* what the clause assumed. Reading it off a
decomposition of the target was the wrong shape as well as redundant: a target has many
decompositions, and the clause asked the condition of every one of them. -/
structure XPhaseResvd (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1)
    (Θ Δ Δ' : XSystem S α ι) : Prop where
  /-- The step's target keeps the reservations. -/
  start : XResvd R Z Θ
  /-- So does every system of the pre-resolution run. -/
  pre : Relation.ReflTransGen
    (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ
  /-- And every system of the `Discard` run. -/
  disc : Relation.ReflTransGen
    (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Δ'

/-- The pre-resolved system the run ends at keeps them. -/
theorem XPhaseResvd.mid {Θ Δ Δ' : XSystem S α ι} (h : XPhaseResvd R Z Θ Δ Δ') :
    XResvd R Z Δ := by
  induction h.pre with
  | refl => exact h.start
  | tail _ hs _ => exact hs.2

/-- And so does the phase's end. -/
theorem XPhaseResvd.last {Θ Δ Δ' : XSystem S α ι} (h : XPhaseResvd R Z Θ Δ Δ') :
    XResvd R Z Δ' := by
  induction h.disc with
  | refl => exact h.mid
  | tail _ hs _ => exact hs.2

/-- A pre-resolution run whose targets are reserved is a pre-resolution run. -/
theorem XPreStar.of_resvdRun {Θ Δ : XSystem S α ι}
    (h : Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ) :
    XPreStar Θ Δ := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.tail hs.1

/-- And likewise a `Discard` run. -/
theorem XDiscardStar.of_resvdRun {Δ Δ' : XSystem S α ι}
    (h : Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Δ') :
    XDiscardStar Δ Δ' := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact ih.tail hs.1

/-- The runs it carries are runs. -/
theorem XPhaseResvd.toPreStar {Θ Δ Δ' : XSystem S α ι} (h : XPhaseResvd R Z Θ Δ Δ') :
    XPreStar Θ Δ := XPreStar.of_resvdRun h.pre

theorem XPhaseResvd.toDiscardStar {Θ Δ Δ' : XSystem S α ι} (h : XPhaseResvd R Z Θ Δ Δ') :
    XDiscardStar Δ Δ' := XDiscardStar.of_resvdRun h.disc

end Conventions

/-! ### The conventions under a renaming

§4.1's conventions along a phase are conditions on *fixed* variables — the witnesses `Z` and the
rewrite rules' own names — so they are not equivariant for an arbitrary invertible renaming, only
for one that fixes those names. That is exactly the renaming the counting compares successors by,
the fresh choices on both sides avoiding the reserved names.
-/

section ConvRen

variable [DecidableEq (Sigma α)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
  {Γ : XSystem S α ι} {ρ σ : Ren S α}

/-- **The variables a phase reserves**: the witnesses `Z` the sixth component is read at, and the
variables of the rewrite rules. `XResvd` is a condition on these *fixed* names, so it is **not**
equivariant for an arbitrary invertible renaming — one that carries a variable of the system onto a
reserved name breaks it — but it is for a renaming fixing them. -/
def xResvdSet (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) : Set (Sigma α) :=
  {p | (∃ q : Sigma (Hole S α), p = ⟨q.1, Z q⟩) ∨
    ∃ rule ∈ R, p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset}

/-- **A renaming fixing the reservations keeps them.** -/
theorem xResvd_ren (hinv : RenInv ρ σ) (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2)
    (h : XResvd R Z Γ) : XResvd R Z (xRen ρ Γ) := by
  refine ⟨fun q => ?_, fun rule hrule p hp => ?_⟩
  · have hn := not_mem_xVars_ren hinv (h.zed q)
    rwa [hfix ⟨q.1, Z q⟩ (Or.inl ⟨q, rfl⟩)] at hn
  · have hn := not_mem_xVars_ren hinv (h.rules rule hrule p hp)
    rwa [hfix p (Or.inr ⟨rule, hrule, hp⟩)] at hn

/-- **So the reservations travel along the equivalence** `XRenEq`, which is what the run covers
read their predicate along. -/
theorem xResvd_renEq {Γ Δ : XSystem S α ι} (h : XRenEq (xResvdSet R Z) Γ Δ)
    (hres : XResvd R Z Γ) : XResvd R Z Δ := by
  obtain ⟨ρ, σ, hinv, hV, rfl⟩ := h
  exact xResvd_ren hinv hV hres

variable [Kinds S]

/-- **A reserved pre-resolution run renames step by step.** -/
theorem resvdPreRun_ren (hinv : RenInv ρ σ) (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2)
    {Θ Δ : XSystem S α ι}
    (h : Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ) :
    Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') (xRen ρ Θ) (xRen ρ Δ) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨xStep_ren hinv hs.1, xResvd_ren hinv hfix hs.2⟩

/-- **And so does a reserved `Discard` run.** -/
theorem resvdDiscardRun_ren (hinv : RenInv ρ σ) (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2)
    {Δ Δ' : XSystem S α ι}
    (h : Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Δ') :
    Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') (xRen ρ Δ) (xRen ρ Δ') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨xDiscardStep_ren hinv hs.1, xResvd_ren hinv hfix hs.2⟩

/-- **And so the conventions replay**, system by system along the two runs. -/
theorem xPhaseResvd_ren (hinv : RenInv ρ σ) (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2)
    {Θ Δ Δ' : XSystem S α ι} (h : XPhaseResvd R Z Θ Δ Δ') :
    XPhaseResvd R Z (xRen ρ Θ) (xRen ρ Δ) (xRen ρ Δ') :=
  ⟨xResvd_ren hinv hfix h.start, resvdPreRun_ren hinv hfix h.pre,
    resvdDiscardRun_ren hinv hfix h.disc⟩

end ConvRen


/-! ## The cases, assembled

Each case now reads off what a standard derivation carries: the bundle above at the system the step
fired on, the step's own premises, the phase, and the stopping condition. -/

section KnowCount

variable [Kinds S] [DecidableEq (Sigma α)]

/-- The constraints a `Context` block inserts are no rules. -/
theorem xKnowSize_constraints {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) : xKnowSize (d.constraints (ι := ι) Ys) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isKnow]

/-- Nor are its normalisation conditions. -/
theorem xKnowSize_norms {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l) :
    xKnowSize (d.norms (ι := ι)) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isKnow]

/-- **`Context-1`'s block carries exactly one rule**, the one it derives. -/
theorem xKnowSize_block₁ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    (Ys : (q : Sigma (Hole S α)) → α q.1) (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) :
    xKnowSize (d.block₁ (ι := ι) Ys rcp rcp' r) = 1 := by
  unfold Decomp.block₁
  rw [xKnowSize_append, xKnowSize_append, xKnowSize_constraints, xKnowSize_norms, xKnowSize,
    List.countP_cons_of_pos (p := XItem.isKnow) rfl,
    List.countP_cons_of_neg (p := XItem.isKnow) (by simp [XItem.isKnow]), List.countP_nil]

end KnowCount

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
to the end (`XSysOk.preStar`); §4.1's conventions along the phase (`XPhaseResvd`);
and the step's two premises. Nothing else is left. -/
theorem measT_lt_relate (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hok : XSysOk Γ) (hresΓ : XPreResolved Γ)
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hconv : XPhaseResvd R Z (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) Δ Δ')
    (hphase : XPreStar (Γ ++ [XItem.ded X₀ t₀,
      XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀, XItem.norm t₀]) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ') (hstop : ¬ XSubN Γ Δ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  have hokΓ₁ := hok.relate hrule hX₀
  have hokΔ := hokΓ₁.preStar hphase
  exact (measT_lt_or_subsumes_relate i hR hsubt hC hrule hX₀ hok.wf hok.strat hresΓ hokΓ₁.wf
    hokΓ₁.strat hokΓ₁.nps hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hokΓ₁.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)).resolve_right hstop

/-- **`Context-2`'s plank with the step's rule taken from the closure**, the measure and the
reservations staying at `ℛ`. This is finding 144's decoupling arriving at the plank. -/
theorem measT_lt_context₂_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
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
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseResvd R Z (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ Δ')
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hstop : ¬ XSubN (Γ₁ ++ Γ₂) Δ) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₂ Ys rcp ctx') (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₂_renClosureInj
      i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs
    hqfresh hYnew
    hresΓ hok.wf hok.strat hoktgt.wf hoktgt.strat hoktgt.nps hphase hdis
    hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)
    hnorm hsuppl hzone).resolve_right hstop


/-- **`lem:term_princ`'s `Context-2` case, assembled** (procedure.tex:7346–7352): the measure drops
across the step and the phase that follows it, the subsumption the case hands back in its other
branch being at the system the phase first makes pre-resolved — which the derivation passes through,
so the stopping condition rules it out.

Besides the step's own premises, three things enter: the invariant bundle at the system the step
fired on and at its target (`XSysOk`, which the phase carries to the end), §4.1's conventions along
the phase (`XPhaseResvd`), and two readings the step alone does not give — `hsuppl`, which is §4.1's
convention on the unifier, and `hzone`, which is the block's position at the end of an arity zone.

`hsuppl` is now a statement about the unifier and the rule and nothing else: *if each `tᵢ` is an
instance of `lᵢ`, the support lies in `var(l₁,…,lₙ)`* — the thesis' "nous avons supposé par
convention que dans ce cas-là" (procedure.tex:7265), with no mention of the measure. Its premise is
**proved** from the branch: the first component's equality puts each `tᵢ` in `Φ^ℱ` and the fourth's
then makes it an instance of `lᵢ` (`exists_matcher_context₂`). And everything the fifth component's
bound used to take as a hypothesis follows from the convention — the `lᵢ`'s variables are fresh for
the system, so the unifier fixes every variable the system has, and `lᵢμ = tᵢ` puts an image's
variables inside the value of a rule the system already had (`himg_of_supp_lsVars`). What the step
gives on its own is read off here too: the unifier's images are marked normal by the block
(`xStNorm_image_of_block`). -/
theorem measT_lt_context₂ (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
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
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseResvd R Z (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ Δ')
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hstop : ¬ XSubN (Γ₁ ++ Γ₂) Δ) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₂ Ys rcp ctx') (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₂ i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs
    hqfresh hYnew
    hresΓ hok.wf hok.strat hoktgt.wf hoktgt.strat hoktgt.nps hphase hdis
    hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)
    hnorm hsuppl hzone).resolve_right hstop

/-- **And `Context-1`'s.** -/
theorem measT_lt_context₁_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseResvd R Z (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ Δ')
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length)
    (hstop : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → ¬ XSubN (Γ₁ ++ Γ₂) Δ'') :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₁ Ys rcp rcp' r) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₁_renClosureInj
      i hR hsubt hC d hproper hRmem hr hrules hsame hunif
    hsupp hxs
    hqfresh hYnew hsuppl hpol hdisc hresΓ hok.wf
    hok.strat hnorm
    (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) (xSysWF_block_cut hoktgt.wf)
    hoktgt.wf hoktgt.strat hoktgt.nps hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)
    hzone hcut hcut' hlen).resolve_right fun ⟨hn, hc, hl, hs⟩ => hstop hn hc hl hs

/-- **And `Context-1`'s, with the stopping condition tested at a cut the search computes**: the
pre-resolved system the phase reaches, cut at the item standing where the block's rule was
inserted — the number of non-slack items before it being the cut's — must not be subsumed by the
system the step started from, and there is nothing to test when no rule stands there. -/
theorem measT_lt_context₁_cut_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseResvd R Z (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ Δ')
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hstop : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (υ₀ : S.Srt) (M : Term S α υ₀) (t : Val S α ι υ₀),
      Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
      ¬ XSubN (Γ₁ ++ Γ₂) (Λ₁ ++ Λ₂)) :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₁ Ys rcp rcp' r) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_cut_context₁_renClosureInj
      i hR hsubt hC d hproper hRmem hr hrules hsame hunif
    hsupp hxs
    hqfresh hYnew hsuppl hpol hdisc hresΓ hok.wf
    hok.strat hnorm
    (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) (xSysWF_block_cut hoktgt.wf)
    hoktgt.wf hoktgt.strat hoktgt.nps hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)
    hzone).resolve_right fun ⟨hn, hc, hl, Λ₁, Λ₂, υ₀, M, t, h₁, h₂, h₃⟩ =>
      hstop hn hc hl Λ₁ Λ₂ υ₀ M t h₁ h₂ h₃


/-- **`lem:term_princ`'s `Context-1` case, assembled** (procedure.tex:7066–7345): the measure drops
across the step and the phase that follows it, the subsumption the case hands back in its other
branch being at the target of the `Discard` that takes the rule the step added away again — a system
the derivation passes through, so the stopping condition rules it out.

Four of the case's readings are discharged here from the step's own premises: the unifier's images
are marked normal by the block and by the block cut at the rule it adds (`xStNorm_image_of_block`
twice), the narrowable terms the step leaves are the narrowed ones (`xNarrSet_subset_of_context₁`),
the block cut leaves the system well formed (`xSysWF_block_cut`) and leaves the first component
where it is (`xNarr_blockFree_of_context₁`). What is left besides the step's premises and the three
bundles is `hsuppl` (§4.1's convention on the unifier, conditional on each `tᵢ` being an instance of
`lᵢ` — which the branch proves, here at the **phase's** end, that being where this rule's fourth
component is read at all: `exists_matcher_context₁`; and the idempotence the fourth component's own
reading needs comes from `hsupp` and `hμimg`), `hadded` (the rule the step adds is gone by the
phase's end, or was there already), `hzone` and the position of the `Discard` the subsumption is
built at. -/
theorem measT_lt_context₁ (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Γ₁ Γ₂ Δ Δ' Δ'' Λ₁ Λ₂ : XSystem S α ι} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    {υ₀ : S.Srt} {M N : Term S α υ₀} {t : Val S α ι υ₀}
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hok : XSysOk (Γ₁ ++ Γ₂)) (hresΓ : XPreResolved (Γ₁ ++ Γ₂))
    (hoktgt : XSysOk (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ))
    (hconv : XPhaseResvd R Z (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ Δ')
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
      ++ xRecordsFo xs μ) Δ)
    (hresΔ : XPreResolved Δ) (hdis : XDiscardStar Δ Δ')
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : Δ = Λ₁ ++ XItem.know M t :: Λ₂)
    (hcut' : Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N M :: Λ₂)
    (hlen : (xFrameList Λ₁).length = (xFrameList Γ₁).length)
    (hstop : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) → ¬ XSubN (Γ₁ ++ Γ₂) Δ'') :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ Γ₂) i := by
  have hokΔ := hoktgt.preStar hphase
  have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.block₁ Ys rcp rcp' r) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
    (B := d.constraints Ys ++ d.norms ++
      [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
    (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
  exact (measT_lt_or_subsumes_context₁ i hR hsubt hC d hproper hRmem hr hrules hsame hunif
    hsupp hxs
    hqfresh hYnew hsuppl hpol hdisc hresΓ hok.wf
    hok.strat hnorm
    (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) (xSysWF_block_cut hoktgt.wf)
    hoktgt.wf hoktgt.strat hoktgt.nps hphase hdis hokΔ.wf hresΔ
    (fun p hp hc => hoktgt.sep p hp (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
    (fun q => ⟨hconv.start.zed q, hconv.mid.zed q⟩)
    (fun rule hrl p hp => ⟨hconv.start.rules rule hrl p hp,
      hconv.mid.rules rule hrl p hp⟩)
    hzone hcut hcut' hlen).resolve_right fun ⟨hn, hc, hl, hs⟩ => hstop hn hc hl hs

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
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') :
    measT R Z Cst Δ' i < measT R Z Cst Γ i :=
  measT_lt_narrowing i hR hnar ht₀ hsupp hrm hoktgt.wf hoktgt.strat hoktgt.nps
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
    (hphase : XPreStar (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Δ)
    (hdis : XDiscardStar Δ Δ') :
    measT R Z Cst Δ' i < measT R Z Cst (Γ₁ ++ XItem.eq u v :: Γ₂) i :=
  measT_lt_constrain i hR hsupp hoktgt.wf hoktgt.strat hoktgt.nps
    (hphase.toPrioStar.trans hdis.toPrioStar)

end CasesDrop

/-! ## `lem:term_princ`

The five cases differ in what they ask of the step beyond the rule, so the lemma's hypothesis is a
relation of its own: a main step **together with the readings §4.5 takes of it**. It carries less
than the rule does — nothing about legality or freshness that only soundness needs — and more:
§4.1's convention on the unifier at the two `Context` rules — conditional on each `tᵢ` being an
instance of `lᵢ`, which is a statement about the unifier and the rule alone, the branch of the
measure it is spent in being *proved* rather than assumed — the zone-end position for their block,
the three side conditions `Narrowing` needs and that `Constrain`'s unifier marks its images normal,
and, at `Context-1`, that the rule the step adds is gone by the phase's end together with the
`Discard` that takes it away.

So the shape here is **weaker** than "a main rule fired", which is what a termination statement
wants: the fewer premises it reads, the more derivations it covers. -/

section Princ

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι] [Fintype ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
  {Cst : (τ : S.Srt) → Term S α τ}

/-- **A main step, with what §4.5 reads of it.** The four systems are the step's source, its target,
the system its phase first makes pre-resolved, and the phase's end: `Context-1` is the one case that
mentions the last two, because the rule it adds has to be gone by then. -/
inductive XTermSide (R : Rules S α) (i : ι) :
    XSystem S α ι → XSystem S α ι → XSystem S α ι → XSystem S α ι → Prop
  | /-- **Narrowing**, with the three side conditions the rule does not state, the rewrite rule it
    fires at and §4.1's convention on its own unifier. -/
    narrowing {Γ Γ₁ Δ Δ' : XSystem S α ι} {e : ElemRepl S α}
      {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
      (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
      (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
      (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
        (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i)
      (hrm : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
        ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α)) :
      XTermSide R i Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Constrain**, with the one reading of its unifier the first component needs and §4.1's
    convention on it. -/
    constrain {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hmgu : Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)])
      (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
        (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i) :
      XTermSide R i (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Relate**, which asks for nothing beyond the rule it fires at and its fresh variable. -/
    relate {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} (X₀ : α τ) {M₀ : Term S α τ}
      {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
      XTermSide R i Γ
        (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Δ Δ'
  | /-- **Context-2**, with §4.1's convention on its unifier — nothing at all unless each `tᵢ` is
    an instance of `lᵢ`, and then only that the support lies in `var(l₁,…,lₙ)` — the decomposition's
    properness, which is what makes the `lᵢ` **strict** subterms of `l` and so terms the fourth
    component is read over, and its block's position at the end of an arity zone. -/
    context₂ {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
      (hproper : d.Proper)
      {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
      {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
      (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
        (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
          xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
            < xNres (Γ₁ ++ Γ₂))
      (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
      XTermSide R i (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Context-1**, with the same three — the premise of its convention being read at the
    **phase's** end, which is where this rule's fourth component is read at all — and,
    besides, the `Discard` that takes the rule it adds away again (spent at its position), and
    the thesis' clause (3) on the phase's `Discard` run: it removes the rule standing at the
    block's cut first (`hpol`), and that rule can be removed once the three first components have
    not moved (`hdisc`) — which the thesis claims and the search tests. -/
    context₁ {Γ₁ Γ₂ Δ Δ' Δ'' : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (d : Decomp l) (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
      {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
          (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
      (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
        (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
          xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
            < xNres (Γ₁ ++ Γ₂))
      (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
      (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
        xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
        ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
          Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
          ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
      (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
      (hcut : XDiscardStep Δ Δ'')
      (hlen : ∀ Λ₁ Λ₂ : XSystem S α ι, ∀ (υ₀ : S.Srt) (M₀ N₀ : Term S α υ₀)
        (t₀ : Val S α ι υ₀), Δ = Λ₁ ++ XItem.know M₀ t₀ :: Λ₂ →
        Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N₀ M₀ :: Λ₂ →
        (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
      XTermSide R i (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ'
/-- **A main step, with what §4.6's *size count* reads of it**, which is less than `XTermSide`:
`Context-1`'s two unconditional premises about a `Discard` step out of the phase's pre-resolved
system — the step itself (`hcut`) and its position (`hlen`) — are dropped. The measure's drop needs
them (`measT_lt_of_phase` spends them at the endgame); the count never reads them, and a phase whose
first three components dropped need not have such a step at all, its `Discard` run being free where
clause (3) does not order it. This is `PLAN-CH4.md`'s finding 167. -/
inductive XTermSideW (R : Rules S α) (i : ι) :
    XSystem S α ι → XSystem S α ι → XSystem S α ι → XSystem S α ι → Prop
  | /-- **Narrowing**, with the three side conditions the rule does not state, the rewrite rule it
    fires at and §4.1's convention on its own unifier. -/
    narrowing {Γ Γ₁ Δ Δ' : XSystem S α ι} {e : ElemRepl S α}
      {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
      (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
      (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
      (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
        (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i)
      (hrm : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
        ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α)) :
      XTermSideW R i Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Constrain**, with the one reading of its unifier the first component needs and §4.1's
    convention on it. -/
    constrain {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hmgu : Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)])
      (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
        (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
          xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i) :
      XTermSideW R i (Γ₁ ++ XItem.eq u v :: Γ₂)
        (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Relate**, which asks for nothing beyond the rule it fires at and its fresh variable. -/
    relate {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} (X₀ : α τ) {M₀ : Term S α τ}
      {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
      XTermSideW R i Γ
        (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Δ Δ'
  | /-- **Context-2**, with §4.1's convention on its unifier — nothing at all unless each `tᵢ` is
    an instance of `lᵢ`, and then only that the support lies in `var(l₁,…,lₙ)` — the decomposition's
    properness, which is what makes the `lᵢ` **strict** subterms of `l` and so terms the fourth
    component is read over, and its block's position at the end of an arity zone. -/
    context₂ {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l)
      (hproper : d.Proper)
      {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
      {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
      (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
        (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
          xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
            < xNres (Γ₁ ++ Γ₂))
      (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
      XTermSideW R i (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ'
  | /-- **Context-1**, with the same three and the thesis' clause (3) on the phase's `Discard` run
    — it removes the rule standing at the block's cut first (`hpol`), and that rule can be removed
    once the three first components have not moved (`hdisc`) — and **without** the `Discard` step
    out of the phase's pre-resolved system that `XTermSide` asks for unconditionally. -/
    context₁ {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt} {l r : Term S α τ₀}
      (d : Decomp l) (hproper : d.Proper) {Ys : (q : Sigma (Hole S α)) → α q.1}
      {rcp rcp' : Subst S (Hole S α) α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
      {μ : Subst S α α} {xs : List (Sigma α)}
      (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R)
      (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
      (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
          (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
      (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
      (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
      (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
        = Val.isubst (diag μ) (fun _ => q.2))
      (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
      (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
        p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
      (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
      (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
      (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
        (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
          xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
            < xNres (Γ₁ ++ Γ₂))
      (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
      (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
        xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
        ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
          Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
          ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
      (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
      XTermSideW R i (Γ₁ ++ Γ₂)
        (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ'
omit [Nonempty ι] [Subsingleton ι] [Fintype ι] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **And a step §4.5 reads is one the count reads**, the two premises being dropped. -/
theorem XTermSide.toW {i : ι} {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermSide R i Γ Θ Δ Δ') :
    XTermSideW R i Γ Θ Δ Δ' := by
  cases h with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm => exact .narrowing hRmem hmgu hnar ht₀ hsupp hrm
  | constrain hmgu hsupp => exact .constrain hmgu hsupp
  | relate X₀ hrule hX₀ => exact .relate X₀ hrule hX₀
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact .context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone
  | context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl hpol
      hdisc hzone _ _ =>
    exact .context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl
      hpol hdisc hzone


/-- **`lem:term_princ`'s step side with the step's rule taken from the closure**, which is finding
144's decoupling at the plank the whole chapter funnels through: the step fires at a *fresh copy* of
a rule of `ℛ`, while the measure, the reservations and the finiteness are all read at `ℛ` itself.

Three of the five branches do not notice at all — `Constrain` and `Relate` never name the rule's
rule set, and `Narrowing` names it only at the two reads `section Closure` proves invariant, so the
first component's set and the closed reduced reduct cross by rewriting. The two `Context` branches
go to their closure variants. -/
theorem measT_lt_of_phase_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide (renClosureInj R) i Γ Θ Δ Δ')
    (hok : XSysOk Γ) (hresΓ : XPreResolved Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ)
    (hdis : XDiscardStar Δ Δ')
    (hstop : ∀ Λ : XSystem S α ι, XPrioStar Θ Λ → ¬ XSubN Γ Λ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact measT_lt_narrowing_of_phase i hR hnar (xNarrSet_renClosureInj Γ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp) hoktgt hphase hdis
  | constrain hmgu hsupp =>
    exact measT_lt_constrain_of_phase i hR hsupp hoktgt hphase hdis
  | relate X₀ hrule hX₀ =>
    exact measT_lt_relate i hR hsubt hC hok hresΓ hrule hX₀ hconv hphase hresΔ hdis
      (hstop Δ hphase.toPrioStar)
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact measT_lt_context₂_renClosureInj i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hok hresΓ hoktgt hconv hphase hresΔ hdis hzone
      (hstop Δ hphase.toPrioStar)
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    cases hcut with
    | @mk Λ₁ Λ₂ υ₀ M N t hded hN hprec =>
      exact measT_lt_context₁_renClosureInj i hR hsubt hC d hproper hRmem
        hr hrules hsame hunif hsupp hxs
        hqfresh
        hYnew hsuppl hpol
        (fun hn hc hl => hdisc (by rwa [xNarr_renClosureInj, xNarr_renClosureInj]) hc
          (by rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj]))
        hok hresΓ hoktgt hconv hphase hresΔ hdis hzone rfl rfl
        (hlen Λ₁ Λ₂ υ₀ M N t rfl rfl)
        fun _ _ _ => hstop _ (hphase.toPrioStar.tail (XDiscardStep.mk hded hN hprec).toPrioStep)


/-- **The same, with the stopping condition tested where the phase spends it**: at the system the
pre-resolution run reaches and at the one-step `Discard` targets of that system. These are the two
tests a search makes, the universal form over every priority run being what §4.5 states and not
what its proof uses. -/
theorem measT_lt_of_phase_tested_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide (renClosureInj R) i Γ Θ Δ Δ')
    (hok : XSysOk Γ) (hresΓ : XPreResolved Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ)
    (hdis : XDiscardStar Δ Δ')
    (hstopΔ : ¬ XSubN Γ Δ)
    (hstopD : ∀ Δ'' : XSystem S α ι, XDiscardStep Δ Δ'' → ¬ XSubN Γ Δ'') :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact measT_lt_narrowing_of_phase i hR hnar (xNarrSet_renClosureInj Γ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp) hoktgt hphase hdis
  | constrain hmgu hsupp =>
    exact measT_lt_constrain_of_phase i hR hsupp hoktgt hphase hdis
  | relate X₀ hrule hX₀ =>
    exact measT_lt_relate i hR hsubt hC hok hresΓ hrule hX₀ hconv hphase hresΔ hdis hstopΔ
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact measT_lt_context₂_renClosureInj i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hok hresΓ hoktgt hconv hphase hresΔ hdis hzone hstopΔ
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    have hstop'' := hstopD Δ'' hcut
    cases hcut with
    | @mk Λ₁ Λ₂ υ₀ M N t hded hN hprec =>
      exact measT_lt_context₁_renClosureInj i hR hsubt hC d hproper hRmem
        hr hrules hsame hunif hsupp hxs
        hqfresh
        hYnew hsuppl hpol
        (fun hn hc hl => hdisc (by rwa [xNarr_renClosureInj, xNarr_renClosureInj]) hc
          (by rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj]))
        hok hresΓ hoktgt hconv hphase hresΔ hdis hzone rfl rfl
        (hlen Λ₁ Λ₂ υ₀ M N t rfl rfl) fun _ _ _ => hstop''

/-- **The same, with the stopping condition tested at the pre-resolved system alone**, for a step
that adds no rule: that rules the `Context-1` case out, the one reading that spends the condition
elsewhere. The search takes it for the four other main rules, whose targets keep the number of
rules, and `measT_lt_context₁_cut_renClosureInj` for `Context-1`. -/
theorem measT_lt_of_phase_testedΔ_renClosureInj (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide (renClosureInj R) i Γ Θ Δ Δ') (hknow : xKnowSize Θ ≤ xKnowSize Γ)
    (hok : XSysOk Γ) (hresΓ : XPreResolved Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ)
    (hdis : XDiscardStar Δ Δ')
    (hstopΔ : ¬ XSubN Γ Δ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact measT_lt_narrowing_of_phase i hR hnar (xNarrSet_renClosureInj Γ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp) hoktgt hphase hdis
  | constrain hmgu hsupp =>
    exact measT_lt_constrain_of_phase i hR hsupp hoktgt hphase hdis
  | relate X₀ hrule hX₀ =>
    exact measT_lt_relate i hR hsubt hC hok hresΓ hrule hX₀ hconv hphase hresΔ hdis hstopΔ
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact measT_lt_context₂_renClosureInj i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hok hresΓ hoktgt hconv hphase hresΔ hdis hzone hstopΔ
  | @context₁ Γ₁ Γ₂ _ _ _ _ _ _ d _ Ys rcp rcp' _ μ xs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exfalso
    simp only [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_block₁] at hknow
    omega

/-- **`lem:term_princ`** (procedure.tex:6889–6910): along one phase of a standard derivation — a
main rule on a system saturated for the priority rules, then the priority rules until the system is
saturated for them again — the measure **drops**.

The stopping condition enters as the thesis states it, at every system the phase passes through:
"tout système intermédiaire `Σ''`, `Σ ≱ Σ''`". Three of the five cases spend it, at the system the
phase first makes pre-resolved and — for `Context-1` — at the target of the `Discard` that takes
the rule the step added away.

The thesis' two further conclusions, the bounds on `|Σ'|¹_st`, belong with §4.6: they are about the
*size* of the systems, which is not one of the seven components, and they are what the complexity
argument reads rather than the termination one. -/
theorem measT_lt_of_phase (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide R i Γ Θ Δ Δ')
    (hok : XSysOk Γ) (hresΓ : XPreResolved Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ)
    (hdis : XDiscardStar Δ Δ')
    (hstop : ∀ Λ : XSystem S α ι, XPrioStar Θ Λ → ¬ XSubN Γ Λ) :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact measT_lt_narrowing_of_phase i hR hnar ht₀ hsupp hrm hoktgt hphase hdis
  | constrain hmgu hsupp =>
    exact measT_lt_constrain_of_phase i hR hsupp hoktgt hphase hdis
  | relate X₀ hrule hX₀ =>
    exact measT_lt_relate i hR hsubt hC hok hresΓ hrule hX₀ hconv hphase hresΔ hdis
      (hstop Δ hphase.toPrioStar)
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact measT_lt_context₂ i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs hqfresh hYnew
      hsuppl hok hresΓ hoktgt hconv hphase hresΔ hdis hzone (hstop Δ hphase.toPrioStar)
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    cases hcut with
    | @mk Λ₁ Λ₂ υ₀ M N t hded hN hprec =>
      exact measT_lt_context₁ i hR hsubt hC d hproper hRmem hr hrules hsame hunif hsupp hxs
        hqfresh
        hYnew hsuppl hpol hdisc hok hresΓ hoktgt hconv hphase hresΔ hdis hzone rfl rfl
        (hlen Λ₁ Λ₂ υ₀ M N t rfl rfl)
        fun _ _ _ => hstop _ (hphase.toPrioStar.tail (XDiscardStep.mk hded hN hprec).toPrioStep)

/-- **And at the chapter's own rule set, with the stopping condition tested where the phase spends
it**: at the system the pre-resolution run reaches, and — only for `Context-1`, the one reading
that spends it elsewhere — at the `Discard` target the step's own cut names. The universal form
over every priority run is what §4.5 *states*; this is what its proof uses, and the difference is
not cosmetic: a condition quantified over runs the derivation never takes is one the completeness
construction cannot be asked to deliver, and finding 160 showed that such a quantification can even
be unsatisfiable. -/
theorem measT_lt_of_phase_tested (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide R i Γ Θ Δ Δ')
    (hok : XSysOk Γ) (hresΓ : XPreResolved Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hresΔ : XPreResolved Δ)
    (hdis : XDiscardStar Δ Δ')
    (hstopΔ : ¬ XSubN Γ Δ)
    (hstopD : ∀ Δ'' : XSystem S α ι, XDiscardStep Δ Δ'' → ¬ XSubN Γ Δ'') :
    measT R Z Cst Δ' i < measT R Z Cst Γ i := by
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact measT_lt_narrowing_of_phase i hR hnar ht₀ hsupp hrm hoktgt hphase hdis
  | constrain hmgu hsupp =>
    exact measT_lt_constrain_of_phase i hR hsupp hoktgt hphase hdis
  | relate X₀ hrule hX₀ =>
    exact measT_lt_relate i hR hsubt hC hok hresΓ hrule hX₀ hconv hphase hresΔ hdis hstopΔ
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact measT_lt_context₂ i hR hsubt hC d hproper hRmem hrules hunif hsupp hxs hqfresh hYnew
      hsuppl hok hresΓ hoktgt hconv hphase hresΔ hdis hzone hstopΔ
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    cases hcut with
    | @mk Λ₁ Λ₂ υ₀ M N t hded hN hprec =>
      exact measT_lt_context₁ i hR hsubt hC d hproper hRmem hr hrules hsame hunif hsupp hxs
        hqfresh
        hYnew hsuppl hpol hdisc hok hresΓ hoktgt hconv hphase hresΔ hdis hzone rfl rfl
        (hlen Λ₁ Λ₂ υ₀ M N t rfl rfl)
        fun _ _ _ => hstopD _ (XDiscardStep.mk hded hN hprec)

/-! ## `prop:terminaison`'s first half: the phases are well founded

The thesis concludes termination from three things: `lem:term_princ`, the priority rules' own
termination, and the well-foundedness of `>_t` (procedure.tex:7379–7386). The middle one is what
makes each phase *finite* and is already in `Procedure/PreTerm.lean`; what is left is the outer
induction, which is this. -/

end Princ

/-! ### From the rule to the bundle, at `Narrowing`

`XTermSide` is weaker than `XMainStep` in what it asks about legality and freshness and stronger in
what it asks about the measure, so neither implies the other outright. What §4.5 needs, though, is
only one direction: that a step the procedure makes *satisfies the readings*. At `Narrowing` it
does, and all three readings are theorems — the rule's own premise that the redex is a term of
`Φ;𝒞`, its side condition on `𝒩`, its unifier, and the subterm property are between them enough.
-/

section SideOfRule

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **`Constrain`'s bundle is a reading of the rule too**, and a shorter one: the rule adds the
value it unifies to `𝒩`, so the images need only be nodes of that value's instance. -/
theorem xTermSide_constrain_of_rule (i : ι) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hmgu : ∀ j : ι, Mgu μ [(⟨τ, u j, v j⟩ : Rule S α)]) :
    XTermSide R i (Γ₁ ++ XItem.eq u v :: Γ₂)
      (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) Δ Δ' :=
  XTermSide.constrain (hmgu i) (mem_xStNorm_of_mgu_constrain i hunif (hmgu i))

/-- **And `Relate`'s is the rule**, which carries nothing the measure does not read: the rule it
fires at and the fresh variable it invents. -/
theorem xTermSide_relate_of_rule (i : ι) {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt} (X₀ : α τ)
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    XTermSide R i Γ
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) Δ Δ' :=
  XTermSide.relate X₀ hrule hX₀

variable [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **§4.5's premise bundle at `Narrowing` is a reading of the rule.** -/
theorem xTermSide_narrowing_of_rule (i : ι) (hsubt : SubtermProperty R)
    {Γ Γ₁ Δ Δ' : XSystem S α ι} {e : ElemRepl S α}
    {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort e.head), l ≠ Term.var y)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ → ∀ j : ι,
      (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∉ (t j).subterms)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
    (ht₀st : ∃ j : ι, (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ j) :
    XTermSide R i Γ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) Δ Δ' :=
  XTermSide.narrowing hR hmgu hnar (mem_xNarrSet_of_narrowing R i hR hunif hnorm ht₀st)
    (mem_xStNorm_of_mgu_narrowing i hl hunif hmgu hsupp hxs)
    (mem_xStNorm_target_of_subtermProperty i hsubt hR hunif)

/-- **So a `Narrowing` step of the procedure is one `lem:term_princ` reads**, which is the first
plank of the bridge the plan never recorded as owed: until it, `wellFounded_xTermPhase` spoke of a
relation no derivation was known to satisfy. -/
theorem xTermSide_of_narrowStep (i : ι) (hsubt : SubtermProperty R) {Γ Θ : XSystem S α ι}
    (hstep : XNarrowStep R Γ Θ) (Δ Δ' : XSystem S α ι) : XTermSide R i Γ Θ Δ Δ' := by
  cases hstep with
  | mk hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh ht₀vars
      hμvars hmgu ht₀st =>
    exact xTermSide_narrowing_of_rule i hsubt hR hl hunif hnar hsupp hxs hnorm hmgu ht₀st

end SideOfRule

/-! ### And the two `Context` rules, bar their positions

What stood between the two `Context` rules and their planks was §4.5's convention on the unifier,
which no rule can carry, no unifier having that support at a problem whose `lᵢ` share a variable.
What a rule *can* carry is the premise it now does — *if the step's problem has a common matcher,
the unifier applied fixes every variable the system has* — and the convention's conditional form is
then a theorem (`suppl_or_xNres_lt_context₂`/`₁`): either the support lies in `var(l₁,…,lₙ)`, or the
step drops the fifth component and the case of `lem:term_princ` closes there.

So the planks below read everything §4.5 asks of the **step** off the rule. What is left is about
positions, not unifiers: `hzone` is the block's place at the end of an arity zone, which the rule
does not fix but `XContext₂Step.move` does, and at `Context-1` the four `hpol`, `hdisc`, `hlen`,
`hcut` are about the **phase** — the `Discard` run that takes the added rule away again, first — so
they can only come from the phase-level plank.
-/

section SideOfContext

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] {R : Rules S α}

/-- **`Context-2`'s premise bundle is a reading of the rule**, bar the block's position. -/
theorem xTermSide_context₂_of_rule (i : ι) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp : Subst S (Hole S α) α} {ctx' : Term S (Hole S α) τ₀}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hmgu : ∀ j : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 j, q.2⟩ : Rule S α)))
    (hμfix : ∀ j : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 j) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    XTermSide R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ' :=
  XTermSide.context₂ d hproper hR (hmgu i) hrules hunif hsupp hxs hqfresh hYnew
    (fun hinst => suppl_or_xNres_lt_context₂ i d (hmgu i) hunif hsupp hxs hrules hqfresh
      (hμfix i) hinst) hzone

/-- **And `Context-1`'s is**, bar the block's position and the `Discard` that takes the rule it
adds away again. -/
theorem xTermSide_context₁_of_rule (i : ι) {Γ₁ Γ₂ Δ Δ' Δ'' : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hmgu : ∀ j : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 j, q.2⟩ : Rule S α)))
    (hμfix : ∀ j : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 j) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : XDiscardStep Δ Δ'')
    (hlen : ∀ Λ₁ Λ₂ : XSystem S α ι, ∀ (υ₀ : S.Srt) (M₀ N₀ : Term S α υ₀)
      (t₀ : Val S α ι υ₀), Δ = Λ₁ ++ XItem.know M₀ t₀ :: Λ₂ →
      Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N₀ M₀ :: Λ₂ →
      (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    XTermSide R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ' :=
  XTermSide.context₁ d hproper hR (hmgu i) hr hrules hsame hunif hsupp hxs hqfresh hYnew
    (fun hinst => suppl_or_xNres_lt_context₁ i d (hmgu i) hunif hsupp hxs hrules hqfresh hr
      (hμfix i) hinst) hpol hdisc hzone hcut hlen

/-- **`Context-1`'s reading at the count's own relation**, which is the constructor with the two
cut premises dropped (finding 167): what is left is the rule, the unifier, clause (3)'s run and the
conditional discardability — everything a phase can be asked for. -/
theorem xTermSideW_context₁_of_rule (i : ι) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hmgu : ∀ j : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 j, q.2⟩ : Rule S α)))
    (hμfix : ∀ j : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 j) →
      ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    XTermSideW R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ' :=
  XTermSideW.context₁ d hproper hR (hmgu i) hr hrules hsame hunif hsupp hxs hqfresh hYnew
    (fun hinst => suppl_or_xNres_lt_context₁ i d (hmgu i) hunif hsupp hxs hrules hqfresh hr
      (hμfix i) hinst) hpol hdisc hzone

end SideOfContext

/-! ### And the sixth rule: a phase whose main rule is `Discard`

`Discard` is a rule of the procedure, so `XMainStep` carries it — `XTrans` is that relation together
with the pre-resolution ones — and it is at the same time a **priority** rule of §4.4's order, above
the five rules `lem:term_princ` is about. The encoding of a standard derivation does not forbid a
phase from taking it as its main step, and §4.5 gives no drop for such a phase: the measure's sixth
and seventh components are compared only in the endgame branch, where the phase is known to be
unification-free, so a run of priority rules alone is not even known to leave the measure where it
was.

What *is* true is that such a phase is a run of priority rules from end to end — `Discard`, then
the pre-resolution rules, then `Discard` again — and the outer induction has the priority rules'
own termination to spend on it. So the derivation-level plank of the bridge concludes a
**disjunction**: a phase is one `lem:term_princ` reads, or a priority run. This is its second half,
and it needs nothing but the priority order.
-/

section DiscardPhase

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The invariant bundle travels along a whole standard derivation.** Each phase is a main rule
and then priority rules, and `XSysOk` is kept by both (`XSysOk.mainStep`, `.preStar`,
`.discardStar`), so a derivation from a system that has it lands on systems that have it. This is
what the derivation-level plank reads the bundle off. -/
theorem XSysOk.stdStar {R : Rules S α} {Γ Δ : XSystem S α ι} (h : XSysOk Γ)
    (hd : XStdStar R Γ Δ) : XSysOk Δ := by
  induction hd with
  | start hdisc => exact h.discardStar hdisc
  | phase _ hpre hstep hrun hres hdisc ih =>
    exact ((ih.mainStep hstep).preStar hrun).discardStar hdisc

/-- **A phase whose main rule is `Discard` is a run of priority rules.** -/
theorem xPrioStar_of_discardPhase {Δ Θ Λ₁ Λ : XSystem S α ι} (hstep : XDiscardStep Δ Θ)
    (hrun : XPreStar Θ Λ₁) (hdisc : XDiscardStar Λ₁ Λ) : XPrioStar Δ Λ :=
  (XPrioStar.head hstep.toPrioStep hrun.toPrioStar).trans hdisc.toPrioStar

end DiscardPhase

/-! ## The phase-level plank: a main rule of the procedure, read as §4.5 reads it

Four of the six rules a phase can take are read off the rule alone — `Narrowing`, `Constrain`,
`Relate` and, in the disjunction's other branch, `Discard`. The two `Context` rules owe what is
**not** about the rule, and both pieces are properties of the derivation the step sits in rather
than premises a rule could carry: the **position** of the block — the thesis' `𝒞` is a set, so any
position inside the arity zone is faithful and the encoding has to choose one — and, at `Context-1`,
the `Discard` that takes the rule the step adds away again. They enter here as conditions on the
phase, stated over the data a block insertion exposes.
-/

section PhasePlank

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
  {R : Rules S α}

/-- **What the two `Context` rules owe, as a condition on the phase.** Their premise bundles are
readings of the rule bar two things, and neither can be a premise: the **position** of the block —
the thesis' `𝒞` is a set, so any position inside the arity zone is faithful and the encoding has to
choose one, and the end of the zone is the choice that keeps `Coalesce` from permuting `𝒞` — and, at
`Context-1`, the `Discard` that takes the rule the step adds away again. So what a phase whose main
rule is a `Context` rule owes is exactly the bundle at that step, and
`xTermSide_context₂_of_rule`/`xTermSide_context₁_of_rule` are what a caller holding a zone-end step
and the phase's `Discard` gives it with.

Stating it this way rather than as a condition on the splits of the system is deliberate: the
condition has to be **dischargeable by whoever built the step**, and the completeness construction
builds one step at one split — it knows nothing of the other ways its target might read as a block
insertion. -/
def XCtxSideOwed (R : Rules S α) (i : ι) (Δ Θ Λ₁ Λ : XSystem S α ι) : Prop :=
  XContext₁Step R Δ Θ ∨ XContext₂Step R Δ Θ → XTermSide R i Δ Θ Λ₁ Λ

/-- **A main rule of the procedure is one `lem:term_princ` reads, or it is `Discard`.** This is the
bridge's last per-step plank: every one of §4.5's readings of the step comes off the rule's own
premises, except the two the derivation owes, which are hypotheses here. -/
theorem xTermSide_or_discardStep_of_mainStep (i : ι) (hsubt : SubtermProperty R)
    {Δ Θ Λ₁ Λ : XSystem S α ι} (hstep : XMainStep R Δ Θ) (hctx : XCtxSideOwed R i Δ Θ Λ₁ Λ) :
    XTermSide R i Δ Θ Λ₁ Λ ∨ XDiscardStep Δ Θ := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact Or.inl
      (xTermSide_narrowing_of_rule i hsubt hR hl hunif hnar hsupp hxs hnorm hmgu ht₀st)
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact Or.inl (xTermSide_constrain_of_rule i hunif hmgu)
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
      hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    exact Or.inl (hctx (Or.inl (XContext₁Step.mk hR d hproper hr rcp rcp' zc Ys hrules hfresh
      hsame hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg
      hqfo hqfresh hμvars hmgu hμfix)))
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    exact Or.inl (hctx (Or.inr (XContext₂Step.mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys
      hrules hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
      hqfresh hμvars hmgu hμfix)))
  | relate X₀ hrule hX₀ => exact Or.inl (xTermSide_relate_of_rule i X₀ hrule hX₀)
  | discard hded hN hprec => exact Or.inr (.mk hded hN hprec)

/-- **What they owe the *count*, which is less.** `XTermSideW` drops `Context-1`'s two unconditional
premises about a `Discard` step out of the phase's pre-resolved system, so this is the condition
§4.6's size bound asks of a `Context` phase (finding 167) where `prop:terminaison`(1) asks
`XCtxSideOwed`. A phase whose first three components dropped has no such `Discard` step to exhibit —
clause (3) orders its run only where the rule at the cut is discardable — so the difference is not
bookkeeping: it is the whole of what an enumerated phase cannot supply. -/
def XCtxSideOwedW (R : Rules S α) (i : ι) (Δ Θ Λ₁ Λ : XSystem S α ι) : Prop :=
  XContext₁Step R Δ Θ ∨ XContext₂Step R Δ Θ → XTermSideW R i Δ Θ Λ₁ Λ

omit [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] in
/-- **And the stronger condition implies it.** -/
theorem XCtxSideOwed.toW {i : ι} {Δ Θ Λ₁ Λ : XSystem S α ι}
    (h : XCtxSideOwed R i Δ Θ Λ₁ Λ) : XCtxSideOwedW R i Δ Θ Λ₁ Λ := fun hc => (h hc).toW

/-- **The plank at the count's reading**: the same five cases, the three rules that owe nothing
going through `XTermSide.toW`. -/
theorem xTermSideW_or_discardStep_of_mainStep (i : ι) (hsubt : SubtermProperty R)
    {Δ Θ Λ₁ Λ : XSystem S α ι} (hstep : XMainStep R Δ Θ) (hctx : XCtxSideOwedW R i Δ Θ Λ₁ Λ) :
    XTermSideW R i Δ Θ Λ₁ Λ ∨ XDiscardStep Δ Θ := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact Or.inl
      (xTermSide_narrowing_of_rule i hsubt hR hl hunif hnar hsupp hxs hnorm hmgu ht₀st).toW
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact Or.inl (xTermSide_constrain_of_rule i hunif hmgu).toW
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
      hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    exact Or.inl (hctx (Or.inl (XContext₁Step.mk hR d hproper hr rcp rcp' zc Ys hrules hfresh
      hsame hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg
      hqfo hqfresh hμvars hmgu hμfix)))
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    exact Or.inl (hctx (Or.inr (XContext₂Step.mk hR d hproper ctx' hpub' hinst' hvars' rcp Ys
      hrules hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
      hqfresh hμvars hmgu hμfix)))
  | relate X₀ hrule hX₀ => exact Or.inl (xTermSide_relate_of_rule i X₀ hrule hX₀).toW
  | discard hded hN hprec => exact Or.inr (.mk hded hN hprec)

end PhasePlank

/-! ## The premise bundle replays under a renaming

`prop:terminaison`'s first clause counts the successors of a system **modulo renaming**, and the
relation it counts is the phase — so `XTermSide`, the bundle of premises `lem:term_princ` reads, has
to be equivariant. It is, for a renaming that fixes the rewrite rules' own variables, and the fixing
is needed in exactly one place per case: the rule the step fires at has to stay a rule of `ℛ`.
Everything else is carried by the `_ren` lemmas of `Procedure/Rename.lean` — the rules' own replays
— read at the renamed decomposition and the conjugated unifier.

The cases are stated one at a time, each taking the rule-membership premise **already renamed**, so
that the rule set enters only where it has to.
-/

section SideRen

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {ρ σ : Ren S α} {i : ι}

/-- **`Relate` replays**: it asks for the rule it fires at and a fresh variable, and both travel. -/
theorem xTermSide_relate_ren (hinv : RenInv ρ σ) {Γ Δ Δ' : XSystem S α ι} {τ : S.Srt}
    {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) :
    XTermSide R i (xRen ρ Γ)
      (xRen ρ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
      (xRen ρ Δ) (xRen ρ Δ') := by
  have hΘ : xRen ρ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
      = xRen ρ Γ ++ [XItem.ded (ρ τ X₀) (Val.isubst (diag ρ.toSubst) t₀),
          XItem.eqn [] (Term.var (ρ τ X₀)) (M₀.subst ρ.toSubst),
          XItem.norm (Val.isubst (diag ρ.toSubst) t₀)] := by
    simp [xRen, XItem.ren]
  rw [hΘ]
  exact XTermSide.relate _ (xRule_ren ρ hrule) (not_mem_xVars_ren hinv hX₀)

/-- **`Constrain` replays**: its unifier is the conjugate and the one clause it carries about the
unifier's images is `xSuppNorm_ren`. -/
theorem xTermSide_constrain_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hmgu : Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)])
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) i) :
    XTermSide R i (xRen ρ (Γ₁ ++ XItem.eq u v :: Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
      (xRen ρ Δ) (xRen ρ Δ') := by
  have hsrc : xRen ρ (Γ₁ ++ XItem.eq u v :: Γ₂)
      = xRen ρ Γ₁ ++ XItem.eq (Val.isubst (diag ρ.toSubst) u) (Val.isubst (diag ρ.toSubst) v)
          :: xRen ρ Γ₂ := by
    simp [XItem.ren]
  have hblk : xRen ρ (Γ₁ ++ Γ₂ ++ [XItem.norm u])
      = xRen ρ Γ₁ ++ xRen ρ Γ₂ ++ [XItem.norm (Val.isubst (diag ρ.toSubst) u)] := by
    simp [XItem.ren]
  have hΘ : xRen ρ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      = xSubstFo (rcRen ρ σ μ)
          (xRen ρ Γ₁ ++ xRen ρ Γ₂ ++ [XItem.norm (Val.isubst (diag ρ.toSubst) u)])
        ++ xRecordsFo (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
            (rcRen ρ σ μ) := by
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hblk]
  have hsupp' := xSuppNorm_ren hinv hsupp
  rw [hΘ] at hsupp'
  rw [hsrc, hΘ]
  refine XTermSide.constrain ?_ hsupp'
  have hm := Mgu.ren hinv hmgu
  have heqs : ([(⟨τ, u i, v i⟩ : Rule S α)].map (substEqn ρ.toSubst))
      = [(⟨τ, Val.isubst (diag ρ.toSubst) u i, Val.isubst (diag ρ.toSubst) v i⟩ : Rule S α)] := by
    simp [substEqn, isubst_diag_apply]
  rwa [heqs] at hm

/-- **`Narrowing` replays.** The replacement renames (`ElemRepl.ren`), the narrowed system renames
with it (`xRen_narrows`), the redex is the renamed redex and so is in the renamed narrowable set
(`xNarrSet_xRen`), and the two clauses about the unifier's images are `xSuppNorm_ren` and — for the
rule's own right-hand side — `xStNorm_xRen` and `closedRed_ren_iff`. The rule it fires at enters
only as the membership premise, taken here already renamed. -/
theorem xTermSide_narrowing_ren (hinv : RenInv ρ σ) {Γ Γ₁ Δ Δ' : XSystem S α ι}
    {e : ElemRepl S α} {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hRmem : (⟨S.resSort e.head, l.subst ρ.toSubst, e.target.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
    (hnar : List.Forall₂ (XItem.Narrows e) Γ Γ₁)
    (ht₀ : (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xNarrSet R Γ i)
    (hsupp : ∀ x : Sigma α, μ x.1 x.2 ≠ Term.var x.2 →
      (⟨x.1, μ x.1 x.2⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i)
    (hrm : (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α) ∈
        xStNorm (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ) i ∨
      ClosedRed R (⟨S.resSort e.head, e.target.subst μ⟩ : STerm S α)) :
    XTermSide R i (xRen ρ Γ) (xRen ρ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ))
      (xRen ρ Δ) (xRen ρ Δ') := by
  have hΘ : xRen ρ (xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)
      = xSubstFo (rcRen ρ σ μ) (xRen ρ Γ₁ ++ xNorms (e.ren ρ))
        ++ xRecordsFo (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
            (rcRen ρ σ μ) := by
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, xRen_append,
      xNorms_ren ρ e]
  have htgt : ((e.ren ρ).target.subst (rcRen ρ σ μ) : Term S α (S.resSort e.head))
      = (e.target.subst μ).subst ρ.toSubst := subst_rcRen hinv.left μ e.target
  have hsupp' := xSuppNorm_ren hinv hsupp
  rw [hΘ] at hsupp'
  rw [hΘ]
  refine XTermSide.narrowing hRmem ?_ (xRen_narrows hinv.left hnar) ?_ hsupp' ?_
  · have hm := Mgu.ren hinv hmgu
    have heqs : ([(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)].map
          (substEqn ρ.toSubst))
        = [(⟨S.resSort e.head, Term.app (e.ren ρ).head rfl (e.ren ρ).args,
            l.subst ρ.toSubst⟩ : Rule S α)] := by
      simp [substEqn, Rule.lhs, Rule.rhs, ElemRepl.ren, Term.subst_app]
    rwa [heqs] at hm
  · rw [xNarrSet_xRen hinv]
    exact ⟨_, ht₀, by simp [ElemRepl.ren, Term.subst_app]⟩
  · rw [htgt, ← hΘ]
    rcases hrm with hc | hc
    · refine Or.inl ?_
      rw [xStNorm_xRen]
      exact ⟨_, hc, rfl⟩
    · exact Or.inr ((closedRed_ren_iff ρ).mpr hc)

/-- **`Context-2` replays.** Every premise but one is a `_ren` lemma of `Procedure/Rename.lean` read
at the renamed decomposition `d.ren hinv` and the conjugated unifier: the block it inserts renames
(`Decomp.block₂_ren`), the unification problem is the renamed problem (`eqs_ren_of_decomp`), and
§4.1's convention on the unifier's support is read through `Decomp.lsVars_ren`. The one premise that
is not is the rule membership, taken here already renamed — which is why the counting needs a
renaming that fixes the rewrite rules' variables. -/
theorem xTermSide_context₂_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ Δ Δ' : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hRmem : (⟨τ₀, l.subst ρ.toSubst, r.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) :
    XTermSide R i (xRen ρ (Γ₁ ++ Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
      (xRen ρ Δ) (xRen ρ Δ') := by
  have hΘ : xRen ρ (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
      = xSubstFo (rcRen ρ σ μ)
          (xRen ρ Γ₁ ++ (d.ren hinv).block₂ (ysRen ρ σ Ys) (rcpRen ρ σ rcp)
              (ctx'.subst (holeRen ρ).toSubst) ++ xRen ρ Γ₂)
        ++ xRecordsFo (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
            (rcRen ρ σ μ) := by
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, xRen_append, xRen_append,
      d.block₂_ren hinv Ys rcp ctx']
  rw [xRen_append, hΘ]
  refine XTermSide.context₂ (d.ren hinv) (Decomp.proper_ren hinv hproper) hRmem ?_
    (xCtxRules_ren hinv hrules) (xCtxUnif_ren hinv hunif)
    (rcRen_eq_var_of_not_mem_map hinv hsupp) (xCtxXs_ren hinv hxs)
    (xCtxQfresh_ren hinv hqfresh) ?_ ?_ ?_
  · have hm := Mgu.ren hinv hmgu
    rwa [← eqs_ren_of_decomp hinv d tv i] at hm
  · intro q hq
    rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [ysRen_ren hinv, ← xRen_append]
    exact not_mem_xVars_ren hinv (hYnew q₀ hq₀)
  · intro hinst
    have hinst' : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i := by
      intro q hq
      obtain ⟨ν, hν⟩ := hinst ⟨q.1, holeRen ρ q.1 q.2⟩
        (by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq)
      dsimp only at hν
      rw [tvRen_ren hinv, isubst_diag_apply, holeRen] at hν
      refine ⟨fun υ y => (ν υ (ρ υ y)).subst σ.toSubst, ?_⟩
      rw [subst_comp_ren_inv ν (q.2), hν, Term.subst_ren_ren hinv.left]
    rcases hsuppl hinst' with hs | hlt
    · refine Or.inl fun p hne => ?_
      rw [Decomp.lsVars_ren hinv]
      exact ⟨⟨p.1, σ p.1 p.2⟩, hs _ (rcRen_ne_var hinv hne), by simp [hinv.right]⟩
    · refine Or.inr ?_
      rw [← hΘ, ← xRen_append, xNres_ren hinv, xNres_ren hinv]
      exact hlt
  · intro p hp
    rw [xDed_xRen] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [nPars_xRen, ← xRen_append, dedLevel_xRen hinv.injective]
    exact hzone p₀ hp₀

/-- **`Context-1` replays.** It shares every premise of `Context-2` but carries more, and each is
read back through the renaming: the rule's right-hand side is a strict subterm of one of the `lᵢ`
or a closed normal term (`Term.subterms_subst_ren` and `normal_ren`), the second recipe agrees with
the first on the holes it reuses (`rcpRen_ren`), the `Discard` run respects clause (3) at the
renamed cut (`xPolicyRun_ren`), and the rule standing at that cut can be removed — the cut read
back at the system itself and the discardability renamed forward (`xDiscardable_ren`), as in
`xPolicyRun_ren`'s proof. -/
theorem xTermSide_context₁_ren (hinv : RenInv ρ σ) {Γ₁ Γ₂ Δ Δ' Δ'' : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} (d : Decomp l) (hproper : d.Proper)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hRmem : (⟨τ₀, l.subst ρ.toSubst, r.subst ρ.toSubst⟩ : Rule S α) ∈ R)
    (hmgu : Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩))
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉ xVars (Γ₁ ++ Γ₂))
    (hsuppl : (∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i) →
      (∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars) ∨
        xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          < xNres (Γ₁ ++ Γ₂))
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hcut : XDiscardStep Δ Δ'')
    (hlen : ∀ Λ₁ Λ₂ : XSystem S α ι, ∀ (υ₀ : S.Srt) (M₀ N₀ : Term S α υ₀)
      (t₀ : Val S α ι υ₀), Δ = Λ₁ ++ XItem.know M₀ t₀ :: Λ₂ →
      Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N₀ M₀ :: Λ₂ →
      (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    XTermSide R i (xRen ρ (Γ₁ ++ Γ₂))
      (xRen ρ (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ))
      (xRen ρ Δ) (xRen ρ Δ') := by
  have hΘ : xRen ρ (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
      = xSubstFo (rcRen ρ σ μ)
          (xRen ρ Γ₁ ++ (d.ren hinv).block₁ (ysRen ρ σ Ys) (rcpRen ρ σ rcp) (rcpRen ρ σ rcp')
              (r.subst ρ.toSubst) ++ xRen ρ Γ₂)
        ++ xRecordsFo (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
            (rcRen ρ σ μ) := by
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, xRen_append, xRen_append,
      d.block₁_ren hinv Ys rcp rcp' r]
  have hctx : (d.ren hinv).ctx.subst (rcpRen ρ σ rcp')
      = (d.ctx.subst rcp').subst ρ.toSubst := subst_rcpRen hinv rcp' d.ctx
  have hval : Val.isubst (diag (rcRen ρ σ μ)) (fun _ : ι => r.subst ρ.toSubst)
      = Val.isubst (diag ρ.toSubst) (Val.isubst (diag μ) (fun _ : ι => r)) := by
    funext j
    rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, subst_rcRen hinv.left]
  rw [xRen_append, hΘ]
  refine XTermSide.context₁ (d.ren hinv) (Decomp.proper_ren hinv hproper) hRmem ?_ ?_
    (xCtxRules_ren hinv hrules) ?_ (xCtxUnif_ren hinv hunif)
    (rcRen_eq_var_of_not_mem_map hinv hsupp) (xCtxXs_ren hinv hxs)
    (xCtxQfresh_ren hinv hqfresh) ?_ ?_ ?_ ?_ ?_ (xDiscardStep_ren hinv hcut) ?_
  · have hm := Mgu.ren hinv hmgu
    rwa [← eqs_ren_of_decomp hinv d tv i] at hm
  · obtain ⟨q₀, hq₀, hsub, hne⟩ := hr
    refine ⟨⟨q₀.1, holeRen ρ q₀.1 q₀.2⟩,
      by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq₀, ?_, ?_⟩
    · change (⟨τ₀, r.subst ρ.toSubst⟩ : STerm S α)
        ∈ ((q₀.2).subst ρ.toSubst).subterms
      rw [Term.subterms_subst_ren]
      exact ⟨_, hsub, rfl⟩
    · intro hc
      exact hne (STerm.subst_ren_injective hinv hc)
  · intro q hq
    rw [Decomp.ren_ls, Decomp.ren_ys, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [rcpRen_ren hinv, rcpRen_ren hinv, hsame q₀ hq₀]
  · intro q hq
    rw [Decomp.ren_ys, Decomp.ren_zs, ← List.map_append] at hq
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
    rw [ysRen_ren hinv, ← xRen_append]
    exact not_mem_xVars_ren hinv (hYnew q₀ hq₀)
  · intro hinst
    have hinst' : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i := by
      intro q hq
      obtain ⟨ν, hν⟩ := hinst ⟨q.1, holeRen ρ q.1 q.2⟩
        (by rw [Decomp.ren_ls]; exact List.mem_map_of_mem hq)
      dsimp only at hν
      rw [tvRen_ren hinv, isubst_diag_apply, holeRen] at hν
      refine ⟨fun υ y => (ν υ (ρ υ y)).subst σ.toSubst, ?_⟩
      rw [subst_comp_ren_inv ν (q.2), hν, Term.subst_ren_ren hinv.left]
    rcases hsuppl hinst' with hs | hlt
    · refine Or.inl fun p hne => ?_
      rw [Decomp.lsVars_ren hinv]
      exact ⟨⟨p.1, σ p.1 p.2⟩, hs _ (rcRen_ne_var hinv hne), by simp [hinv.right]⟩
    · refine Or.inr ?_
      rw [← hΘ, ← xRen_append, xNres_ren hinv, xNres_ren hinv]
      exact hlt
  · rw [xFrameList_xRen, length_xRen]
    exact xPolicyRun_ren hinv hpol
  · intro hn hc hl Λ₁ Λ₂ τ M t hΔ hlen'
    have hn' : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i := by
      rw [← xNarr_ren hinv Δ', ← xNarr_ren hinv (Γ₁ ++ Γ₂), xRen_append]
      exact hn
    have hc' : cCount Δ' = cCount (Γ₁ ++ Γ₂) := by
      rw [← cCount_ren ρ Δ', ← cCount_ren ρ (Γ₁ ++ Γ₂), xRen_append]
      exact hc
    have hl' : xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) := by
      rw [← xLevelSum_ren hinv Δ', ← xLevelSum_ren hinv (Γ₁ ++ Γ₂), xRen_append]
      exact hl
    -- the cut, read back at the system itself
    have hΔ₀ : Δ = xRen σ Λ₁ ++
        XItem.know (M.subst σ.toSubst) (Val.isubst (diag σ.toSubst) t) :: xRen σ Λ₂ := by
      have h₀ := congrArg (xRen σ) hΔ
      rw [xRen_xRen hinv.left] at h₀
      simpa only [xRen_append, xRen_cons, XItem.ren] using h₀
    have hlen₀ : (xFrameList (xRen σ Λ₁)).length = (xFrameList Γ₁).length := by
      rw [xFrameList_xRen, length_xRen, hlen', xFrameList_xRen, length_xRen]
    obtain ⟨N, hN⟩ := hdisc hn' hc' hl' _ _ τ _ _ hΔ₀ hlen₀
    -- and the discardability renamed forward again
    have hN' := xDiscardable_ren hinv hN
    rw [xRen_xRen hinv.right, xRen_xRen hinv.right, Term.subst_ren_ren hinv.right,
      Val.isubst_ren_ren hinv.right] at hN'
    exact ⟨_, hN'⟩
  · intro p hp
    rw [xDed_xRen] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    rw [nPars_xRen, ← xRen_append, dedLevel_xRen hinv.injective]
    exact hzone p₀ hp₀
  · intro Λ₁ Λ₂ υ₀ M₀ N₀ t₀ hdec hdec''
    rw [xRen] at hdec hdec''
    obtain ⟨A, B, hAB, hA, hB⟩ := List.map_eq_append_iff.mp hdec
    obtain ⟨a, B', hB', ha, hB'Λ⟩ := List.map_eq_cons_iff.mp hB
    -- the `Discard`'s target decomposes at the same prefix and suffix, the renaming being
    -- injective on systems
    obtain ⟨A'', B'', hAB'', hA'', hB''⟩ := List.map_eq_append_iff.mp hdec''
    obtain ⟨a'', B₂, hB₂, ha'', hB₂Λ⟩ := List.map_eq_cons_iff.mp hB''
    have hAA : A'' = A := by
      have h1 : xRen ρ A'' = xRen ρ A := hA''.trans hA.symm
      rw [← xRen_xRen hinv.left A'', h1, xRen_xRen hinv.left]
    have hBB : B₂ = B' := by
      have h1 : xRen ρ B₂ = xRen ρ B' := hB₂Λ.trans hB'Λ.symm
      rw [← xRen_xRen hinv.left B₂, h1, xRen_xRen hinv.left]
    rw [hAA] at hAB''
    rw [hBB] at hB₂
    obtain ⟨M₁, t₁, rfl⟩ : ∃ (M₁ : Term S α υ₀) (t₁ : Val S α ι υ₀),
        a = XItem.know M₁ t₁ := by
      cases a <;> simp only [XItem.ren, XItem.know.injEq, reduceCtorEq] at ha
      obtain ⟨rfl, -, -⟩ := ha
      exact ⟨_, _, rfl⟩
    simp only [XItem.ren, XItem.know.injEq] at ha
    obtain ⟨-, hM₁, -⟩ := ha
    obtain ⟨N₁, rfl⟩ : ∃ N₁ : Term S α υ₀, a'' = XItem.eqn ([] : List (Sigma α)) N₁ M₁ := by
      cases a'' with
      | eqn Zs M N =>
        simp only [XItem.ren, XItem.eqn.injEq] at ha''
        obtain ⟨hZs, rfl, hM, hN⟩ := ha''
        obtain rfl := List.map_eq_nil_iff.mp hZs
        have hNM : N = M₁ :=
          Term.subst_ren_injective hinv.left ((eq_of_heq hN).trans (eq_of_heq hM₁).symm)
        subst hNM
        exact ⟨M, rfl⟩
      | _ => simp [XItem.ren] at ha''
    have hlen' := hlen A B' υ₀ M₁ N₁ t₁ (by rw [hAB, hB']) (by rw [hAB'', hB₂])
    rw [← hA, show List.map (XItem.ren ρ) A = xRen ρ A from rfl, xFrameList_xRen,
      length_xRen, xFrameList_xRen, length_xRen]
    exact hlen'

/-- **So the whole bundle replays**, under a renaming that fixes the rewrite rules' own
variables — §4.1's "quitte à renommer les règles", which is what makes the rule the step fires at
a rule of `ℛ` again on the other side. Nothing else of the rule set is read. -/
theorem xTermSide_ren (hinv : RenInv ρ σ)
    (hR : ∀ rule ∈ R, ∀ p ∈ rule.lhs.varFinset ∪ rule.rhs.varFinset, ρ p.1 p.2 = p.2)
    {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermSide R i Γ Θ Δ Δ') :
    XTermSide R i (xRen ρ Γ) (xRen ρ Θ) (xRen ρ Δ) (xRen ρ Δ') := by
  cases h with
  | @narrowing Γ₀ Γ₁ Δ₁ Δ₂ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
    have hl : l.subst ρ.toSubst = l :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_left _ hp)
    have ht : e.target.subst ρ.toSubst = e.target :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_right _ hp)
    exact xTermSide_narrowing_ren hinv (by rw [hl, ht]; exact hRmem) hmgu hnar ht₀ hsupp hrm
  | @constrain Γ₁ Γ₂ Δ₁ Δ₂ τ u v μ xs hmgu hsupp =>
    exact xTermSide_constrain_ren hinv hmgu hsupp
  | @relate Γ₀ Δ₁ Δ₂ τ X₀ M₀ t₀ hrule hX₀ =>
    exact xTermSide_relate_ren hinv hrule hX₀
  | @context₂ Γ₁ Γ₂ Δ₁ Δ₂ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp
      hxs hqfresh hYnew hsuppl hzone =>
    have hl : l.subst ρ.toSubst = l :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_left _ hp)
    have hr : r.subst ρ.toSubst = r :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_right _ hp)
    exact xTermSide_context₂_ren (r := r) hinv d hproper (by rw [hl, hr]; exact hRmem) hmgu
      hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone
  | @context₁ Γ₁ Γ₂ Δ₁ Δ₂ Δ₃ τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    have hl : l.subst ρ.toSubst = l :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_left _ hp)
    have hr' : r.subst ρ.toSubst = r :=
      Term.subst_ren_eq_self fun p hp => hR _ hRmem p (Finset.mem_union_right _ hp)
    exact xTermSide_context₁_ren (r := r) hinv d hproper (by rw [hl, hr']; exact hRmem) hmgu hr
      hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen

end SideRen

section StClause

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **`lem:term_princ`'s third conclusion**: along the phase the **size** rises by at most the
rewrite rules' own terms, `|Σ'|¹_st ≤ |Σ|¹_st + |ℛ|_st`. The priority rules never raise it
(`XTermPre.st`), so the main step is the only place it can rise, and there what it adds is the
block's own terms — the holes' and the rule's right-hand side's, all of them `st(ℛ)`'s — or, at
`Narrowing`, what the replacement puts in. `Relate` and `Constrain` add nothing at all.

The thesis' *second* conclusion, that the size does not rise when the measure's five first
components coincide, is the one §4.6's polynomial bound reads; it is not here. -/
theorem ncard_xSt_le_of_phase (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide R i Γ Θ Δ Δ') (hok : XSysOk Γ) (hoktgt : XSysOk Θ)
    (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ) (hdis : XDiscardStar Δ Δ') :
    (xSt Δ' i).ncard ≤ (xSt Γ i).ncard + (xStRules R).ncard := by
  have htail := (xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
    (hphase.toPrioStar.trans hdis.toPrioStar)).pre.st
  refine le_trans htail ?_
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    exact ncard_xSt_le_narrowing hR hRmem hnar ht₀.1 hmgu
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    refine le_trans (ncard_xSt_le_constrain (xMguClosed_of_mgu ?_ ?_ hmgu))
      (Nat.le_add_right _ _)
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, u⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
    · exact mem_xSt_of_mem_measVals (q := ⟨τ, v⟩)
        (List.mem_append_right _ (List.mem_cons_self ..)) (by simp [XItem.measVals]) i
  | relate X₀ hrule hX₀ =>
    exact le_trans (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf (hok.relate hrule hX₀).wf
      hok.strat hX₀).pre.st (Nat.le_add_right _ _)
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact ncard_xSt_le_context₂ d hR hRmem hrules hmgu
  | context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl
      hpol hdisc hzone hcut hlen =>
    exact ncard_xSt_le_context₁ d hR hRmem hrules hmgu

section StClauseEq

variable [Nonempty ι]

/-- **`lem:term_princ`'s second conclusion** (procedure.tex:6906–6908): once the measure's five
first components coincide, the size does not rise **at all**. Four of the five are read here — the
first, the second, the third and the fifth.

Two cases are vacuous: `Narrowing` drops the first component strictly and `Constrain` the second, so
the hypothesis is contradictory there. `Relate` never raises the size anyway. And at the two
`Context` rules the **first, fourth and fifth** components' equality is what makes the step a **pure
insertion**: the first two make each `tᵢ` an instance of `lᵢ`, the convention then puts the
unifier's support inside `var(l₁,…,lₙ)` so that it fixes everything the system had, and then the
block's constraints ask for terms the system already has and the only term the step can add is the
value of the one rule `Context-1` derives. A rule carrying that value at the phase's end is then an
old rule's image, clause (3) having removed the added one first
(`exists_rules_context₁_of_policy_noUnif`), so the value was in the system to begin with — or no
rule carries it, and then nothing does (`XStBut`, `xSt_subset_of_xStBut`). -/
theorem ncard_xSt_le_of_phase_of_eq (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (hside : XTermSide R i Γ Θ Δ Δ') (hok : XSysOk Γ) (hresΓ : XPreResolved Γ)
    (hoktgt : XSysOk Θ) (hconv : XPhaseResvd R Z Θ Δ Δ') (hphase : XPreStar Θ Δ)
    (hdis : XDiscardStar Δ Δ')
    (hnarr : xNarr R Δ' i = xNarr R Γ i) (hc : cCount Δ' = cCount Γ)
    (hl : xLevelSum R Δ' = xLevelSum R Γ)
    (hnmatch : xNmatch R Δ' i = xNmatch R Γ i) (hnres : xNres Δ' = xNres Γ) :
    (xSt Δ' i).ncard ≤ (xSt Γ i).ncard := by
  -- what the phase does to the three components and to the size, whatever the step was
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases hside with
  | narrowing hRmem hmgu hnar ht₀ hsupp hrm =>
    have h1 := xNarr_lt_of_narrowing (R := R) hnar ht₀ hsupp hrm
    have h2 := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have h2 := htail.pre.c
    omega
  | relate X₀ hrule hX₀ =>
    exact le_trans htail.pre.st
      (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf (hok.relate hrule hX₀).wf
        hok.strat hX₀).pre.st
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    -- the step's own fourth-component equality, read off the phase's: the first has not moved, so
    -- the fourth is monotone across the step and across the tail, and both ends agree
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hnarrstep : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i := by
      have h1 := xNarr_le_of_context₂ (R := R) d Ys rcp ctx' hnorm
      have h2 := htail.pre.narr
      omega
    have hnmstep : xNmatch R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNmatch R (Γ₁ ++ Γ₂) i := by
      have h3 := xNmatch_le_context₂ i hR d Ys rcp ctx' hnorm hnarrstep
      have h4 := htail.nmatch (by omega)
      omega
    have hs : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars := by
      rcases hsuppl (exists_matcher_context₂ i hR d hproper hRmem hnorm hrules hunif hnarrstep
          hnmstep) with hs | hlt
      · exact hs
      · -- the step dropping the fifth component is the unifier's other branch, which the
        -- hypothesis that it has not moved excludes
        exfalso
        have h3 := htail.pre.nres
        omega
    have himg := himg_of_supp_lsVars d i hs hqfresh hrules hunif
    -- the fifth component pins the unifier: the step is a pure insertion
    have hle : xNres (Γ₁ ++ Γ₂) ≤ xNres (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂)
        ++ xRecordsFo xs μ) := by
      have h3 := htail.pre.nres
      omega
    have hμnres := fun p (hp : p ∈ xNresSet (Γ₁ ++ Γ₂)) =>
      fix_of_xNres_le_context₂ (Ys := Ys) (ctx' := ctx') (xs := xs) d himg hrules hunif hle hp
    obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh hμnres
    exact le_trans htail.pre.st (Set.ncard_le_ncard
      (xSt_subset_of_block₂ d hμ hrules hunif) (xSt_finite (Γ₁ ++ Γ₂) i))
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
    -- the same two components, read at the phase's end, which is where this rule's fourth is read
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hnarrstep : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) i = xNarr R (Γ₁ ++ Γ₂) i := by
      have h1 := xNarr_le_of_context₁ (R := R) (i := i) d Ys rcp rcp' hr hnorm
      have h2 := htail.pre.narr
      omega
    have hpull : ∃ ν : Subst S α α, ∀ (υ : S.Srt) (M : Term S α υ) (v : Val S α ι υ),
        XRule Δ' M v → XNormBased R Δ' v →
        ∃ (M₁ : Term S α υ) (v₁ : Val S α ι υ), XRule (Γ₁ ++ Γ₂) M₁ v₁ ∧
          XNormBased R (Γ₁ ++ Γ₂) v₁ ∧ v i = (v₁ i).subst (compSo μ ν) := by
      have h2 : xNarr R Δ i ≤ xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
          ++ xRecordsFo xs μ) i :=
        (xTermPreStep_of_preStar i hR hoktgt.wf hoktgt.strat hoktgt.nps hphase).pre.narr
      have h3 : xNarr R Δ' i ≤ xNarr R Δ i :=
        (xTermPre_of_discardStar (R := R) (i := i) hdis).narr
      exact exists_pull_context₁ i hR d hproper
        (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) hnarrstep hoktgt.wf hoktgt.strat
        hoktgt.nps hphase (by omega) hpol (hdisc hnarr hc hl)
    have hs : ∀ p : Sigma α, μ p.1 p.2 ≠ Term.var p.2 → p ∈ d.lsVars := by
      rcases hsuppl (exists_matcher_context₁ i hR hproper hRmem hrules hunif
          (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr hnorm) hnarrstep hpull hnmatch)
        with hs | hlt
      · exact hs
      · exfalso
        have h3 := htail.pre.nres
        omega
    have himg := himg_of_supp_lsVars d i hs hqfresh hrules hunif
    have hle : xNres (Γ₁ ++ Γ₂) ≤ xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) := by
      have h3 := htail.pre.nres
      omega
    have hμnres := fun p (hp : p ∈ xNresSet (Γ₁ ++ Γ₂)) =>
      fix_of_xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
        d himg hrules hunif hr hle hp
    obtain ⟨hμ, -⟩ := context₂_insert_data d hrules hunif hsupp hxs hqfresh hμnres
    -- the reading travels along the phase
    have hB := xStBut_of_block₁ (i := i) (r := r) (rcp' := rcp') (Ys := Ys) (xs := xs)
      d hμ hrules hunif
    obtain ⟨-, -, hded0, -⟩ :=
      context₁_readings_free d hrules hunif hsupp hxs hqfresh hYnew hμnres
    have hnresmid : xNres Δ = xNres (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂)
        ++ xRecordsFo xs μ) := by
      have h1 := xNres_le_context₁ (Ys := Ys) (rcp := rcp) (rcp' := rcp') (xs := xs)
        d himg hrules hunif hr
      have h2 := xNres_le_of_preStar i hphase
      have h3 := (xTermPre_of_discardStar (R := R) (i := i) hdis).nres
      omega
    obtain ⟨ρ₀, ρ, σ, V', hrun, hok', hinv, hagree⟩ :=
      exists_noUnif_data i hoktgt.wf hphase hnresmid hded0 hresΓ
    have hB' := (hB.noUnifStar hrun).discardStar hdis
    -- either a rule carries the added rule's value at the end — an old rule's image, whose value
    -- the unifier fixes — or none does
    by_cases hsome : ∃ M : Term S α τ₀, XItem.know M (Val.isubst (diag μ) (fun _ : ι => r)) ∈ Δ'
    · obtain ⟨M, hM⟩ := hsome
      obtain ⟨M₀, v₀, hv₀, -, hveq⟩ :=
        exists_rules_context₁_of_policy_noUnif d hproper hrun hpol (hdisc hnarr hc hl) τ₀ M _ hM
      have hold : Term.subterms ((Val.isubst (diag μ) (fun _ : ι => r)) i) ⊆ xSt (Γ₁ ++ Γ₂) i := by
        intro w hw
        have hfix : Val.isubst (diag μ) v₀ = v₀ :=
          Val.isubst_diag_eq_self fun z hz => hμ z
            (mem_xVars_of_mem_xValVars (Set.mem_biUnion hv₀ hz))
        rw [hveq, hfix] at hw
        have hmem : (⟨τ₀, v₀ i⟩ : STerm S α) ∈ xSt (Γ₁ ++ Γ₂) i :=
          mem_xSt_of_mem_measVals hv₀
            (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
        exact mem_xSt_of_mem_subterms hmem hw
      exact Set.ncard_le_ncard (xSt_subset_of_xStBut_of_old hB' hold) (xSt_finite (Γ₁ ++ Γ₂) i)
    · exact Set.ncard_le_ncard
        (xSt_subset_of_xStBut hB' (fun M hM => hsome ⟨M, hM⟩)) (xSt_finite (Γ₁ ++ Γ₂) i)

end StClauseEq

end StClause

section Termination

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **The stopping condition where a phase spends it.** §4.5 *states* the condition over every
system the priority rules could reach from the step's target; its proof tests it at two places only
— the system the pre-resolution run reaches, and the `Discard` targets of that system, which only
the `Context-1` reading consults (`measT_lt_of_phase_tested`). The difference decides who can
discharge it: a condition quantified over runs the derivation never takes is not something the
completeness construction can be asked to deliver, and such a quantification can be outright
unsatisfiable — `Imitate` drawing its fresh family from any name outside the system makes it
so. So this is the form the phase relations carry, and the universal form
implies it (`xStopTested_of_prioStar`). -/
def XStopTested (Γ Δ : XSystem S α ι) : Prop :=
  ¬ XSubsumes Γ Δ ∧ ∀ Δ'' : XSystem S α ι, XDiscardStep Δ Δ'' → ¬ XSubsumes Γ Δ''

/-- **And §4.5's own form gives it**, the pre-resolution run being a priority run and a `Discard`
step one more of its steps. The order is the thesis' `≥` on both sides, which is why
`exists_noLoop_xSubsumes` — `lem:comp_std` at that order — is what can discharge the tested form. -/
theorem xStopTested_of_prioStar {Γ Θ Δ : XSystem S α ι} (hphase : XPreStar Θ Δ)
    (h : ∀ Ξ : XSystem S α ι, XPrioStar Θ Ξ → ¬ XSubsumes Γ Ξ) : XStopTested Γ Δ :=
  ⟨h Δ hphase.toPrioStar, fun _ hd => h _ (hphase.toPrioStar.tail hd.toPrioStep)⟩

/-- **And a renaming carries it**, as it carries the universal form (`xStop_ren`). -/
theorem xStopTested_ren {ν ν' : Ren S α} (hinv : RenInv ν ν')
    {Γ Δ : XSystem S α ι} (h : XStopTested Γ Δ) : XStopTested (xRen ν Γ) (xRen ν Δ) := by
  refine ⟨fun hsub => h.1 ?_, fun Δ'' hd hsub => ?_⟩
  · have hback := xSubsumes_ren hinv.symm hsub
    rwa [xRen_xRen hinv.left, xRen_xRen hinv.left] at hback
  · refine h.2 (xRen ν' Δ'') ?_ ?_
    · have hb := xDiscardStep_ren hinv.symm hd
      rwa [xRen_xRen hinv.left] at hb
    · have hback := xSubsumes_ren hinv.symm hsub
      rwa [xRen_xRen hinv.left] at hback

/-- **One phase of a standard derivation that respects the stopping condition**: a main rule on a
system the invariants hold of, read with what §4.5 takes of it, then the pre-resolution rules to a
pre-resolved system and `Discard` to the end — with no system the phase passes through subsumed by
the one it started from. -/
def XTermPhase (R R₀ : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι)
    (Γ Δ' : XSystem S α ι) : Prop :=
  ∃ Θ Δ : XSystem S α ι, XTermSide R i Γ Θ Δ Δ' ∧ XSysOk Γ ∧ XPreResolved Γ ∧ XSysOk Θ ∧
    XPhaseResvd R₀ Z Θ Δ Δ' ∧ XPreStar Θ Δ ∧ XPreResolved Δ ∧ XDiscardStar Δ Δ' ∧
    XStopTested Γ Δ

/-- **A phase of a standard derivation is one of those, as soon as its main step satisfies the
readings.** This is the assembly the derivation-level plank of the bridge comes down to: the phase
enters as `XStdStar.phase` has it, the invariant bundle travels across the main step by
`XSysOk.mainStep`, and the two conventions — the reservations along the phase and the stopping
condition — enter as hypotheses, being what §4.1 and §4.5 assume of the derivation rather than
consequences of the rules. -/
theorem xTermPhase_of_side (i : ι) {Δ Θ Λ₁ Λ : XSystem S α ι}
    (hside : XTermSide R i Δ Θ Λ₁ Λ) (hok : XSysOk Δ) (hpre : XPreResolved Δ)
    (hstep : XMainStep R Δ Θ) (hrun : XPreStar Θ Λ₁) (hres : XPreResolved Λ₁)
    (hdisc : XDiscardStar Λ₁ Λ) (hconv : XPhaseResvd R Z Θ Λ₁ Λ)
    (hstop : XStopTested Δ Λ₁) :
    XTermPhase R R Z i Δ Λ :=
  ⟨Θ, Λ₁, hside, hok, hpre, hok.mainStep hstep, hconv, hrun, hres, hdisc, hstop⟩

/-! ### The relation the chapter's termination is really about

`XTermPhase` is the premise bundle §4.5 invents, and `XStdStar` is the derivations soundness and
completeness are proved of; neither implies the other. What the termination theorem should speak of
is the two **together**: a phase of a standard derivation — a main rule of the procedure, then the
priority rules — that satisfies §4.5's readings and the two conventions §4.5 assumes of the
derivation it sits in. That is `XStdTermPhase`, and the bridge is what turns a phase of a standard
derivation into one of these.
-/

/-- **A phase of a standard derivation, with §4.5's own readings of it.** The step is an
`XMainStep`, so the phase is a phase of `XStdStar`; `XTermSide` is what `lem:term_princ` reads of
it; and the reservations along the phase and the stopping condition at it are the two conventions,
which are properties of the derivation rather than of the rule. -/
def XStdTermPhase (R R₀ : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι)
    (Δ Λ : XSystem S α ι) : Prop :=
  ∃ Θ Λ₁ : XSystem S α ι, XPreResolved Δ ∧ XMainStep R Δ Θ ∧ XPreStar Θ Λ₁ ∧
    XPreResolved Λ₁ ∧ XDiscardStar Λ₁ Λ ∧ XTermSide R i Δ Θ Λ₁ Λ ∧ XPhaseResvd R₀ Z Θ Λ₁ Λ ∧
    XStopTested Δ Λ₁

/-- **Such a phase extends a standard derivation**, which is the half of the two that soundness and
completeness speak of. -/
theorem XStdTermPhase.toStdStar {R₀ : Rules S α} {Γ Δ Λ : XSystem S α ι} (h : XStdStar R Γ Δ)
    (hph : XStdTermPhase R R₀ Z i Δ Λ) : XStdStar R Γ Λ := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, -, -, -⟩ := hph
  exact h.phase hpre hstep hrun hres hdisc

/-- **And it is one `lem:term_princ` reads**, as soon as the invariants hold where it starts. -/
theorem xTermPhase_of_stdTermPhase {Δ Λ : XSystem S α ι} (hok : XSysOk Δ)
    (hph : XStdTermPhase R R Z i Δ Λ) : XTermPhase R R Z i Δ Λ := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩ := hph
  exact xTermPhase_of_side i hside hok hpre hstep hrun hres hdisc hconv hstop

/-- **The invariants travel across it**, so a derivation made of such phases stays inside them. -/
theorem XSysOk.stdTermPhase {R₀ : Rules S α} {Δ Λ : XSystem S α ι} (hok : XSysOk Δ)
    (hph : XStdTermPhase R R₀ Z i Δ Λ) : XSysOk Λ := by
  obtain ⟨Θ, Λ₁, -, hstep, hrun, -, hdisc, -, -, -⟩ := hph
  exact ((hok.mainStep hstep).preStar hrun).discardStar hdisc

variable [Subsingleton ι]

/-- **And a phase whose main rule is `Narrowing` is one outright** — the plank with nothing left
owing, the rule's own premises carrying every reading §4.5 takes of the step. -/
theorem xTermPhase_of_narrowPhase [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hsubt : SubtermProperty R) {Δ Θ Λ₁ Λ : XSystem S α ι} (hstep : XNarrowStep R Δ Θ)
    (hok : XSysOk Δ) (hpre : XPreResolved Δ) (hrun : XPreStar Θ Λ₁)
    (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ) (hconv : XPhaseResvd R Z Θ Λ₁ Λ)
    (hstop : XStopTested Δ Λ₁) :
    XTermPhase R R Z i Δ Λ :=
  xTermPhase_of_side i (xTermSide_of_narrowStep i hsubt hstep Λ₁ Λ) hok hpre hstep.toMainStep
    hrun hres hdisc hconv hstop

/-- **And a phase of a standard derivation is one of the relation the chapter's termination is
about, or a run of priority rules.** This is the bridge from the rules to §4.5's relation,
assembled: the four rules whose readings are their own premises, the two `Context` rules with what
the derivation owes them (`XCtxSideOwed`), and `Discard` in the other branch. What is left as
hypotheses is what §4.5 assumes of the derivation and not of the rule — §4.1's reservations along
the phase, the stopping condition, and the two conditions above. -/
theorem xStdTermPhase_or_prioStar [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hsubt : SubtermProperty R)
    {Δ Θ Λ₁ Λ : XSystem S α ι} (hpre : XPreResolved Δ) (hstep : XMainStep R Δ Θ)
    (hrun : XPreStar Θ Λ₁) (hres : XPreResolved Λ₁) (hdisc : XDiscardStar Λ₁ Λ)
    (hconv : XPhaseResvd R Z Θ Λ₁ Λ) (hstop : XStopTested Δ Λ₁)
    (hctx : XCtxSideOwed R i Δ Θ Λ₁ Λ) :
    XStdTermPhase R R Z i Δ Λ ∨ XPrioStar Δ Λ := by
  rcases xTermSide_or_discardStep_of_mainStep i hsubt hstep hctx with hside | hdstep
  · exact Or.inl ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩
  · exact Or.inr (xPrioStar_of_discardPhase hdstep hrun hdisc)

variable [Finite ι]

/-- **And the same with the steps taken over the renaming closure**, the measure and the
reservations staying at `ℛ`. This is the decoupling of the two rule sets at the termination
result: §4.1's
rules each ask for a *fresh instance* of a rule of `ℛ`, so the relation a derivation of the
procedure satisfies is this one, and the chapter's `ℛ` — finite, and what the measure counts — is
the second parameter. -/
theorem wellFounded_xTermPhase_renClosureInj [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite)
    (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) :
    WellFounded (fun Δ' Γ : XSystem S α ι => XTermPhase (renClosureInj R) R Z i Γ Δ') := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Subrelation.wf (r := InvImage (fun m m' : MeasT => m < m')
    fun Θ => measT R Z Cst Θ i) (fun {Δ' Γ} h => ?_)
    (InvImage.wf (fun Θ => measT R Z Cst Θ i) wellFounded_measT)
  obtain ⟨Θ, Δ, hside, hok, hresΓ, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩ := h
  exact measT_lt_of_phase_tested_renClosureInj i hR hsubt hC hside hok hresΓ hoktgt hconv hphase
    hresΔ hdis (fun hs => hstop.1 (xSubsumes_of_subN hs))
    fun Δ'' hd hs => hstop.2 Δ'' hd (xSubsumes_of_subN hs)

/-- **`prop:terminaison`'s first half**: that relation is **well founded**, so a standard derivation
respecting the stopping condition cannot go on for ever. It is `lem:term_princ` read as a
subrelation of the inverse image of `<` under the measure, which `wellFounded_measT` well-founds.

The thesis' remaining step here is König's lemma, to pass from "the derivations terminate" to "the
*set* of reachable systems is finite". That needs the other half of its argument — that a system has
finitely many successors modulo renaming — and no König: a finitely branching tree whose branches
are bounded is finite by the same induction as this one. -/
theorem wellFounded_xTermPhase [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite)
    (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) :
    WellFounded (fun Δ' Γ : XSystem S α ι => XTermPhase R R Z i Γ Δ') := by
  have : Fintype ι := Fintype.ofFinite ι
  refine Subrelation.wf (r := InvImage (fun m m' : MeasT => m < m')
    fun Θ => measT R Z Cst Θ i) (fun {Δ' Γ} h => ?_)
    (InvImage.wf (fun Θ => measT R Z Cst Θ i) wellFounded_measT)
  obtain ⟨Θ, Δ, hside, hok, hresΓ, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩ := h
  exact measT_lt_of_phase_tested i hR hsubt hC hside hok hresΓ hoktgt hconv hphase hresΔ hdis
    (fun hs => hstop.1 (xSubsumes_of_subN hs))
    fun Δ'' hd hs => hstop.2 Δ'' hd (xSubsumes_of_subN hs)

/-- **And so is the relation the chapter's termination is about** (`XStdTermPhase`): a standard
derivation whose phases satisfy §4.5's readings cannot go on for ever. The invariants enter where
they belong — as a condition on the system the phase starts from, which `XSysOk.stdTermPhase`
carries along the derivation, so that a derivation from a system the invariants hold of stays
inside them and every one of its phases is counted here.

This is the first statement of the chapter's termination that speaks of `XMainStep`, the relation
soundness and completeness are proved of, rather than of the premise bundle §4.5 invents for it. -/
theorem wellFounded_xStdTermPhase [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R) (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) :
    WellFounded (fun Λ Δ : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ) :=
  Subrelation.wf (r := fun Λ Δ : XSystem S α ι => XTermPhase R R Z i Δ Λ)
    (fun {_ _} h => xTermPhase_of_stdTermPhase h.1 h.2)
    (wellFounded_xTermPhase (Cst := Cst) i hR hsubt hC)

/-- **A run of phases of a standard derivation**, with two counts: `m` the phases that move the
**first or the second** component, and `n` all the phases that move one of the four
`lem:term_princ`'s second conclusion reads — so `n − m` counts those where only the **fourth or the
fifth** moves. The split matters because the first two components never rise, and the other two do.

The fourth is in the list because the second conclusion's own reading of the two `Context` rules
goes through it: the convention their fifth component rests on is one the thesis takes in the branch
where the fourth is equal, so a phase can only be known to leave the size alone once *both* are. -/
inductive XTermRun (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) :
    ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | refl (Γ : XSystem S α ι) : XTermRun R Z i 0 0 Γ Γ
  | /-- A phase that leaves all four where they were: by the second conclusion it raises no
    size. -/
    keep {m n : ℕ} {Γ Δ Λ : XSystem S α ι} (h : XTermRun R Z i m n Γ Δ)
      (hph : XTermPhase R R Z i Δ Λ) (hnarr : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (hnmatch : xNmatch R Λ i = xNmatch R Δ i)
      (hnres : xNres Λ = xNres Δ) : XTermRun R Z i m n Γ Λ
  | /-- One that moves the first or the second component. -/
    early {m n : ℕ} {Γ Δ Λ : XSystem S α ι} (h : XTermRun R Z i m n Γ Δ)
      (hph : XTermPhase R R Z i Δ Λ)
      (hne : xNarr R Λ i ≠ xNarr R Δ i ∨ cCount Λ ≠ cCount Δ) :
      XTermRun R Z i (m + 1) (n + 1) Γ Λ
  | /-- And one that leaves those two alone and moves only the fifth. -/
    late {m n : ℕ} {Γ Δ Λ : XSystem S α ι} (h : XTermRun R Z i m n Γ Δ)
      (hph : XTermPhase R R Z i Δ Λ) (hnarr : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) : XTermRun R Z i m (n + 1) Γ Λ

/-- **`prop:terminaison`'s second clause, as far as `lem:term_princ` carries it**: along a run the
size rises by at most `|ℛ|_st` **per phase that moves one of the four components the second
conclusion reads**, and not at all at the others. -/
theorem ncard_xSt_le_of_termRun [Nonempty ι] (i : ι) (hR : R.Finite) {m n : ℕ}
    {Γ Λ : XSystem S α ι}
    (h : XTermRun R Z i m n Γ Λ) :
    (xSt Λ i).ncard ≤ (xSt Γ i).ncard + n * (xStRules R).ncard := by
  induction h with
  | refl Γ => simp
  | keep h hph hnarr hc hl hnmatch hnres ih =>
    obtain ⟨Θ, Δ₀, hside, hokΓ, hresΓ, hoktgt, hconv, hpre, hresΔ, hdis, hstop⟩ := hph
    exact le_trans (ncard_xSt_le_of_phase_of_eq i hR hside hokΓ hresΓ hoktgt hconv hpre hdis
      hnarr hc hl hnmatch hnres) ih
  | @early m n Γ Δ Λ h hph hne ih =>
    obtain ⟨Θ, Δ₀, hside, hokΓ, hresΓ, hoktgt, hconv, hpre, hresΔ, hdis, hstop⟩ := hph
    refine le_trans (ncard_xSt_le_of_phase i hR hside hokΓ hoktgt hconv hpre hdis)
      (le_trans (Nat.add_le_add_right ih _) ?_)
    rw [Nat.succ_mul]
    omega
  | @late m n Γ Δ Λ h hph hnarr hc ih =>
    obtain ⟨Θ, Δ₀, hside, hokΓ, hresΓ, hoktgt, hconv, hpre, hresΔ, hdis, hstop⟩ := hph
    refine le_trans (ncard_xSt_le_of_phase i hR hside hokΓ hoktgt hconv hpre hdis)
      (le_trans (Nat.add_le_add_right ih _) ?_)
    rw [Nat.succ_mul]
    omega

/-- **And the phases of the first kind are at most `narr(Γ) + c(Γ)` many**: those two components
never rise along a phase — whatever the step was — so a phase that moves one of them drops their
sum. They are the only two of the five that are monotone at every rule: the fifth rises at each rule
that imports a rewrite rule's own variables, which is why the count `n` above is **not** bounded by
this argument. -/
theorem le_of_termRun (i : ι) (hR : R.Finite) {m n : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRun R Z i m n Γ Λ) :
    m + xNarr R Λ i + cCount Λ ≤ xNarr R Γ i + cCount Γ := by
  -- the first two components never rise along a phase
  have hmono : ∀ Δ Λ' : XSystem S α ι, XTermPhase R R Z i Δ Λ' →
      xNarr R Λ' i ≤ xNarr R Δ i ∧ cCount Λ' ≤ cCount Δ := by
    rintro Δ Λ' ⟨Θ, Δ₀, hside, hok, hresΓ, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩
    have htail : XTermPreStep R i Θ Λ' :=
      xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
        (hphase.toPrioStar.trans hdis.toPrioStar)
    cases hside with
    | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
      have h1 := xNarr_lt_of_narrowing (R := R) hnar ht₀ hsupp hrm
      have h2 := cCount_narrowing (μ := μ) (xs := xs) hnar
      exact ⟨by have := htail.pre.narr; omega, by have := htail.pre.c; omega⟩
    | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
      have h1 := xNarr_le_of_constrain (R := R) (v := v) hsupp
      have h2 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
      exact ⟨by have := htail.pre.narr; omega, by have := htail.pre.c; omega⟩
    | relate X₀ hrule hX₀ =>
      have hstep := (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
        (hok.relate hrule hX₀).wf hok.strat hX₀).pre
      exact ⟨le_trans htail.pre.narr hstep.narr, le_of_eq (htail.pre.c.trans hstep.c)⟩
    | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
        hqfresh hYnew hsuppl hzone =>
      have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
        (B := d.block₂ Ys rcp ctx') (xs := xs)
        (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
      exact ⟨le_trans htail.pre.narr (xNarr_le_of_context₂ d Ys rcp ctx' hnorm),
        le_of_eq (htail.pre.c.trans (cCount_context₂ d Ys rcp ctx' μ xs))⟩
    | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
        hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcut hlen =>
      have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
        (B := d.block₁ Ys rcp rcp' r) (xs := xs)
        (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
      exact ⟨le_trans htail.pre.narr (xNarr_le_of_context₁ d Ys rcp rcp' hr hnorm),
        le_of_eq (htail.pre.c.trans (cCount_context₁ d Ys rcp rcp' r μ xs))⟩
  -- and so the sum of the two drops at each phase of the first kind
  induction h with
  | refl Γ => omega
  | keep h hph hnarr hc hl hnmatch hnres ih => omega
  | @early m n Γ Δ Λ h hph hne ih =>
    obtain ⟨h1, h2⟩ := hmono Δ Λ hph
    rcases hne with hne | hne <;> omega
  | @late m n Γ Δ Λ h hph hnarr hc ih => omega

/-- **A well-founded, finitely branching relation reaches finitely many points.** This is the step
the thesis takes with König's lemma ("comme le nombre de successeurs d'un système est fini, on
obtient par le lemme de König que le nombre de systèmes accessibles est fini",
procedure.tex:7383–7386), and it needs no König: the reachable set of a point is the point together
with the reachable sets of its successors, finitely many of them, and the recursion is the
well-founded one. -/
theorem finite_reflTransGen_of_wf {β : Type*} {r : β → β → Prop}
    (hwf : WellFounded (fun y x => r x y)) (hfin : ∀ x : β, {y | r x y}.Finite) (x : β) :
    {y | Relation.ReflTransGen r x y}.Finite := by
  induction x using hwf.induction with
  | _ x ih =>
    refine Set.Finite.subset
      (((hfin x).biUnion fun z hz => ih z hz).insert x) fun y hy => ?_
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, hz, hzy⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_biUnion hz hzy)

/-! ### And finitely many *classes* reached, which is what the thesis counts

`finite_reflTransGen_of_wf` asks for branching to be finite on the nose, and that is **false** of
the phase relation: a phase chooses fresh variables, so a system has infinitely many successors and
only finitely many up to renaming, which is why the thesis counts "modulo renommage". So the clause
has to be read against an equivalence, and the induction is the same one: a point's reachable
classes are its own class together with the reachable classes of the finitely many successors a
cover picks out.

Two things are asked of the relation `e`, and they are what "modulo renaming" means: it is a
**bisimulation** for `r` — an equivalent point has an equivalent successor — and each point has a
*finite set of successors* covering all of them up to `e`. The cover has to sit inside the
successors themselves, which is what lets the induction recurse on it. Of `e` itself only
reflexivity and transitivity are used; symmetry is not, so the statement covers a simulation
ordered one way as well.
-/

/-- **An equivalent point has an equivalent point reachable from it**, by the bisimulation one step
at a time. -/
theorem exists_reflTransGen_of_bisim {β : Type*} {r e : β → β → Prop}
    (hbi : ∀ x x' y : β, e x x' → r x y → ∃ y', r x' y' ∧ e y y')
    {x x' y : β} (hxx' : e x x') (h : Relation.ReflTransGen r x y) :
    ∃ y', Relation.ReflTransGen r x' y' ∧ e y y' := by
  induction h with
  | refl => exact ⟨x', .refl, hxx'⟩
  | @tail b c hab hbc ih =>
    obtain ⟨b', hb', hbb'⟩ := ih
    obtain ⟨c', hc', hcc'⟩ := hbi b b' c hbb' hbc
    exact ⟨c', hb'.tail hc', hcc'⟩

/-- **The same, counted by an invariant measure.** This is the form the cover is *provable* in. The
previous statement recurses on the relation, so the cover it asks for has to sit inside the
successors — every representative has to be a system the rules actually reach, fresh variables and
all. Here the recursion runs on a measure the equivalence does not see and the relation drops, so
the cover may be *any* finite set of representatives: a canonical choice of fresh names is enough,
and it does not have to be reachable on the nose.

What it costs is that the measure be invariant under the equivalence, which for `𝔪_t` and a
renaming is a theorem about its seven components rather than an assumption. -/
theorem exists_finite_cover_of_measure {β : Type*} {γ : Type*} {lt : γ → γ → Prop}
    (hwf : WellFounded lt) {r e : β → β → Prop} (m : β → γ)
    (hm : ∀ x y : β, e x y → m x = m y) (hdec : ∀ x y : β, r x y → lt (m y) (m x))
    (hrefl : ∀ x : β, e x x) (htrans : ∀ x y z : β, e x y → e y z → e x z)
    (hbi : ∀ x x' y : β, e x x' → r x y → ∃ y', r x' y' ∧ e y y')
    (hfin : ∀ x : β, ∃ T : Set β, T.Finite ∧ ∀ y, r x y → ∃ y₀ ∈ T, e y y₀)
    (x : β) :
    ∃ T : Set β, T.Finite ∧ ∀ y, Relation.ReflTransGen r x y → ∃ y₀ ∈ T, e y y₀ := by
  induction x using (InvImage.wf m hwf).induction with
  | _ x ih =>
    obtain ⟨T, hTfin, hTcov⟩ := hfin x
    have hT'fin : {z ∈ T | ∃ y, r x y ∧ e y z}.Finite := hTfin.subset fun _ hz => hz.1
    have hT'lt : ∀ z ∈ {z ∈ T | ∃ y, r x y ∧ e y z}, lt (m z) (m x) := by
      rintro z ⟨-, y, hy, hey⟩
      rw [← hm y z hey]
      exact hdec x y hy
    choose! U hUfin hUcov using
      fun z (hz : z ∈ {z ∈ T | ∃ y, r x y ∧ e y z}) => ih z (hT'lt z hz)
    refine ⟨insert x (⋃ z ∈ {z ∈ T | ∃ y, r x y ∧ e y z}, U z),
      (hT'fin.biUnion hUfin).insert x, fun y hy => ?_⟩
    rcases hy.cases_head with rfl | ⟨z, hz, hzy⟩
    · exact ⟨x, Set.mem_insert .., hrefl x⟩
    · obtain ⟨z₀, hz₀, hez⟩ := hTcov z hz
      have hz₀' : z₀ ∈ {w ∈ T | ∃ y, r x y ∧ e y w} := ⟨hz₀, z, hz, hez⟩
      obtain ⟨y', hy', hey'⟩ := exists_reflTransGen_of_bisim hbi hez hzy
      obtain ⟨y₀, hy₀, hey₀⟩ := hUcov z₀ hz₀' y' hy'
      exact ⟨y₀, Set.mem_insert_of_mem _ (Set.mem_biUnion hz₀' hy₀),
        htrans y y' y₀ hey' hey₀⟩

/-- **Finitely many lists over a finite set of items, of bounded length.** This is how a *system*
is counted: a successor has the length of the system it comes from, and its items come from a
finite stock — the old ones and the finitely many a rule can add. -/
theorem finite_lists_of_finite {β : Type*} {A : Set β} (hA : A.Finite) (n : ℕ) :
    {l : List β | l.length ≤ n ∧ ∀ x ∈ l, x ∈ A}.Finite := by
  have : Finite A := hA.to_subtype
  refine Set.Finite.subset
    ((List.finite_length_le A n).image fun l : List A => l.map Subtype.val) ?_
  rintro l ⟨hlen, hmem⟩
  refine ⟨l.attach.map fun x => (⟨x.1, hmem x.1 x.2⟩ : A), ?_, ?_⟩
  · simpa using hlen
  · dsimp only
    rw [List.map_map]
    exact List.attach_map_subtype_val l

/-- **And a finite set has finitely many repetition-free lists over it.** A rule that unifies
records its support as a *list*, and the records it writes are in that list's order, so the order is
part of the finite datum a cover reads the step off. -/
theorem finite_nodup_lists {β : Type*} {A : Set β} (hA : A.Finite) :
    {l : List β | l.Nodup ∧ ∀ x ∈ l, x ∈ A}.Finite := by
  classical
  refine (finite_lists_of_finite hA hA.toFinset.card).subset fun l hl => ⟨?_, hl.2⟩
  have hsub : l.toFinset ⊆ hA.toFinset := by
    intro a ha
    rw [List.mem_toFinset] at ha
    exact hA.mem_toFinset.mpr (hl.2 a ha)
  rw [← List.toFinset_card_of_nodup hl.1]
  exact Finset.card_le_card hsub

/-- **Covers add up**: a relation that is a disjunction of relations each branching finitely up to
`e` branches finitely up to `e`. Every rule of the procedure is read this way — `XStep` is three
rules in one inductive, and `XTermSide` five. -/
theorem exists_finite_cover_union {β : Type*} {r₁ r₂ : β → Prop} {e : β → β → Prop}
    (h₁ : ∃ T : Set β, T.Finite ∧ ∀ x, r₁ x → ∃ x₀ ∈ T, e x x₀)
    (h₂ : ∃ T : Set β, T.Finite ∧ ∀ x, r₂ x → ∃ x₀ ∈ T, e x x₀) :
    ∃ T : Set β, T.Finite ∧ ∀ x, (r₁ x ∨ r₂ x) → ∃ x₀ ∈ T, e x x₀ := by
  obtain ⟨T₁, hT₁, hc₁⟩ := h₁
  obtain ⟨T₂, hT₂, hc₂⟩ := h₂
  refine ⟨T₁ ∪ T₂, hT₁.union hT₂, fun x hx => ?_⟩
  rcases hx with hx | hx
  · obtain ⟨x₀, hx₀, he⟩ := hc₁ x hx
    exact ⟨x₀, Or.inl hx₀, he⟩
  · obtain ⟨x₀, hx₀, he⟩ := hc₂ x hx
    exact ⟨x₀, Or.inr hx₀, he⟩

/-- **A list has finitely many splittings.** Every rule of the procedure fires at a *position* in
the system, so this is the first half of the finite data each per-rule cover is read off: the map
to the length of the first part is injective, two splittings agreeing there agreeing outright. -/
theorem finite_splits {β : Type*} (l : List β) :
    {p : List β × β × List β | l = p.1 ++ p.2.1 :: p.2.2}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : List β × β × List β => p.1.length) ?_ ?_
  · refine (Set.finite_Iio l.length).subset ?_
    rintro n ⟨p, hp, rfl⟩
    have hlen : l.length = p.1.length + (p.2.2.length + 1) := by
      rw [hp, List.length_append, List.length_cons]
    refine Set.mem_Iio.mpr ?_
    dsimp only
    omega
  · rintro p hp q hq hlen
    obtain ⟨h1, h2⟩ := List.append_inj (hp.symm.trans hq) hlen
    obtain ⟨h3, h4⟩ := List.cons.inj h2
    exact Prod.ext h1 (Prod.ext h3 h4)

/-- **A list has finitely many two-way splittings**, which is the datum of a rule that fires at a
*position* rather than at an item — the two `Context` rules insert their block at a split. -/
theorem finite_splits₂ {β : Type*} (l : List β) :
    {p : List β × List β | l = p.1 ++ p.2}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : List β × List β => p.1.length) ?_ ?_
  · refine (Set.finite_Iic l.length).subset ?_
    rintro n ⟨p, hp, rfl⟩
    have hlen : l.length = p.1.length + p.2.length := by rw [hp, List.length_append]
    refine Set.mem_Iic.mpr ?_
    dsimp only
    omega
  · rintro p hp q hq hlen
    exact Prod.ext (List.append_inj_left (hp.symm.trans hq) hlen)
      (List.append_inj_right (hp.symm.trans hq) hlen)

/-- **A list is related pointwise to its own image**, which is how a rule that reuses one of the
system's rules at each hole exhibits the list of items as its datum. -/
theorem forall₂_map_self {A B : Type*} (f : A → B) (l : List A) :
    List.Forall₂ (fun a b => b = f a) l (l.map f) := by
  induction l with
  | nil => exact .nil
  | cons a l ih => exact .cons rfl ih

/-- **And two lists related pointwise to the same list agree where it looks.** A rule that reuses
one of the system's own rules at each hole of a decomposition is read off the **list** of the items
it reuses, and this is what makes that list a datum: two steps reusing the same items reuse the same
recipes and the same values. -/
theorem eq_of_forall₂_eq {A B : Type*} {f g : A → B} :
    ∀ {l : List A} {m : List B}, List.Forall₂ (fun a b => b = f a) l m →
      List.Forall₂ (fun a b => b = g a) l m → ∀ a ∈ l, f a = g a := by
  intro l m h₁
  induction h₁ with
  | nil => intro _ a ha; exact absurd ha (by simp)
  | @cons a b l' m' hab h ih =>
    intro h₂ c hc
    cases h₂ with
    | cons hab' h' =>
      rcases List.mem_cons.mp hc with rfl | hc'
      · rw [← hab, hab']
      · exact ih h' c hc'

/-- **And a finite set of names can be avoided, as many times over as a rule needs.** This is the
second half: a rule draws fresh variables, and a cover has to pick them canonically. Where §4.1 says
"une variable fraîche" it presupposes a supply, and at this encoding the supply has to avoid the
**reserved** names too, so what is asked is that the unreserved names be infinite — which the thesis
has for free, its `𝒴` being finite. -/
theorem exists_injective_avoiding {A : Type*} {W : Set A} (hW : W.Infinite) (n : ℕ) :
    ∃ f : Fin n → A, Function.Injective f ∧ ∀ i, f i ∈ W := by
  obtain ⟨t, hts, hcard⟩ := hW.exists_subset_card_eq n
  refine ⟨fun i => ((Finset.equivFinOfCardEq hcard).symm i : A), ?_, ?_⟩
  · exact Subtype.val_injective.comp (Finset.equivFinOfCardEq hcard).symm.injective
  · exact fun i => hts ((Finset.equivFinOfCardEq hcard).symm i).2

/-- **A cover read off a finite set of recipes for building the successors.** This is the shape the
per-rule obligations take: exhibit a finite set of *data* — a split of the list, a rewrite rule, a
decomposition, an mgu — and a way of building a system from a datum, such that every successor is
equivalent to one so built. The fresh names a rule invents need not be guessed right: the
equivalence absorbs them. -/
theorem exists_finite_cover_of_image {β : Type*} {δ : Type*} {r : β → Prop} {e : β → β → Prop}
    {D : Set δ} (hD : D.Finite) (g : δ → β) (hg : ∀ x, r x → ∃ d ∈ D, e x (g d)) :
    ∃ T : Set β, T.Finite ∧ ∀ x, r x → ∃ x₀ ∈ T, e x x₀ :=
  ⟨g '' D, hD.image g, fun x hx => by
    obtain ⟨d, hd, he⟩ := hg x hx
    exact ⟨g d, ⟨d, hd, rfl⟩, he⟩⟩

/-- **A cover read off finite *data*, with no need to build the successor from it.** This is the
shape the per-rule obligations actually take. `exists_finite_cover_of_image` asks for a function
from the datum to a system, which at a dependently typed encoding means digging the rule's symbol
and arguments back out of the item it fires at; here the datum is related to the successor rather
than computing it, so each rule has only to say **two** things: that every successor arises at some
datum of a finite set, and that two successors arising at the *same* datum are equivalent. The
second is where the fresh names a rule invents are absorbed, by a renaming that transposes one
choice onto the other. -/
theorem exists_finite_cover_of_data {β : Type*} {δ : Type*} {r : β → Prop} {e : β → β → Prop}
    {D : Set δ} (hD : D.Finite) {P : β → δ → Prop} (hex : ∀ x, r x → ∃ d ∈ D, P x d)
    (hclass : ∀ (x y : β) (d : δ), r x → r y → P x d → P y d → e x y) :
    ∃ T : Set β, T.Finite ∧ ∀ x, r x → ∃ x₀ ∈ T, e x x₀ := by
  classical
  refine ⟨Set.range fun d : {d : δ // d ∈ D ∧ ∃ x, r x ∧ P x d} => d.2.2.choose, ?_, ?_⟩
  · have : Finite {d : δ // d ∈ D ∧ ∃ x, r x ∧ P x d} :=
      Set.Finite.to_subtype (hD.subset fun _ h => h.1)
    exact Set.finite_range _
  · intro x hx
    obtain ⟨d, hd, hPx⟩ := hex x hx
    refine ⟨_, Set.mem_range_self
      (⟨d, hd, x, hx, hPx⟩ : {d : δ // d ∈ D ∧ ∃ x, r x ∧ P x d}), ?_⟩
    obtain ⟨hr₀, hP₀⟩ :=
      (⟨d, hd, x, hx, hPx⟩ : {d : δ // d ∈ D ∧ ∃ x, r x ∧ P x d}).2.2.choose_spec
    exact hclass x _ d hx hr₀ hPx hP₀

/-- **And the degenerate case**: a relation with finitely many successors *on the nose* branches
finitely up to any reflexive equivalence. Two of the nine rules are in this case — `Discard` and
`Coalesce` invent no variable — so for them the quotient is not needed at all. -/
theorem exists_finite_cover_of_finite {β : Type*} {r : β → Prop} {e : β → β → Prop}
    (hrefl : ∀ x : β, e x x) (hfin : {x | r x}.Finite) :
    ∃ T : Set β, T.Finite ∧ ∀ x, r x → ∃ x₀ ∈ T, e x x₀ :=
  ⟨{x | r x}, hfin, fun x hx => ⟨x, hx, hrefl x⟩⟩

/-- **Finite branching up to an equivalence composes**, and this one needs no well-foundedness at
all: the cover of a composition is the union, over the cover of the first relation, of the covers
of the second. What makes it go is that the second relation be read up to the equivalence — a
bisimulation — so that a representative of the first step still has the second step available. -/
theorem exists_finite_cover_comp {β : Type*} {r₁ r₂ e : β → β → Prop}
    (htrans : ∀ x y z : β, e x y → e y z → e x z)
    (hbi₂ : ∀ x x' y : β, e x x' → r₂ x y → ∃ y', r₂ x' y' ∧ e y y')
    (hfin₁ : ∀ x : β, ∃ T : Set β, T.Finite ∧ ∀ y, r₁ x y → ∃ y₀ ∈ T, e y y₀)
    (hfin₂ : ∀ x : β, ∃ T : Set β, T.Finite ∧ ∀ y, r₂ x y → ∃ y₀ ∈ T, e y y₀)
    (x : β) :
    ∃ T : Set β, T.Finite ∧ ∀ z, (∃ y, r₁ x y ∧ r₂ y z) → ∃ z₀ ∈ T, e z z₀ := by
  obtain ⟨T₁, hT₁fin, hT₁cov⟩ := hfin₁ x
  choose! U hUfin hUcov using hfin₂
  refine ⟨⋃ y₀ ∈ T₁, U y₀, hT₁fin.biUnion fun y₀ _ => hUfin y₀, ?_⟩
  rintro z ⟨y, hy, hyz⟩
  obtain ⟨y₀, hy₀, hey⟩ := hT₁cov y hy
  obtain ⟨z', hz', hez⟩ := hbi₂ y y₀ z hey hyz
  obtain ⟨z₀, hz₀, hez₀⟩ := hUcov y₀ z' hz'
  exact ⟨z₀, Set.mem_biUnion hy₀ hz₀, htrans z z' z₀ hez hez₀⟩

/-- **A well-founded relation that branches finitely *up to an equivalence* reaches finitely many
classes.** This is the thesis' König step read where the thesis reads it, and it needs no König
either: the recursion is the well-founded one. -/
theorem exists_finite_cover_reflTransGen {β : Type*} {r e : β → β → Prop}
    (hwf : WellFounded (fun y x => r x y))
    (hrefl : ∀ x : β, e x x) (htrans : ∀ x y z : β, e x y → e y z → e x z)
    (hbi : ∀ x x' y : β, e x x' → r x y → ∃ y', r x' y' ∧ e y y')
    (hfin : ∀ x : β, ∃ T : Set β, T.Finite ∧ T ⊆ {y | r x y} ∧
      ∀ y, r x y → ∃ y₀ ∈ T, e y y₀)
    (x : β) :
    ∃ T : Set β, T.Finite ∧ ∀ y, Relation.ReflTransGen r x y → ∃ y₀ ∈ T, e y y₀ := by
  induction x using hwf.induction with
  | _ x ih =>
    obtain ⟨T, hTfin, hTsub, hTcov⟩ := hfin x
    choose! U hUfin hUcov using fun z (hz : z ∈ T) => ih z (hTsub hz)
    refine ⟨insert x (⋃ z ∈ T, U z), (hTfin.biUnion fun z hz => hUfin z hz).insert x,
      fun y hy => ?_⟩
    rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, hz, hzy⟩
    · exact ⟨x, Set.mem_insert _ _, hrefl x⟩
    · obtain ⟨z₀, hz₀T, hzz₀⟩ := hTcov z hz
      obtain ⟨y', hy', hyy'⟩ :=
        exists_reflTransGen_of_bisim hbi hzz₀ hzy
      obtain ⟨y₀, hy₀U, hy'y₀⟩ := hUcov z₀ hz₀T y' hy'
      exact ⟨y₀, Set.mem_insert_of_mem _ (Set.mem_biUnion hz₀T hy₀U),
        htrans y y' y₀ hyy' hy'y₀⟩

/-- **`prop:terminaison`'s first clause, reduced to finite branching**: the systems a standard
derivation respecting the stopping condition reaches, phase by phase, are finitely many — as soon as
each system has finitely many phase-successors.

The hypothesis is where the remaining work is, and it is **false as stated** for this encoding: a
phase chooses fresh variables, so a system has infinitely many successors on the nose and only
finitely many *up to renaming*, which is why the thesis counts modulo `≡`. What that asks for is the
quotient by `≡` together with the phase relation's equivariance under a renaming — the per-rule
halves of which are in `Procedure/Rename.lean` — and finite branching up to renaming, which in turn
needs the rules' unifiers to be **most general**: a condition `XStep` deliberately leaves out,
because soundness and completeness never read it. -/
theorem finite_reach_of_termPhase [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite)
    (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    (hfin : ∀ Θ : XSystem S α ι, {Λ | XTermPhase R R Z i Θ Λ}.Finite) (Γ : XSystem S α ι) :
    {Λ | Relation.ReflTransGen (XTermPhase R R Z i) Γ Λ}.Finite :=
  finite_reflTransGen_of_wf (wellFounded_xTermPhase (Cst := Cst) i hR hsubt hC) hfin Γ

/-- **And the same clause read as the thesis reads it**, modulo renaming: the systems a standard
derivation respecting the stopping condition reaches are finitely many **up to renaming**, as soon
as a system's successors are. This is the form the hypothesis is *satisfiable* in — the one above
asks for branching on the nose, which a phase's fresh variables rule out.

The renaming reserves `V`, and it has to: §4.1's conventions along the phase say that the witnesses
`Z` and the rewrite rules' own variables are *not* the system's, and an arbitrary invertible
renaming can carry one of the system's variables onto a reserved name. What is asked of `XRenEq V`
is then that it be a bisimulation for the phase relation — the relation's equivariance under a
renaming, whose per-step halves are `xStep_ren`, `xMainStep_ren`, `xDiscardStep_ren`, `Mgu.ren` and
whose run halves are `xPreStar_ren`, `xPrioStar_ren`, `xDiscardStar_ren` — and that a cover exist
among the successors themselves. -/
theorem exists_finite_cover_of_termPhase [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)] (i : ι)
    (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) (V : Set (Sigma α))
    (hbi : ∀ Θ Θ' Λ : XSystem S α ι, XRenEq V Θ Θ' → XTermPhase R R Z i Θ Λ →
      ∃ Λ', XTermPhase R R Z i Θ' Λ' ∧ XRenEq V Λ Λ')
    (hfin : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      T ⊆ {Λ | XTermPhase R R Z i Θ Λ} ∧ ∀ Λ, XTermPhase R R Z i Θ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen (XTermPhase R R Z i) Γ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ :=
  exists_finite_cover_reflTransGen (wellFounded_xTermPhase (Cst := Cst) i hR hsubt hC)
    (XRenEq.refl V) (fun _ _ _ h h' => h.trans h') hbi hfin Γ

end Termination

/-! ## The bisimulation, assembled

Every condition a phase is read between replays under a renaming, and `XTermSide` replays under one
that fixes the rewrite rules' variables — so the equivalence `XRenEq V` is a **bisimulation** for
the phase relation whenever `V` holds the reservations. That is the first of the two hypotheses
`prop:terminaison`'s first clause rests on, discharged; what is left is the cover.
-/

section PhaseRen

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A phase replays under a renaming that fixes the reservations** — the bisimulation
`prop:terminaison`'s first clause asks for. Each of the nine conditions it bundles has its own
replay: the premise bundle (`xTermSide_ren`, whose rule-membership half is where the reservation of
the rewrite rules' variables is spent), the invariants at both ends (`xSysOk_ren`,
`xPreResolved_ren`), §4.1's conventions along the phase (`xPhaseConv_ren`, the other half of the
reservation), the two runs (`xPreStar_ren`, `xDiscardStar_ren`) and the stopping condition
(`xStop_ren`). -/
theorem xTermPhase_ren {ρ σ : Ren S α} {i : ι} (hinv : RenInv ρ σ)
    (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2) {Γ Δ' : XSystem S α ι}
    (h : XTermPhase R R Z i Γ Δ') : XTermPhase R R Z i (xRen ρ Γ) (xRen ρ Δ') := by
  obtain ⟨Θ, Δ, hside, hok, hres, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩ := h
  exact ⟨xRen ρ Θ, xRen ρ Δ,
    xTermSide_ren hinv (fun rule hrule p hp => hfix p (Or.inr ⟨rule, hrule, hp⟩)) hside,
    xSysOk_ren hinv hok, xPreResolved_ren hinv.injective hres, xSysOk_ren hinv hoktgt,
    xPhaseResvd_ren hinv hfix hconv, xPreStar_ren hinv hphase,
    xPreResolved_ren hinv.injective hresΔ, xDiscardStar_ren hinv hdis, xStopTested_ren hinv hstop⟩

/-- **So `XRenEq V` is a bisimulation for the phase**, as soon as `V` holds the reservations. This
is the first hypothesis the branching count needs, discharged. -/
theorem xTermPhase_bisim {i : ι} {V : Set (Sigma α)} (hV : xResvdSet R Z ⊆ V)
    (Θ Θ' Λ : XSystem S α ι) (hren : XRenEq V Θ Θ') (h : XTermPhase R R Z i Θ Λ) :
    ∃ Λ' : XSystem S α ι, XTermPhase R R Z i Θ' Λ' ∧ XRenEq V Λ Λ' := by
  obtain ⟨ρ, σ, hinv, hVfix, rfl⟩ := hren
  exact ⟨xRen ρ Λ, xTermPhase_ren hinv (fun p hp => hVfix p (hV hp)) h,
    ⟨ρ, σ, hinv, hVfix, rfl⟩⟩

/-- **And a phase of the procedure's own derivations replays** — the bisimulation
`prop:terminaison`'s first clause asks for, read at `XStdTermPhase`. Besides what `xTermPhase_ren`
replays, the **step** itself has to: `xMainStep_ren_resvd` is where the reservation of the rewrite
rules' variables is spent, `RulesRenClosed` being unavailable at a finite `R`. -/
theorem xStdTermPhase_ren {ρ σ : Ren S α} {i : ι} (hinv : RenInv ρ σ)
    (hfix : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2) {Δ Λ : XSystem S α ι}
    (h : XStdTermPhase R R Z i Δ Λ) : XStdTermPhase R R Z i (xRen ρ Δ) (xRen ρ Λ) := by
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩ := h
  exact ⟨xRen ρ Θ, xRen ρ Λ₁, xPreResolved_ren hinv.injective hpre,
    xMainStep_ren_resvd hinv (fun rule hrule p hp => hfix p (Or.inr ⟨rule, hrule, hp⟩)) hstep,
    xPreStar_ren hinv hrun, xPreResolved_ren hinv.injective hres, xDiscardStar_ren hinv hdisc,
    xTermSide_ren hinv (fun rule hrule p hp => hfix p (Or.inr ⟨rule, hrule, hp⟩)) hside,
    xPhaseResvd_ren hinv hfix hconv, xStopTested_ren hinv hstop⟩

/-- **So `XRenEq V` is a bisimulation for it too**, which is that same hypothesis discharged at the
relation the chapter's termination is about. -/
theorem xStdTermPhase_bisim {i : ι} {V : Set (Sigma α)} (hV : xResvdSet R Z ⊆ V)
    (Θ Θ' Λ : XSystem S α ι) (hren : XRenEq V Θ Θ') (h : XStdTermPhase R R Z i Θ Λ) :
    ∃ Λ' : XSystem S α ι, XStdTermPhase R R Z i Θ' Λ' ∧ XRenEq V Λ Λ' := by
  obtain ⟨ρ, σ, hinv, hVfix, rfl⟩ := hren
  exact ⟨xRen ρ Λ, xStdTermPhase_ren hinv (fun p hp => hVfix p (hV hp)) h,
    ⟨ρ, σ, hinv, hVfix, rfl⟩⟩

end PhaseRen

/-! ## `prop:terminaison`'s first clause, at the procedure's own derivations

With the bisimulation discharged at `XStdTermPhase` the clause reads, for the derivations soundness
and completeness speak of, exactly as it does for the premise bundle: finitely many systems up to
renaming, as soon as a system has finitely many phase-successors up to renaming. That cover is the
one thing left, and it is where the rules' fresh variables have to be absorbed by a renaming.
-/

section StdReach

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  [∀ τ : S.Srt, Infinite (α τ)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}
  {Cst : (τ : S.Srt) → Term S α τ}

/-- **The systems such a derivation reaches are finitely many up to renaming.** The invariants ride
along as a condition on the system each phase starts from — which is how `XTermPhase` carries them
too — so the relation counted is "a phase, from a system the invariants hold of"; `XSysOk` is
preserved (`XSysOk.stdTermPhase`), so no phase of a derivation from such a system falls outside it.

The renaming reserves `V`, and it has to. What is left is the cover, and the step's own half of it
is where a rule's fresh variables are absorbed. -/
theorem exists_finite_cover_of_stdTermPhase (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {V : Set (Sigma α)} (hV : xResvdSet R Z ⊆ V)
    (hfin : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      T ⊆ {Λ | XSysOk Θ ∧ XStdTermPhase R R Z i Θ Λ} ∧
      ∀ Λ, XSysOk Θ ∧ XStdTermPhase R R Z i Θ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen
          (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ') Γ Λ →
        ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ := by
  refine exists_finite_cover_reflTransGen
    (wellFounded_xStdTermPhase (Cst := Cst) i hR hsubt hC) (XRenEq.refl V)
    (fun _ _ _ h h' => h.trans h') (fun Θ Θ' Λ hren hr => ?_) hfin Γ
  obtain ⟨ρ, σ, hinv, hVfix, rfl⟩ := hren
  obtain ⟨hokΘ, hph⟩ := hr
  exact ⟨xRen ρ Λ, ⟨xSysOk_ren hinv hokΘ,
    xStdTermPhase_ren hinv (fun p hp => hVfix p (hV hp)) hph⟩, ⟨ρ, σ, hinv, hVfix, rfl⟩⟩

end StdReach

section MeasRenEq

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **The measure does not see the equivalence.** Both of §4.1's reservations are spent here: the
sixth component is counted against the rewrite rules and the witnesses, and a renaming fixing those
two leaves every one of the seven alone (`measT_ren`). -/
theorem measT_renEq {V : Set (Sigma α)} (hV : xResvdSet R Z ⊆ V)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {i : ι} {Γ Δ : XSystem S α ι}
    (h : XRenEq V Γ Δ) : measT R Z Cst Γ i = measT R Z Cst Δ i := by
  obtain ⟨ρ, σ, hinv, hVfix, rfl⟩ := h
  exact (measT_ren hinv Γ i (fun rule hmem p hp => hVfix p (hV (Or.inr ⟨rule, hmem, hp⟩)))
    (fun q => hVfix ⟨q.1, Z q⟩ (hV (Or.inl ⟨q, rfl⟩))) hC).symm

end MeasRenEq

section RelateCover

variable [DecidableEq (Sigma α)]

/-- **The variable `Relate` invents is one of its target's.** Read with the predicate the covers
carry, this says the reservations miss it: a rule is free to draw a reserved name, and what forbids
it is that the system it leaves keeps the reservations. -/
theorem mem_xVars_relate_target {Γ : XSystem S α ι} {τ : S.Srt} (X₀ : α τ)
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} :
    (⟨τ, X₀⟩ : Sigma α) ∈ xVars (Γ ++
      [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) :=
  mem_xVars_of_mem_xIntro (Set.mem_biUnion
    (List.mem_append_right _ (List.mem_cons_self ..)) rfl)

/-- **Two `Relate` steps at the same rule of the system differ only in the fresh variable they
invent**, so a transposition carries one target onto the other, reserving `V`. This is the pairwise
half of the cover below, and it is what an *enumerator*'s completeness needs: the rule allows any
fresh variable, a deterministic supply picks one, and the two steps are the same step. -/
theorem xRenEq_relate {V : Set (Sigma α)} {Γ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {M₁ : Term S α τ} {t₁ : Val S α ι τ} (hitΓ : XItem.know M₁ t₁ ∈ Γ)
    (hX₁ : (⟨τ, X₁⟩ : Sigma α) ∉ xVars Γ) (hX₁V : (⟨τ, X₁⟩ : Sigma α) ∉ V)
    (hX₂ : (⟨τ, X₂⟩ : Sigma α) ∉ xVars Γ) (hX₂V : (⟨τ, X₂⟩ : Sigma α) ∉ V) :
    XRenEq V (Γ ++ [XItem.ded X₁ t₁, XItem.eqn [] (Term.var X₁) M₁, XItem.norm t₁])
      (Γ ++ [XItem.ded X₂ t₁, XItem.eqn [] (Term.var X₂) M₁, XItem.norm t₁]) := by
  classical
  -- the transposition of the two fresh variables
  obtain ⟨ρ, σ, hinv, hρeq, hρfix⟩ :=
    exists_renInv_of_injOn_fix ({(⟨τ, X₁⟩ : Sigma α)} : Finset (Sigma α))
      (fun p => if h : (⟨τ, X₁⟩ : Sigma α) = p then h ▸ X₂ else p.2)
      (fun p hp q hq _ _ => by
        rw [Finset.mem_singleton] at hp hq
        rw [hp, hq])
  have hρ1 : ρ τ X₁ = X₂ := by
    have h := hρeq ⟨τ, X₁⟩ (Finset.mem_singleton_self _)
    simpa using h
  have hfix : ∀ p : Sigma α, p ≠ (⟨τ, X₁⟩ : Sigma α) → p ≠ (⟨τ, X₂⟩ : Sigma α) →
      ρ p.1 p.2 = p.2 := by
    intro p h1 h2
    refine hρfix p (by simpa using h1) fun q hq => ?_
    rw [Finset.mem_singleton] at hq
    subst hq
    simpa using Ne.symm h2
  -- it fixes everything the system has, both fresh variables being outside it
  have hfixΓ : ∀ p ∈ xVars Γ, ρ p.1 p.2 = p.2 := fun p hp =>
    hfix p (fun hc => hX₁ (hc ▸ hp)) (fun hc => hX₂ (hc ▸ hp))
  have hΓ : xRen ρ Γ = Γ := xRen_eq_self_of_fix hfixΓ
  have ht₁ : Val.isubst (diag ρ.toSubst) t₁ = t₁ :=
    Val.isubst_ren_eq_self fun p hp => hfixΓ p (Or.inl (Or.inl (Set.mem_biUnion hitΓ hp)))
  have hM₁ : M₁.subst ρ.toSubst = M₁ :=
    Term.subst_ren_eq_self fun p hp =>
      hfixΓ p (Or.inl (Or.inr (Set.mem_biUnion hitΓ (Finset.mem_coe.mpr hp))))
  refine ⟨ρ, σ, hinv,
    fun p hp => hfix p (fun hc => hX₁V (hc ▸ hp)) (fun hc => hX₂V (hc ▸ hp)), ?_⟩
  rw [xRen_append, hΓ]
  simp only [xRen, List.map_cons, List.map_nil, XItem.ren, Term.subst_var, Ren.toSubst_apply,
    hρ1, ht₁, hM₁]


/-- **`Relate` branches finitely up to renaming.** The step appends a constraint, an equation and a
normality condition read off a rule of the system, so the datum is **that rule** — one of finitely
many items — and two steps at the same rule differ only in the fresh variable they invent, which a
transposition carries one onto the other. The transposition comes from
`exists_renInv_of_injOn_fix`, whose extension fixes everything outside the two names, and it fixes
the reserved ones because the step's variable is outside them: §4.1's reservations say that of
every variable the system has, and the rule's premise makes this one fresh.

This is the shape the other rules' covers take: a finite datum, and a renaming absorbing what the
rule invents. -/
theorem exists_finite_cover_relate {V : Set (Sigma α)} (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ : XSystem S α ι, (∃ (τ : S.Srt) (X₀ : α τ) (M₀ : Term S α τ) (t₀ : Val S α ι τ),
          XRule Γ M₀ t₀ ∧ (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ ∧ (⟨τ, X₀⟩ : Sigma α) ∉ V ∧
          Δ = Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) →
        ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ := by
  classical
  refine exists_finite_cover_of_data (D := {it | it ∈ Γ}) Γ.finite_toSet
    (P := fun Δ it => ∃ (τ : S.Srt) (X₀ : α τ) (M₀ : Term S α τ) (t₀ : Val S α ι τ),
      it = XItem.know M₀ t₀ ∧ XRule Γ M₀ t₀ ∧ (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ ∧
      (⟨τ, X₀⟩ : Sigma α) ∉ V ∧
      Δ = Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀])
    (fun Δ hΔ => ?_) (fun Δ Δ' it hΔ hΔ' hP hP' => ?_)
  · obtain ⟨τ, X₀, M₀, t₀, hrule, hX₀, hX₀V, rfl⟩ := hΔ
    exact ⟨XItem.know M₀ t₀, hrule, τ, X₀, M₀, t₀, rfl, hrule, hX₀, hX₀V, rfl⟩
  obtain ⟨τ, X₁, M₁, t₁, rfl, hitΓ, hX₁, hX₁V, rfl⟩ := hP
  obtain ⟨τ', X₂, M₂, t₂, hit, -, hX₂, hX₂V, rfl⟩ := hP'
  -- the same item, so the same rule: only the fresh variable differs
  simp only [XItem.know.injEq] at hit
  obtain ⟨rfl, hM, ht⟩ := hit
  obtain rfl : M₁ = M₂ := eq_of_heq hM
  obtain rfl : t₁ = t₂ := eq_of_heq ht
  exact xRenEq_relate hitΓ hX₁ hX₁V hX₂ hX₂V

/-- **`Constrain` branches finitely, on the nose.** It invents no variable, and — by
`Mgu.eq_of_suppIn` — its unifier is *determined* by the equality constraint it fires at and by the
list `xs` it records: both of the premises that lemma needs are premises of the rule, the support
being `xs` and the images avoiding it (§4.1's convention). So the datum is the constraint's
**position** (`finite_splits`) together with `xs` (`finite_nodup_lists`), and the target is a
function of it; no renaming is needed at all.

This is the payoff of reading §4.1's convention as the rules do: at a rule that only unifies, the
step is finitely branching outright, and only the variables a rule *invents* ever need a renaming
(as at `Relate`). -/
theorem finite_constrain [Finite ι] (i₀ : ι) (Γ : XSystem S α ι) :
    {Δ : XSystem S α ι | ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ)
        (μ : Subst S α α) (xs : List (Sigma α)),
      Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧ Mgu μ [(⟨τ, u i₀, v i₀⟩ : Rule S α)] ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      Δ = xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ}.Finite := by
  classical
  obtain ⟨T, hT, hcov⟩ :=
    exists_finite_cover_of_data (e := fun Δ Δ' : XSystem S α ι => Δ = Δ')
      (r := fun Δ : XSystem S α ι => ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (u v : Val S α ι τ)
        (μ : Subst S α α) (xs : List (Sigma α)),
        Γ = Γ₁ ++ XItem.eq u v :: Γ₂ ∧ Mgu μ [(⟨τ, u i₀, v i₀⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) ∧ xs.Nodup ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
        Δ = xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
      (D := {q : (XSystem S α ι × XItem S α ι × XSystem S α ι) × List (Sigma α) |
        (Γ = q.1.1 ++ q.1.2.1 :: q.1.2.2) ∧ q.2.Nodup ∧ ∀ p ∈ q.2, p ∈ xVars Γ})
      (((finite_splits Γ).prod (finite_nodup_lists (xVars_finite Γ))).subset
        fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩)
      (P := fun Δ q => ∃ (τ : S.Srt) (u v : Val S α ι τ) (μ : Subst S α α),
        q.1.2.1 = XItem.eq u v ∧ Mgu μ [(⟨τ, u i₀, v i₀⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ q.2 → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ q.2, ∀ r ∈ (μ p.1 p.2).varFinset, r ∉ q.2) ∧
        Δ = xSubstFo μ (q.1.1 ++ q.1.2.2 ++ [XItem.norm u]) ++ xRecordsFo q.2 μ)
      (by
        rintro Δ ⟨Γ₁, Γ₂, τ, u, v, μ, xs, hsplit, hmgu, hsupp, hxs, hxsnd, hμimg, rfl⟩
        refine ⟨⟨⟨Γ₁, XItem.eq u v, Γ₂⟩, xs⟩, ⟨hsplit, hxsnd, fun p hp => ?_⟩,
          τ, u, v, μ, rfl, hmgu, hsupp, hμimg, rfl⟩
        refine Or.inl (Or.inl (Set.mem_biUnion (x := XItem.eq u v) ?_ (hxs p hp)))
        rw [hsplit]
        exact List.mem_append_right _ (List.mem_cons_self ..))
      (by
        rintro Δ Δ' q - - ⟨τ, u, v, μ, hit, hmgu, hsupp, hμimg, rfl⟩
          ⟨τ', u', v', μ', hit', hmgu', hsupp', hμimg', rfl⟩
        -- the same item, so the same problem
        rw [hit] at hit'
        simp only [XItem.eq.injEq] at hit'
        obtain ⟨rfl, hu, hv⟩ := hit'
        obtain rfl : u = u' := eq_of_heq hu
        obtain rfl : v = v' := eq_of_heq hv
        -- and then the same unifier, by its support
        have hμeq : μ = μ' := by
          funext υ x
          exact hmgu.eq_of_suppIn hmgu' hsupp hsupp' hμimg ⟨υ, x⟩
        rw [hμeq])
  refine hT.subset fun Δ hΔ => ?_
  obtain ⟨Δ₀, hΔ₀, heq⟩ := hcov Δ hΔ
  rw [heq]
  exact hΔ₀

variable {R : Rules S α}

/-- **The head symbol of a term of the system, read sort-independently.** A replacement is
determined by its redex, and the redex enters the rules as an `STerm` — a term together with its
sort — so reading the head off *that* is what identifies the replacement without any transport
between sorts. -/
def STerm.head? : STerm S α → Option S.Op
  | ⟨_, .var _⟩ => none
  | ⟨_, .app f _ _⟩ => some f

/-- **And `Narrowing` branches finitely too, on the nose.** It invents nothing either: its unifier
is determined by its support (`Mgu.eq_of_suppIn`), the system it narrows to is determined by the
replacement (`forall₂_narrows_unique`), and the replacement itself is determined by its **redex** —
a term of the system, so one of finitely many (`xSt_finite`), which is the premise the rule now
carries — together with the rewrite rule it fires at, one of finitely many since `ℛ` is finite. -/
theorem finite_narrowing [Finite ι] (i₀ : ι) (hR : R.Finite) (Γ : XSystem S α ι) :
    {Δ : XSystem S α ι | ∃ (Γ₁ : XSystem S α ι) (e : ElemRepl S α)
        (l : Term S α (S.resSort e.head)) (μ : Subst S α α) (xs : List (Sigma α)),
      (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R ∧
      (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i₀ ∧
      List.Forall₂ (XItem.Narrows e) Γ Γ₁ ∧
      Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)] ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      Δ = xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ}.Finite := by
  classical
  -- the variables the step's support can hold: the system's, and the rewrite rules' own
  have hvarsfin : (xVars Γ ∪ ⋃ rule ∈ R,
      (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))).Finite :=
    (xVars_finite Γ).union (hR.biUnion fun rule _ =>
      (Rule.lhs rule).varFinset.finite_toSet.union (Rule.rhs rule).varFinset.finite_toSet)
  obtain ⟨T, hT, hcov⟩ :=
    exists_finite_cover_of_data (e := fun Δ Δ' : XSystem S α ι => Δ = Δ')
      (r := fun Δ : XSystem S α ι => ∃ (Γ₁ : XSystem S α ι) (e : ElemRepl S α)
        (l : Term S α (S.resSort e.head)) (μ : Subst S α α) (xs : List (Sigma α)),
        (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R ∧
        (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ i₀ ∧
        List.Forall₂ (XItem.Narrows e) Γ Γ₁ ∧
        Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset) ∧ xs.Nodup ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
        Δ = xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo xs μ)
      (D := {q : (STerm S α × Rule S α) × List (Sigma α) |
        q.1.1 ∈ xSt Γ i₀ ∧ q.1.2 ∈ R ∧ q.2.Nodup ∧ ∀ p ∈ q.2, p ∈ xVars Γ ∪
          ⋃ rule ∈ R, (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset :
            Set (Sigma α))})
      ((((xSt_finite Γ i₀).prod hR).prod (finite_nodup_lists hvarsfin)).subset
        fun q hq => ⟨⟨hq.1, hq.2.1⟩, hq.2.2.1, hq.2.2.2⟩)
      (P := fun Δ q => ∃ (Γ₁ : XSystem S α ι) (e : ElemRepl S α)
        (l : Term S α (S.resSort e.head)) (μ : Subst S α α),
        q.1.1 = (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∧
        q.1.2 = (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∧
        List.Forall₂ (XItem.Narrows e) Γ Γ₁ ∧
        Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ q.2 → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ q.2, ∀ r ∈ (μ p.1 p.2).varFinset, r ∉ q.2) ∧
        Δ = xSubstFo μ (Γ₁ ++ xNorms e) ++ xRecordsFo q.2 μ)
      (by
        rintro Δ ⟨Γ₁, e, l, μ, xs, hRmem, ht₀, hnar, hmgu, hsupp, hxs, hxsnd, hμimg, rfl⟩
        refine ⟨⟨⟨⟨S.resSort e.head, Term.app e.head rfl e.args⟩,
            ⟨S.resSort e.head, l, e.target⟩⟩, xs⟩,
          ⟨ht₀, hRmem, hxsnd, fun p hp => ?_⟩, Γ₁, e, l, μ, rfl, rfl, hnar, hmgu, hsupp,
            hμimg, rfl⟩
        rcases Finset.mem_union.mp (hxs p hp) with h | h
        · exact Or.inl (mem_xVars_of_mem_xValVars
            (xNresSet_subset_xValVars Γ (mem_xNresSet_of_mem_varFinset_xSt ht₀ h)))
        · exact Or.inr (Set.mem_biUnion hRmem (Or.inl (Finset.mem_coe.mpr h))))
      (by
        rintro Δ Δ' q - - ⟨Γ₁, e, l, μ, ht, hrule, hnar, hmgu, hsupp, hμimg, rfl⟩
          ⟨Γ₁', e', l', μ', ht', hrule', hnar', hmgu', hsupp', hμimg', rfl⟩
        obtain ⟨eh, ea, et⟩ := e
        obtain ⟨eh', ea', et'⟩ := e'
        -- the same redex and the same rule, so the same replacement
        rw [ht] at ht'
        rw [hrule] at hrule'
        -- the head comes off the redex with no transport between sorts
        obtain rfl : eh = eh' := by
          have h := congrArg STerm.head? ht'
          simpa [STerm.head?] using h
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Term.app.injEq] at ht' hrule'
        obtain rfl : ea = ea' := ht'
        obtain ⟨rfl, rfl⟩ := hrule'
        -- and then the same narrowed system and the same unifier
        obtain rfl : Γ₁ = Γ₁' := forall₂_narrows_unique hnar hnar'
        have hμeq : μ = μ' := by
          funext υ x
          exact hmgu.eq_of_suppIn hmgu' hsupp hsupp' hμimg ⟨υ, x⟩
        rw [hμeq])
  refine hT.subset fun Δ hΔ => ?_
  obtain ⟨Δ₀, hΔ₀, heq⟩ := hcov Δ hΔ
  rw [heq]
  exact hΔ₀

/-- **`Coalesce` branches finitely, on the nose.** It invents nothing and unifies nothing: the step
is read off the **two constraints** it coalesces, so the datum is their two positions — a split of
the system and a split of what follows the first (`finite_splits`, read over the finitely many
tails) — and the target is a function of those. -/
theorem finite_coalesce (Γ : XSystem S α ι) :
    {Δ : XSystem S α ι | ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ)
        (t : Val S α ι τ),
      Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∧
      Δ = xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))}.Finite := by
  classical
  obtain ⟨T, hT, hcov⟩ :=
    exists_finite_cover_of_data (e := fun Δ Δ' : XSystem S α ι => Δ = Δ')
      (r := fun Δ : XSystem S α ι => ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ)
        (t : Val S α ι τ),
        Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∧
        Δ = xSubstSo (oneSubst X₂ (Term.var X₁))
          (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))
      (D := {q : (XSystem S α ι × XItem S α ι × XSystem S α ι) ×
          (XSystem S α ι × XItem S α ι × XSystem S α ι) |
        (Γ = q.1.1 ++ q.1.2.1 :: q.1.2.2) ∧ q.1.2.2 = q.2.1 ++ q.2.2.1 :: q.2.2.2})
      (((finite_splits Γ).prod
        (Set.Finite.biUnion Γ.tails.finite_toSet fun l _ => finite_splits l)).subset
          fun q hq => ⟨hq.1, Set.mem_biUnion
            (List.mem_tails .. |>.mpr ⟨q.1.1 ++ [q.1.2.1], by rw [hq.1]; simp⟩) hq.2⟩)
      (P := fun Δ q => ∃ (τ : S.Srt) (X₁ X₂ : α τ) (t : Val S α ι τ),
        q.1.2.1 = XItem.ded X₁ t ∧ q.2.2.1 = XItem.ded X₂ t ∧
        Δ = xSubstSo (oneSubst X₂ (Term.var X₁))
          (q.1.1 ++ XItem.ded X₁ t :: (q.2.1 ++ XItem.solSo X₂ (Term.var X₁) :: q.2.2.2)))
      (by
        rintro Δ ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hsplit, rfl⟩
        exact ⟨⟨⟨Γ₁, XItem.ded X₁ t, Γ₂ ++ XItem.ded X₂ t :: Γ₃⟩, ⟨Γ₂, XItem.ded X₂ t, Γ₃⟩⟩,
          ⟨hsplit, rfl⟩, τ, X₁, X₂, t, rfl, rfl, rfl⟩)
      (by
        rintro Δ Δ' q - - ⟨τ, X₁, X₂, t, hit₁, hit₂, rfl⟩
          ⟨τ', X₁', X₂', t', hit₁', hit₂', rfl⟩
        rw [hit₁] at hit₁'
        rw [hit₂] at hit₂'
        simp only [XItem.ded.injEq] at hit₁' hit₂'
        obtain ⟨rfl, hX₁, ht⟩ := hit₁'
        obtain rfl : X₁ = X₁' := eq_of_heq hX₁
        obtain rfl : t = t' := eq_of_heq ht
        obtain ⟨-, hX₂, -⟩ := hit₂'
        obtain rfl : X₂ = X₂' := eq_of_heq hX₂
        rfl)
  refine hT.subset fun Δ hΔ => ?_
  obtain ⟨Δ₀, hΔ₀, heq⟩ := hcov Δ hΔ
  rw [heq]
  exact hΔ₀

/-- **And `Project` branches finitely, on the nose** — the last rule that unifies without inventing.
The datum is the **constraint** it fires at (its position, which carries the variable it resolves
and the value it asks for), the **rule** it projects (an item of the system) and the list `xs`; the
unifier is then determined by `Mgu.eq_of_suppIn`, and the recipe the step substitutes is the rule's.

The set covered is a little larger than the rule's successors — nothing here asks the constraint's
value to be an application, which `Project` does — and that is all a cover needs. -/
theorem finite_project [Finite ι] (i₀ : ι) (Γ : XSystem S α ι) :
    {Δ : XSystem S α ι | ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (v t : Val S α ι τ)
        (M : Term S α τ) (μ : Subst S α α) (xs : List (Sigma α)),
      Γ = Γ₁ ++ XItem.ded X v :: Γ₂ ∧ XItem.know M t ∈ Γ ∧
      Mgu μ [(⟨τ, t i₀, v i₀⟩ : Rule S α)] ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars v) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      Δ = xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
        xRecordsFo xs μ}.Finite := by
  classical
  obtain ⟨T, hT, hcov⟩ :=
    exists_finite_cover_of_data (e := fun Δ Δ' : XSystem S α ι => Δ = Δ')
      (r := fun Δ : XSystem S α ι => ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ)
        (v t : Val S α ι τ) (M : Term S α τ) (μ : Subst S α α) (xs : List (Sigma α)),
        Γ = Γ₁ ++ XItem.ded X v :: Γ₂ ∧ XItem.know M t ∈ Γ ∧
        Mgu μ [(⟨τ, t i₀, v i₀⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars v) ∧ xs.Nodup ∧
        (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
        Δ = xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ)
      (D := {q : (XSystem S α ι × XItem S α ι × XSystem S α ι) × XItem S α ι ×
          List (Sigma α) |
        (Γ = q.1.1 ++ q.1.2.1 :: q.1.2.2) ∧ q.2.1 ∈ Γ ∧ q.2.2.Nodup ∧
          ∀ p ∈ q.2.2, p ∈ xVars Γ})
      (((finite_splits Γ).prod (Γ.finite_toSet.prod
          (finite_nodup_lists (xVars_finite Γ)))).subset
        fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩)
      (P := fun Δ q => ∃ (τ : S.Srt) (X : α τ) (v t : Val S α ι τ) (M : Term S α τ)
        (μ : Subst S α α),
        q.1.2.1 = XItem.ded X v ∧ q.2.1 = XItem.know M t ∧
        Mgu μ [(⟨τ, t i₀, v i₀⟩ : Rule S α)] ∧
        (∀ p : Sigma α, p ∉ q.2.2 → μ p.1 p.2 = Term.var p.2) ∧
        (∀ p ∈ q.2.2, ∀ r ∈ (μ p.1 p.2).varFinset, r ∉ q.2.2) ∧
        Δ = xSubstFo μ (xSubstSo (oneSubst X M) (q.1.1 ++ XItem.solSo X M :: q.1.2.2)) ++
          xRecordsFo q.2.2 μ)
      (by
        rintro Δ ⟨Γ₁, Γ₂, τ, X, v, t, M, μ, xs, hsplit, hknow, hmgu, hsupp, hxs, hxsnd,
          hμimg, rfl⟩
        refine ⟨⟨⟨Γ₁, XItem.ded X v, Γ₂⟩, XItem.know M t, xs⟩,
          ⟨hsplit, hknow, hxsnd, fun p hp => ?_⟩, τ, X, v, t, M, μ, rfl, rfl, hmgu, hsupp,
            hμimg, rfl⟩
        rcases hxs p hp with h | h
        · exact Or.inl (Or.inl (Set.mem_biUnion (x := XItem.know M t) hknow h))
        · refine Or.inl (Or.inl (Set.mem_biUnion (x := XItem.ded X v) ?_ h))
          rw [hsplit]
          exact List.mem_append_right _ (List.mem_cons_self ..))
      (by
        rintro Δ Δ' q - - ⟨τ, X, v, t, M, μ, hded, hknow, hmgu, hsupp, hμimg, rfl⟩
          ⟨τ', X', v', t', M', μ', hded', hknow', hmgu', hsupp', hμimg', rfl⟩
        rw [hded] at hded'
        rw [hknow] at hknow'
        simp only [XItem.ded.injEq] at hded'
        obtain ⟨rfl, hX, hv⟩ := hded'
        obtain rfl : X = X' := eq_of_heq hX
        obtain rfl : v = v' := eq_of_heq hv
        simp only [XItem.know.injEq, true_and, heq_eq_eq] at hknow'
        obtain ⟨rfl, rfl⟩ := hknow'
        have hμeq : μ = μ' := by
          funext υ x
          exact hmgu.eq_of_suppIn hmgu' hsupp hsupp' hμimg ⟨υ, x⟩
        rw [hμeq])
  refine hT.subset fun Δ hΔ => ?_
  obtain ⟨Δ₀, hΔ₀, heq⟩ := hcov Δ hΔ
  rw [heq]
  exact hΔ₀

/-- **Two `Imitate` steps at the same constraint differ only in the family of fresh variables they
invent**, so a renaming between the families carries one target onto the other, reserving `V`. This
is the pairwise half of the cover below, and what an *enumerator*'s completeness needs: the rule
allows any fresh injective family, a deterministic supply produces one, and the two steps are the
same step. -/
theorem xRenEq_imitate [Finite ι] {V : Set (Sigma α)} {Γ Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs Xs' : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hsplit : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ)
    (hV : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ V)
    (hinj : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j)
    (hfresh' : ∀ i, (⟨S.argSort f i, Xs' i⟩ : Sigma α) ∉ xVars Γ)
    (hV' : ∀ i, (⟨S.argSort f i, Xs' i⟩ : Sigma α) ∉ V)
    (hinj' : ∀ i j, (⟨S.argSort f i, Xs' i⟩ : Sigma α) = ⟨S.argSort f j, Xs' j⟩ → i = j) :
    XRenEq V
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs' i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs' i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs' i)) :: Γ₂)) := by
  classical
  -- the system's own variables, which the fresh families avoid
  have hmemΓ : ∀ p : Sigma α, p ∈ xVars Γ₁ ∨ p ∈ xVars Γ₂ ∨
      p ∈ XItem.valVars (XItem.ded X (fun j => Term.app f hf fun i => ts i j)) ∨
      p ∈ XItem.intro (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι) →
      p ∈ xVars Γ := by
    intro p hp
    rw [hsplit]
    rcases hp with hp | hp | hp | hp
    · exact xVars_mono (fun it hit => List.mem_append_left _ hit) hp
    · exact xVars_mono (fun it hit =>
        List.mem_append_right _ (List.mem_cons_of_mem _ hit)) hp
    · exact Or.inl (Or.inl (Set.mem_biUnion
        (List.mem_append_right _ (List.mem_cons_self ..)) hp))
    · exact mem_xVars_of_mem_xIntro (Set.mem_biUnion
        (List.mem_append_right _ (List.mem_cons_self ..)) hp)
  -- the renaming carrying one family of fresh variables onto the other
  have hex : ∀ p : Sigma α, ∃ y : α p.1,
      ∀ i : Fin (S.arity f), p = (⟨S.argSort f i, Xs i⟩ : Sigma α) →
        (⟨p.1, y⟩ : Sigma α) = ⟨S.argSort f i, Xs' i⟩ := by
    intro p
    by_cases hp : ∃ i : Fin (S.arity f), p = (⟨S.argSort f i, Xs i⟩ : Sigma α)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨Xs' i, fun j hj => ?_⟩
      obtain rfl : i = j := hinj i j hj
      rfl
    · exact ⟨p.2, fun i hi => absurd ⟨i, hi⟩ hp⟩
  choose g hg using hex
  have hmemW : ∀ p : Sigma α,
      p ∈ (Finset.univ.image fun i : Fin (S.arity f) => (⟨S.argSort f i, Xs i⟩ : Sigma α)) ↔
        ∃ i : Fin (S.arity f), p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := by
    intro p
    rw [Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i, -, hi⟩ := h
      exact ⟨i, hi.symm⟩
    · intro h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_univ i, hi.symm⟩
  obtain ⟨ρ, σ, hinv, hagree, hfixρ⟩ :=
    exists_renInv_of_injOn_fix
      (Finset.univ.image fun i : Fin (S.arity f) => (⟨S.argSort f i, Xs i⟩ : Sigma α)) g (by
        intro p hp r hr _ hge
        obtain ⟨i, rfl⟩ := (hmemW p).mp hp
        obtain ⟨j, rfl⟩ := (hmemW r).mp hr
        rw [hg _ i rfl, hg _ j rfl] at hge
        exact congrArg (fun k : Fin (S.arity f) => (⟨S.argSort f k, Xs k⟩ : Sigma α))
          (hinj' i j hge))
  -- what it does: the two families, and nothing else
  have hXsρ : ∀ i : Fin (S.arity f), ρ (S.argSort f i) (Xs i) = Xs' i := by
    intro i
    have h := hagree _ ((hmemW _).mpr ⟨i, rfl⟩)
    have h2 := hg (⟨S.argSort f i, Xs i⟩ : Sigma α) i rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
    rw [h, h2]
  have hfixΓ : ∀ p ∈ xVars Γ, ρ p.1 p.2 = p.2 := by
    intro p hp
    refine hfixρ p (fun hc => ?_) fun r hr hre => ?_
    · obtain ⟨i, rfl⟩ := (hmemW p).mp hc
      exact hfresh i hp
    · obtain ⟨i, rfl⟩ := (hmemW r).mp hr
      rw [hg _ i rfl] at hre
      exact hfresh' i (hre ▸ hp)
  have hfixV : ∀ p ∈ V, ρ p.1 p.2 = p.2 := by
    intro p hp
    refine hfixρ p (fun hc => ?_) fun r hr hre => ?_
    · obtain ⟨i, rfl⟩ := (hmemW p).mp hc
      exact hV i hp
    · obtain ⟨i, rfl⟩ := (hmemW r).mp hr
      rw [hg _ i rfl] at hre
      exact hV' i (hre ▸ hp)
  -- so the two targets correspond under it
  refine ⟨ρ, σ, hinv, hfixV, ?_⟩
  have hX : ρ τ X = X :=
    hfixΓ ⟨τ, X⟩ (hmemΓ _ (Or.inr (Or.inr (Or.inr (by
      change XItem.bound (XItem.ded X (fun j => Term.app f hf fun i => ts i j) : XItem S α ι)
        = some ⟨τ, X⟩
      rfl)))))
  have hts : ∀ i : Fin (S.arity f), Val.isubst (diag ρ.toSubst) (ts i) = ts i := by
    intro i
    refine Val.isubst_ren_eq_self fun p hp => hfixΓ p (hmemΓ _ (Or.inr (Or.inr (Or.inl ?_))))
    rw [XItem.valVars]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [Finset.mem_coe, Term.varFinset_app]
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj⟩
  have hMρ : (Term.app f hf fun i => Term.var (Xs i)).subst ρ.toSubst
      = Term.app f hf fun i => Term.var (Xs' i) := by
    rw [Term.subst_app]
    exact congrArg _ (funext fun i => by rw [Term.subst_var, Ren.toSubst_apply, hXsρ i])
  have h1 : xRen ρ Γ₁ = Γ₁ :=
    xRen_eq_self_of_fix fun p hp => hfixΓ p (hmemΓ _ (Or.inl hp))
  have h2 : xRen ρ (List.ofFn fun i => XItem.ded (ι := ι) (Xs i) (ts i))
      = List.ofFn fun i => XItem.ded (ι := ι) (Xs' i) (ts i) := by
    rw [xRen, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Function.comp_apply, XItem.ren, hXsρ i, hts i]
  have h3 : xRen ρ (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)
      = XItem.solSo X (Term.app f hf fun i => Term.var (Xs' i)) :: Γ₂ := by
    rw [xRen, List.map_cons, ← xRen,
      xRen_eq_self_of_fix fun p hp => hfixΓ p (hmemΓ _ (Or.inr (Or.inl hp)))]
    simp only [XItem.ren, hX, hMρ]
  rw [← xSubstSo_ren hinv.left, rcRen_oneSubst hinv, hX, hMρ, xRen_append, xRen_append, h1, h2,
    h3]

/-- **`Imitate` branches finitely up to renaming.** It is the first rule whose invented names are a
*family*: the datum is the **constraint** it fires at — whose position carries the variable it
resolves and the public symbol and arguments it imitates — and two steps at the same constraint
differ only in the family of fresh variables they invent. The renaming carrying one family onto the
other is `exists_renInv_of_injOn_fix` again: the map between the families is injective because each
family is (the rule's `hXsnd`), and the extension fixes everything outside the two, which both
freshness premises put outside the system.

The two readings the target needs of the renaming are `xSubstSo_ren` — it commutes with
substituting the recipes — and `rcRen_oneSubst` — it carries the one-point substitution the step
records to the one at the renamed variable. -/
theorem exists_finite_cover_imitate [Finite ι] (i₀ : ι) {V : Set (Sigma α)}
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ : XSystem S α ι, (∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (f : S.Op)
          (hf : S.resSort f = τ) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
          (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
          Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ ∧
          (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ) ∧
          (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ V) ∧
          (∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) ∧
          Δ = xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
            (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
              XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) →
        ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ := by
  classical
  refine exists_finite_cover_of_data
      (D := {q : XSystem S α ι × XItem S α ι × XSystem S α ι | Γ = q.1 ++ q.2.1 :: q.2.2})
      (finite_splits Γ)
      (P := fun Δ q => (Γ = q.1 ++ q.2.1 :: q.2.2) ∧ ∃ (τ : S.Srt) (X : α τ) (f : S.Op)
        (hf : S.resSort f = τ) (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
        (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
        q.2.1 = XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∧
        (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ) ∧
        (∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ V) ∧
        (∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) ∧
        Δ = xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (q.1 ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: q.2.2))
      (fun Δ hΔ => ?_) (fun Δ Δ' q hΔ hΔ' hP hP' => ?_)
  · obtain ⟨Γ₁, Γ₂, τ, X, f, hf, Xs, ts, hsplit, hfresh, hV, hinj, rfl⟩ := hΔ
    exact ⟨⟨Γ₁, XItem.ded X (fun j => Term.app f hf fun i => ts i j), Γ₂⟩, hsplit,
      hsplit, τ, X, f, hf, Xs, ts, rfl, hfresh, hV, hinj, rfl⟩
  obtain ⟨hsplit, τ, X, f, hf, Xs, ts, hded, hfresh, hV, hinj, rfl⟩ := hP
  obtain ⟨-, τ', X', f', hf', Xs', ts', hded', hfresh', hV', hinj', rfl⟩ := hP'
  -- the same constraint, so the same variable, symbol and arguments
  rw [hded] at hded'
  simp only [XItem.ded.injEq] at hded'
  obtain ⟨rfl, hX, hv⟩ := hded'
  obtain rfl : X = X' := eq_of_heq hX
  have hval := congrFun (eq_of_heq hv) i₀
  simp only [Term.app.injEq] at hval
  obtain rfl : f = f' := hval.1
  obtain rfl : ts = ts' := by
    funext i j
    have h := congrFun (eq_of_heq hv) j
    simp only [Term.app.injEq, heq_eq_eq, true_and] at h
    exact congrFun h i
  subst hsplit
  exact xRenEq_imitate (by rw [hded]) hfresh hV hinj hfresh' hV' hinj'

end RelateCover

section RunStar

variable [Kinds S] [DecidableEq (Sigma α)]


/-- **The runs are the reflexive-transitive closures of their steps**, which is the form the
counting frame is stated for. -/
theorem xPreStar_iff_reflTransGen {Γ Δ : XSystem S α ι} :
    XPreStar Γ Δ
      ↔ Relation.ReflTransGen (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ')) Γ Δ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.tail hstep

theorem xDiscardStar_iff_reflTransGen {Γ Δ : XSystem S α ι} :
    XDiscardStar Γ Δ ↔ Relation.ReflTransGen XDiscardStep Γ Δ := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail hstep
  · intro h
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.tail hstep

/-- **An equation read the other way round.** `Discard` replaces the rule `M ▷ t` by the equation
`N ⋈ M`, where `N` is a recipe deriving `t`; `Qadd`'s first clause counts the equations `M ⋈ N` for
the same pairs, so the item `Discard` adds is one of those read backwards. -/
def XItem.swapEqn : XItem S α ι → XItem S α ι
  | .eqn Zs M N => .eqn Zs N M
  | it => it

/-- **A `Discard` step has finitely many targets, on the nose**: it invents no variable. Its target
has the length of the system and its items are the old ones together with the equation it adds,
which is one of the finitely many `Qadd`'s first clause counts — read backwards. -/
theorem finite_xDiscardStep [Subsingleton ι] (i₀ : ι) (Γ : XSystem S α ι) :
    {Δ : XSystem S α ι | XDiscardStep Γ Δ}.Finite := by
  classical
  refine (finite_lists_of_finite (A := {it | it ∈ Γ} ∪ XItem.swapEqn '' xQaddDiscardSet Γ)
    (Γ.finite_toSet.union ((xQaddDiscardSet_finite i₀ Γ).image _)) Γ.length).subset ?_
  intro Δ hstep
  cases hstep with
  | @mk Γ₁ Γ₂ τ M N t hded hN hprec =>
    refine ⟨by simp, fun it hit => ?_⟩
    rcases List.mem_append.mp hit with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · refine Or.inr ⟨XItem.eqn [] M N, ⟨τ, M, N, t, rfl,
          List.mem_append_right _ (List.mem_cons_self ..), ?_⟩, rfl⟩
        exact hded.mono (xFactsC_mono _ _ (by
          intro jt hjt
          rcases List.mem_append.mp hjt with h' | h'
          · exact List.mem_append_left _ h'
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h')))
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ h))

/-- **So `Discard` branches finitely up to renaming**, with the quotient not needed at all. -/
theorem exists_finite_cover_xDiscardStep [Subsingleton ι] (i₀ : ι) {V : Set (Sigma α)}
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XDiscardStep Γ Δ → ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ :=
  exists_finite_cover_of_finite (XRenEq.refl V) (finite_xDiscardStep i₀ Γ)

/-- **The reservations along the opening run**, read as the counting frame asks. -/
theorem reflTransGen_resvd_of_discardStar_start {Γ Λ : XSystem S α ι}
    (hres : ∀ Δ : XSystem S α ι, XDiscardStar Γ Δ → XResvd R Z Δ) (hrun : XDiscardStar Γ Λ) :
    Relation.ReflTransGen
      (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Γ Λ := by
  induction hrun with
  | refl => exact .refl
  | @tail Δ₁ Δ₂ hrun hstep ih => exact ih.tail ⟨hstep, hres Δ₂ (hrun.tail hstep)⟩

section TailBisim

variable {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **The priority tail is a bisimulation under the equivalence**, which is what composing the
covers asks of the second relation. -/
theorem exists_prioTail_of_renEq {Θ Θ' Λ : XSystem S α ι}
    (h : XRenEq (xResvdSet R Z) Θ Θ')
    (htail : ∃ Δ : XSystem S α ι,
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ ∧
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Λ) :
    ∃ Λ' : XSystem S α ι, (∃ Δ' : XSystem S α ι,
        Relation.ReflTransGen
          (fun Γ' Δ'' : XSystem S α ι => XStep Γ' (some Δ'') ∧ XResvd R Z Δ'') Θ' Δ' ∧
        Relation.ReflTransGen
          (fun Γ' Δ'' : XSystem S α ι => XDiscardStep Γ' Δ'' ∧ XResvd R Z Δ'') Δ' Λ') ∧
      XRenEq (xResvdSet R Z) Λ Λ' := by
  obtain ⟨Δ, hpre, hdisc⟩ := htail
  obtain ⟨Δ', hpre', hΔ⟩ :=
    exists_reflTransGen_of_bisim (r := fun Γ' Δ'' : XSystem S α ι =>
      XStep Γ' (some Δ'') ∧ XResvd R Z Δ'')
      (fun x x' y hxx' hxy => by
        obtain ⟨ρ, σ, hinv, hV, rfl⟩ := hxx'
        exact ⟨xRen ρ y, ⟨xStep_ren hinv hxy.1, xResvd_ren hinv hV hxy.2⟩,
          ⟨ρ, σ, hinv, hV, rfl⟩⟩) h hpre
  obtain ⟨Λ', hdisc', hΛ⟩ :=
    exists_reflTransGen_of_bisim (r := fun Γ' Δ'' : XSystem S α ι =>
      XDiscardStep Γ' Δ'' ∧ XResvd R Z Δ'')
      (fun x x' y hxx' hxy => by
        obtain ⟨ρ, σ, hinv, hV, rfl⟩ := hxx'
        exact ⟨xRen ρ y, ⟨xDiscardStep_ren hinv hxy.1, xResvd_ren hinv hV hxy.2⟩,
          ⟨ρ, σ, hinv, hV, rfl⟩⟩) hΔ hdisc
  exact ⟨Λ', ⟨Δ', hpre', hdisc'⟩, hΛ⟩

end TailBisim

variable [Finite ι]

/-! The run covers are read along a **predicate** the steps' targets satisfy, and that is not
decoration. Without it the claim is false: a rule is free to draw its fresh variable from a
*reserved* name, and two successors that differ in which reserved name they drew are in no common
class of `XRenEq V`, so the successors of a bare `XStep` have infinitely many classes as soon as
the reserved set is infinite. What rules those successors out is §4.1's convention itself — a
system of a standard derivation keeps the reservations (`XPhaseResvd`) — so the predicate the
runs are read along is `XResvd`. -/

/-- **And a pre-resolution step branches finitely up to renaming** — the hypothesis the run cover is
stated against, discharged. Of `tab:proc_rules1`'s four rules `Fail` produces no system, `Coalesce`
and `Project` are finite **on the nose** (`finite_coalesce`, `finite_project`: neither invents a
name, and `Project`'s unifier is determined by its support) and `Imitate` is finite up to renaming
(`exists_finite_cover_imitate`), its invented family being outside the reservations because the
system it leaves **keeps** them, which is what the predicate says. -/
theorem exists_finite_cover_xStep {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1} (i₀ : ι)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XStep Γ (some Δ) → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  classical
  obtain ⟨T, hT, hcov⟩ := exists_finite_cover_union
    (exists_finite_cover_union
      (exists_finite_cover_of_finite (XRenEq.refl (xResvdSet R Z)) (finite_coalesce Γ))
      (exists_finite_cover_of_finite (XRenEq.refl (xResvdSet R Z)) (finite_project i₀ Γ)))
    (exists_finite_cover_imitate (V := xResvdSet R Z) i₀ Γ)
  refine ⟨T, hT, fun Δ hstep hres => hcov Δ ?_⟩
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    exact Or.inl (Or.inl ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, rfl, rfl⟩)
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine Or.inr ⟨Γ₁, Γ₂, τ, X, f, hf, Xs, ts, rfl, hXs, fun i hc => ?_, hXsnd, rfl⟩
    -- the invented variable is one the system it leaves has, so the reservations miss it
    have hmem : (⟨S.argSort f i, Xs i⟩ : Sigma α) ∈ xVars
        (xSubstSo (oneSubst X (Term.app f hf fun k => Term.var (Xs k)))
          (Γ₁ ++ (List.ofFn fun k => XItem.ded (Xs k) (ts k)) ++
            XItem.solSo X (Term.app f hf fun k => Term.var (Xs k)) :: Γ₂)) := by
      refine mem_xVars_of_mem_xIntro (Set.mem_biUnion
        (x := XItem.ded (ι := ι) (Xs i) (ts i)) ?_ ?_)
      · refine List.mem_map.mpr ⟨XItem.ded (Xs i) (ts i), ?_, rfl⟩
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
      · change XItem.bound (XItem.ded (ι := ι) (Xs i) (ts i)) = some ⟨S.argSort f i, Xs i⟩
        rfl
    rcases hc with ⟨q, hq⟩ | ⟨rule, hrule, hp⟩
    · exact hres.zed q (hq ▸ hmem)
    · exact hres.rules rule hrule _ hp hmem
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh
      hμimg hμvars hmgu =>
    exact Or.inl (Or.inr ⟨Γ₁, Γ₂, τ, X, _, t, M, μ, xs, rfl, hrule, hmgu i₀, hsupp,
      fun p hp => hxs p hp, hxsnd, fun p hp r hr => (hμimg p hp r hr).1, rfl⟩)

/-- **A pre-resolution run is covered by the covers of its steps**, along such a predicate. -/
theorem exists_finite_cover_xPreStar [Nonempty ι] {V : Set (Sigma α)}
    {P : XSystem S α ι → Prop}
    (hstep : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XStep Γ (some Δ) → P Δ → ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀)
    (hPren : ∀ Γ Δ : XSystem S α ι, XRenEq V Γ Δ → P Γ → P Δ) (Θ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, Relation.ReflTransGen (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ P Δ') Θ Δ →
        ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hm : ∀ x y : XSystem S α ι, XRenEq V x y → prioMeas x = prioMeas y := by
    rintro x y ⟨ρ, σ, hinv, -, rfl⟩
    exact (prioMeas_ren hinv x).symm
  have hbi : ∀ x x' y : XSystem S α ι, XRenEq V x x' → (XStep x (some y) ∧ P y) →
      ∃ y', (XStep x' (some y') ∧ P y') ∧ XRenEq V y y' := by
    rintro x x' y ⟨ρ, σ, hinv, hV, rfl⟩ ⟨hs, hP⟩
    exact ⟨xRen ρ y, ⟨xStep_ren hinv hs, hPren y (xRen ρ y) ⟨ρ, σ, hinv, hV, rfl⟩ hP⟩,
      ⟨ρ, σ, hinv, hV, rfl⟩⟩
  exact exists_finite_cover_of_measure
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
    prioMeas hm (fun _ _ h => prioMeas_lt_of_xPrioStep (.pre h.1)) (XRenEq.refl V)
    (fun _ _ _ h h' => h.trans h') hbi
    (fun Γ => by
      obtain ⟨T, hT, hcov⟩ := hstep Γ
      exact ⟨T, hT, fun Δ h => hcov Δ h.1 h.2⟩) Θ

/-- **And a `Discard` phase likewise.** -/
theorem exists_finite_cover_xDiscardStar [Nonempty ι] {V : Set (Sigma α)}
    {P : XSystem S α ι → Prop}
    (hdisc : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XDiscardStep Γ Δ → P Δ → ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀)
    (hPren : ∀ Γ Δ : XSystem S α ι, XRenEq V Γ Δ → P Γ → P Δ) (Θ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, Relation.ReflTransGen (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ P Δ') Θ Δ →
        ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  have hm : ∀ x y : XSystem S α ι, XRenEq V x y → prioMeas x = prioMeas y := by
    rintro x y ⟨ρ, σ, hinv, -, rfl⟩
    exact (prioMeas_ren hinv x).symm
  have hbi : ∀ x x' y : XSystem S α ι, XRenEq V x x' → (XDiscardStep x y ∧ P y) →
      ∃ y', (XDiscardStep x' y' ∧ P y') ∧ XRenEq V y y' := by
    rintro x x' y ⟨ρ, σ, hinv, hV, rfl⟩ ⟨hs, hP⟩
    exact ⟨xRen ρ y, ⟨xDiscardStep_ren hinv hs, hPren y (xRen ρ y) ⟨ρ, σ, hinv, hV, rfl⟩ hP⟩,
      ⟨ρ, σ, hinv, hV, rfl⟩⟩
  exact exists_finite_cover_of_measure
    (WellFounded.prod_lex wellFounded_lt (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
    prioMeas hm (fun _ _ h => prioMeas_lt_of_xPrioStep h.1.toPrioStep) (XRenEq.refl V)
    (fun _ _ _ h h' => h.trans h') hbi
    (fun Γ => by
      obtain ⟨T, hT, hcov⟩ := hdisc Γ
      exact ⟨T, hT, fun Δ h => hcov Δ h.1 h.2⟩) Θ

/-! ### The priority tail of a phase, covered

With the three pre-resolution rules' covers in hand the run covers have nothing left to assume: the
pre-resolution run's hypothesis is `exists_finite_cover_xStep`, the `Discard` run's is
`finite_xDiscardStep`, and the predicate the two are read along — the system keeps §4.1's
reservations — travels under a renaming that fixes them (`xResvd_ren`). So **the whole priority tail
of a phase** branches finitely up to renaming, which is the half of a phase's cover that does not
depend on the main rule.
-/

section TailCover

variable [Nonempty ι] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A pre-resolution run has finitely many ends up to renaming**, with nothing left to assume. -/
theorem exists_finite_cover_preStar_resvd (i₀ : ι) (Θ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ :=
  exists_finite_cover_xPreStar (fun Γ => exists_finite_cover_xStep i₀ Γ)
    (fun _ _ h hres => xResvd_renEq h hres) Θ

variable [Subsingleton ι]

/-- **And a `Discard` run likewise**, its steps being finite on the nose. -/
theorem exists_finite_cover_discardStar_resvd (i₀ : ι) (Θ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Θ Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ :=
  exists_finite_cover_xDiscardStar
    (fun Γ => by
      obtain ⟨T, hT, hcov⟩ := exists_finite_cover_xDiscardStep (V := xResvdSet R Z) i₀ Γ
      exact ⟨T, hT, fun Δ hstep _ => hcov Δ hstep⟩)
    (fun _ _ h hres => xResvd_renEq h hres) Θ

/-- **So the priority tail of a phase has finitely many ends up to renaming**: the pre-resolution
run to a pre-resolved system and then the `Discard` run, which is the order a phase runs them in.
This is a phase's cover bar its main rule. -/
theorem exists_finite_cover_prioTail_resvd (i₀ : ι) (Θ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, (∃ Δ : XSystem S α ι,
          Relation.ReflTransGen
            (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ ∧
          Relation.ReflTransGen
            (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Λ) →
        ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ := by
  refine exists_finite_cover_comp (fun _ _ _ h h' => h.trans h') (fun x x' y hxx' hxy => ?_)
    (fun Θ' => exists_finite_cover_preStar_resvd i₀ Θ')
    (fun Θ' => exists_finite_cover_discardStar_resvd i₀ Θ') Θ
  refine exists_reflTransGen_of_bisim (fun z z' w hzz' hzw => ?_) hxx' hxy
  obtain ⟨ρ, σ, hinv, hV, rfl⟩ := hzz'
  exact ⟨xRen ρ w, ⟨xDiscardStep_ren hinv hzw.1, xResvd_ren hinv hV hzw.2⟩,
    ⟨ρ, σ, hinv, hV, rfl⟩⟩

end TailCover

section MainCover

variable [Subsingleton ι] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A main rule branches finitely up to renaming**, given the two `Context` rules' covers. Of the
six, four are in: `Narrowing` and `Constrain` are finite on the nose, `Discard` is too, and
`Relate`'s one invented variable is absorbed by a transposition — and it is outside the reservations
because the system the step leaves keeps them, which is what the predicate says. -/
theorem exists_finite_cover_xMainStep (i₀ : ι) (hR : R.Finite)
    (hctx : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₁Step R Γ Δ ∨ XContext₂Step R Γ Δ) → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XMainStep R Γ Δ → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  classical
  obtain ⟨Tc, hTc, hcc⟩ := hctx Γ
  obtain ⟨T, hT, hcov⟩ := exists_finite_cover_union
    (exists_finite_cover_union
      (exists_finite_cover_union
        (exists_finite_cover_of_finite (XRenEq.refl (xResvdSet R Z)) (finite_narrowing i₀ hR Γ))
        (exists_finite_cover_of_finite (XRenEq.refl (xResvdSet R Z)) (finite_constrain i₀ Γ)))
      (exists_finite_cover_union
        (exists_finite_cover_relate (V := xResvdSet R Z) Γ)
        (exists_finite_cover_xDiscardStep (V := xResvdSet R Z) i₀ Γ)))
    (⟨Tc, hTc, fun Δ (h : (XContext₁Step R Γ Δ ∨ XContext₂Step R Γ Δ) ∧ XResvd R Z Δ) =>
      hcc Δ h.1 h.2⟩)
  refine ⟨T, hT, fun Δ hstep hres => hcov Δ ?_⟩
  cases hstep with
  | @narrowing Γ' Γ₁ e l μ xs hR' hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg
      hvfo hlfresh ht₀vars hμvars hmgu ht₀st =>
    obtain ⟨j, hj⟩ := ht₀st
    refine Or.inl (Or.inl (Or.inl ⟨Γ₁, e, l, μ, xs, hR', ?_, hnar, hmgu, hsupp, hxs, hxsnd,
      fun p hp q hq => (hμimg p hp q hq).1, rfl⟩))
    rwa [Subsingleton.elim i₀ j]
  | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact Or.inl (Or.inl (Or.inr ⟨Γ₁, Γ₂, τ, u, v, μ, xs, rfl, hmgu i₀, hsupp, hxs, hxsnd,
      fun p hp q hq => (hμimg p hp q hq).1, rfl⟩))
  | @context₁ Γ₁ Γ₂ τ₀ l r hR' d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
      hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix =>
    exact Or.inr ⟨Or.inl (XContext₁Step.mk hR' d hproper hr rcp rcp' zc Ys hrules hfresh hsame
      hzpub hzc
      hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      hmgu hμfix), hres⟩
  | @context₂ Γ₁ Γ₂ τ₀ l r hR' d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu
      hμfix =>
    exact Or.inr ⟨Or.inr (XContext₂Step.mk hR' d hproper ctx' hpub' hinst' hvars' rcp Ys hrules
      hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
      hmgu hμfix), hres⟩
  | relate X₀ hrule hX₀ =>
    refine Or.inl (Or.inr (Or.inl ⟨_, X₀, _, _, hrule, hX₀, fun hc => ?_, rfl⟩))
    rcases hc with ⟨q, hq⟩ | ⟨rule, hrule', hp⟩
    · exact hres.zed q (hq ▸ mem_xVars_relate_target X₀)
    · exact hres.rules rule hrule' _ hp (mem_xVars_relate_target X₀)
  | @discard Γ₁ Γ₂ τ M N t hded hN hprec =>
    exact Or.inl (Or.inr (Or.inr (.mk hded hN hprec)))

/-- **So a phase of a standard derivation branches finitely up to renaming**, given the two
`Context` rules' covers: the main rule's cover composed with the priority tail's. What makes the
composition legitimate is that the tail is read along `XResvd`, and a phase carries exactly that
(`XPhaseResvd.pre` and `XPhaseResvd.disc`).

With `exists_finite_cover_of_stdTermPhase` this is `prop:terminaison`'s first clause at the
procedure's own derivations, owing only the two `Context` covers. -/
theorem exists_finite_cover_stdTermPhase [Nonempty ι] (i₀ : ι) (hR : R.Finite)
    (hctx : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₁Step R Γ Δ ∨ XContext₂Step R Γ Δ) → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, XStdTermPhase R R Z i₀ Γ Λ → ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ := by
  obtain ⟨T, hT, hcov⟩ :=
    exists_finite_cover_comp (r₁ := fun Γ' Θ : XSystem S α ι =>
        XMainStep R Γ' Θ ∧ XResvd R Z Θ)
      (r₂ := fun Θ Λ : XSystem S α ι => ∃ Δ : XSystem S α ι,
        Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ ∧
        Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Λ)
      (fun _ _ _ h h' => h.trans h')
      (fun _ _ _ hxx' hxy => exists_prioTail_of_renEq hxx' hxy)
      (fun Γ' => by
        obtain ⟨T', hT', hcov'⟩ := exists_finite_cover_xMainStep i₀ hR hctx Γ'
        exact ⟨T', hT', fun Δ h => hcov' Δ h.1 h.2⟩)
      (fun Θ => exists_finite_cover_prioTail_resvd i₀ Θ) Γ
  refine ⟨T, hT, fun Λ hph => hcov Λ ?_⟩
  obtain ⟨Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩ := hph
  exact ⟨Θ, ⟨hstep, hconv.start⟩, Λ₁,
    hconv.pre,
    hconv.disc⟩

end MainCover

/-! ### The two `Context` rules' covers

A `Context` step is read off more data than any other rule, and all of it is finite: the **split**
at which the block goes (`finite_splits₂`), the **rewrite rule** (`ℛ` is finite), a
**decomposition** of its left-hand side (`decomp_univ_finite`, which the thesis asserts in passing),
the second **context** at `Context-2` (`ctxsOver_finite`), the **items** it reuses at the holes —
one of the system's own rules per hole — and the list `xs`, the unifier being determined by it
(`Mgu.eq_of_suppIn`). What is left over is the family `Ys` of fresh variables the block binds, and
that is absorbed by a renaming exactly as at `Imitate`.
-/

section ContextCover

variable {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **The data a `Context` step reads off its rewrite rule**: the left-hand side, a decomposition of
it and a context over the right-hand side. A sigma, because a decomposition's *type* depends on the
term it decomposes. -/
def CtxData : Type := Σ τ₀ : S.Srt, Σ l : Term S α τ₀, Decomp l × Term S (Hole S α) τ₀

/-- **And there are finitely many of them**, over a finite rule set. -/
theorem finite_ctxData (hR : R.Finite) :
    {q : CtxData (S := S) (α := α) | ∃ r : Term S α q.1, (⟨q.1, q.2.1, r⟩ : Rule S α) ∈ R ∧
      q.2.2.2 ∈ ctxsOver r}.Finite := by
  refine (hR.biUnion fun rule _ =>
    ((decomp_univ_finite (Rule.lhs rule)).prod (ctxsOver_finite (Rule.rhs rule))).image
      (fun p => (⟨rule.1, Rule.lhs rule, p⟩ : CtxData (S := S) (α := α)))).subset ?_
  rintro ⟨τ₀, l, d, ctx'⟩ ⟨r, hmem, hctx⟩
  exact Set.mem_biUnion hmem ⟨(d, ctx'), ⟨Set.mem_univ d, hctx⟩, rfl⟩

/-- **`Context-2` branches finitely up to renaming.** The datum is everything but the family of
fresh variables the block binds: the split the block goes at, the rule with its decomposition and
its second context, the items the step reuses at the holes — related to the holes pointwise, which
is what makes a *list* of them a datum — and the list `xs`, which with `Mgu.eq_of_suppIn` pins the
unifier. Two steps at the same datum then differ only in that family, and the renaming carrying one
onto the other is `exists_renInv_of_injOn_fix`, exactly as at `Imitate`; the block follows it by
`block₂_ren_of_fix` and the unifier is untouched by `rcRen_eq_self_of_fix`. -/
theorem exists_finite_cover_context₂ (i₀ : ι) (hR : R.Finite) (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XContext₂Step R Γ Δ → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  classical
  suffices h : ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₂Step R Γ Δ ∧ XResvd R Z Δ) →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ by
    obtain ⟨T, hT, hcov⟩ := h
    exact ⟨T, hT, fun Δ h₁ h₂ => hcov Δ ⟨h₁, h₂⟩⟩
  refine exists_finite_cover_of_data
    (D := {q : (XSystem S α ι × XSystem S α ι) × CtxData (S := S) (α := α) ×
        List (XItem S α ι) × List (Sigma α) |
      (Γ = q.1.1 ++ q.1.2) ∧
      (∃ r : Term S α q.2.1.1, (⟨q.2.1.1, q.2.1.2.1, r⟩ : Rule S α) ∈ R ∧
        q.2.1.2.2.2 ∈ ctxsOver r) ∧
      (q.2.2.1.length ≤ (q.2.1.2.2.1).ls.length ∧ ∀ it ∈ q.2.2.1, it ∈ Γ) ∧
      (q.2.2.2.Nodup ∧ ∀ p ∈ q.2.2.2, p ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)))})
    ?_
    (P := fun Δ q => ∃ (Ys : (q' : Sigma (Hole S α)) → α q'.1) (rcp : Subst S (Hole S α) α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (μ : Subst S α α),
      Γ = q.1.1 ++ q.1.2 ∧
      List.Forall₂ (fun q' it => it = XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2))
        (q.2.1.2.2.1).ls q.2.2.1 ∧
      (∀ q' ∈ (q.2.1.2.2.1).ls, ∀ p ∈ (rcp q'.1 q'.2).varFinset, p ∈ xVars Γ) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs, rcp q'.1 q'.2 = Term.var (Ys q')) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xVars Γ) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ q.2.2.2) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs, ∀ q'' ∈ (q.2.1.2.2.1).pars,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ (↑(q''.2).varFinset : Set (Sigma α))) ∧
      (∀ q' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs,
        ∀ q'' ∈ (q.2.1.2.2.1).ys ++ (q.2.1.2.2.1).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) = ⟨q''.1, Ys q''⟩ → q' = q'') ∧
      (∀ q' ∈ (q.2.1.2.2.1).pars, ∀ p ∈ (q'.2).varFinset, p ∉ xVars Γ) ∧
      (∀ q' : Sigma (Hole S α), HoleIn q' (q.2.1.2.2.2) → q' ∈ (q.2.1.2.2.1).pars) ∧
      Mgu μ ((q.2.1.2.2.1).ls.map fun q' => (⟨q'.1, tv q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) ∧
      (∀ p : Sigma α, p ∉ q.2.2.2 → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ q.2.2.2, ∀ w ∈ (μ p.1 p.2).varFinset, w ∉ q.2.2.2) ∧
      (∀ p ∈ q.2.2.2, p ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))) ∧
      (∀ p ∈ q.2.2.2, ∀ w ∈ (μ p.1 p.2).varFinset, w ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))) ∧
      Δ = xSubstFo μ (q.1.1 ++ (q.2.1.2.2.1).block₂ Ys rcp (q.2.1.2.2.2) ++ q.1.2) ++
        xRecordsFo q.2.2.2 μ)
    ?_ ?_
  · -- the datum set is finite
    have hvarsfin : (xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))).Finite :=
      (xVars_finite Γ).union (hR.biUnion fun rule _ =>
        (Rule.lhs rule).varFinset.finite_toSet.union (Rule.rhs rule).varFinset.finite_toSet)
    refine ((finite_ctxData hR).biUnion fun c _ =>
      (((finite_splits₂ Γ).prod ((finite_lists_of_finite Γ.finite_toSet
          (c.2.2.1).ls.length).prod (finite_nodup_lists hvarsfin))).image
        (fun p => (p.1, c, p.2.1, p.2.2)))).subset ?_
    rintro q ⟨hsplit, hc, ⟨hlen, hitems⟩, hxsnd, hxs⟩
    exact Set.mem_biUnion hc ⟨(q.1, q.2.2.1, q.2.2.2),
      ⟨hsplit, ⟨hlen, hitems⟩, hxsnd, hxs⟩, rfl⟩
  · -- every successor arises at such a datum
    rintro Δ ⟨hstep, hres⟩
    cases hstep with
    | @mk Γ₁ Γ₂ τ₀ l r hR' d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
        hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars
        hmgu hμfix =>
      -- the invented variables are the target's own, so the reservations miss them
      have hYsΔ : ∀ q' ∈ d.ys ++ d.zs, (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z := by
        intro q' hq' hc
        have hmem : (⟨q'.1, Ys q'⟩ : Sigma α) ∈ xVars
            (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
          refine mem_xVars_of_mem_xIntro ?_
          rcases List.mem_append.mp hq' with hq'' | hq''
          · refine Set.mem_biUnion
              (x := XItem.substFo μ (XItem.ded (ι := ι) (Ys q') (fun _ => q'.2))) ?_ rfl
            refine List.mem_append_left _ (List.mem_map.mpr
              ⟨XItem.ded (Ys q') (fun _ => q'.2), ?_, rfl⟩)
            refine List.mem_append_left _ (List.mem_append_right _
              (List.mem_append_left _ (List.mem_append_left _ ?_)))
            exact List.mem_map.mpr ⟨q', hq'', rfl⟩
          · refine Set.mem_biUnion
              (x := XItem.substFo μ (XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
                (ctx'.subst rcp))) ?_ ?_
            · refine List.mem_append_left _ (List.mem_map.mpr
                ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp), ?_, rfl⟩)
              refine List.mem_append_left _ (List.mem_append_right _
                (List.mem_append_right _ ?_))
              exact List.mem_cons_self ..
            · exact List.mem_map.mpr ⟨q', hq'', rfl⟩
        rcases hc with ⟨qz, hqz⟩ | ⟨rule, hrule, hp⟩
        · exact hres.zed qz (hqz ▸ hmem)
        · exact hres.rules rule hrule _ hp hmem
      -- a variable of one of the two terms the step unifies is the system's or the rule's
      have hloc : ∀ p : Sigma α, (∃ q' ∈ d.ls,
          p ∈ Val.vars (tv q'.1 q'.2) ∪ (↑(q'.2).varFinset : Set (Sigma α))) →
          p ∈ xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
            (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)) := by
        rintro p ⟨q', hq', h | h⟩
        · exact Or.inl (mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules q' hq') h))
        · refine Or.inr (Set.mem_biUnion hR' (Or.inl ?_))
          exact d.varFinset_subset_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq')) h
      -- the items the step reuses at the holes are the system's own
      have hitemsΓ : ∀ it ∈ d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)),
          it ∈ Γ₁ ++ Γ₂ := by
        intro it hit
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hit
        exact hrules q' hq'
      -- and so are the recipes it reuses, variables and all
      have hrcpΓ : ∀ q' ∈ d.ls, ∀ p ∈ (rcp q'.1 q'.2).varFinset, p ∈ xVars (Γ₁ ++ Γ₂) := by
        intro q' hq' p hp
        refine Or.inl (Or.inr (Set.mem_biUnion (hrules q' hq') ?_))
        change p ∈ (↑(rcp q'.1 q'.2).varFinset : Set (Sigma α))
        exact Finset.mem_coe.mpr hp
      exact ⟨((Γ₁, Γ₂), ⟨τ₀, l, (d, ctx')⟩,
          d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)), xs),
        ⟨rfl, ⟨r, hR', hinst'⟩, ⟨by simp, hitemsΓ⟩, hxsnd, fun p hp => hloc p (hxs p hp)⟩,
        Ys, rcp, tv, μ, rfl, forall₂_map_self _ _, hrcpΓ, hfresh,
        (fun q' hq' hc => hYnew q' hq' (Or.inl (Or.inl hc))), hYsΔ,
        (fun q' hq' hc => hYnew q' hq' (Or.inl (Or.inr hc))),
        (fun q' hq' q'' hq'' hc => hYnew q' hq' (Or.inr (Set.mem_biUnion hq'' hc))),
        hYinj, hqfresh, hvars', hmgu i₀, hsupp, (fun p hp w hw => (hμimg p hp w hw).1),
        (fun p hp => hloc p (hxs p hp)), (fun p hp w hw => hloc w (hμvars p hp w hw)), rfl⟩
  · -- and two successors at the same datum are renamings of each other
    rintro Δ Δ' ⟨⟨Γ₁, Γ₂⟩, ⟨τ₀, l, d, ctx'⟩, items, xs⟩ - -
      ⟨Ys, rcp, tv, μ, rfl, hitems, hrcpΓ, hfresh, hYΓ, hYV, hYxs, hYpars, hYinj, -,
        hvars', hmgu, hsupp, hμimg, hxsV, hμV, rfl⟩
      ⟨Ys', rcp', tv', μ', -, hitems', -, hfresh', hYΓ', hYV', hYxs', hYpars', hYinj', -, -,
        hmgu', hsupp', -, -, -, rfl⟩
    dsimp only
    -- the items the two steps reuse pin their recipes and their values at the holes
    have hrcpls : ∀ q' ∈ d.ls, rcp q'.1 q'.2 = rcp' q'.1 q'.2 ∧
        tv q'.1 q'.2 = tv' q'.1 q'.2 := by
      intro q' hq'
      have h := eq_of_forall₂_eq hitems hitems' q' hq'
      simp only [XItem.know.injEq, heq_eq_eq, true_and] at h
      exact h
    -- so the two steps unify the same problem, and their unifiers coincide
    have hmgu'' : Mgu μ' (d.ls.map fun q' => (⟨q'.1, tv q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) := by
      rw [List.map_congr_left fun q' hq' => by rw [(hrcpls q' hq').2]]
      exact hmgu'
    obtain rfl : μ = μ' :=
      funext fun υ => funext fun x => hmgu.eq_of_suppIn hmgu'' hsupp hsupp' hμimg ⟨υ, x⟩
    -- the renaming carrying one family of fresh variables onto the other
    have hmemW : ∀ p : Sigma α,
        p ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset ↔
          ∃ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α) := by
      intro p
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨q', hq', rfl⟩
        exact ⟨q', hq', rfl⟩
      · rintro ⟨q', hq', rfl⟩
        exact ⟨q', hq', rfl⟩
    have hex : ∀ p : Sigma α, ∃ y : α p.1,
        ∀ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α) →
          (⟨p.1, y⟩ : Sigma α) = ⟨q'.1, Ys' q'⟩ := by
      intro p
      by_cases hp : ∃ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α)
      · obtain ⟨q', hq', rfl⟩ := hp
        refine ⟨Ys' q', fun q'' hq'' hq => ?_⟩
        obtain rfl : q' = q'' := hYinj q' hq' q'' hq'' hq
        rfl
      · exact ⟨p.2, fun q' hq' hq => absurd ⟨q', hq', hq⟩ hp⟩
    choose g hg using hex
    have hinjW : ∀ p ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset,
        ∀ w ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset,
        p.1 = w.1 → (⟨p.1, g p⟩ : Sigma α) = ⟨w.1, g w⟩ → p = w := by
      intro p hp w hw _ hgw
      obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hp
      obtain ⟨q'', hq'', rfl⟩ := (hmemW w).mp hw
      rw [hg _ q' hq' rfl, hg _ q'' hq'' rfl] at hgw
      exact congrArg (fun k : Sigma (Hole S α) => (⟨k.1, Ys k⟩ : Sigma α))
        (hYinj' q' hq' q'' hq'' hgw)
    obtain ⟨ρ, σ, hinv, hagree, hfixρ⟩ := exists_renInv_of_injOn_fix _ g hinjW
    -- what it does: the two families, and nothing else
    have hYsρ : ∀ q' ∈ d.ys ++ d.zs, ρ q'.1 (Ys q') = Ys' q' := by
      intro q' hq'
      have h := hagree _ ((hmemW _).mpr ⟨q', hq', rfl⟩)
      have h2 := hg (⟨q'.1, Ys q'⟩ : Sigma α) q' hq' rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      rw [h, h2]
    have hfixΓ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYΓ q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYΓ' q' hq' (hwe ▸ hp)
    have hfixV : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYV q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYV' q' hq' (hwe ▸ hp)
    have hfixxs : ∀ p ∈ xs, ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYxs q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYxs' q' hq' (hwe ▸ hp)
    have hfixpars : ∀ q' ∈ d.pars, ∀ p ∈ (q'.2).varFinset, ρ p.1 p.2 = p.2 := by
      intro q₀ hq₀ p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYpars q' hq' q₀ hq₀ (Finset.mem_coe.mpr hp)
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYpars' q' hq' q₀ hq₀ (Finset.mem_coe.mpr (hwe ▸ hp))
    -- the unifier is untouched: its support and its images are the system's or the rule's
    have hfixVμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)),
        ρ p.1 p.2 = p.2 := by
      rintro p (hp | hp)
      · exact hfixΓ p hp
      · obtain ⟨rule, hrule, hp'⟩ := Set.mem_iUnion₂.mp hp
        refine hfixV p (Or.inr ⟨rule, hrule, ?_⟩)
        rcases hp' with h | h
        · exact Finset.mem_union_left _ (Finset.mem_coe.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_coe.mp h)
    have hrc : rcRen ρ σ μ = μ := by
      refine rcRen_eq_self_of_fix hinv (V := xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)))
        (fun p hp => ?_) (fun p hp w hw => ?_) hfixVμ
      · by_cases hxp : p ∈ xs
        · exact hxsV p hxp
        · exact absurd (hsupp p hxp) hp
      · by_cases hxp : p ∈ xs
        · exact hμV p hxp w hw
        · rw [hsupp p hxp, Term.varFinset_var, Finset.mem_singleton] at hw
          subst hw
          exact hp
    -- so the two targets correspond under it
    refine ⟨ρ, σ, hinv, hfixV, ?_⟩
    have h1 : xRen ρ Γ₁ = Γ₁ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_left _ hit) hp)
    have h2 : xRen ρ Γ₂ = Γ₂ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_right _ hit) hp)
    have hblock : xRen ρ (d.block₂ (ι := ι) Ys rcp ctx') = d.block₂ Ys' rcp' ctx' := by
      refine block₂_ren_of_fix d ctx' hvars' hYsρ hfixpars fun q₀ hq₀ => ?_
      have hcase : q₀ ∈ d.ls ∨ q₀ ∈ d.ys ++ d.zs := by
        simp only [Decomp.pars, List.mem_append] at hq₀
        rcases hq₀ with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (List.mem_append_left _ h)
        · exact Or.inr (List.mem_append_right _ h)
      rcases hcase with hq | hq
      · rw [(hrcpls q₀ hq).1]
        exact Term.subst_ren_eq_self fun p hp =>
          hfixΓ p (hrcpΓ q₀ hq p ((hrcpls q₀ hq).1 ▸ hp))
      · rw [hfresh q₀ hq, hfresh' q₀ hq, Term.subst_var, Ren.toSubst_apply, hYsρ q₀ hq]
    have hxsρ : (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = xs := by
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
      rw [hfixxs p hp]
      rfl
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hrc, xRen_append,
      xRen_append, h1, h2, hblock, hxsρ]

/-- **The data a `Context-1` step reads off its rewrite rule**: the rule itself — both sides, since
the right-hand side is what the rule the step *adds* derives — and a decomposition of its left-hand
side. -/
def Ctx₁Data : Type := Σ τ₀ : S.Srt, Σ l : Term S α τ₀, Term S α τ₀ × Decomp l

/-- **And there are finitely many of them**, over a finite rule set. -/
theorem finite_ctx₁Data (hR : R.Finite) :
    {q : Ctx₁Data (S := S) (α := α) |
      (⟨q.1, q.2.1, q.2.2.1⟩ : Rule S α) ∈ R}.Finite := by
  refine (hR.biUnion fun rule _ => (decomp_univ_finite (Rule.lhs rule)).image
    (fun d => (⟨rule.1, Rule.lhs rule, (Rule.rhs rule, d)⟩ :
      Ctx₁Data (S := S) (α := α)))).subset ?_
  rintro ⟨τ₀, l, r, d⟩ hmem
  exact Set.mem_biUnion hmem ⟨d, Set.mem_univ d, rfl⟩

/-- **`Context-1` branches finitely up to renaming.** The datum is the same as `Context-2`'s with
the rule's right-hand side in place of the second context, and the argument is the same, with one
addition: the second recipe `M'` is pinned too, being the offered one away from the `z_j` and the
*fixed* constant `c_τ` at them — which is exactly why the thesis fixes that constant once and for
all, a rule free to choose a closed public recipe each time having infinitely many targets even up
to renaming. -/
theorem exists_finite_cover_context₁ (i₀ : ι) (hR : R.Finite) (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XContext₁Step R Γ Δ → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  classical
  suffices h : ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₁Step R Γ Δ ∧ XResvd R Z Δ) →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ by
    obtain ⟨T, hT, hcov⟩ := h
    exact ⟨T, hT, fun Δ h₁ h₂ => hcov Δ ⟨h₁, h₂⟩⟩
  refine exists_finite_cover_of_data
    (D := {q : (XSystem S α ι × XSystem S α ι) × Ctx₁Data (S := S) (α := α) ×
        List (XItem S α ι) × List (Sigma α) |
      (Γ = q.1.1 ++ q.1.2) ∧
      ((⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2.1⟩ : Rule S α) ∈ R) ∧
      (q.2.2.1.length ≤ (q.2.1.2.2.2).ls.length ∧ ∀ it ∈ q.2.2.1, it ∈ Γ) ∧
      (q.2.2.2.Nodup ∧ ∀ p ∈ q.2.2.2, p ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)))})
    ?_
    (P := fun Δ q => ∃ (Ys : (q' : Sigma (Hole S α)) → α q'.1)
      (rcp rcp' : Subst S (Hole S α) α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (μ : Subst S α α),
      Γ = q.1.1 ++ q.1.2 ∧
      ((⟨q.2.1.1, q.2.1.2.1, q.2.1.2.2.1⟩ : Rule S α) ∈ R) ∧
      List.Forall₂ (fun q' it => it = XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2))
        (q.2.1.2.2.2).ls q.2.2.1 ∧
      (∀ q' ∈ (q.2.1.2.2.2).ls, ∀ p ∈ (rcp q'.1 q'.2).varFinset, p ∈ xVars Γ) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs, rcp q'.1 q'.2 = Term.var (Ys q')) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ls ++ (q.2.1.2.2.2).ys, rcp' q'.1 q'.2 = rcp q'.1 q'.2) ∧
      (∀ q' ∈ (q.2.1.2.2.2).zs, rcp' q'.1 q'.2 = cstTerm S α q'.1) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xVars Γ) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ q.2.2.2) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs, ∀ q'' ∈ (q.2.1.2.2.2).pars,
        (⟨q'.1, Ys q'⟩ : Sigma α) ∉ (↑(q''.2).varFinset : Set (Sigma α))) ∧
      (∀ q' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs,
        ∀ q'' ∈ (q.2.1.2.2.2).ys ++ (q.2.1.2.2.2).zs,
        (⟨q'.1, Ys q'⟩ : Sigma α) = ⟨q''.1, Ys q''⟩ → q' = q'') ∧
      Mgu μ ((q.2.1.2.2.2).ls.map fun q' => (⟨q'.1, tv q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) ∧
      (∀ p : Sigma α, p ∉ q.2.2.2 → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ q.2.2.2, ∀ w ∈ (μ p.1 p.2).varFinset, w ∉ q.2.2.2) ∧
      (∀ p ∈ q.2.2.2, p ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))) ∧
      (∀ p ∈ q.2.2.2, ∀ w ∈ (μ p.1 p.2).varFinset, w ∈ xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))) ∧
      Δ = xSubstFo μ (q.1.1 ++ (q.2.1.2.2.2).block₁ Ys rcp rcp' (q.2.1.2.2.1) ++ q.1.2) ++
        xRecordsFo q.2.2.2 μ)
    ?_ ?_
  · -- the datum set is finite
    have hvarsfin : (xVars Γ ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α))).Finite :=
      (xVars_finite Γ).union (hR.biUnion fun rule _ =>
        (Rule.lhs rule).varFinset.finite_toSet.union (Rule.rhs rule).varFinset.finite_toSet)
    refine ((finite_ctx₁Data hR).biUnion fun c _ =>
      (((finite_splits₂ Γ).prod ((finite_lists_of_finite Γ.finite_toSet
          (c.2.2.2).ls.length).prod (finite_nodup_lists hvarsfin))).image
        (fun p => (p.1, c, p.2.1, p.2.2)))).subset ?_
    rintro q ⟨hsplit, hc, ⟨hlen, hitems⟩, hxsnd, hxs⟩
    exact Set.mem_biUnion hc ⟨(q.1, q.2.2.1, q.2.2.2),
      ⟨hsplit, ⟨hlen, hitems⟩, hxsnd, hxs⟩, rfl⟩
  · -- every successor arises at such a datum
    rintro Δ ⟨hstep, hres⟩
    cases hstep with
    | @mk Γ₁ Γ₂ τ₀ l r hR' d hproper hrsub rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
        hzfix μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
        hqfresh hμvars hmgu hμfix =>
      -- the invented variables are the target's own, so the reservations miss them
      have hYsΔ : ∀ q' ∈ d.ys ++ d.zs, (⟨q'.1, Ys q'⟩ : Sigma α) ∉ xResvdSet R Z := by
        intro q' hq' hc
        have hmem : (⟨q'.1, Ys q'⟩ : Sigma α) ∈ xVars
            (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
          refine mem_xVars_of_mem_xIntro ?_
          rcases List.mem_append.mp hq' with hq'' | hq''
          · refine Set.mem_biUnion
              (x := XItem.substFo μ (XItem.ded (ι := ι) (Ys q') (fun _ => q'.2))) ?_ rfl
            refine List.mem_append_left _ (List.mem_map.mpr
              ⟨XItem.ded (Ys q') (fun _ => q'.2), ?_, rfl⟩)
            refine List.mem_append_left _ (List.mem_append_right _
              (List.mem_append_left _ (List.mem_append_left _ ?_)))
            exact List.mem_map.mpr ⟨q', hq'', rfl⟩
          · refine Set.mem_biUnion
              (x := XItem.substFo μ (XItem.eqn (ι := ι) (d.binders Ys) (d.ctx.subst rcp)
                (d.ctx.subst rcp'))) ?_ ?_
            · refine List.mem_append_left _ (List.mem_map.mpr
                ⟨XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp'), ?_, rfl⟩)
              refine List.mem_append_left _ (List.mem_append_right _
                (List.mem_append_right _ ?_))
              exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            · exact List.mem_map.mpr ⟨q', hq'', rfl⟩
        rcases hc with ⟨qz, hqz⟩ | ⟨rule, hrule, hp⟩
        · exact hres.zed qz (hqz ▸ hmem)
        · exact hres.rules rule hrule _ hp hmem
      -- a variable of one of the two terms the step unifies is the system's or the rule's
      have hloc : ∀ p : Sigma α, (∃ q' ∈ d.ls,
          p ∈ Val.vars (tv q'.1 q'.2) ∪ (↑(q'.2).varFinset : Set (Sigma α))) →
          p ∈ xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
            (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)) := by
        rintro p ⟨q', hq', h | h⟩
        · exact Or.inl (mem_xVars_of_mem_xValVars (Set.mem_biUnion (hrules q' hq') h))
        · refine Or.inr (Set.mem_biUnion hR' (Or.inl ?_))
          exact d.varFinset_subset_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq')) h
      -- the items the step reuses at the holes are the system's own
      have hitemsΓ : ∀ it ∈ d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)),
          it ∈ Γ₁ ++ Γ₂ := by
        intro it hit
        obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hit
        exact hrules q' hq'
      -- and so are the recipes it reuses, variables and all
      have hrcpΓ : ∀ q' ∈ d.ls, ∀ p ∈ (rcp q'.1 q'.2).varFinset, p ∈ xVars (Γ₁ ++ Γ₂) := by
        intro q' hq' p hp
        refine Or.inl (Or.inr (Set.mem_biUnion (hrules q' hq') ?_))
        change p ∈ (↑(rcp q'.1 q'.2).varFinset : Set (Sigma α))
        exact Finset.mem_coe.mpr hp
      exact ⟨((Γ₁, Γ₂), ⟨τ₀, l, (r, d)⟩,
          d.ls.map (fun q' => XItem.know (rcp q'.1 q'.2) (tv q'.1 q'.2)), xs),
        ⟨rfl, hR', ⟨by simp, hitemsΓ⟩, hxsnd, fun p hp => hloc p (hxs p hp)⟩,
        Ys, rcp, rcp', tv, μ, rfl, hR', forall₂_map_self _ _, hrcpΓ, hfresh, hsame,
        (fun q' hq' => (hzpub q' hq').2),
        (fun q' hq' hc => hYnew q' hq' (Or.inl (Or.inl hc))), hYsΔ,
        (fun q' hq' hc => hYnew q' hq' (Or.inl (Or.inr hc))),
        (fun q' hq' q'' hq'' hc => hYnew q' hq' (Or.inr (Set.mem_biUnion hq'' hc))),
        hYinj, hmgu i₀, hsupp, (fun p hp w hw => (hμimg p hp w hw).1),
        (fun p hp => hloc p (hxs p hp)), (fun p hp w hw => hloc w (hμvars p hp w hw)), rfl⟩
  · -- and two successors at the same datum are renamings of each other
    rintro Δ Δ' ⟨⟨Γ₁, Γ₂⟩, ⟨τ₀, l, r, d⟩, items, xs⟩ - -
      ⟨Ys, rcp, rcpb, tv, μ, rfl, hRmem, hitems, hrcpΓ, hfresh, hsame, hzcst, hYΓ, hYV, hYxs,
        hYpars, hYinj, hmgu, hsupp, hμimg, hxsV, hμV, rfl⟩
      ⟨Ys', rcpa, rcpb', tv', μ', -, -, hitems', -, hfresh', hsame', hzcst', hYΓ', hYV', hYxs',
        hYpars', hYinj', hmgu', hsupp', -, -, -, rfl⟩
    dsimp only
    -- the items the two steps reuse pin their recipes and their values at the holes
    have hrcpls : ∀ q' ∈ d.ls, rcp q'.1 q'.2 = rcpa q'.1 q'.2 ∧
        tv q'.1 q'.2 = tv' q'.1 q'.2 := by
      intro q' hq'
      have h := eq_of_forall₂_eq hitems hitems' q' hq'
      simp only [XItem.know.injEq, heq_eq_eq, true_and] at h
      exact h
    -- so the two steps unify the same problem, and their unifiers coincide
    have hmgu'' : Mgu μ' (d.ls.map fun q' => (⟨q'.1, tv q'.1 q'.2 i₀, q'.2⟩ : Rule S α)) := by
      rw [List.map_congr_left fun q' hq' => by rw [(hrcpls q' hq').2]]
      exact hmgu'
    obtain rfl : μ = μ' :=
      funext fun υ => funext fun x => hmgu.eq_of_suppIn hmgu'' hsupp hsupp' hμimg ⟨υ, x⟩
    -- the renaming carrying one family of fresh variables onto the other
    have hmemW : ∀ p : Sigma α,
        p ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset ↔
          ∃ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α) := by
      intro p
      rw [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨q', hq', rfl⟩
        exact ⟨q', hq', rfl⟩
      · rintro ⟨q', hq', rfl⟩
        exact ⟨q', hq', rfl⟩
    have hex : ∀ p : Sigma α, ∃ y : α p.1,
        ∀ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α) →
          (⟨p.1, y⟩ : Sigma α) = ⟨q'.1, Ys' q'⟩ := by
      intro p
      by_cases hp : ∃ q' ∈ d.ys ++ d.zs, p = (⟨q'.1, Ys q'⟩ : Sigma α)
      · obtain ⟨q', hq', rfl⟩ := hp
        refine ⟨Ys' q', fun q'' hq'' hq => ?_⟩
        obtain rfl : q' = q'' := hYinj q' hq' q'' hq'' hq
        rfl
      · exact ⟨p.2, fun q' hq' hq => absurd ⟨q', hq', hq⟩ hp⟩
    choose g hg using hex
    have hinjW : ∀ p ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset,
        ∀ w ∈ ((d.ys ++ d.zs).map fun q' => (⟨q'.1, Ys q'⟩ : Sigma α)).toFinset,
        p.1 = w.1 → (⟨p.1, g p⟩ : Sigma α) = ⟨w.1, g w⟩ → p = w := by
      intro p hp w hw _ hgw
      obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hp
      obtain ⟨q'', hq'', rfl⟩ := (hmemW w).mp hw
      rw [hg _ q' hq' rfl, hg _ q'' hq'' rfl] at hgw
      exact congrArg (fun k : Sigma (Hole S α) => (⟨k.1, Ys k⟩ : Sigma α))
        (hYinj' q' hq' q'' hq'' hgw)
    obtain ⟨ρ, σ, hinv, hagree, hfixρ⟩ := exists_renInv_of_injOn_fix _ g hinjW
    -- what it does: the two families, and nothing else
    have hYsρ : ∀ q' ∈ d.ys ++ d.zs, ρ q'.1 (Ys q') = Ys' q' := by
      intro q' hq'
      have h := hagree _ ((hmemW _).mpr ⟨q', hq', rfl⟩)
      have h2 := hg (⟨q'.1, Ys q'⟩ : Sigma α) q' hq' rfl
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h2
      rw [h, h2]
    have hfixΓ : ∀ p ∈ xVars (Γ₁ ++ Γ₂), ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYΓ q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYΓ' q' hq' (hwe ▸ hp)
    have hfixV : ∀ p ∈ xResvdSet R Z, ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYV q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYV' q' hq' (hwe ▸ hp)
    have hfixxs : ∀ p ∈ xs, ρ p.1 p.2 = p.2 := by
      intro p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYxs q' hq' hp
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYxs' q' hq' (hwe ▸ hp)
    have hfixpars : ∀ q' ∈ d.pars, ∀ p ∈ (q'.2).varFinset, ρ p.1 p.2 = p.2 := by
      intro q₀ hq₀ p hp
      refine hfixρ p (fun hc => ?_) fun w hw hwe => ?_
      · obtain ⟨q', hq', rfl⟩ := (hmemW p).mp hc
        exact hYpars q' hq' q₀ hq₀ (Finset.mem_coe.mpr hp)
      · obtain ⟨q', hq', rfl⟩ := (hmemW w).mp hw
        rw [hg _ q' hq' rfl] at hwe
        exact hYpars' q' hq' q₀ hq₀ (Finset.mem_coe.mpr (hwe ▸ hp))
    -- the rule's own variables are reserved, so the right-hand side is fixed too
    have hrvars : ∀ p ∈ r.varFinset, ρ p.1 p.2 = p.2 := fun p hp =>
      hfixV p (Or.inr ⟨⟨τ₀, l, r⟩, hRmem, Finset.mem_union_right _ hp⟩)
    -- the unifier is untouched: its support and its images are the system's or the rule's
    have hfixVμ : ∀ p ∈ xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)),
        ρ p.1 p.2 = p.2 := by
      rintro p (hp | hp)
      · exact hfixΓ p hp
      · obtain ⟨rule, hrule, hp'⟩ := Set.mem_iUnion₂.mp hp
        refine hfixV p (Or.inr ⟨rule, hrule, ?_⟩)
        rcases hp' with h | h
        · exact Finset.mem_union_left _ (Finset.mem_coe.mp h)
        · exact Finset.mem_union_right _ (Finset.mem_coe.mp h)
    have hrc : rcRen ρ σ μ = μ := by
      refine rcRen_eq_self_of_fix hinv (V := xVars (Γ₁ ++ Γ₂) ∪ ⋃ rule ∈ R,
        (↑(Rule.lhs rule).varFinset ∪ ↑(Rule.rhs rule).varFinset : Set (Sigma α)))
        (fun p hp => ?_) (fun p hp w hw => ?_) hfixVμ
      · by_cases hxp : p ∈ xs
        · exact hxsV p hxp
        · exact absurd (hsupp p hxp) hp
      · by_cases hxp : p ∈ xs
        · exact hμV p hxp w hw
        · rw [hsupp p hxp, Term.varFinset_var, Finset.mem_singleton] at hw
          subst hw
          exact hp
    -- so the two targets correspond under it
    refine ⟨ρ, σ, hinv, hfixV, ?_⟩
    have h1 : xRen ρ Γ₁ = Γ₁ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_left _ hit) hp)
    have h2 : xRen ρ Γ₂ = Γ₂ :=
      xRen_eq_self_of_fix fun p hp =>
        hfixΓ p (xVars_mono (fun it hit => List.mem_append_right _ hit) hp)
    have hcase : ∀ q₀ ∈ d.pars, q₀ ∈ d.ls ∨ q₀ ∈ d.ys ++ d.zs := by
      intro q₀ hq₀
      simp only [Decomp.pars, List.mem_append] at hq₀
      rcases hq₀ with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
      · exact Or.inr (List.mem_append_right _ h)
    have hrcp₁ : ∀ q₀ ∈ d.pars, (rcp q₀.1 q₀.2).subst ρ.toSubst = rcpa q₀.1 q₀.2 := by
      intro q₀ hq₀
      rcases hcase q₀ hq₀ with hq | hq
      · rw [(hrcpls q₀ hq).1]
        exact Term.subst_ren_eq_self fun p hp =>
          hfixΓ p (hrcpΓ q₀ hq p ((hrcpls q₀ hq).1 ▸ hp))
      · rw [hfresh q₀ hq, hfresh' q₀ hq, Term.subst_var, Ren.toSubst_apply, hYsρ q₀ hq]
    have hrcp₂ : ∀ q₀ ∈ d.pars, (rcpb q₀.1 q₀.2).subst ρ.toSubst = rcpb' q₀.1 q₀.2 := by
      intro q₀ hq₀
      rcases List.mem_append.mp (by rw [Decomp.pars] at hq₀; exact hq₀) with hq | hq
      · rw [hsame q₀ hq, hsame' q₀ hq]
        exact hrcp₁ q₀ hq₀
      · rw [hzcst q₀ hq, hzcst' q₀ hq, cstTerm_subst]
    have hblock : xRen ρ (d.block₁ (ι := ι) Ys rcp rcpb r) = d.block₁ Ys' rcpa rcpb' r :=
      block₁_ren_of_fix d hYsρ hfixpars hrvars hrcp₁ hrcp₂
    have hxsρ : (xs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α)) = xs := by
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
      rw [hfixxs p hp]
      rfl
    rw [xRen_append, ← xSubstFo_ren hinv.left, xRecordsFo_ren hinv, hrc, xRen_append,
      xRen_append, h1, h2, hblock, hxsρ]

/-- **The two `Context` covers together** — the hypothesis the main rule's cover and the phase's
take, now discharged. -/
theorem exists_finite_cover_context (i₀ : ι) (hR : R.Finite) (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, (XContext₁Step R Γ Δ ∨ XContext₂Step R Γ Δ) → XResvd R Z Δ →
        ∃ Δ₀ ∈ T, XRenEq (xResvdSet R Z) Δ Δ₀ := by
  obtain ⟨T, hT, hcov⟩ := exists_finite_cover_union
    (r₁ := fun Δ : XSystem S α ι => XContext₁Step R Γ Δ ∧ XResvd R Z Δ)
    (r₂ := fun Δ : XSystem S α ι => XContext₂Step R Γ Δ ∧ XResvd R Z Δ)
    (by
      obtain ⟨T₁, hT₁, hc₁⟩ := exists_finite_cover_context₁ (Z := Z) i₀ hR Γ
      exact ⟨T₁, hT₁, fun Δ h => hc₁ Δ h.1 h.2⟩)
    (by
      obtain ⟨T₂, hT₂, hc₂⟩ := exists_finite_cover_context₂ (Z := Z) i₀ hR Γ
      exact ⟨T₂, hT₂, fun Δ h => hc₂ Δ h.1 h.2⟩)
  exact ⟨T, hT, fun Δ hstep hres => hcov Δ (hstep.imp (fun h => ⟨h, hres⟩) fun h => ⟨h, hres⟩)⟩

end ContextCover

end RunStar

section PhaseCover

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] {R : Rules S α}
  {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **And with the bisimulation discharged**, the clause rests on the cover alone: a system has
finitely many successors up to a renaming reserving `V`. That is the one thing still owed, and the
statement now says exactly what it is. -/
theorem exists_finite_cover_of_termPhase_of_cover [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {V : Set (Sigma α)}
    (hV : xResvdSet R Z ⊆ V)
    (hfin : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      T ⊆ {Λ | XTermPhase R R Z i Θ Λ} ∧ ∀ Λ, XTermPhase R R Z i Θ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen (XTermPhase R R Z i) Γ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ :=
  exists_finite_cover_of_termPhase (Cst := Cst) i hR hsubt hC V (xTermPhase_bisim hV) hfin Γ

/-- **`prop:terminaison`'s first clause, with everything but the branching discharged**: the systems
a standard derivation respecting the stopping condition reaches are finitely many **up to
renaming**, as soon as a system has finitely many successors up to renaming.

Against `exists_finite_cover_of_termPhase_of_cover` this asks strictly less, and the difference is
the point: the cover need not sit inside the successors. A canonical choice of the fresh names a
phase invents is enough, reachable on the nose or not — and that is the form in which "le nombre de
successeurs d'un système (modulo renommage) par les règles est fini" can be proved at all, because
the fresh names are exactly what the quotient is there to forget. -/
theorem exists_finite_cover_of_termPhase_of_branching [Nonempty ι]
    [∀ τ : S.Srt, Infinite (α τ)] (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {V : Set (Sigma α)}
    (hV : xResvdSet R Z ⊆ V)
    (hfin : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, XTermPhase R R Z i Θ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen (XTermPhase R R Z i) Γ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  refine exists_finite_cover_of_measure (r := XTermPhase R R Z i) (e := XRenEq V)
    wellFounded_measT (fun Δ => measT R Z Cst Δ i)
    (fun _ _ h => measT_renEq hV hC h) (fun _ _ h => ?_) (XRenEq.refl V)
    (fun _ _ _ h h' => h.trans h') (xTermPhase_bisim hV) hfin Γ
  obtain ⟨Θ, Δ, hside, hok, hresΓ, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩ := h
  exact measT_lt_of_phase_tested i hR hsubt hC hside hok hresΓ hoktgt hconv hphase hresΔ hdis
    (fun hs => hstop.1 (xSubsumes_of_subN hs))
    fun Δ'' hd hs => hstop.2 Δ'' hd (xSubsumes_of_subN hs)

/-! ### Down to the rules

The clause's one remaining hypothesis is about a whole **phase**, and a phase is a main rule
followed by two runs. Both reductions below are now cheap: finite branching composes with no
well-foundedness at all (`exists_finite_cover_comp`), and a *run* is covered by the same
measure-counted induction as the phases — read at §4.1.3's measure for the priority rules, which is
invariant under a renaming with no reservation at all (`prioMeas_ren`).

So what is left is finite branching **for one step of one rule**, up to renaming: the main rules
through `XTermSide`, and the two priority relations.
-/

/-- **`prop:terminaison`'s first clause, down to the rules.** The systems a standard derivation
reaches are finitely many up to renaming as soon as **one step of one rule** has finitely many
targets up to renaming — the main rules through `XTermSide` and the pre-resolution rules through
`XStep`. `Discard` is already discharged: it invents no variable, so its targets are finitely many
on the nose.

Both hypotheses are read at targets that **keep the reservations**, and that is not a convenience:
without it they are false, a rule being free to draw its fresh variable from a reserved name
(§4.1's conventions are what rule that out, and a phase carries them at every system it passes
through). Nothing else of the phase is read — the remaining premises only restrict its successors,
and a cover of a larger relation covers a smaller one. -/
theorem exists_finite_cover_of_termPhase_of_rules [Nonempty ι] [∀ τ : S.Srt, Infinite (α τ)]
    (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {V : Set (Sigma α)}
    (hV : xResvdSet R Z ⊆ V)
    (hside : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Θ, ((∃ Δ Δ' : XSystem S α ι, XTermSide R i Γ Θ Δ Δ') ∧ XResvd R Z Θ) →
        ∃ Θ₀ ∈ T, XRenEq V Θ Θ₀)
    (hstep : ∀ Γ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XStep Γ (some Δ) → XResvd R Z Δ → ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen (XTermPhase R R Z i) Γ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ := by
  have hPren : ∀ Γ' Δ' : XSystem S α ι, XRenEq V Γ' Δ' → XResvd R Z Γ' → XResvd R Z Δ' := by
    rintro Γ' Δ' ⟨ρ, σ, hinv, hVfix, rfl⟩ hres
    exact xResvd_ren hinv (fun p hp => hVfix p (hV hp)) hres
  have hdisc : ∀ Γ' : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Δ, XDiscardStep Γ' Δ → XResvd R Z Δ → ∃ Δ₀ ∈ T, XRenEq V Δ Δ₀ := by
    intro Γ'
    obtain ⟨T, hT, hcov⟩ := exists_finite_cover_xDiscardStep (V := V) i Γ'
    exact ⟨T, hT, fun Δ h _ => hcov Δ h⟩
  -- the two relativised steps replay under a renaming, one step at a time and so along a run
  have hbipre : ∀ x x' y : XSystem S α ι, XRenEq V x x' →
      (XStep x (some y) ∧ XResvd R Z y) →
      ∃ y', (XStep x' (some y') ∧ XResvd R Z y') ∧ XRenEq V y y' := by
    rintro x x' y ⟨ρ, σ, hinv, hVfix, rfl⟩ ⟨hs, hP⟩
    exact ⟨xRen ρ y, ⟨xStep_ren hinv hs, hPren y (xRen ρ y) ⟨ρ, σ, hinv, hVfix, rfl⟩ hP⟩,
      ⟨ρ, σ, hinv, hVfix, rfl⟩⟩
  have hbidis : ∀ x x' y : XSystem S α ι, XRenEq V x x' →
      (XDiscardStep x y ∧ XResvd R Z y) →
      ∃ y', (XDiscardStep x' y' ∧ XResvd R Z y') ∧ XRenEq V y y' := by
    rintro x x' y ⟨ρ, σ, hinv, hVfix, rfl⟩ ⟨hs, hP⟩
    exact ⟨xRen ρ y, ⟨xDiscardStep_ren hinv hs, hPren y (xRen ρ y) ⟨ρ, σ, hinv, hVfix, rfl⟩ hP⟩,
      ⟨ρ, σ, hinv, hVfix, rfl⟩⟩
  have hbidisrun : ∀ x x' y : XSystem S α ι, XRenEq V x x' →
      Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') x y →
      ∃ y', Relation.ReflTransGen
        (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') x' y' ∧
        XRenEq V y y' := fun _ _ _ h hrun => exists_reflTransGen_of_bisim hbidis h hrun
  -- so the composite run has a cover
  have hfinrun : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, (∃ Δ, Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') Θ Δ ∧
        Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ Λ) →
        ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ :=
    fun Θ => exists_finite_cover_comp (fun _ _ _ h h' => h.trans h') hbidisrun
      (exists_finite_cover_xPreStar hstep hPren)
      (exists_finite_cover_xDiscardStar hdisc hPren) Θ
  have hbirun : ∀ x x' y : XSystem S α ι, XRenEq V x x' →
      (∃ Δ, Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') x Δ ∧
        Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ y) →
      ∃ y', (∃ Δ, Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XStep Γ' (some Δ') ∧ XResvd R Z Δ') x' Δ ∧
        Relation.ReflTransGen
          (fun Γ' Δ' : XSystem S α ι => XDiscardStep Γ' Δ' ∧ XResvd R Z Δ') Δ y') ∧
        XRenEq V y y' := by
    rintro x x' y hxx' ⟨Δ, hpre, hdis⟩
    obtain ⟨Δ', hpre', hΔ⟩ := exists_reflTransGen_of_bisim hbipre hxx' hpre
    obtain ⟨y', hdis', hy⟩ := hbidisrun Δ Δ' y hΔ hdis
    exact ⟨y', ⟨Δ', hpre', hdis'⟩, hy⟩
  refine exists_finite_cover_of_termPhase_of_branching (Cst := Cst) i hR hsubt hC hV
    (fun Θ => ?_) Γ
  obtain ⟨T, hT, hcov⟩ := exists_finite_cover_comp
    (r₁ := fun Γ' Θ' : XSystem S α ι =>
      (∃ Δ Δ' : XSystem S α ι, XTermSide R i Γ' Θ' Δ Δ') ∧ XResvd R Z Θ')
    (fun _ _ _ h h' => h.trans h') hbirun hside hfinrun Θ
  refine ⟨T, hT, fun Λ hph => hcov Λ ?_⟩
  obtain ⟨Θ₁, Δ, hside', -, -, -, hconv, hpre, -, hdis, -⟩ := hph
  exact ⟨Θ₁, ⟨⟨Δ, Λ, hside'⟩, hconv.start⟩, Δ,
    hconv.pre,
    hconv.disc⟩

end PhaseCover

/-! ## `prop:terminaison`, at the procedure's own derivations

Both clauses, with nothing assumed of the branching: a standard derivation whose phases satisfy
§4.5's readings reaches finitely many systems up to a renaming that reserves §4.1's names. The
measure well-founds the derivations (`measT_lt_of_phase`, `lem:term_princ`) and the nine rules'
covers count the branching, the two `Context` rules' among them (`exists_finite_cover_context`).
-/

section StdBranching

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1} {Cst : (τ : S.Srt) → Term S α τ}

/-- **The shape of a standard derivation, read through the plank**: an opening run of `Discard` and
then phases of the relation the chapter's termination is about (`XStdStar.start`, `.phase`).

What the derivation has to satisfy is listed in one hypothesis, quantified over its phases the way
`Complete.lean` quantifies its freshness condition: §4.1's reservations and the stopping condition —
the two conventions §4.5 assumes of the derivation — the two conditions the `Context` rules owe
(`XCtxSideOwed`), and that no phase takes `Discard` as its **main** rule. The last is the one shape
the thesis' own derivations cannot have: `Discard` is a priority rule, so there it belongs to a
phase's tail, and on lists the encoding has to say so. -/
theorem exists_stdTermPhases_of_stdStar (i : ι) (hsubt : SubtermProperty R)
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar R Γ Δ → XPreResolved Δ → XMainStep R Δ Θ →
      XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XPhaseResvd R Z Θ Λ₁ Λ' ∧ XStopTested Δ Λ₁ ∧
        XCtxSideOwed R i Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ)
    (h : XStdStar R Γ Λ) :
    ∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧
      Relation.ReflTransGen (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ')
        Δ₀ Λ := by
  induction h with
  | @start Λ₀ hdisc => exact ⟨Λ₀, hdisc, .refl⟩
  | @phase Δ Θ Λ₁ Λ' hstd hpre hstep hrun hres hdisc ih =>
    obtain ⟨Δ₀, hd₀, hchain⟩ := ih
    obtain ⟨hconv, hstop, hctx, hnd⟩ := hph Δ Θ Λ₁ Λ' hstd hpre hstep hrun hres hdisc
    rcases xTermSide_or_discardStep_of_mainStep i hsubt hstep hctx with hside | hdstep
    · exact ⟨Δ₀, hd₀, hchain.tail ⟨hok.stdStar hstd,
        Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩⟩
    · exact absurd hdstep hnd

/-! ### And with the `Discard` condition read off the derivation

Of the four conditions above, one is not a convention at all but a **shape**, and the completeness
construction delivers it: no phase of the derivation it builds takes `Discard` as its main rule
(`exists_resolved_of_cases_noDisc`). A derivation carrying that shape is `XStdNoDisc`, and read at
it the two statements below ask for three conditions rather than four — which closes the open end
for the derivations §4.4 produces, the general case staying open because a `Discard` phase is a
legitimate reading of `XStdStar` (`PLAN-CH4.md`'s finding 129).
-/

/-- **The shape of a standard derivation none of whose phases takes `Discard`**: the same reading,
with that condition carried by the derivation rather than assumed of it. -/
theorem exists_stdTermPhases_of_stdNoDisc (i : ι) (hsubt : SubtermProperty R)
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar R Γ Δ → XPreResolved Δ → XMainStep R Δ Θ →
      XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XPhaseResvd R Z Θ Λ₁ Λ' ∧ XStopTested Δ Λ₁ ∧
        XCtxSideOwed R i Δ Θ Λ₁ Λ')
    (h : XStdNoDisc R Γ Λ) :
    ∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧
      Relation.ReflTransGen (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ')
        Δ₀ Λ := by
  induction h with
  | @start Λ₀ hdisc => exact ⟨Λ₀, hdisc, .refl⟩
  | @phase Δ Θ Λ₁ Λ' hstd hpre hstep hnd hrun hres hdisc ih =>
    obtain ⟨Δ₀, hd₀, hchain⟩ := ih
    obtain ⟨hconv, hstop, hctx⟩ :=
      hph Δ Θ Λ₁ Λ' hstd.toStdStar hpre hstep hrun hres hdisc
    rcases xTermSide_or_discardStep_of_mainStep i hsubt hstep hctx with hside | hdstep
    · exact ⟨Δ₀, hd₀, hchain.tail ⟨hok.stdStar hstd.toStdStar,
        Θ, Λ₁, hpre, hstep, hrun, hres, hdisc, hside, hconv, hstop⟩⟩
    · exact absurd hdstep hnd

variable [Finite ι] [Nonempty ι]

/-- **The clause with the containment dropped**: as at `XTermPhase`
(`exists_finite_cover_of_termPhase_of_branching`), the cover need not sit inside the successors,
the measure being what the induction runs on. -/
theorem exists_finite_cover_of_stdTermPhase_of_branching (i : ι) (hR : R.Finite)
    (hsubt : SubtermProperty R) (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅)
    {V : Set (Sigma α)} (hV : xResvdSet R Z ⊆ V)
    (hfin : ∀ Θ : XSystem S α ι, ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, XSysOk Θ ∧ XStdTermPhase R R Z i Θ Λ → ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀)
    (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen
          (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ') Γ Λ →
        ∃ Λ₀ ∈ T, XRenEq V Λ Λ₀ := by
  have : Fintype ι := Fintype.ofFinite ι
  refine exists_finite_cover_of_measure wellFounded_measT (fun Δ => measT R Z Cst Δ i)
    (fun _ _ h => measT_renEq hV hC h) (fun _ _ h => ?_) (XRenEq.refl V)
    (fun _ _ _ h h' => h.trans h') (fun Θ Θ' Λ hren hr => ?_) hfin Γ
  · obtain ⟨Θ, Δ, hside, hok, hresΓ, hoktgt, hconv, hphase, hresΔ, hdis, hstop⟩ :=
      xTermPhase_of_stdTermPhase h.1 h.2
    exact measT_lt_of_phase_tested i hR hsubt hC hside hok hresΓ hoktgt hconv hphase hresΔ hdis
      (fun hs => hstop.1 (xSubsumes_of_subN hs))
      fun Δ'' hd hs => hstop.2 Δ'' hd (xSubsumes_of_subN hs)
  · obtain ⟨ρ, σ, hinv, hVfix, rfl⟩ := hren
    obtain ⟨hokΘ, hph⟩ := hr
    exact ⟨xRen ρ Λ, ⟨xSysOk_ren hinv hokΘ,
      xStdTermPhase_ren hinv (fun p hp => hVfix p (hV hp)) hph⟩, ⟨ρ, σ, hinv, hVfix, rfl⟩⟩

/-- **`prop:terminaison` at the procedure's own derivations.** A standard derivation whose phases
satisfy §4.5's readings and §4.1's two conventions reaches **finitely many systems up to renaming**,
with the renaming reserving the names §4.1 reserves — and nothing is assumed: the branching is the
nine rules' covers, assembled.

The thesis proves the two clauses and appeals to König's lemma; here the one induction on the
measure does both at once (`exists_finite_cover_of_measure`), which is why no compactness argument
appears. -/
theorem exists_finite_cover_stdReach (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) (Γ : XSystem S α ι) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, Relation.ReflTransGen
          (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ') Γ Λ →
        ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ :=
  exists_finite_cover_of_stdTermPhase_of_branching (Cst := Cst) i hR hsubt hC subset_rfl
    (fun Θ => by
      obtain ⟨T, hT, hcov⟩ := exists_finite_cover_stdTermPhase i hR
        (fun Γ' => exists_finite_cover_context i hR Γ') Θ
      exact ⟨T, hT, fun Λ h => hcov Λ h.2⟩)
    Γ

/-- **`prop:terminaison` at the derivations soundness and completeness speak of.** The systems a
standard derivation reaches are **finitely many up to a renaming reserving §4.1's names**: the
opening run of `Discard` has finitely many ends up to renaming
(`exists_finite_cover_discardStar_resvd`), from each of them the phases reach finitely many
(`exists_finite_cover_stdReach`), and the two compose because the chain of phases is a bisimulation
under the equivalence (`exists_finite_cover_comp`).

Nothing is assumed of the branching; what is assumed is what the derivation owes — the two
conventions, the two positional conditions, and that no phase takes `Discard` as its main rule. -/
theorem exists_finite_cover_of_stdPhases (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ : XSystem S α ι}
    (hres₀ : ∀ Δ : XSystem S α ι, XDiscardStar Γ Δ → XResvd R Z Δ)
    {P : XSystem S α ι → Prop}
    (hshape : ∀ Λ : XSystem S α ι, P Λ → ∃ Δ₀ : XSystem S α ι, XDiscardStar Γ Δ₀ ∧
      Relation.ReflTransGen (fun Δ Λ' : XSystem S α ι => XSysOk Δ ∧ XStdTermPhase R R Z i Δ Λ')
        Δ₀ Λ) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, P Λ → ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ := by
  have hbi : ∀ x x' y : XSystem S α ι, XRenEq (xResvdSet R Z) x x' →
      Relation.ReflTransGen
        (fun Δ' Λ' : XSystem S α ι => XSysOk Δ' ∧ XStdTermPhase R R Z i Δ' Λ') x y →
      ∃ y', Relation.ReflTransGen
        (fun Δ' Λ' : XSystem S α ι => XSysOk Δ' ∧ XStdTermPhase R R Z i Δ' Λ') x' y' ∧
        XRenEq (xResvdSet R Z) y y' := by
    intro x x' y hxx' hxy
    refine exists_reflTransGen_of_bisim (fun z z' w hzz' hzw => ?_) hxx' hxy
    obtain ⟨ρ, σ, hinv, hV, rfl⟩ := hzz'
    exact ⟨xRen ρ w, ⟨xSysOk_ren hinv hzw.1, xStdTermPhase_ren hinv hV hzw.2⟩,
      ⟨ρ, σ, hinv, hV, rfl⟩⟩
  obtain ⟨T, hT, hcov⟩ := exists_finite_cover_comp
    (r₁ := fun Γ' Δ : XSystem S α ι => Relation.ReflTransGen
      (fun Γ'' Δ' : XSystem S α ι => XDiscardStep Γ'' Δ' ∧ XResvd R Z Δ') Γ' Δ)
    (r₂ := fun Δ Λ : XSystem S α ι => Relation.ReflTransGen
      (fun Δ' Λ' : XSystem S α ι => XSysOk Δ' ∧ XStdTermPhase R R Z i Δ' Λ') Δ Λ)
    (fun _ _ _ h h' => h.trans h') hbi
    (fun Θ => exists_finite_cover_discardStar_resvd i Θ)
    (fun Θ => exists_finite_cover_stdReach (Cst := Cst) i hR hsubt hC Θ) Γ
  refine ⟨T, hT, fun Λ hP => hcov Λ ?_⟩
  obtain ⟨Δ₀, hd₀, hchain⟩ := hshape Λ hP
  exact ⟨Δ₀, reflTransGen_resvd_of_discardStar_start hres₀ hd₀, hchain⟩

/-- **`prop:terminaison` at the derivations soundness and completeness speak of**, with what the
derivation owes assumed of it: the two conventions, the two positional conditions, and that no phase
takes `Discard` as its main rule. -/
theorem exists_finite_cover_stdStar (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ : XSystem S α ι} (hok : XSysOk Γ)
    (hres₀ : ∀ Δ : XSystem S α ι, XDiscardStar Γ Δ → XResvd R Z Δ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar R Γ Δ → XPreResolved Δ → XMainStep R Δ Θ →
      XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XPhaseResvd R Z Θ Λ₁ Λ' ∧ XStopTested Δ Λ₁ ∧
        XCtxSideOwed R i Δ Θ Λ₁ Λ' ∧ ¬ XDiscardStep Δ Θ) :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, XStdStar R Γ Λ → ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ :=
  exists_finite_cover_of_stdPhases (Cst := Cst) i hR hsubt hC hres₀
    (fun _ hstd => exists_stdTermPhases_of_stdStar i hsubt hok hph hstd)

/-- **`prop:terminaison` at a derivation that carries the `Discard` condition**: the same cover,
with three conditions assumed of the derivation instead of four. This is the form the completeness
construction's derivations have (`exists_resolved_of_cases_noDisc`). -/
theorem exists_finite_cover_stdNoDisc (i : ι) (hR : R.Finite) (hsubt : SubtermProperty R)
    (hC : ∀ τ : S.Srt, (Cst τ).varFinset = ∅) {Γ : XSystem S α ι} (hok : XSysOk Γ)
    (hres₀ : ∀ Δ : XSystem S α ι, XDiscardStar Γ Δ → XResvd R Z Δ)
    (hph : ∀ Δ Θ Λ₁ Λ' : XSystem S α ι, XStdStar R Γ Δ → XPreResolved Δ → XMainStep R Δ Θ →
      XPreStar Θ Λ₁ → XPreResolved Λ₁ → XDiscardStar Λ₁ Λ' →
      XPhaseResvd R Z Θ Λ₁ Λ' ∧ XStopTested Δ Λ₁ ∧
        XCtxSideOwed R i Δ Θ Λ₁ Λ') :
    ∃ T : Set (XSystem S α ι), T.Finite ∧
      ∀ Λ, XStdNoDisc R Γ Λ → ∃ Λ₀ ∈ T, XRenEq (xResvdSet R Z) Λ Λ₀ :=
  exists_finite_cover_of_stdPhases (Cst := Cst) i hR hsubt hC hres₀
    (fun _ hstd => exists_stdTermPhases_of_stdNoDisc i hsubt hok hph hstd)

end StdBranching

end Procedure
