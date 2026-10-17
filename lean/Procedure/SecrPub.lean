import Procedure.TermRefine

/-!
# Which nodes can be secrets (§4.6's invariant, the local half)

§4.6's hypothesis (P) is down to one count: the phases of a standard derivation that lower §4.5's
third component `ℓ(Σ) = ∑_{t ∈ Secr(Σ)} ℓ(Σ,t)`. The thesis' remark says what would bound it — the
nodes a refinement creates are never secrets, because stratification covers the refined variable by
a constraint `X ▷? x` with `X ⪯ M` for every rule `M ▷ t` whose value mentions `x`, and the public
recipes built on `X` and on the constraints the pre-resolution rules derive from it deduce the
pieces by recipes `⪯ M`.

This file is the **local** half of that: what one pre-resolved stratified system already says about
`Secr`. `XDedPrec` names the attacker's reach below a recipe — the values some `N ⪯ M₀` derives
from `Φ^𝒩, 𝒞` — and the two facts about it are that it is closed under public application and that
it contains every variable a constraint asks for. Clause (iii) of `Secr` is exactly its negation, so

* **no first-order variable of the system is a secret** (`not_mem_xSecrSet_var`), and
* **nor is any node built from public symbols alone** (`not_mem_xSecrSet_of_pubTerm`).

A secret therefore carries a symbol the attacker has no access to — a name — at a position it
cannot reach below the rule that exposes it. What the **derivation**-level half has to add is that
the non-public-headed pieces of a refinement are reachable: the constraint on the refined variable
travels down through `Imitate`, and a piece whose head is not public is either met by an environment
rule (`Project`) or kills the branch (`XStep.fail`, whose premise is exactly a constraint on a
non-public head that no rule meets).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section DedPrec

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ : XSystem S α ι}

/-- **The attacker's reach below a recipe**: the values some recipe `N ⪯ M₀` derives from
`Φ^𝒩, 𝒞`. Clause (iii) of `Secr(Σ)` says of a candidate secret that it is *not* in the reach below
the rule that exposes it, so this is the predicate the whole invariant is about. -/
def XDedPrec (R : Rules S α) (Γ : XSystem S α ι) {τ₀ : S.Srt} (M₀ : Term S α τ₀)
    {τ : S.Srt} (s : Term S α τ) : Prop :=
  ∃ N : Term S α τ, XPrec Γ N M₀ ∧ XDed (xFactsNorm R Γ) N (fun _ => s)

/-- **The reach is closed under public application**: `maxpar` of an application is the greatest of
its arguments' and its variables are their variables, so the recipes compose without leaving
`⪯ M₀`. -/
theorem xDedPrec_app {τ₀ : S.Srt} {M₀ : Term S α τ₀} {τ : S.Srt} {f : S.Op}
    (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    {ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)}
    (h : ∀ i, XDedPrec R Γ M₀ (ts i)) : XDedPrec R Γ M₀ (Term.app f hf ts) := by
  choose Ns hprec hded using h
  refine ⟨Term.app f hf Ns, ⟨?_, ?_⟩, XDed.app hf hpub Ns (fun i _ => ts i) hded⟩
  · rw [maxpar, Term.varFinset_app]
    refine Finset.sup_le fun p hp => ?_
    obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
    exact le_trans (Finset.le_sup (f := parLevel Γ) hpi) (hprec i).1
  · intro p hp
    rw [Term.varFinset_app] at hp
    obtain ⟨i, -, hpi⟩ := Finset.mem_biUnion.mp hp
    exact (hprec i).2 p hpi

/-- **A term a constraint asks for is in the reach below that constraint's own variable.** The
constraint is a fact of `𝒞`, so the variable is a recipe for it. This is one of the two ways the
pre-resolution rules discharge an opaque node: `Imitate` splits a public head until each opaque
piece carries its own constraint. -/
theorem xDedPrec_of_ded {τ₀ : S.Srt} {M₀ : Term S α τ₀} {τ : S.Srt} {Y : α τ} {s : Term S α τ}
    (hit : XItem.ded Y (fun _ : ι => s) ∈ Γ) (hprec : XPrec Γ (Term.var Y) M₀) :
    XDedPrec R Γ M₀ s :=
  ⟨Term.var Y, hprec, XDed.fact (Or.inl ⟨Y, rfl, hit⟩)⟩

/-- **And so is the value of an environment rule of `Φ^𝒩`**, its own recipe deriving it. This is
the other way: `Project` meets a constraint whose head is not public with a rule of the frame, and
the thesis' `maxpar(M), maxar(M) ≤ ar(X)` is what puts that rule's recipe below the exposing
one. -/
theorem xDedPrec_of_rule {τ₀ : S.Srt} {M₀ : Term S α τ₀} {τ : S.Srt} {M : Term S α τ}
    {s : Term S α τ} (hit : XRule Γ M (fun _ : ι => s))
    (hnb : XNormBased R Γ (fun _ : ι => s)) (hprec : XPrec Γ M M₀) :
    XDedPrec R Γ M₀ s :=
  ⟨M, hprec, XDed.fact (Or.inr ⟨hit, hnb⟩)⟩

/-- **And it contains every variable a constraint asks for.** At a pre-resolved system a
constraint's value *is* a variable, so a constraint covering `x` asks for `x` itself and its own
variable is a recipe for it. -/
theorem xDedPrec_var_of_covers [Nonempty ι] (hpre : XPreResolved Γ) {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} {τ : S.Srt} {x : α τ} {p : Sigma α}
    (hcov : XCovers Γ p (⟨τ, x⟩ : Sigma α)) (hprec : XPrec Γ (Term.var p.2) M₀) :
    XDedPrec R Γ M₀ (Term.var x) := by
  obtain ⟨it, hit, hd, hcx⟩ := hcov
  cases it with
  | ded Y s =>
    obtain rfl := Option.some.inj hd
    obtain ⟨y, rfl⟩ := hpre.varRhs _ hit
    simp only [XItem.covered] at hcx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hcx
    have heq : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩ := by simpa using hj
    injection heq with h₁ h₂
    subst h₁
    cases eq_of_heq h₂
    exact xDedPrec_of_ded hit hprec
  | _ => exact absurd hd (by simp [XItem.dedVar])

/-- **A public term over covered variables is in the reach**, by induction on it: its variables are
asked for and the symbols above them are ones the attacker can apply. -/
theorem xDedPrec_of_pubTerm [Nonempty ι] (hpre : XPreResolved Γ) {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} :
    ∀ {τ : S.Srt} {s : Term S α τ}, PubTerm s →
      (∀ p ∈ s.varFinset, ∃ q : Sigma α, XCovers Γ q p ∧ XPrec Γ (Term.var q.2) M₀) →
      XDedPrec R Γ M₀ s := by
  intro τ s
  induction s with
  | var x =>
    intro _ hvars
    obtain ⟨q, hcov, hprec⟩ := hvars ⟨_, x⟩ (by simp)
    exact xDedPrec_var_of_covers hpre hcov hprec
  | app f hf ts ih =>
    intro hs hvars
    refine xDedPrec_app hf (hs f (Occurs.head hf ts)) fun i => ih i ?_ ?_
    · exact fun g hg => hs g (Occurs.arg ts i hg)
    · intro p hp
      refine hvars p ?_
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

/-- **An opaque node**: one whose head is a symbol the attacker cannot apply, so that no public
recipe rebuilds it from its arguments. A variable is never opaque — a constraint asks for it. -/
def Opaque {τ : S.Srt} : Term S α τ → Prop
  | .var _ => False
  | .app f _ _ => ¬ Kinds.Pub f

/-- **A node the attacker reaches as soon as it reaches the opaque nodes inside it.** The symbols
above them are its own and the variables below are asked for by constraints, so the recipe
assembles from theirs. This is the structural half of §4.6's invariant: the pieces a refinement
creates have their heads among the rewrite rule's symbols, so what has to be reached are the
**old** nodes sitting at their leaves. -/
theorem xDedPrec_of_opaque [Nonempty ι] (hpre : XPreResolved Γ) {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} :
    ∀ {τ : S.Srt} {s : Term S α τ},
      (∀ p ∈ s.varFinset, ∃ q : Sigma α, XCovers Γ q p ∧ XPrec Γ (Term.var q.2) M₀) →
      (∀ w ∈ s.subterms, Opaque w.2 → XDedPrec R Γ M₀ w.2) →
      XDedPrec R Γ M₀ s := by
  intro τ s
  induction s with
  | var x =>
    intro hvars _
    obtain ⟨q, hcov, hprec⟩ := hvars ⟨_, x⟩ (by simp)
    exact xDedPrec_var_of_covers hpre hcov hprec
  | app f hf ts ih =>
    intro hvars hop
    by_cases hpub : Kinds.Pub f
    · refine xDedPrec_app hf hpub fun i => ih i (fun p hp => ?_) (fun w hw hwo => ?_)
      · refine hvars p ?_
        rw [Term.varFinset_app]
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩
      · refine hop w ?_ hwo
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hw⟩)
    · exact hop ⟨_, Term.app f hf ts⟩ (Term.self_mem_subterms _) hpub

/-- **An opaque node is discharged in one of two ways**, and either puts the node that contains it
in the reach: a constraint asks for it (`Imitate` having split the public symbols above it), or an
environment rule of `Φ^𝒩` already has it as its value (`Project` having met it). With
`xDedPrec_of_opaque` that is the shape §4.6's invariant needs of a refinement's piece: its head is
one of the rewrite rule's symbols, so only its opaque leaves have to be met. -/
theorem xDedPrec_of_opaque_met [Nonempty ι] (hpre : XPreResolved Γ) {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} {τ : S.Srt} {s : Term S α τ}
    (hvars : ∀ p ∈ s.varFinset, ∃ q : Sigma α, XCovers Γ q p ∧ XPrec Γ (Term.var q.2) M₀)
    (hop : ∀ w ∈ s.subterms, Opaque w.2 →
      (∃ Y : α w.1, XItem.ded Y (fun _ : ι => w.2) ∈ Γ ∧ XPrec Γ (Term.var Y) M₀) ∨
      (∃ M : Term S α w.1, XRule Γ M (fun _ : ι => w.2) ∧
        XNormBased R Γ (fun _ : ι => w.2) ∧ XPrec Γ M M₀)) :
    XDedPrec R Γ M₀ s := by
  refine xDedPrec_of_opaque hpre hvars fun w hw hwo => ?_
  rcases hop w hw hwo with ⟨Y, hit, hprec⟩ | ⟨M, hit, hnb, hprec⟩
  · exact xDedPrec_of_ded hit hprec
  · exact xDedPrec_of_rule hit hnb hprec

end DedPrec

/-! ## What that rules out of `Secr(Σ)` -/

section Secrets

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ : XSystem S α ι}

/-- **A node the attacker reaches below every rule that exposes it is no secret**, which is clause
(iii) of the definition read as it stands. -/
theorem not_mem_xSecrSet_of_dedPrec {q : STerm S α}
    (h : ∀ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XRule Γ M₀ t₀ →
      XNormBased R Γ t₀ → (∃ i : ι, IsProperSubterm q.2 (t₀ i)) → XDedPrec R Γ M₀ q.2) :
    q ∉ xSecrSet R Γ := by
  rintro ⟨τ₀, M₀, t₀, hrule, hnb, hsub, -, hiii⟩
  obtain ⟨N, hprec, hded⟩ := h τ₀ M₀ t₀ hrule hnb hsub
  exact hiii N hprec hded

/-- **No first-order variable of the system is a secret.** A secret is a strict subterm of the value
of a rule `M₀ ▷ t₀`; were it a variable, Proposition 4.19 would cover it by a constraint `X ▷? x`
with `X ⪯ M₀` (`xPrec_of_xRuleOk`), and `X` is then a recipe for it below `M₀`. -/
theorem not_mem_xSecrSet_var [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {τ : S.Srt} (x : α τ) :
    (⟨τ, Term.var x⟩ : STerm S α) ∉ xSecrSet R Γ := by
  refine not_mem_xSecrSet_of_dedPrec fun τ₀ M₀ t₀ hrule _ h => ?_
  obtain ⟨i, hsub⟩ := h
  have hx : (⟨τ, x⟩ : Sigma α) ∈ Val.vars t₀ := by
    refine Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr ?_⟩
    exact varFinset_subset_of_isProperSubterm hsub (by simp)
  obtain ⟨p, hcov, hprec⟩ := xPrec_of_xRuleOk hwf (hstrat _ hrule) hx
  exact xDedPrec_var_of_covers hpre hcov hprec

/-- **And no node built from public symbols alone is**: its variables are variables of the rule's
value, hence covered below the rule, and the symbols above them are the attacker's own. So a secret
carries a symbol the attacker has no access to — a name. -/
theorem not_mem_xSecrSet_of_pubTerm [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {τ : S.Srt} {s : Term S α τ} (hs : PubTerm s) :
    (⟨τ, s⟩ : STerm S α) ∉ xSecrSet R Γ := by
  refine not_mem_xSecrSet_of_dedPrec fun τ₀ M₀ t₀ hrule _ h => ?_
  obtain ⟨i, hsub⟩ := h
  refine xDedPrec_of_pubTerm hpre hs fun p hp => ?_
  refine xPrec_of_xRuleOk hwf (hstrat _ hrule) ?_
  exact Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (varFinset_subset_of_isProperSubterm hsub hp)⟩

/-- **A node is a secret only because of the opaque nodes inside it.** Its variables are variables
of the rule's value, hence covered below the rule (Proposition 4.19); so if the attacker reaches the
opaque nodes it reaches the whole of it, and clause (iii) falls. `not_mem_xSecrSet_of_pubTerm` is
the case where there are none. -/
theorem not_mem_xSecrSet_of_opaque [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {τ : S.Srt} {s : Term S α τ}
    (h : ∀ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XRule Γ M₀ t₀ →
      (∃ i : ι, IsProperSubterm s (t₀ i)) →
      ∀ w ∈ s.subterms, Opaque w.2 → XDedPrec R Γ M₀ w.2) :
    (⟨τ, s⟩ : STerm S α) ∉ xSecrSet R Γ := by
  refine not_mem_xSecrSet_of_dedPrec fun τ₀ M₀ t₀ hrule _ hsub => ?_
  refine xDedPrec_of_opaque hpre (fun p hp => ?_) (h τ₀ M₀ t₀ hrule hsub)
  obtain ⟨i, hsub'⟩ := hsub
  exact xPrec_of_xRuleOk hwf (hstrat _ hrule)
    (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (varFinset_subset_of_isProperSubterm hsub' hp)⟩)

/-- **Every secret contains an opaque node.** Contrapositive of the above: a node with no opaque
subterm is built from public symbols over the rule's own variables, and the attacker reaches all of
those. So the secrets of a pre-resolved stratified system are the nodes that carry a symbol outside
`ℱpub` — a name, or a constructor the attacker cannot apply — and §4.6's count comes back to which
of those it cannot reach. -/
theorem exists_opaque_of_mem_xSecrSet [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {q : STerm S α} (hq : q ∈ xSecrSet R Γ) :
    ∃ w ∈ q.2.subterms, Opaque w.2 := by
  by_contra hc
  push Not at hc
  exact not_mem_xSecrSet_of_opaque hwf hpre hstrat (s := q.2)
    (fun _ _ _ _ _ w hw hwo => absurd hwo (hc w hw)) hq

/-- **A node whose opaque parts the pre-resolution phase has met is no secret.** This is the form
§4.6's invariant has to be proved in: for every rule that exposes the node, each opaque node inside
it is asked for by a constraint below that rule, or is the value of an environment rule below it.
The derivation-level half is that a refinement's pieces are in that state once the phase has run —
`Imitate` splits the public symbols above an opaque piece, and on the piece itself either `Project`
meets it or the branch dies. -/
theorem not_mem_xSecrSet_of_opaque_met [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) {τ : S.Srt} {s : Term S α τ}
    (h : ∀ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XRule Γ M₀ t₀ →
      (∃ i : ι, IsProperSubterm s (t₀ i)) →
      ∀ w ∈ s.subterms, Opaque w.2 →
        (∃ Y : α w.1, XItem.ded Y (fun _ : ι => w.2) ∈ Γ ∧ XPrec Γ (Term.var Y) M₀) ∨
        (∃ M : Term S α w.1, XRule Γ M (fun _ : ι => w.2) ∧
          XNormBased R Γ (fun _ : ι => w.2) ∧ XPrec Γ M M₀)) :
    (⟨τ, s⟩ : STerm S α) ∉ xSecrSet R Γ := by
  refine not_mem_xSecrSet_of_dedPrec fun τ₀ M₀ t₀ hrule _ hsub => ?_
  refine xDedPrec_of_opaque_met hpre (fun p hp => ?_) (h τ₀ M₀ t₀ hrule hsub)
  obtain ⟨i, hsub'⟩ := hsub
  exact xPrec_of_xRuleOk hwf (hstrat _ hrule)
    (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr (varFinset_subset_of_isProperSubterm hsub' hp)⟩)

end Secrets

/-! ## What that leaves of the third component

`ℓ(Σ)` sums the levels of the secrets, and each level is at most `k₀ + 1` with `k₀` the number of
parameters the frame publishes. So the third component is bounded by the **number of secrets**,
and §4.6's last open count comes back to that number: inside a stretch of phases along which the
first two components stand still, `ℓ` never rises (`xLevelSum_le_of_phaseAt`), so the phases that
lower it are at most `ℓ` at the stretch's start, and there are at most `narr(Σ₀) + c(Σ₀) + 1`
stretches.

What the local half above does *not* give is a bound on that number in terms of `Σ₀`: a phase that
drops the first component changes which rules are norm-based, and the thesis itself notes that
`Nmatch` and `Secr` may grow there ("c'est la première composante qui absorbe ce cas",
procedure.tex:7291–7293). Bounding the secrets along a whole derivation is what the invariant is
for, and that is the derivation-level half.
-/

section LevelCount

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] {R : Rules S α} {Γ : XSystem S α ι}

/-- **The third component is at most `(k₀ + 1)` per secret.** Every level is at most `k₀ + 1`
(`xLevel_le`), `k₀` being the parameters the frame publishes, and `ℓ` sums the levels of the
secrets — so §4.6's last count comes back to the **number of secrets**. -/
theorem xLevelSum_le_ncard_xSecrSet :
    xLevelSum R Γ ≤ (xSecrSet R Γ).ncard * (nPars Γ + 1) := by
  classical
  have hfin := xSecrSet_finite (R := R) Γ
  rw [xLevelSum, finsum_mem_eq_finite_toFinset_sum _ hfin,
    Set.ncard_eq_toFinset_card _ hfin]
  refine le_trans (Finset.sum_le_card_nsmul _ _ (nPars Γ + 1) fun q _ => xLevel_le Γ q) ?_
  rw [smul_eq_mul]

end LevelCount

end Procedure
