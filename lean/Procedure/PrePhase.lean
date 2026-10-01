import Procedure.Fail
import Procedure.PreTerm

/-!
# The pre-resolution phase of a standard derivation

§4.1.3's termination (`Procedure/PreTerm.lean`) says the pre-resolution rules cannot run forever;
§4.4's three lemmas (`comp_coalesce`, `comp_imitate`, `comp_project`) say each of them keeps a
solution and does not raise the measure; and Lemma 4.8 (`xPreResolved_iff`) says a system no rule
applies to is pre-resolved. Put together: **a satisfied system reaches a pre-resolved one by a run
of the pre-resolution rules, keeping a solution and without raising the measure** — which is the
second half of every phase of a standard derivation, and what `lem:comp_prio` adds to the main rule
it opens with.

The per-step input is left as a hypothesis, as `exists_resolved_of_phase` leaves the phase: an
invariant `Inv` the step must carry, which is where the three lemmas' remaining conditions (the
system's well-formedness, the records' finiteness, the levels) will go once they are known to be
preserved. What this file contributes is the induction, on §4.1.3's measure rather than on `>_c` —
the pre-resolution rules do not lower `>_c`, which is exactly why the thesis measures them
separately.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Pieces

/-- **An equation of a system a unifier has gone through is one of its equations**, with the same
bound variables: what `Project` appends records no equation. -/
theorem exists_eqn_of_mem_project {Δ : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}
    {Zs : List (Sigma α)} {τ : S.Srt} {A B : Term S α τ}
    (h : (XItem.eqn Zs A B : XItem S α ι) ∈ xSubstFo μ Δ ++ xRecordsFo xs μ) :
    ∃ (A₁ B₁ : Term S α τ), (XItem.eqn Zs A₁ B₁ : XItem S α ι) ∈ Δ := by
  rcases List.mem_append.mp h with hmem | hmem
  · obtain ⟨jt, hjt, hje⟩ := List.mem_map.mp hmem
    cases jt with
    | eqn Zs₁ A₁ B₁ =>
      rw [XItem.substFo, XItem.eqn.injEq] at hje
      obtain ⟨hτ, hZs, -, -⟩ := hje
      subst hτ
      subst hZs
      exact ⟨A₁, B₁, hjt⟩
    | _ => exact absurd hje (by simp [XItem.substFo])
  · obtain ⟨q, -, hq⟩ := List.mem_map.mp hmem
    exact absurd hq (by simp)

variable [DecidableEq (Sigma α)]

/-- **The assignment `Imitate` extends still avoids an equation's bound variables**: it moves only
at the fresh variables, and what it puts there are the arguments of a recipe it already read, whose
variables the old assignment kept away from the binders. -/
theorem soAvoids_imitate {τ : S.Srt} {X : α τ} {f : S.Op} {hf : S.resSort f = τ}
    {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)} {rc rc₁ : Subst S α α}
    {Zs : List (Sigma α)}
    (hmove : ∀ p : Sigma α, (∀ i, p ≠ (⟨S.argSort f i, Xs i⟩ : Sigma α)) →
      rc₁ p.1 p.2 = rc p.1 p.2)
    (hX : rc₁ τ X = Term.app f hf fun i => rc₁ (S.argSort f i) (Xs i))
    (hrcX : rc₁ τ X = rc τ X) (hXZ : (⟨τ, X⟩ : Sigma α) ∉ Zs)
    (hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ Zs) (h : SoAvoids rc Zs) :
    SoAvoids rc₁ Zs := by
  -- the arguments' recipes are read inside the one the resolved variable had
  have hargs : ∀ (i : Fin (S.arity f)) (q : Sigma α),
      q ∈ (rc₁ (S.argSort f i) (Xs i)).varFinset → q ∈ (rc τ X).varFinset := by
    intro i q hq
    rw [← hrcX, hX, Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hq⟩
  refine ⟨fun p hp => ?_, fun υ y hy q hq => ?_⟩
  · rw [hmove p fun i hc => hfresh i (hc ▸ hp)]
    exact h.1 p hp
  · by_cases hyX : ∃ i, (⟨υ, y⟩ : Sigma α) = (⟨S.argSort f i, Xs i⟩ : Sigma α)
    · obtain ⟨i, hi⟩ := hyX
      obtain ⟨rfl, hv⟩ := Sigma.mk.injEq .. ▸ hi
      obtain rfl : y = Xs i := by simpa using hv
      exact h.2 τ X hXZ q (hargs i q hq)
    · rw [hmove ⟨υ, y⟩ fun i hc => hyX ⟨i, hc⟩] at hq
      exact h.2 υ y hy q hq

end Pieces

section WellFormed

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **An equation's free variables are parameters or constraint variables**, which is one of the
conditions `Coalesce`'s lemma asks of the system: well-formedness says the equation's two recipes
are legal where it stands, its own bound variables excepted, and legality is exactly this. So the
condition is not an extra invariant to carry — the companion fact for the environment rules is
`varFinset_subset_of_mem_xFactsStrat`. -/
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

/-- **And a constraint the step leaves is one the old system had, not the one it resolved.** -/
theorem mem_xDed_project {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t₀ : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X t₀ :: Γ₂)) {p : Sigma α}
    (hp : p ∈ xDed (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ)) :
    p ∈ xDed (Γ₁ ++ XItem.ded X t₀ :: Γ₂) ∧ p ≠ (⟨τ, X⟩ : Sigma α) := by
  rw [xDed_append, xDed_substFo, xDed_substSo,
    xDed_eq_of_dedVar_none (it := XItem.solSo X M) rfl Γ₁ Γ₂] at hp
  have hrec : p ∉ xDed (xRecordsFo (ι := ι) xs μ) := by
    intro hc
    obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hc
    exact (dedVar_ne_of_mem_records p jt hjt).2 hdv
  have hp' : p ∈ xDed (Γ₁ ++ Γ₂) := hp.elim id fun hc => absurd hc hrec
  obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar (it := XItem.ded X t₀) hwf rfl
  rw [xDed_append] at hp'
  refine ⟨?_, ?_⟩
  · rw [xDed_append]
    exact hp'.elim Or.inl fun hc => Or.inr (List.mem_cons_of_mem _ hc)
  · rintro rfl
    exact hp'.elim h1 h2

/-- **A constraint `Imitate` leaves is an old one or one of the step's own.** -/
theorem mem_xDed_imitate {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hwf : XSysWF (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    {p : Sigma α} (hp : p ∈ xDed (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :
    (p ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∧
        p ≠ (⟨τ, X⟩ : Sigma α)) ∨
      ∃ i, p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := by
  rw [xDed_substSo] at hp
  obtain ⟨jt, hjt, hdv⟩ := List.mem_map.mp hp
  have hXnot : p = (⟨τ, X⟩ : Sigma α) →
      jt ∈ Γ₁ ++ Γ₂ → False := by
    intro hpX hmem
    obtain ⟨h1, h2⟩ := not_mem_xDed_of_dedVar
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) hwf rfl
    rcases List.mem_append.mp hmem with h | h
    · exact h1 (List.mem_map.mpr ⟨jt, h, hpX ▸ hdv⟩)
    · exact h2 (List.mem_map.mpr ⟨jt, h, hpX ▸ hdv⟩)
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · exact Or.inl ⟨List.mem_map.mpr ⟨jt, List.mem_append_left _ hj, hdv⟩,
        fun hc => hXnot hc (List.mem_append_left _ hj)⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      rw [XItem.dedVar, Option.some.injEq] at hdv
      exact Or.inr ⟨i, hdv.symm⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hdv (by simp [XItem.dedVar])
    · exact Or.inl ⟨List.mem_map.mpr ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hj), hdv⟩,
        fun hc => hXnot hc (List.mem_append_right _ hj)⟩

/-- **A constraint's variable is not an equation's bound variable**: a well-formed system
introduces each variable once. -/
theorem not_mem_binders_of_bound {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι} {p : Sigma α}
    (hwf : XSysWF (Γ₁ ++ it :: Γ₂)) (hb : XItem.bound it = some p) {Zs : List (Sigma α)}
    {υ : S.Srt} {A B : Term S α υ} (hit : (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ it :: Γ₂) :
    p ∉ Zs := by
  obtain ⟨h1, h2⟩ := not_mem_xIntro_of_intro hwf (XItem.mem_intro_of_bound hb)
  intro hpZ
  rcases List.mem_append.mp hit with h | h
  · exact h1 (mem_xIntro_of_mem h hpZ)
  · rcases List.mem_cons.mp h with heq | h
    · rw [← heq] at hb
      exact absurd hb (by simp [XItem.bound])
    · exact h2 (mem_xIntro_of_mem h hpZ)

end WellFormed

section Restrict

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The third conclusion of Corollaries 4.25 to 4.27, its first half**: a constraint is derivable
from the rules whose recipes need at most `ar(X)` parameters. With the corollary's *second*
conclusion — which bounds `ar(X)` by `k'` for every variable the run leaves unresolved — this is the
thesis' `Xλ' ⊢_{(Φ₁σ')λ'} tλ'` but for the exclusion of the rule the step published. It is the whole
of the third conclusion for `cor:appl_relate` and `cor:appl_narrowing`, whose steps publish no
recipe; `Context-1`'s needs the exclusion too, which is `exists_xDed_restricted_ne`. -/
theorem exists_xDed_restricted {Λ : XSystem S α ι} {k : ℕ} (hstrat : XTotStratSys Λ)
    (hrc : RcOk rc Λ) (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (hit : XItem.ded Y u ∈ Λ)
    (hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k) :
    ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
      Val.isubst lv w = Val.isubst lv u ∧
      XDed {q : XFact S α ι | q ∈ xFactsStrat Λ ∧ maxpar Λ q.2.1 ≤ k} N w := by
  obtain ⟨N, w, hN, hw, hded⟩ := exists_syn_strat_of_sat hstrat hrc hsat hit
  refine ⟨N, w, hN, hw, xDed_restrict_maxpar k hded ?_⟩
  -- the recipe as written needs no more parameters than its instance, which the arity bounds
  refine le_trans (maxpar_le_maxpar_subst hrc N) ?_
  rw [hN]
  exact le_trans (hlevels ⟨υ, Y⟩ (List.mem_map.mpr ⟨_, hit, rfl⟩)) hbound

/-- **The third conclusion of Corollaries 4.25 to 4.27**, in full: in the middle of a
pre-resolution phase a constraint on a value that is not pre-resolved is derivable from the rules
whose recipes need at most `k` parameters **and are not the one the step published**. The second
half is the thesis' own argument: the rules the derivation reads are nodes of the constraint's own
recipe, and Lemma 4.17(5) (`not_mem_subterms_subst_of_xPrec`) says the published recipe is not one
of those, `X ⪯ M'σ'` holding and `M'` not being `X`.

What this is *for* is that it asks of Proposition 4.28 only the **excused** form
(`XTotStratBut Λ (some ⟨τ₀, M₀⟩)`): the derivation is read first over the system's rules as
written, where nothing is asked of them, then restricted, and only then are the rules it keeps
shown to be totally stratified — which they are, the excused one being exactly the one the
restriction has dropped. That is what makes the dispatch available in the middle of a phase opened
by `Context-1` (finding 66). -/
theorem exists_xDed_restricted_ne {Λ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hbut : XTotStratBut Λ (some ⟨τ₀, M₀⟩))
    (hrc : RcOk rc Λ) (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    {υ : S.Srt} {Y : α υ} {u : Val S α ι υ} (hit : XItem.ded Y u ∈ Λ)
    (hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k)
    (hprec : XPrec Λ (Term.var Y : Term S α υ) M₀)
    (hne : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ≠ ⟨υ, Y⟩)
    (hpar₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∈ xPars Λ) :
    ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
      Val.isubst lv w = Val.isubst lv u ∧
      XDed {q : XFact S α ι | (q ∈ xFactsStrat Λ ∧ maxpar Λ q.2.1 ≤ k) ∧
        (⟨q.1, q.2.1⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨τ₀, M₀⟩} N w := by
  have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Λ := List.mem_map.mpr ⟨_, hit, rfl⟩
  -- the derivation as written, over the system's own rules
  obtain ⟨N, w, hN, hw, hded⟩ := exists_syn_of_xDed hrc (xDed_of_xSatBy hsat hit)
  -- the published recipe is no node of the constraint's own, by Lemma 4.17(5)
  have hout : (⟨τ₀, M₀.subst rc⟩ : (ν : S.Srt) × Term S α ν) ∉ (rc υ Y).subterms := by
    refine not_mem_subterms_subst_of_xPrec hprec (fun y hy hc => hne y hy ?_) hpar₀ hrc
      (fun p hp _ => ?_) (⟨υ, Y⟩ : Sigma α) (by simp)
    · rw [Term.varFinset_var, Finset.mem_singleton] at hc
      exact hc
    · rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hlevels _ hYd
  -- restrict it by the parameters the recipe allows, then to its own nodes
  have hle : maxpar Λ N ≤ k := by
    refine le_trans (maxpar_le_maxpar_subst hrc N) ?_
    rw [hN]
    exact le_trans (hlevels _ hYd) hbound
  have h2 := xDed_restrict_sub (Q := N) (xDed_restrict_maxpar k hded hle)
    (Term.self_mem_subterms _)
  refine ⟨N, w, hN, hw, h2.mono ?_⟩
  rintro q ⟨⟨hqsyn, hqmax⟩, hqsub⟩
  -- a node of the recipe is not the published one
  have hqne : (⟨q.1, q.2.1⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨τ₀, M₀⟩ := by
    intro hc
    refine hout ?_
    rw [← hN]
    have h3 := Term.mem_subterms_subst rc hqsub
    rw [hc] at h3
    exact h3
  -- and the rule it comes from is one the excused form stratifies
  obtain ⟨it, hit', hfact⟩ := List.mem_map.mp hqsyn
  refine ⟨⟨⟨it, hit', hbut it hit' ?_, hfact⟩, hqmax⟩, hqne⟩
  intro hc
  cases it with
  | know M t =>
    rw [XItem.knowRecipe, Option.some.injEq] at hc
    refine hqne ?_
    rw [XItem.fact, Option.some.injEq] at hfact
    rw [← hfact, Term.subst_id]
    exact hc
  | _ => exact absurd hc (by simp [XItem.knowRecipe])

/-- **And so the dispatch has its restricted derivations.** With the corollaries' *second*
conclusion in hand — every variable the run leaves unresolved is `⪯ M₀`, which is what
`xPrec_xVnps_step` composes along the run — this is the hypothesis
`exists_pre_step_of_not_preResolved` asks for, over the thesis' `Φ₁`: the rules of arity at most `k`
other than the one the step published. The two readings of `X ⪯ M₀` both bound the constraint's
arity by `k`, by `maxpar M₀` in one case and by `maxar M₀` in the other. -/
theorem exists_dedF_of_xVnps {Λ : XSystem S α ι} {k : ℕ} {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    (hwf : XSysWF Λ) (hbut : XTotStratBut Λ (some ⟨τ₀, M₀⟩)) (hrc : RcOk rc Λ)
    (hsat : XSatBy E R false rc lv Λ)
    (hlevels : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    (hprec : ∀ Y ∈ xVnps Λ, Y ∈ M₀.varFinset ∨ dedLevel Λ Y < maxpar Λ M₀)
    (hk : maxpar Λ M₀ ≤ k) (hkar : maxar Λ M₀ ≤ k)
    (hpar₀ : ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∈ xPars Λ) :
    ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Λ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Λ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧
        XDed {q : XFact S α ι | (q ∈ xFactsStrat Λ ∧ maxpar Λ q.2.1 ≤ k) ∧
          (⟨q.1, q.2.1⟩ : (ν : S.Srt) × Term S α ν) ≠ ⟨τ₀, M₀⟩} N w := by
  intro υ Y u hit hnps
  have hYd : (⟨υ, Y⟩ : Sigma α) ∈ xDed Λ := List.mem_map.mpr ⟨_, hit, rfl⟩
  -- the constraint's variable is one the run leaves unresolved, so it is `⪯ M₀`
  have hYv : (⟨υ, Y⟩ : Sigma α) ∈ xVnps Λ := mem_xVnps.mpr ⟨u, hit, Or.inl hnps⟩
  have hcase := hprec _ hYv
  have hbound : dedLevel Λ (⟨υ, Y⟩ : Sigma α) ≤ k := by
    rcases hcase with hin | hlt
    · exact le_trans (dedLevel_le_maxar hin) hkar
    · omega
  -- and `⪯` itself, the constraint's variable being no parameter
  have hpar : parLevel Λ (⟨υ, Y⟩ : Sigma α) = 0 := by
    by_contra hc
    exact hwf.not_mem_xDed ((parLevel_pos_iff Λ _).mp (by omega)) hYd
  have hprec' : XPrec Λ (Term.var Y : Term S α υ) M₀ := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [maxpar_var, hpar]
      exact Nat.zero_le _
    · rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact hcase
  refine exists_xDed_restricted_ne hbut hrc hsat hlevels hit hbound hprec' ?_ hpar₀
  exact fun y hy hc => hwf.not_mem_xDed (hpar₀ y hy) (hc ▸ hYd)

end Restrict

section DiscardData

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι]

/-- **The data `Discard` needs, from a rule whose value is a variable.** This is
`lem:comp_prio`'s property (a) read as a step: if an environment rule asks for a bare variable,
the stratification invariant (Proposition 4.19) hands over a constraint `X ⊩ x` with `X ⪯ M`, which
is exactly what `Discard` reads — so no *saturated* system has such a rule (finding 68).

Where the two readings of the invariant meet is pre-resolvedness: well-formedness puts a constraint
covering `x` in the prefix, and Proposition 4.19 puts one with `X ⪯ M` somewhere; a pre-resolved
system has at most one constraint covering `x`, so they are the same. -/
theorem exists_discard_data {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt} {M₀ : Term S α τ₀} {x₀ : α τ₀}
    (hdec : Γ = Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hpre : XPreResolved Γ) :
    ∃ X : α τ₀, XItem.ded X (fun _ => Term.var x₀) ∈ Γ₁ ∧
      XRecipeOpen Γ₁ (Term.var X : Term S α τ₀) ∧
      XPrec Γ (Term.var X : Term S α τ₀) M₀ ∧
      ∀ y : α τ₀, M₀ = Term.var y → (⟨τ₀, y⟩ : Sigma α) ∉ (Term.var X : Term S α τ₀).varFinset := by
  subst hdec
  have hit : XItem.know M₀ (fun _ => Term.var x₀ : Val S α ι τ₀)
      ∈ Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hx₀ : (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars (fun _ => Term.var x₀ : Val S α ι τ₀) :=
    Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp⟩
  -- well-formedness puts a constraint covering `x₀` in the prefix
  obtain ⟨-, hv, -⟩ := hwf.at_pos (Γ₁ := Γ₁) (Γ₂ := Γ₂) rfl
  obtain ⟨jt, hjt, hcov⟩ := Set.mem_iUnion₂.mp (hv hx₀)
  -- Proposition 4.19 puts one whose variable is `⪯ M₀`
  obtain ⟨-, hrule⟩ := hstrat _ hit
  obtain ⟨p, ⟨kt, hkt, hkd, hkcov⟩, hprec⟩ := hrule _ hx₀
  -- and a pre-resolved system has only one constraint covering it, so they agree
  have hsame : jt = kt := by
    by_contra hne
    obtain ⟨A, B, C, hsplit⟩ := exists_split (List.mem_append_left _ hjt) hkt hne
    rcases hsplit with ⟨hsplit⟩ | ⟨hsplit⟩
    · exact Set.disjoint_left.mp (hpre.disj A B C jt kt hsplit) hcov hkcov
    · exact Set.disjoint_left.mp (hpre.disj A B C kt jt hsplit) hkcov hcov
  subst hsame
  -- the constraint is on a variable, so it asks for `x₀` itself
  obtain ⟨X, hX⟩ : ∃ X : α τ₀, jt = XItem.ded X (fun _ => Term.var x₀) := by
    cases jt with
    | ded Y u =>
      obtain ⟨y, rfl⟩ := hpre.varRhs _ (List.mem_append_left _ hjt)
      have hy : (⟨τ₀, x₀⟩ : Sigma α) = ⟨_, y⟩ := by
        simpa [XItem.covered, Val.vars] using hcov
      obtain ⟨rfl, hyv⟩ := Sigma.mk.injEq .. ▸ hy
      obtain rfl : y = x₀ := by simpa using hyv.symm
      exact ⟨Y, rfl⟩
    | _ => exact absurd hcov (by simp [XItem.covered])
  subst hX
  obtain rfl : p = (⟨τ₀, X⟩ : Sigma α) := by simpa [XItem.dedVar] using hkd.symm
  refine ⟨X, hjt, ⟨pubTerm_var X, ?_⟩, ⟨?_, fun q hq => ?_⟩, fun y hy => ?_⟩
  · intro q hq
    rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hq
    exact Or.inr (hq ▸ List.mem_map.mpr ⟨_, hjt, rfl⟩)
  · -- the constraint's variable is no parameter, so it needs none
    rw [maxpar_var]
    have hnp : (⟨τ₀, X⟩ : Sigma α)
        ∉ xPars (Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂) := by
      refine fun hc => hwf.not_mem_xDed hc ?_
      exact List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, hkd⟩
    have h0 : parLevel (Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
        (⟨τ₀, X⟩ : Sigma α) = 0 := by
      by_contra hc
      exact hnp ((parLevel_pos_iff _ (⟨τ₀, X⟩ : Sigma α)).mp (by omega))
    rw [h0]
    exact Nat.zero_le _
  · rw [Term.varFinset_var, Finset.mem_singleton] at hq
    exact hq ▸ hprec
  · -- and a rule's recipe that is a variable is a parameter, which `X` is not
    refine fun hc => hwf.not_mem_xDed ((hstrat _ hit).1 y hy) ?_
    rw [Term.varFinset_var, Finset.mem_singleton] at hc
    exact hc ▸ List.mem_map.mpr ⟨_, List.mem_append_left _ hjt, hkd⟩

end DiscardData

section Shape

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] [Subsingleton ι]

/-- **Why a system fails to be pre-resolved**, in the shape the rules read: either a constraint
asks for an application, or two constraints ask for the same variable. This is Lemma 4.8's hard
half (`xVarRhs_of_not_xStep`, `xDisj_of_not_xStep`) read forwards — there the conclusion was that
some rule applies, here it is the data the rule applies to, because the rule the *solution* dictates
is not the one the syntax offers. -/
theorem exists_dec_of_not_preResolved {Γ : XSystem S α ι} (hwf : XSysWF Γ)
    (hres : ¬ XPreResolved Γ) :
    (∃ (Γ₁ Γ₂ : XSystem S α ι) (τ : S.Srt) (X : α τ) (f : S.Op) (hf : S.resSort f = τ)
      (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
        Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) ∨
      ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (τ : S.Srt) (X₁ X₂ : α τ) (t : Val S α ι τ),
        Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) ∧
          (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩ := by
  classical
  by_cases hvar : ∀ it ∈ Γ, XItem.VarRhs it
  · -- every constraint asks for a variable, so it is the disjointness that fails
    refine Or.inr ?_
    obtain ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hdisj⟩ : ∃ (Γ₁ Γ₂ Γ₃ : XSystem S α ι) (it it' : XItem S α ι),
        Γ = Γ₁ ++ it :: (Γ₂ ++ it' :: Γ₃) ∧ ¬ Disjoint (XItem.covered it) (XItem.covered it') := by
      by_contra hc
      refine hres ⟨hvar, fun Γ₁ Γ₂ Γ₃ it it' hdec => ?_⟩
      by_contra hd
      exact hc ⟨Γ₁, Γ₂, Γ₃, it, it', hdec, hd⟩
    have hmem : it ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    have hmem' : it' ∈ Γ := by
      rw [hdec]
      exact List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨p, hp, hp'⟩ := Set.not_disjoint_iff.mp hdisj
    -- a covered variable makes both items constraints, and on the same variable
    cases it with
    | ded X₁ t₁ =>
      cases it' with
      | ded X₂ t₂ =>
        obtain ⟨x₁, rfl⟩ := hvar _ hmem
        obtain ⟨x₂, rfl⟩ := hvar _ hmem'
        have hx₁ : p = (⟨_, x₁⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp
          exact hp
        have hx₂ : p = (⟨_, x₂⟩ : Sigma α) := by
          simp only [XItem.covered, Val.vars, Set.mem_iUnion, Term.varFinset_var,
            Finset.coe_singleton, Set.mem_singleton_iff, exists_const] at hp'
          exact hp'
        obtain ⟨rfl, hxv⟩ := Sigma.mk.injEq .. ▸ hx₁.symm.trans hx₂
        obtain rfl : x₁ = x₂ := by simpa using hxv
        exact ⟨Γ₁, Γ₂, Γ₃, _, X₁, X₂, _, hdec, fun hc =>
          hwf.bound_ne hdec (p := ⟨_, X₁⟩) rfl (by rw [XItem.bound, ← hc])⟩
      | _ => simp [XItem.covered] at hp'
    | _ => simp [XItem.covered] at hp
  · -- some constraint asks for an application
    refine Or.inl ?_
    obtain ⟨it, hit, hnv⟩ : ∃ it ∈ Γ, ¬ XItem.VarRhs it := by
      by_contra hc
      exact hvar fun it hit => not_not.mp fun hn => hc ⟨it, hit, hn⟩
    obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
    cases it with
    | ded X t =>
      cases ht : t (Classical.arbitrary ι) with
      | var x =>
        exact absurd ⟨x, funext fun i => by
          rw [Subsingleton.elim i (Classical.arbitrary ι), ht]⟩ hnv
      | app f hf us =>
        refine ⟨Γ₁, Γ₂, _, X, f, hf, fun i _ => us i, ?_⟩
        have hshape : t = fun j => Term.app f hf fun i => (fun _ : ι => us i) j := by
          funext j
          rw [Subsingleton.elim j (Classical.arbitrary ι), ht]
        rw [hshape]
    | _ => exact absurd trivial hnv

end Shape

section Below

variable {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The class of values the pre-resolution phase runs in**: closed under passing to a subterm,
read at the one index the encoding reads values at. The thesis names two of these and never the
notion — *every* value, when no quadruple anywhere is missing an equation, and `sst(t₀)`, the strict
subterms of the value a `Relate` step fired at, when the quadruples are missing one only above it.
Only `Coalesce` reads the class, and all it reads is that the arguments of a value in it are in it
(finding 64). -/
def SubClosed (i₀ : ι) (P : SVal S α ι → Prop) : Prop :=
  ∀ (υ ν : S.Srt) (v : Val S α ι υ) (u : Val S α ι ν), SubOrSelf (u i₀) (v i₀) → P ⟨υ, v⟩ →
    P ⟨ν, u⟩

/-- **Every value is a class**, which is the one the progression lemma's second and third cases
run in. -/
theorem subClosed_true (i₀ : ι) : SubClosed i₀ (fun _ : SVal S α ι => True) :=
  fun _ _ _ _ _ _ => trivial

/-- **And the strict subterms of one value are a class**, which is the one its first case runs in:
the thesis' `sst(t₀)`. -/
theorem subClosed_properSubterm (i₀ : ι) {τ₀ : S.Srt} (w : Val S α ι τ₀) :
    SubClosed i₀ fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (w i₀) :=
  fun _ _ _ _ hsub hv => IsProperSubterm.of_subOrSelf hsub hv

/-- **And the `R`-reduced values are a class**, which is the one the thesis reads `Rfun` at
throughout: "pour tout `t` clos `R`-réduit". A subterm of a reduced term is reduced
(`Normal.of_isProperSubterm`). -/
theorem subClosed_normal [Subsingleton ι] (i₀ : ι) (R : Rules S α) :
    SubClosed i₀ fun q : SVal S α ι => ∀ i, Normal R (q.2 i) := by
  intro _ _ v u hsub hv i
  rw [Subsingleton.elim i i₀]
  exact normal_of_mem_subterms (hv i₀) (mem_subterms_of_subOrSelf hsub)

/-- **An intersection of classes is a class.** -/
theorem SubClosed.and {i₀ : ι} {P Q : SVal S α ι → Prop} (hP : SubClosed i₀ P)
    (hQ : SubClosed i₀ Q) : SubClosed i₀ fun q => P q ∧ Q q :=
  fun υ ν v u hsub h => ⟨hP υ ν v u hsub h.1, hQ υ ν v u hsub h.2⟩

/-- **An argument of a value of the class is one too**, which is the form the dispatch of the three
rules asks for it in. -/
theorem SubClosed.arg {i₀ : ι} {P : SVal S α ι → Prop} (h : SubClosed i₀ P) :
    ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩ :=
  fun υ _f hf us hP i =>
    h υ _ _ _ (SubOrSelf.proper (IsProperSubterm.direct hf (fun k => us k i₀) i)) hP

variable [Subsingleton ι]

/-- **The class travels along a step's `nps` transfer.** Lemma 4.15(i) says a pre-resolution step
leaves not pre-resolved only *instances* of what was not pre-resolved before, so a class the old
values lie in holds of the new ones too — the step's unifier costing nothing, the assignment
absorbing it. -/
theorem SubClosed.valsIn {i₀ : ι} {P : SVal S α ι → Prop} (hP : SubClosed i₀ P)
    {μ : Subst S α α} {T T' : Set (XVal S α ι)} (hlv : compFo μ lv = lv)
    (h : ValsIn T (valImg μ T'))
    (hbound : ∀ q ∈ T', P ⟨q.1, Val.isubst lv q.2⟩) :
    ∀ q ∈ T, P ⟨q.1, Val.isubst lv q.2⟩ := by
  intro q hq
  obtain ⟨t, ht, i', hmem⟩ := h q hq i₀
  obtain ⟨p, hp, rfl⟩ := ht
  rw [Subsingleton.elim i' i₀] at hmem
  -- the new value is a node of the old one's image, which the assignment reads as the old one
  have hsub := SubOrSelf.subst (subOrSelf_of_mem_subterms hmem) (fun υ y => lv υ y i₀)
  have hval : Val.isubst lv (Val.isubst (diag μ) p.2) i₀ = Val.isubst lv p.2 i₀ := by
    rw [isubst_diag, hlv]
  rw [show (Val.isubst (diag μ) p.2 i₀).subst (fun υ y => lv υ y i₀)
      = Val.isubst lv (Val.isubst (diag μ) p.2) i₀ from rfl, hval] at hsub
  exact hP p.1 q.1 _ _ hsub (hbound p hp)

end Below


section BelowEmpty

variable [Kinds S] [DecidableEq (Sigma α)] {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And so does the emptiness of the sets below it**: the inequality of the third component is
pointwise, so a set that was empty stays empty — which is how the thesis' `Rfun* ⊆ Rfun*` is read
here (finding 64). -/
theorem rSet_eq_empty_of_rFun_le {Γ Δ : XSystem S α ι} {rc' : Subst S α α}
    (hfin : RFinite Γ rc lv) (hfin' : RFinite Δ rc' lv) (hle : rFun Δ rc' lv ≤ rFun Γ rc lv)
    {ν : S.Srt} {u : Val S α ι ν} (h : rSet Γ rc lv u = ∅) : rSet Δ rc' lv u = ∅ := by
  have hcard : rFun Δ rc' lv ⟨ν, u⟩ ≤ rFun Γ rc lv ⟨ν, u⟩ := Finsupp.le_def.mp hle ⟨ν, u⟩
  rw [rFun_apply Δ hfin', rFun_apply Γ hfin, h] at hcard
  simp only [Set.ncard_empty, Nat.le_zero] at hcard
  exact (Set.ncard_eq_zero (hfin'.sets ⟨ν, u⟩)).mp hcard

/-- **What the pre-resolution phase needs beyond the invariant**: a list of equations it reads
`Rfun*` over, no quadruple at a value of the class missing one of them, and the class holding of
every value the system leaves not pre-resolved. The thesis states the triple twice over — once with
`Ψ` the system's own equations and the class everything, where `Relate` has been run to exhaustion,
and once with `Ψ` the equations from before the `Relate` step and the class `sst(t₀)`, where the two
last conditions are `eq:rfun_zero_relate` and `cor:appl_relate`. -/
structure XPreData (P : SVal S α ι → Prop) (Ψ Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop where
  /-- The equations are the system's own, and totally stratified. -/
  eqns : XEqnsOk Ψ Γ
  /-- No quadruple at a value of the class is missing one of them. -/
  empty : ∀ q : SVal S α ι, P q → rStar Γ rc lv (xFactsStrat Γ) Ψ q.2 = ∅
  /-- And everything the system leaves not pre-resolved is in the class. -/
  nps : ∀ q ∈ xNps Γ, P ⟨q.1, Val.isubst lv q.2⟩

/-- **The same with the list of equations left to the phase to choose**, which is what the run
carries: each step replaces it by its own image. -/
def XPreRun (P : SVal S α ι → Prop) (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop :=
  ∃ Ψ : XSystem S α ι, XPreData P Ψ Γ rc lv

/-- **Fewer equations, more missing quadruples**, so what the phase carries is stronger than what
`R(λ,Σ,t)` asks: the emptiness at the system's own equations follows. -/
theorem XPreData.rSet_eq_empty {P : SVal S α ι → Prop} {Ψ Γ : XSystem S α ι}
    (h : XPreData P Ψ Γ rc lv) {q : SVal S α ι} (hq : P q) : rSet Γ rc lv q.2 = ∅ :=
  Set.subset_eq_empty (rStar_anti_eqns fun _ _ _ _ hm => h.eqns.mem _ _ _ _ hm) (h.empty q hq)

/-- **And so does the run's.** -/
theorem XPreRun.rSet_eq_empty {P : SVal S α ι → Prop} {Γ : XSystem S α ι}
    (h : XPreRun P Γ rc lv) {q : SVal S α ι} (hq : P q) : rSet Γ rc lv q.2 = ∅ := by
  obtain ⟨Ψ, h⟩ := h
  exact h.rSet_eq_empty hq

/-- **Where no quadruple anywhere is missing an equation, the class is everything and the equations
are the system's own**: the form the progression lemma's second and third cases have. -/
theorem xPreRun_true {Γ : XSystem S α ι} (htot : XTotStratEqns Γ)
    (h : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) : XPreRun (fun _ => True) Γ rc lv :=
  ⟨Γ.filter XItem.isEqn, xEqnsOk_self htot,
    fun q _ => by rw [rStar_filter_isEqn]; exact h q, fun _ _ => trivial⟩

end BelowEmpty

section Coalesced

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **And two constraints asking for one value are settled by `Coalesce`**: the recipe that needs
more parameters is replaced by the other, which the equations the system already has identify it
with. The semantic condition is `hempty` — no quadruple is missing an equation — and it is where
this reading is coarser than the thesis', whose `Rfun(λ,Σ,t) = ∅` is asked only of the subterms of
one value. -/
theorem exists_pre_step_of_same (i₀ : ι) {Γ Γ₁ Γ₂ Γ₃ Ψ : XSystem S α ι} {τ : S.Srt}
    {X₁ X₂ : α τ} {t : Val S α ι τ} {F : Set (XFact S α ι)}
    (hdec : Γ = Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hrc : RcOk rc Γ) (htot : XTotStratSys Γ)
    (heqn : XEqnsOk Ψ Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅)
    (hPt : P ⟨τ, Val.isubst lv t⟩)
    (hdedF : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Γ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧ XDed F N w)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv) ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsStrat Δ) Ψ' u = ∅ := by
  subst hdec
  have hitX₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hitX₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
    List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_self ..)))
  -- the two constraints make the value one the rules can fire at
  have hnps : (⟨τ, t⟩ : XVal S α ι) ∈ xNps (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    Or.inr ⟨X₁, X₂, hitX₁, hitX₂, fun hc => hne (by rw [hc])⟩
  have hdedt : ∀ Y : α τ, XItem.ded Y t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      ∃ (N : Term S α τ) (w : Val S α ι τ), N.subst rc = rc τ Y ∧
        Val.isubst lv w = Val.isubst lv t ∧ XDed F N w :=
    fun Y hit => hdedF τ Y t hit hnps
  have hstep : XStep (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))
      (some (xSubstSo (oneSubst X₂ (Term.var X₁))
        (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) := .coalesce hne
  have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
  have hveqn : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) →
      ∀ p ∈ A.varFinset ∪ B.varFinset, p ∉ Zs →
        p ∈ xPars (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) ∨
          p ∈ xDed (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
    fun _ _ _ _ hit p hp hZ => mem_pars_or_ded_of_mem_eqn hwf hit hp hZ
  obtain ⟨-, rc', hrc', hsat', hle, hr, hmaxpar, havoid', hrstar⟩ :=
    comp_coalesce rfl hne hwf hstrat hrc htot heqn.mem heqn.tot
    hwfrc hveqn havoid hPclosed hempty hPt hdedt
    (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) (rFinite_all i₀ _ rc lv)
    (fun rc'' => rFinite_all i₀ _ rc'' lv) htot' (xLevelsOk_coalesce hwf) hsat
  have hlev := xLevelsOk_coalesce (ι := ι) (X₁ := X₁) (X₂ := X₂) (t := t) hwf
  refine ⟨_, rc', hstep, hrc', hsat', hle, hr, MultiLe.of_le tMulti_le_coalesce, ?_, ?_,
    ⟨Term.idSubst, ?_, compFo_id lv⟩, xSubstSo (oneSubst X₂ (Term.var X₁)) Ψ,
    ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩, fun υ u h₀ => ?_⟩
  · -- the levels are the old ones, and the recipes need no more parameters than before
    intro p hp
    obtain ⟨hpΓ, hpX₂⟩ := mem_xDed_coalesce hwf hp
    rw [maxpar_congr_levels hlev, dedLevel_coalesce hpX₂]
    exact le_trans (hmaxpar p) (hwfrc p hpΓ)
  · -- and the equations are the old ones, their bound variables included
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem
    refine havoid' Zs υ A₁ B₁ ?_
    rcases List.mem_append.mp hmem₁ with h | h
    · exact List.mem_append_left _ h
    · rcases List.mem_cons.mp h with heq | h
      · exact absurd heq (by simp)
      · rcases List.mem_append.mp h with h | h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
        · rcases List.mem_cons.mp h with heq | h
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ h)))
  · rw [valImg_id]
    exact ValsIn.of_subset xNps_coalesce
  · -- the equations the phase carries travel to the system the step leaves
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    exact eqn_mem_coalesce (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
  · -- and stay totally stratified, the record being legal at the arities
    intro Zs υ A B hmem
    obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
    have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
    have hZs : Zs ∈ xBinders (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      ⟨υ, A₁, B₁, hmemΓ⟩
    refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) hlev (xRecordOk_coalesce' hwf)
      (soAvoids_oneSubst hwf (mem_xDed_of_mem hitX₂) hZs fun q hq => ?_) (fun q hq => ?_)
      (heqn.tot Zs υ A₁ B₁ hmem₁)
    · rw [Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact fun hc => not_mem_xDed_of_binder hwf hZs hc (mem_xDed_of_mem hitX₁)
    · by_cases hqZ : q ∈ Zs
      · exact Or.inr (Or.inr hqZ)
      · exact (hveqn Zs υ A₁ B₁ hmemΓ q hq hqZ).imp id Or.inl
  · -- and the quadruples they leave missing are the images of the old ones, so none
    refine Set.subset_eq_empty (hrstar υ u) ?_
    rw [h₀]
    exact Set.image_empty _

end Coalesced

section Dispatch

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A constraint whose right-hand side is an application is settled by `Imitate` or `Project`**,
and which of the two is read off the solution (`xDed_ded_cases`): the constraint's derivation either
reads a rule of the frame, and then `Project` unifies the constraint's value with the rule's; or it
applies the symbol to recipes deriving the arguments' values, and then `Imitate` hands those recipes
to fresh variables. `Fail` is the third possibility, which `comp_fail` excludes, so nothing else can
happen. The assignment of recipes moves only in the second case, and only at the fresh variables —
which is why the measure is read at the old one through `measOf_congr_rc`. -/
theorem exists_pre_step_of_app (i₀ : ι) {Γ Γ₁ Γ₂ Ψ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {f : S.Op} {hf : S.resSort f = τ} {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hdec : Γ = Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (heqn : XEqnsOk Ψ Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv ∧
        ∀ (τ₀ : S.Srt) (t₀ : Val S α ι τ₀),
          (∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι)) →
          (∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z) →
          (∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
            ∀ (i : ι) (y : α υ), u i ≠ Term.var y) →
          ValsInStrict (xNps Δ) (valImg μ {(⟨τ₀, t₀⟩ : XVal S α ι)})) ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsStrat Δ) Ψ' u = ∅ := by
  subst hdec
  have hit : XItem.ded X (fun j => Term.app f hf fun i => ts i j)
      ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  rcases xDed_ded_cases hsat hit with hmem | ⟨hpub, Ns, hNs, hded⟩
  · -- the derivation reads a rule of the frame: `Project`, with the rule's own value
    obtain ⟨M, t, hrule, hXrc, heq⟩ := exists_xRule_of_mem_xFacts hrc hmem
    obtain ⟨hleg, hXM, hcovt, μ, xs, hunif, hμ, hsupp, hxs, hnd, hfresh, himg, hvars, hlv⟩ :=
      exists_project_data hwf hstrat hrc hsat hsep hrule (xTotStrat_of_xRule htot hrule) hXrc
        heq
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
          ++ xRecordsFo xs μ)) :=
      .project hf ts hrule hleg hXM hcovt hunif hμ hsupp hxs hnd hfresh himg hvars
    have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
    obtain ⟨-, hsat', hle, hr, hrstar⟩ := comp_project hf ts hwf hrule hleg hXM hcovt hunif hμ
      hsupp hxs hnd hfresh himg hvars hXrc hlv (rFinite_all i₀ _ rc lv) (rFinite_all i₀ _ rc lv)
      htot htot' (xLevelsOk_project hwf) hsat
    have hXd : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨_, rc, hstep, ?_, hsat', hle, hr, MultiLe.of_le (tMulti_le_project hlv), ?_, ?_,
      ⟨μ, xNps_project hunif hsupp hxs, hlv, fun _ _ hsingle hone hΦ =>
        xNps_strict_project rfl hwf hsingle hone hΦ hrule hunif hsupp hxs⟩,
      xSubstSo (oneSubst X M) Ψ, ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩, fun υ u h₀ => ?_⟩
    · intro p hp
      rw [xPars_project (t₀ := fun j => Term.app f hf fun i => ts i j)] at hp
      exact hrc p hp
    · -- the levels are the old ones, and the assignment has not moved
      intro p hp
      obtain ⟨hpΓ, hpX⟩ := mem_xDed_project hwf hp
      rw [maxpar_project (t₀ := fun j => Term.app f hf fun i => ts i j) (xs := xs),
        dedLevel_project (t₀ := fun j => Term.app f hf fun i => ts i j) hpX]
      exact hwfrc p hpΓ
    · -- and the equations are the images of the old ones, bound variables and all
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁⟩ := exists_eqn_of_mem_project hmem
      obtain ⟨A₂, B₂, hmem₂, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem₁
      refine havoid Zs υ A₂ B₂ ?_
      rcases List.mem_append.mp hmem₂ with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with heq | h
        · exact absurd heq (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
    · -- the equations the phase carries travel to the system the step leaves
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      exact eqn_mem_project (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
    · -- and stay totally stratified, the recipe the step records being legal at its position
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
      have hZs : Zs ∈
          xBinders (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
        ⟨υ, A₁, B₁, hmemΓ⟩
      refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) (xLevelsOk_project hwf)
        (xRecordOk_project hwf (xSysWF_of_step hwf hstep) hleg (xLevelsOk_project hwf))
        (soAvoids_oneSubst hwf hXd hZs fun q hq => ?_) (fun q hq => ?_)
        (heqn.tot Zs υ A₁ B₁ hmem₁)
      · rcases hleg.2 (Finset.mem_coe.mpr hq) with hqp | hqd
        · exact fun hc => not_mem_xPars_of_binder hwf hZs hc
            (by rw [xPars_append]; exact Or.inl hqp)
        · exact fun hc => not_mem_xDed_of_binder hwf hZs hc
            (by rw [xDed_append]; exact Or.inl hqd)
      · by_cases hqZ : q ∈ Zs
        · exact Or.inr (Or.inr hqZ)
        · exact (mem_pars_or_ded_of_mem_eqn hwf hmemΓ hq hqZ).imp id Or.inl
    · -- and the quadruples they leave missing are the images of the old ones, so none
      refine Set.subset_eq_empty (hrstar Ψ υ u) ?_
      rw [h₀]
      exact Set.image_empty _
  · -- the derivation applies the symbol: `Imitate`, the arguments' recipes going to fresh variables
    obtain ⟨Xs, hXs, hXsnd⟩ := exists_fresh_family (fun i => S.argSort f i)
      (xVars_finite (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    obtain ⟨rc₁, hagree, hmove, hrc₁, hX, hnew⟩ :=
      exists_imitate_data hrc hsat hXs hXsnd hNs hded
    have hstep : XStep (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)
        (some (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
          (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
            XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂))) :=
      .imitate hf hpub Xs ts hXs hXsnd
    have htot' := xTotStratSys_of_step hwf (xSysWF_of_step hwf hstep) hstrat hstep htot
    obtain ⟨-, hsat', hle, hr, hrstar⟩ := comp_imitate hf hpub Xs hwf hXs hXsnd hX hnew
      (rFinite_all i₀ _ rc₁ lv) (rFinite_all i₀ _ rc₁ lv) htot htot'
      (xLevelsOk_imitate hwf hXs) (hsat.congr_rc hagree)
    have hlev := xLevelsOk_imitate (ι := ι) hwf hXs
    have hXd : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨_, rc₁, hstep, ?_, hsat', ?_, ?_, tMulti_le_imitate, ?_, ?_,
      ⟨Term.idSubst, ?_, compFo_id lv,
        fun _ _ hsingle hone _ => xNps_strict_imitate rfl hwf hsingle hone⟩,
      xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i))) Ψ,
      ⟨isEqn_substSo heqn.isEqn, ?_, ?_⟩, fun υ u h₀ => ?_⟩
    · intro p hp
      rw [xPars_substSo, xPars_imitate] at hp
      exact hrc₁ p hp
    · rw [← measOf_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) hagree]
      exact hle
    · rw [← rFun_congr_rc (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) hagree]
      exact hr
    · -- the old constraints keep their arity, and the fresh ones get the resolved one's
      intro p hp
      rw [maxpar_congr_levels hlev]
      rcases mem_xDed_imitate hwf hp with ⟨hpΓ, hpX⟩ | ⟨i, rfl⟩
      · have hpv : p ∈ xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
          mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))
        rw [hagree p hpv, dedLevel_imitate hpX fun i hc => hXs i (hc ▸ hpv)]
        exact hwfrc p hpΓ
      · rw [dedLevel_imitate_fresh hwf hXs i]
        refine le_trans ?_ (hwfrc _ hXd)
        rw [← hagree _ (mem_xVars_of_mem_xIntro
          (xBound_subset_xIntro _ (xDed_subset_xBound _ hXd))), hX]
        refine maxpar_le_of_mem_subterms (q := ⟨S.argSort f i, rc₁ (S.argSort f i) (Xs i)⟩) ?_
        rw [Term.subterms_app]
        exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩)
    · -- and the equations are the old ones, read under an assignment that has not moved on them
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, -, -⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hold : (XItem.eqn Zs A₁ B₁ : XItem S α ι)
          ∈ Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ := by
        rcases List.mem_append.mp hmem₁ with h | h
        · rcases List.mem_append.mp h with h | h
          · exact List.mem_append_left _ h
          · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
            exact absurd hi (by simp)
        · rcases List.mem_cons.mp h with heq | h
          · exact absurd heq (by simp)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      refine soAvoids_imitate hmove hX
        (hagree _ (mem_xVars_of_mem_xIntro
          (xBound_subset_xIntro _ (xDed_subset_xBound _ hXd))))
        (not_mem_binders_of_bound hwf rfl hold)
        (fun i hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hold hc)))
        (havoid Zs υ A₁ B₁ hold)
    · rw [valImg_id]
      exact xNps_imitate
    · -- the equations the phase carries travel to the system the step leaves
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      exact eqn_mem_imitate (List.mem_map.mpr ⟨_, heqn.mem Zs υ A₁ B₁ hmem₁, rfl⟩)
    · -- and stay totally stratified, the fresh variables carrying the resolved one's arity
      intro Zs υ A B hmem
      obtain ⟨A₁, B₁, hmem₁, rfl, rfl⟩ := exists_eqn_of_mem_xSubstSo hmem
      have hmemΓ := heqn.mem Zs υ A₁ B₁ hmem₁
      have hZs : Zs ∈
          xBinders (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
        ⟨υ, A₁, B₁, hmemΓ⟩
      refine xTotStratEqn_subst (xSysWF_of_step hwf hstep) hlev
        (xRecordOk_imitate hwf hXs hlev)
        (soAvoids_oneSubst hwf hXd hZs fun q hq => ?_) (fun q hq => ?_)
        (heqn.tot Zs υ A₁ B₁ hmem₁)
      · rw [Term.varFinset_app, Finset.mem_biUnion] at hq
        obtain ⟨i, -, hq⟩ := hq
        rw [Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        exact fun hc => hXs i (mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hmemΓ hc))
      · by_cases hqZ : q ∈ Zs
        · exact Or.inr (Or.inr hqZ)
        · exact (mem_pars_or_ded_of_mem_eqn hwf hmemΓ hq hqZ).imp id Or.inl
    · -- and the quadruples they leave missing are the images of the old ones, so none
      refine Set.subset_eq_empty (hrstar Ψ υ u) ?_
      rw [rStar_congr_rc heqn.sub
        (fun _ hq => varFinset_subset_of_mem_xFactsStrat hwf hq) hagree, h₀]
      exact Set.image_empty _

/-- **A satisfied system that is not pre-resolved admits a pre-resolution step**, keeping a solution
and without raising the measure: Lemma 4.8 says which shape the system has, and the three lemmas
settle each shape. This is the dispatch `lem:comp_prio` runs the priority phase on. -/
theorem exists_pre_step_of_not_preResolved (i₀ : ι) {Γ Ψ : XSystem S α ι}
    {F : Set (XFact S α ι)}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ)
    (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    {P : SVal S α ι → Prop}
    (hPclosed : ∀ (υ : S.Srt) (f : S.Op) (hf : S.resSort f = υ)
      (us : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)),
      P ⟨υ, fun j => Term.app f hf fun i => us i j⟩ → ∀ i, P ⟨S.argSort f i, us i⟩)
    (hempty : ∀ q : SVal S α ι, P q → rStar Γ rc lv F Ψ q.2 = ∅)
    (hPnps : ∀ q ∈ xNps Γ, P ⟨q.1, Val.isubst lv q.2⟩)
    (hdedF : ∀ (υ : S.Srt) (Y : α υ) (u : Val S α ι υ), XItem.ded Y u ∈ Γ →
      (⟨υ, u⟩ : XVal S α ι) ∈ xNps Γ →
      ∃ (N : Term S α υ) (w : Val S α ι υ), N.subst rc = rc υ Y ∧
        Val.isubst lv w = Val.isubst lv u ∧ XDed F N w)
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv) ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsStrat Δ) Ψ' u = ∅ := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, hdec⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hdec, hne⟩
  · obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, hvals, hΨ'⟩ :=
      exists_pre_step_of_app i₀ hdec hwf hstrat htot hrc hsat hsep hwfrc havoid heqn
    exact ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids,
      ⟨hvals.imp fun μ h => ⟨h.1, h.2.1⟩, hΨ'⟩⟩
  · have hPt : P ⟨τ, Val.isubst lv t⟩ := by
      refine hPnps ⟨τ, t⟩ (Or.inr ⟨X₁, X₂, ?_, ?_, fun hc => hne (by rw [hc])⟩)
      · rw [hdec]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      · rw [hdec]
        exact List.mem_append_right _
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_self ..)))
    exact exists_pre_step_of_same i₀ hdec hne hwf hstrat hrc htot heqn hwfrc havoid
      hPclosed hempty hPt hdedF hsat

/-- **The dispatch where no quadruple anywhere is missing an equation**, which is the form the
progression lemma's second and third cases have, `Relate` having been run to exhaustion. -/
theorem exists_pre_step_of_rSet_empty (i₀ : ι) {Γ : XSystem S α ι}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (htoteqn : XTotStratEqns Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅)
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∃ μ : Subst S α α, ValsIn (xNps Δ) (valImg μ (xNps Γ)) ∧ compFo μ lv = lv) ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rSet Γ rc lv u = ∅ →
          rStar Δ rc' lv (xFactsStrat Δ) Ψ' u = ∅ := by
  obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, hvals, Ψ', heq', htr⟩ :=
    exists_pre_step_of_not_preResolved i₀ hwf hstrat htot (Ψ := Γ.filter XItem.isEqn)
      (xEqnsOk_self htoteqn) hrc hsat hsep hwfrc havoid (P := fun _ => True)
      (F := xFactsStrat Γ) (fun _ _ _ _ _ _ => trivial)
      (fun q _ => by rw [rStar_filter_isEqn]; exact hempty q) (fun _ _ => trivial)
      (fun _ _ _ hit _ => exists_syn_strat_of_sat htot hrc hsat hit) hres
  refine ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, hvals, Ψ', heq',
    fun υ u h₀ => htr υ u ?_⟩
  rw [rStar_filter_isEqn]
  exact h₀

/-- **The first pre-resolution step of the phase a `Relate` step opens.** `Relate` leaves exactly
one value not pre-resolved and exactly one constraint asking for it, so `Coalesce` — the one rule
that reads the class — cannot fire, and the step asks nothing of the quadruples at all. What it
leaves not pre-resolved is *strictly* below that value, which is Lemma 4.15(ii), so the rest of the
phase runs in the class `sst(t₀)`, where `eq:rfun_zero_relate` is what the thesis has. That is the
step the thesis never writes down: `cor:appl_relate` is stated for a run of **one or more** rules,
and this is why the first of them needs no hypothesis. -/
theorem exists_pre_step_of_single (i₀ : ι) {Γ Ψ : XSystem S α ι} {τ₀ : S.Srt}
    {t₀ : Val S α ι τ₀}
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hwfrc : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) ∧
      (∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p) ∧
      (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
        (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) ∧
      (∀ q ∈ xNps Δ, IsProperSubterm (Val.isubst lv q.2 i₀) (Val.isubst lv t₀ i₀)) ∧
      ∃ Ψ' : XSystem S α ι, XEqnsOk Ψ' Δ ∧
        ∀ (υ : S.Srt) (u : Val S α ι υ), rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅ →
          rStar Δ rc' lv (xFactsStrat Δ) Ψ' u = ∅ := by
  rcases exists_dec_of_not_preResolved hwf hres with
    ⟨Γ₁, Γ₂, τ, X, f, hf, ts, hdec⟩ | ⟨Γ₁, Γ₂, Γ₃, τ, X₁, X₂, t, hdec, hne⟩
  · obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids,
      ⟨μ, -, hlv, hstrict⟩, hΨ'⟩ :=
      exists_pre_step_of_app i₀ hdec hwf hstrat htot hrc hsat hsep hwfrc havoid heqn
    refine ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, fun q hq => ?_, hΨ'⟩
    obtain ⟨j, hj⟩ := isProperSubterm_of_valsInStrict hlv (hstrict τ₀ t₀ hsingle hone hΦ) hq i₀
    rwa [Subsingleton.elim j i₀] at hj
  · -- `Coalesce`'s shape is two constraints on one value, and only one constraint asks for `t₀`
    exfalso
    subst hdec
    have hmem₁ : XItem.ded X₁ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_self ..)
    have hmem₂ : XItem.ded X₂ t ∈ Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_self ..)))
    have hnps : (⟨τ, t⟩ : XVal S α ι) ∈
        xNps (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) :=
      Or.inr ⟨X₁, X₂, hmem₁, hmem₂, fun hc => hne (by rw [hc])⟩
    have heq := hsingle _ hnps
    rw [Sigma.mk.injEq] at heq
    obtain ⟨rfl, heq2⟩ := heq
    have ht : t = t₀ := eq_of_heq heq2
    subst ht
    exact hne (by rw [hone X₁ X₂ hmem₁ hmem₂])

end Dispatch

section Invariant

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **What the three lemmas ask of the system and of the assignment, bar Proposition 4.29**,
gathered: this is the invariant the pre-resolution phase carries. Six of the eight conditions are
about the system alone and two are about the pair — the arity bound on the recipes and their
avoidance of the equations' bound variables, which the thesis never states because its
`θ, λ ⊨ Σ` is a solution of a *reachable* system.

Proposition 4.29 is **not** here, and that is finding 69: the equation a `Relate` or a `Context`
step records is not totally stratified until the constraint it created is resolved, so the phase
those steps open cannot carry it. What it carries instead is the list of equations it reads `Rfun*`
over (`XEqnsOk`), and Proposition 4.29 comes back at the pre-resolved end. -/
structure XPhaseOkBut (Γ : XSystem S α ι) (rc : Subst S α α) : Prop where
  /-- The system is well formed, which is §4.3's stratification invariant. -/
  wf : XSysWF Γ
  /-- And stratified in the sense of Proposition 4.19. -/
  strat : XStrat Γ
  /-- Its environment rules are totally stratified (Proposition 4.28). -/
  tot : XTotStratSys Γ
  /-- §4.1's kinds of variable are separated (finding 53). -/
  sep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ
  /-- And what the system leaves not pre-resolved sits inside what it normalises (Lemma 4.15). -/
  nps : XNpsOk Γ
  /-- No value mentions a variable the records have resolved, which with well-formedness is all
  `XSigmaOk` asks (`xSigmaOk_of_vals`). -/
  vals : XValsOk Γ
  /-- Each recipe needs no more parameters than its constraint's arity. -/
  levels : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p
  /-- And none of them mentions an equation's bound variables. -/
  avoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
    (XItem.eqn Zs A B : XItem S α ι) ∈ Γ → SoAvoids rc Zs

/-- **And with Proposition 4.29 as well**: this is what `Discard` needs, and what a phase opened by
a rule that records no equation keeps throughout. -/
structure XPhaseOk (Γ : XSystem S α ι) (rc : Subst S α α) : Prop extends
    XPhaseOkBut Γ rc where
  /-- The system's equations are totally stratified (Proposition 4.29). -/
  toteqn : XTotStratEqns Γ

/-- **And `σ` is well formed**, which is what `XSigmaOk` says: its other conditions are
well-formedness read at the item (`xSigmaOk_of_vals`). -/
theorem XPhaseOkBut.sigma {Γ : XSystem S α ι} {rc : Subst S α α} (h : XPhaseOkBut Γ rc) :
    XSigmaOk Γ := xSigmaOk_of_vals h.wf h.vals

theorem XPhaseOk.sigma {Γ : XSystem S α ι} {rc : Subst S α α} (h : XPhaseOk Γ rc) :
    XSigmaOk Γ := h.toXPhaseOkBut.sigma

/-- **`Discard` keeps it too**, which is what lets the priority phase run the four rules: the rule
it reads becomes an equation, so the levels do not move (`xLevelsOk_discard`), no value appears, and
the equation it records binds nothing — `SoAvoids θ []` holding of any assignment. -/
theorem XPhaseOk.discard {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {M N : Term S α τ}
    {t : Val S α ι τ} {rc rc' : Subst S α α} (h : XPhaseOk (Γ₁ ++ XItem.know M t :: Γ₂) rc)
    (hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) N t) (hN : XRecipeOpen Γ₁ N)
    (hprec : XPrec (Γ₁ ++ XItem.know M t :: Γ₂) N M)
    (hmaxpar : ∀ p : Sigma α, maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc' p.1 p.2)
      ≤ maxpar (Γ₁ ++ XItem.eqn [] N M :: Γ₂) (rc p.1 p.2))
    (havoid' : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ (Γ₁ ++ XItem.know M t :: Γ₂) → SoAvoids rc' Zs) :
    XPhaseOk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) rc' := by
  have hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := h.wf.discard hN
  refine ⟨⟨hwf', h.strat.discard, xTotStratSys_discard h.wf hwf' h.tot,
    ?_, xNpsOk_discard h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α)) (.discard hded hN hprec)),
    ?_, ?_⟩, xTotStratEqns_discard h.wf hwf' hprec h.tot h.toteqn⟩
  · -- the rule it reads carries the only value that disappears
    refine sep_of_items (fun jt hjt => ?_) (fun jt hjt p hp => Or.inl ?_) h.sep
    · rcases List.mem_append.mp hjt with hj | hj
      · exact valVars_subset_xValVars (List.mem_append_left _ hj)
      · rcases List.mem_cons.mp hj with rfl | hj
        · simp [XItem.valVars]
        · exact valVars_subset_xValVars (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    · rcases List.mem_append.mp hjt with hj | hj
      · exact mem_xIntro_of_mem (List.mem_append_left _ hj) hp
      · rcases List.mem_cons.mp hj with rfl | hj
        · rw [XItem.intro_eqn] at hp
          exact absurd hp (by simp)
        · exact mem_xIntro_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hj)) hp
  · -- the levels are the old ones, item for item
    intro p hp
    have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know (ι := ι) M t)
      (it' := XItem.eqn [] N M) rfl rfl
    have hdedlev : dedLevel (Γ₁ ++ XItem.eqn [] N M :: Γ₂) p
        = dedLevel (Γ₁ ++ XItem.know M t :: Γ₂) p := dedLevel_forall₂ hf p
    have hpold : p ∈ xDed (Γ₁ ++ XItem.know (ι := ι) M t :: Γ₂) := by
      rw [xDed_eq_of_dedVar_none (it := XItem.know (ι := ι) M t) rfl Γ₁ Γ₂]
      rwa [xDed_eq_of_dedVar_none (it := XItem.eqn (ι := ι) [] N M) rfl Γ₁ Γ₂] at hp
    refine le_trans (hmaxpar p) ?_
    rw [maxpar_congr_levels (xLevelsOk_discard (ι := ι) (M := M) (N := N) (t := t)), hdedlev]
    exact h.levels p hpold
  · -- and the equation it records binds nothing
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · exact havoid' Zs υ A B (List.mem_append_left _ hj)
    · rcases List.mem_cons.mp hj with heq | hj
      · obtain ⟨rfl, hZs, -, -⟩ := XItem.eqn.injEq .. ▸ heq
        subst hZs
        exact ⟨fun p hp => absurd hp (by simp), fun υ y _ p _ => by simp⟩
      · exact havoid' Zs υ A B (List.mem_append_right _ (List.mem_cons_of_mem _ hj))

/-- **`Constrain` keeps the whole invariant**, Proposition 4.29 included: it records no equation,
only the first-order solution of the equality it solves, so the equations are the old ones read
under a unifier the assignment absorbs. The arities do not move either — the item it removes is an
equality constraint, which has neither a parameter nor a constraint variable
(`dedLevel_constrain`) — and the assignment of recipes does not move at all, so the avoidance is
the old one read at the old equations. -/
theorem XPhaseOk.constrain {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} {xs : List (Sigma α)} {rc : Subst S α α}
    (h : XPhaseOk (Γ₁ ++ XItem.eq u v :: Γ₂) rc)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧
      q ∉ xSolved (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v) :
    XPhaseOk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) rc := by
  have hwf' := h.wf.constrain (μ := μ) hxsnd hxsfresh
  refine ⟨⟨hwf', xStrat_constrain h.strat, xTotStratSys_constrain h.wf hwf' h.tot,
    sep_constrain hsupp hxs (fun p hp q hq => (hμimg p hp q hq).1) hμvars h.sep,
    xNpsOk_constrain hunif hsupp hxs h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α))
      (.constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars)), ?_, ?_⟩,
    xTotStratEqns_constrain h.wf hwf' h.toteqn⟩
  · -- the constraints and their arities are the old ones
    intro p hp
    have hpΓ := mem_xDed_constrain (u := u) hp
    have hpΓ' : p ∈ xDed (Γ₁ ++ XItem.eq u v :: Γ₂) := by
      obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hpΓ
      rcases List.mem_append.mp hjt with hk | hk
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hk, hjd⟩
      · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ (List.mem_cons_of_mem _ hk), hjd⟩
    rw [maxpar_congr_levels xLevelsOk_constrain, dedLevel_constrain (v := v) hpΓ]
    exact h.levels p hpΓ'
  · -- and the equations are the old ones, read under an assignment that has not moved
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · have hj' := mem_eqn_of_mem_xSubstFo hj
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact h.avoids Zs υ A B (List.mem_append_left _ hk)
        · exact h.avoids Zs υ A B (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
      · simp at hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

/-- **And the equations it inherits are the ones it reads `Rfun*` over**: the step appends, so the
levels do not move at any variable an old equation mentions — the one it introduces is fresh — and
Proposition 4.29 travels to each of them. The equation the step *records* is not among them, which
is the point (finding 69). -/
theorem xEqnsOk_relate {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hwf : XSysWF Γ) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (htot : XTotStratEqns Γ) :
    XEqnsOk (Γ.filter XItem.isEqn)
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine ⟨fun it hit => (List.mem_filter.mp hit).2,
    fun Zs υ A B hit => List.mem_append_left _ (List.mem_filter.mp hit).1,
    fun Zs υ A B hit p hp hpZ => ?_⟩
  have hmem := (List.mem_filter.mp hit).1
  have hvars := mem_pars_or_ded_of_mem_eqn hwf hmem hp hpZ
  have hpne : p ≠ (⟨τ, X₀⟩ : Sigma α) := by
    refine fun hc => hX₀ (hc ▸ mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ ?_))
    rcases hvars with hpp | hpd
    · exact xPars_subset_xBound _ hpp
    · exact xDed_subset_xBound _ hpd
  have hd : dedLevel (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) p
      = dedLevel Γ p := by
    rcases hvars with hpp | hpd
    · rw [dedLevel_eq_zero_of_not_mem ?_, dedLevel_eq_zero_of_not_mem (hwf.not_mem_xDed hpp)]
      rw [xDed_append]
      rintro (hc | hc)
      · exact hwf.not_mem_xDed hpp hc
      · obtain ⟨jt, hjt, hb⟩ := List.mem_map.mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
        rcases hjt with rfl | rfl | rfl
        · exact hpne (by simpa [XItem.dedVar] using hb.symm)
        · exact absurd hb (by simp [XItem.dedVar])
        · exact absurd hb (by simp [XItem.dedVar])
    · exact dedLevel_append_of_mem _ _ _ hpd
  rw [hd, maxpar_congr_levels xLevelsOk_relate, maxpar_congr_levels xLevelsOk_relate]
  exact htot _ hmem p hp hpZ

/-- **`Relate` keeps the invariant bar Proposition 4.29** — which it breaks, by design: the equation
it records relates the constraint it has just introduced, whose arity is the largest in the system,
to the recipe of the rule it fired at, so that arity is not *below* the parameters the two sides
need (finding 69). Everything else travels: the three system-side conditions by their own per-rule
lemmas, the kinds' separation because the value it publishes is one the system already had and the
variable it introduces is fresh, the arity bound because the recipe the assignment gives that
variable is a recipe at the end of the system, and the avoidance because the assignment moves only
there. -/
theorem XPhaseOkBut.relate {Γ : XSystem S α ι} {rc rc' : Subst S α α} {τ : S.Srt}
    {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ} (h : XPhaseOkBut Γ rc)
    (hrule : XRule Γ M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hrcne : ∀ p : Sigma α, p ≠ (⟨τ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2)
    (hopen : XRecipeOpen Γ (rc' τ X₀)) :
    XPhaseOkBut (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' := by
  have hwf' := h.wf.relate hrule fun hc => hX₀ (mem_xVars_of_mem_xIntro hc)
  -- the value the step publishes is the rule's own, so it adds no first-order variable
  have hvalt₀ : Val.vars t₀ ⊆ xValVars Γ := by
    rcases hrule with ⟨w, rfl, hmem⟩ | hmem
    · exact fun q hq => Set.mem_biUnion hmem hq
    · exact fun q hq => Set.mem_biUnion hmem hq
  have hval : ∀ jt ∈ Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      XItem.valVars jt ⊆ xValVars Γ := by
    intro jt hjt
    rcases List.mem_append.mp hjt with hj | hj
    · exact fun q hq => Set.mem_biUnion hj hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      exacts [hvalt₀, by simp [XItem.valVars], hvalt₀]
  refine ⟨hwf', h.strat.relate X₀ M₀ t₀, xTotStratSys_relate h.wf hwf' h.tot, ?_,
    xNpsOk_relate h.nps,
    xValsOk_of_step h.vals (XTrans.main (R := (∅ : Rules S α)) (.relate X₀ hrule hX₀)), ?_, ?_⟩
  · -- the only variable the step introduces is the fresh one, which no value mentions
    refine sep_of_items hval (fun jt hjt p hp => ?_) h.sep
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (mem_xIntro_of_mem hj hp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl
      · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.intro, XItem.bound] using hp
        exact Or.inr fun hc => hX₀ (Or.inl (Or.inl (xValVars_subset_of_items hval hc)))
      · exact absurd hp (by simp [XItem.intro])
      · exact absurd hp (by simp [XItem.intro, XItem.bound])
  · -- the levels do not move, and the fresh constraint takes the whole system for its arity
    intro p hp
    rw [xDed_append] at hp
    rcases hp with hpΓ | hp
    · have hpne : p ≠ (⟨τ, X₀⟩ : Sigma α) := fun hc => hX₀ (hc ▸
        mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ)))
      rw [hrcne p hpne, maxpar_congr_levels xLevelsOk_relate,
        dedLevel_append_of_mem _ _ _ hpΓ]
      exact h.levels p hpΓ
    · obtain ⟨jt, hjt, hb⟩ := List.mem_map.mp hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hjt
      rcases hjt with rfl | rfl | rfl
      · obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := by simpa [XItem.dedVar] using hb.symm
        exact maxpar_le_dedLevel_of_recipeOpen hwf' hopen
      · exact absurd hb (by simp [XItem.dedVar])
      · exact absurd hb (by simp [XItem.dedVar])
  · -- and the equation it records binds nothing, while the old ones are read as before
    intro Zs υ A B hmem
    rcases List.mem_append.mp hmem with hj | hj
    · refine ⟨fun p hp => ?_, fun ν y hy q hq => ?_⟩
      · rw [hrcne p fun hc => hX₀ (hc ▸ mem_xVars_of_mem_xIntro (mem_xIntro_of_mem hj hp))]
        exact (h.avoids Zs υ A B hj).1 p hp
      · by_cases hyX : (⟨ν, y⟩ : Sigma α) = (⟨τ, X₀⟩ : Sigma α)
        · obtain ⟨rfl, hy'⟩ := Sigma.mk.injEq .. ▸ hyX
          obtain rfl : y = X₀ := eq_of_heq hy'
          intro hcq
          rcases hopen.2 (Finset.mem_coe.mpr hq) with hqp | hqd
          · exact not_mem_xPars_of_binder h.wf ⟨υ, A, B, hj⟩ hcq hqp
          · exact not_mem_xDed_of_binder h.wf ⟨υ, A, B, hj⟩ hcq hqd
        · rw [hrcne ⟨ν, y⟩ hyX] at hq
          exact (h.avoids Zs υ A B hj).2 ν y hy q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with heq | heq | heq
      · exact absurd heq (by simp)
      · obtain ⟨rfl, hZs, -, -⟩ := XItem.eqn.injEq .. ▸ heq
        subst hZs
        exact ⟨fun p hp => absurd hp (by simp), fun υ y _ p _ => by simp⟩
      · exact absurd heq (by simp)

variable [Nonempty ι]

/-- **A pre-resolution step keeps all of it.** -/
theorem XPhaseOkBut.step {Γ Δ : XSystem S α ι}
    {rc rc' : Subst S α α} (h : XPhaseOkBut Γ rc) (hstep : XStep Γ (some Δ))
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOkBut Δ rc' :=
  ⟨xSysWF_of_step h.wf hstep, xStrat_of_step h.wf h.strat hstep,
    xTotStratSys_of_step h.wf (xSysWF_of_step h.wf hstep) h.strat hstep h.tot,
    sep_of_step hstep h.sep, xNpsOk_of_step hstep h.nps,
    xValsOk_of_step h.vals (XTrans.pre (R := (∅ : Rules S α)) hstep), hlevels, havoids⟩

/-- **And with Proposition 4.29 it keeps that too**, which is the form a phase opened by a rule
that records no equation uses. -/
theorem XPhaseOk.step {Γ Δ : XSystem S α ι}
    {rc rc' : Subst S α α} (h : XPhaseOk Γ rc) (hstep : XStep Γ (some Δ))
    (hlevels : ∀ p ∈ xDed Δ, maxpar Δ (rc' p.1 p.2) ≤ dedLevel Δ p)
    (havoids : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Δ → SoAvoids rc' Zs) : XPhaseOk Δ rc' :=
  ⟨h.toXPhaseOkBut.step hstep hlevels havoids,
    xTotStratEqns_of_step h.wf h.strat hstep h.toteqn⟩

end Invariant

section PreData

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A pre-resolution step, with everything it has to carry.** This is the dispatch of the three
lemmas read at the invariant, at the class and at the equations: the step keeps the invariant
(`XPhaseOkBut.step`), carries the equations to their own image — the system's own and still totally
stratified — the quadruples at the class stay empty, and the class still holds of what the step
leaves not pre-resolved (`SubClosed.valsIn`). The readings the thesis uses are the classes of
`SubClosed`, so this one statement runs the pre-resolution phase of all three cases of
`lem:comp_prio`. -/
theorem exists_pre_step_of_preData (i₀ : ι) {P : SVal S α ι → Prop} (hP : SubClosed i₀ P)
    {Γ : XSystem S α ι} (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P Γ rc lv) (hres : ¬ XPreResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ XPhaseOkBut Δ rc' ∧
      RcOk rc' Δ ∧ XSatBy E R false rc' lv Δ ∧ XPreRun P Δ rc' lv ∧
      MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧ rFun Δ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) := by
  obtain ⟨Ψ, hdata⟩ := hdata
  obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, ⟨μ, hvals, hlv⟩,
      Ψ', heqn', htr⟩ :=
    exists_pre_step_of_not_preResolved i₀ hinv.wf hinv.strat hinv.tot hdata.eqns hrc hsat
      hinv.sep hinv.levels hinv.avoids (P := P) (F := xFactsStrat Γ) hP.arg hdata.empty
      hdata.nps (fun _ _ _ hit _ => exists_syn_strat_of_sat hinv.tot hrc hsat hit) hres
  exact ⟨Δ, rc', hstep, hinv.step hstep hlevels havoids, hrc', hsat',
    ⟨Ψ', heqn', fun q hq => htr q.1 q.2 (hdata.empty q hq),
      hP.valsIn hlv hvals hdata.nps⟩, hle, hr, ht⟩

end PreData

section PrioStep

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A rule whose value is a variable is one `Discard` removes**, keeping the solution and the
measure: the data of `exists_discard_data` is what `comp_discard` reads, and the invariant travels
by `XPhaseOk.discard`. With the dispatch of the three pre-resolution rules this is the whole
priority phase's step (finding 68). -/
theorem exists_prio_step_discard (i₀ : ι) {Γ Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {M₀ : Term S α τ₀} {x₀ : α τ₀}
    (hdec : Γ = Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)
    (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XDiscardStep Γ Δ ∧ XPhaseOk Δ rc' ∧
      RcOk rc' Δ ∧ XSatBy E R false rc' lv Δ ∧
      MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) := by
  obtain ⟨X, hX, hN, hprec, hM₀⟩ := exists_discard_data hdec hinv.wf hinv.strat hpre
  subst hdec
  -- the construction asks for one fresh variable
  obtain ⟨X₀, hX₀⟩ := exists_fresh_sigma
    (xVars_finite (Γ₁ ++ XItem.know M₀ (fun _ => Term.var x₀) :: Γ₂)) τ₀
  -- and the constraint is the fact the step reads
  have hded : XDed (xFactsSyn (Γ₁ ++ Γ₂)) (Term.var X : Term S α τ₀)
      (fun _ => Term.var x₀ : Val S α ι τ₀) :=
    .fact (mem_xFactsSyn_iff.mpr (Or.inr (Or.inr ⟨X, rfl, List.mem_append_left _ hX⟩)))
  obtain ⟨-, rc', hrc', hsat', hle, hr, hmaxpar, havoid'⟩ :=
    comp_discard (X₀ := X₀) hinv.wf hinv.strat hrc hX₀ hN hprec hM₀ hded hinv.avoids
      (rFinite_all i₀ _ rc lv) (fun rc'' => rFinite_all i₀ _ rc'' lv) hsat
  exact ⟨_, rc', .mk hded hN hprec, hinv.discard hded hN hprec hmaxpar havoid', hrc',
    hsat', hle, hr, MultiLe.of_le tMulti_le_discard⟩

end PrioStep

section DiscardPhase

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A `Discard` step drops the number of environment rules**, which is how §4.1.3 reads its
termination. -/
theorem xKnowSize_of_xDiscardStep {Γ Δ : XSystem S α ι} (h : XDiscardStep Γ Δ) :
    xKnowSize Δ < xKnowSize Γ := by
  cases h with
  | mk hded hN hprec => exact xKnowSize_discard

end DiscardPhase

section PrioResolved

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Saturated for the priority rules** (Table 4.3): pre-resolved, and no environment rule the
procedure has published asks for a bare variable — `lem:comp_prio`'s property (a). The second
condition is what `Discard` is for, and what the phase delivers by running it to exhaustion
(finding 68). -/
structure XPrioResolved (Γ : XSystem S α ι) : Prop where
  /-- No pre-resolution rule applies. -/
  pre : XPreResolved Γ
  /-- And no published rule has a variable for its value. -/
  rules : ∀ (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ), XItem.know M t ∈ Γ →
    ∀ y : α τ, t ≠ fun _ => Term.var y

/-- **A satisfied system not saturated for the priority rules admits a priority step**, keeping the
solution, the invariant and the measure: a pre-resolution rule where it is not pre-resolved, and
`Discard` where a published rule asks for a variable. -/
theorem exists_prio_step_of_not_prioResolved (i₀ : ι) {Γ : XSystem S α ι} (hinv : XPhaseOk Γ rc)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) (hres : ¬ XPrioResolved Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XPrioStep Γ Δ ∧ XPhaseOk Δ rc' ∧ RcOk rc' Δ ∧
      XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
      rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ) := by
  classical
  by_cases hpre : XPreResolved Γ
  · -- pre-resolved, so it is a published rule with a variable value that stops it
    obtain ⟨τ₀, M₀, t₀, hit, x₀, rfl⟩ :
        ∃ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XItem.know M₀ t₀ ∈ Γ ∧
          ∃ y : α τ₀, t₀ = fun _ => Term.var y := by
      by_contra hc
      refine hres ⟨hpre, fun τ M t hit y hy => hc ⟨τ, M, t, hit, y, hy⟩⟩
    obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
    obtain ⟨Δ, rc', hstep, hrest⟩ := exists_prio_step_discard i₀ hdec hinv hpre hrc hsat
    exact ⟨Δ, rc', hstep.toPrioStep, hrest⟩
  · -- not pre-resolved, so one of the three rules applies
    obtain ⟨Δ, rc', hstep, hrc', hsat', hle, hr, ht, hlevels, havoids, -⟩ :=
      exists_pre_step_of_rSet_empty i₀ hinv.wf hinv.strat hinv.tot hinv.toteqn hrc hsat hinv.sep
        hinv.levels hinv.avoids hempty hpre
    exact ⟨Δ, rc', .pre hstep, hinv.step hstep hlevels havoids, hrc', hsat', hle, hr, ht⟩

/-- **The priority phase**: a satisfied system reaches one saturated for the four priority rules,
keeping a solution, the invariant and the measure. The induction is §4.1.3's, with `Discard`'s own
line in front of it (`prioMeas`). -/
theorem exists_prioResolved (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOk Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPrioStar Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      (∀ q : SVal S α ι, rSet Λ rc' lv q.2 = ∅) ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  refine wellFounded_prioMeas.induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, XPhaseOk Θ rc₀ → RcOk rc₀ Θ →
      XSatBy E R false rc₀ lv Θ → (∀ q : SVal S α ι, rSet Θ rc₀ lv q.2 = ∅) →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPrioStar Θ Λ ∧ XPrioResolved Λ ∧
        XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        (∀ q : SVal S α ι, rSet Λ rc' lv q.2 = ∅) ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Θ))
    Γ ?_ rc hinv hrc hsat hempty
  intro Θ ih rc₀ hinvΘ hrcΘ hsatΘ hemptyΘ
  by_cases hres : XPrioResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hres, hinvΘ, hrcΘ, hsatΘ, hemptyΘ, MeasLe.refl _, le_refl _,
      MultiLe.refl⟩
  obtain ⟨Δ, rc₁, hstep, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ, htΔ⟩ :=
    exists_prio_step_of_not_prioResolved i₀ hinvΘ hrcΘ hsatΘ hemptyΘ hres
  have hemptyΔ : ∀ q : SVal S α ι, rSet Δ rc₁ lv q.2 = ∅ := fun q =>
    rSet_eq_empty_of_rFun_le (rFinite_all i₀ Θ rc₀ lv) (rFinite_all i₀ Δ rc₁ lv) hrΔ (hemptyΘ q)
  obtain ⟨Λ, rc₂, hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hemptyΛ, hleΛ, hrΛ, htΛ⟩ :=
    ih Δ (prioMeas_lt_of_xPrioStep hstep) rc₁ hinvΔ hrcΔ hsatΔ hemptyΔ
  exact ⟨Λ, rc₂, XPrioStar.head hstep hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hemptyΛ,
    MeasLe.trans hleΛ hleΔ, le_trans hrΛ hrΔ, MultiLe.trans htΛ htΔ⟩

/-- **The `Discard` phase**: from a pre-resolved satisfied system, a run of `Discard` steps to one
where no published rule asks for a bare variable — `lem:comp_prio`'s property (a) — keeping the
solution, the invariant, the class and the measure in both its readings. The induction is on the
number of environment rules, §4.1.3's own line for the rule, and pre-resolvedness survives
(`xPreResolved_discard`), so the phase this follows is not undone — which is also why the class
costs nothing here: a pre-resolved system leaves nothing not pre-resolved. -/
theorem exists_discarded_of_preData (i₀ : ι) {P : SVal S α ι → Prop} (Γ : XSystem S α ι)
    (rc : Subst S α α) (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P Γ rc lv) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P Λ rc' lv ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  refine (InvImage.wf (xKnowSize (S := S) (α := α) (ι := ι)) wellFounded_lt).induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, XPhaseOk Θ rc₀ → XPreResolved Θ → RcOk rc₀ Θ →
      XSatBy E R false rc₀ lv Θ → XPreRun P Θ rc₀ lv →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Θ Λ ∧ XPrioResolved Λ ∧
        XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P Λ rc' lv ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Θ))
    Γ ?_ rc hinv hpre hrc hsat hdata
  intro Θ ih rc₀ hinvΘ hpreΘ hrcΘ hsatΘ hdataΘ
  by_cases hres : XPrioResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hres, hinvΘ, hrcΘ, hsatΘ, hdataΘ, MeasLe.refl _, le_refl _,
      MultiLe.refl⟩
  -- a published rule asks for a variable, so `Discard` reads it
  obtain ⟨τ₀, M₀, t₀, hit, x₀, rfl⟩ :
      ∃ (τ₀ : S.Srt) (M₀ : Term S α τ₀) (t₀ : Val S α ι τ₀), XItem.know M₀ t₀ ∈ Θ ∧
        ∃ y : α τ₀, t₀ = fun _ => Term.var y := by
    by_contra hc
    exact hres ⟨hpreΘ, fun τ M t hit y hy => hc ⟨τ, M, t, hit, y, hy⟩⟩
  obtain ⟨Γ₁, Γ₂, hdec⟩ := List.append_of_mem hit
  obtain ⟨Δ, rc₁, hstep, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ, htΔ⟩ :=
    exists_prio_step_discard i₀ hdec hinvΘ hpreΘ hrcΘ hsatΘ
  have hpreΔ : XPreResolved Δ := xPreResolved_discard hstep hpreΘ
  have hdataΔ : XPreRun P Δ rc₁ lv := by
    refine ⟨Δ.filter XItem.isEqn, xEqnsOk_self hinvΔ.toteqn, fun q hq => ?_, fun q hq => ?_⟩
    · rw [rStar_filter_isEqn]
      exact rSet_eq_empty_of_rFun_le (rFinite_all i₀ Θ rc₀ lv) (rFinite_all i₀ Δ rc₁ lv) hrΔ
        (hdataΘ.rSet_eq_empty hq)
    · rw [xNps_eq_empty_of_preResolved hpreΔ] at hq
      exact absurd hq (Set.notMem_empty _)
  obtain ⟨Λ, rc₂, hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hdataΛ, hleΛ, hrΛ, htΛ⟩ :=
    ih Δ (xKnowSize_of_xDiscardStep hstep) rc₁ hinvΔ hpreΔ hrcΔ hsatΔ hdataΔ
  exact ⟨Λ, rc₂, XDiscardStar.head hstep hrun, hresΛ, hinvΛ, hrcΛ, hsatΛ, hdataΛ,
    MeasLe.trans hleΛ hleΔ, le_trans hrΛ hrΔ, MultiLe.trans htΛ htΔ⟩

/-- **And its form where no quadruple anywhere is missing an equation.** -/
theorem exists_discarded (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOk Γ rc) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XDiscardStar Γ Λ ∧ XPrioResolved Λ ∧
      XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      (∀ q : SVal S α ι, rSet Λ rc' lv q.2 = ∅) ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ, rc', hrun, hresΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hle, hr, ht⟩ :=
    exists_discarded_of_preData i₀ Γ rc hinv hpre hrc hsat (xPreRun_true hinv.toteqn hempty)
  exact ⟨Λ, rc', hrun, hresΛ, hokΛ, hrcΛ, hsatΛ,
    fun q => hdataΛ.rSet_eq_empty trivial, hle, hr, ht⟩

end PrioResolved

section Phase

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] {E R : Rules S α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The pre-resolution phase.** From a step for every system that is not pre-resolved — the
dispatch of the three lemmas — a run to a pre-resolved system, with a solution and neither reading
of the measure raised. The assignment of values does not move: none of the three rules touches
it. -/
theorem exists_preResolved_of_steps {Inv : XSystem S α ι → Subst S α α → Prop}
    (hstep : ∀ (Γ : XSystem S α ι) (rc : Subst S α α), Inv Γ rc → RcOk rc Γ →
      XSatBy E R false rc lv Γ → ¬ XPreResolved Γ →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α), XStep Γ (some Δ) ∧ Inv Δ rc' ∧ RcOk rc' Δ ∧
        XSatBy E R false rc' lv Δ ∧ MeasLe R (measOf R rc' lv Δ) (measOf R rc lv Γ) ∧
        rFun Δ rc' lv ≤ rFun Γ rc lv ∧ MultiLe R (tMulti R lv Δ) (tMulti R lv Γ))
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : Inv Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧ Inv Λ rc' ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  refine wellFounded_preMeas.induction
    (C := fun Θ => ∀ rc₀ : Subst S α α, Inv Θ rc₀ → RcOk rc₀ Θ → XSatBy E R false rc₀ lv Θ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Θ Λ ∧ XPreResolved Λ ∧ Inv Λ rc' ∧
        RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
        MeasLe R (measOf R rc' lv Λ) (measOf R rc₀ lv Θ) ∧ rFun Λ rc' lv ≤ rFun Θ rc₀ lv ∧
        MultiLe R (tMulti R lv Λ) (tMulti R lv Θ))
    Γ ?_ rc hinv hrc hsat
  intro Θ ih rc₀ hinvΘ hrcΘ hsatΘ
  by_cases hpre : XPreResolved Θ
  · exact ⟨Θ, rc₀, .refl Θ, hpre, hinvΘ, hrcΘ, hsatΘ, MeasLe.refl _, le_refl _, MultiLe.refl⟩
  obtain ⟨Δ, rc₁, hstepΔ, hinvΔ, hrcΔ, hsatΔ, hleΔ, hrΔ, htΔ⟩ :=
    hstep Θ rc₀ hinvΘ hrcΘ hsatΘ hpre
  obtain ⟨Λ, rc₂, hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, hleΛ, hrΛ, htΛ⟩ :=
    ih Δ (preMeas_lt_of_xStep hstepΔ) rc₁ hinvΔ hrcΔ hsatΔ
  exact ⟨Λ, rc₂, XPreStar.head hstepΔ hrun, hpreΛ, hinvΛ, hrcΛ, hsatΛ, MeasLe.trans hleΛ hleΔ,
    le_trans hrΛ hrΔ, MultiLe.trans htΛ htΔ⟩

/-- **The pre-resolution phase, with nothing left as a hypothesis but the solution**: a satisfied
system carrying the invariant, the class and the equations reaches a pre-resolved one by a run of
the pre-resolution rules, keeping a solution, all three, and the measure in both its readings. This
is `lem:comp_prio`'s second half, discharged — and discharged for all three of its cases at once,
the class and the equations being the only things that separate them (findings 64 and 69).

Proposition 4.29 is *not* carried: the phase a `Relate` or a `Context` step opens cannot (finding
69), and what the equations it carries give instead is exactly what `Coalesce` reads. -/
theorem exists_preResolved_of_preData [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    {P : SVal S α ι → Prop} (hP : SubClosed i₀ P) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOkBut Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hdata : XPreRun P Γ rc lv) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ XPreRun P Λ rc' lv ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ, rc', hrun, hpreΛ, ⟨hokΛ, hdataΛ⟩, hrcΛ, hsatΛ, hle, hr, ht⟩ :=
    exists_preResolved_of_steps (Inv := fun Θ rc₀ => XPhaseOkBut Θ rc₀ ∧ XPreRun P Θ rc₀ lv)
      (fun Θ rc₀ h hrcΘ hsatΘ hpre => by
        obtain ⟨Δ, rc₁, hstepΔ, hokΔ, hrcΔ, hsatΔ, hdataΔ, hleΔ, hrΔ, htΔ⟩ :=
          exists_pre_step_of_preData i₀ hP h.1 hrcΘ hsatΘ h.2 hpre
        exact ⟨Δ, rc₁, hstepΔ, ⟨hokΔ, hdataΔ⟩, hrcΔ, hsatΔ, hleΔ, hrΔ, htΔ⟩)
      Γ rc ⟨hinv, hdata⟩ hrc hsat
  exact ⟨Λ, rc', hrun, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hle, hr, ht⟩

/-- **And its form where no quadruple anywhere is missing an equation**, which is the shape the
progression lemma's second and third cases hand it: there Proposition 4.29 holds when the phase
opens, so it holds when it closes (`xTotStratEqns_of_preStar`). -/
theorem exists_preResolved [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)] (i₀ : ι)
    (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOk Γ rc) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧ XPhaseOk Λ rc' ∧
      RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧ (∀ q : SVal S α ι, rSet Λ rc' lv q.2 = ∅) ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ, rc', hrun, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hle, hr, ht⟩ :=
    exists_preResolved_of_preData i₀ (subClosed_true i₀) Γ rc hinv.toXPhaseOkBut hrc hsat
      (xPreRun_true hinv.toteqn hempty)
  exact ⟨Λ, rc', hrun, hpreΛ,
    ⟨hokΛ, xTotStratEqns_of_preStar hinv.wf hinv.strat hrun hinv.toteqn⟩, hrcΛ, hsatΛ,
    fun q => hdataΛ.rSet_eq_empty trivial, hle, hr, ht⟩

end Phase

section Seq

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The priority phase of a standard derivation, as the thesis runs it**: the pre-resolution
rules to saturation, and then `Discard` to exhaustion. What comes out is saturated for all four
priority rules — pre-resolved *and* with no published rule asking for a bare variable, which is
`lem:comp_prio`'s property (a) — with the solution, the invariant, the class and the measure in both
its readings.

Running them in this order is what keeps Corollaries 4.25 to 4.27 applicable: they are stated for
runs of the three, `Discard` removing a rule and so breaking the transfer they rest on. -/
theorem exists_prioResolved_seq_of_preData (i₀ : ι) {P : SVal S α ι → Prop}
    (hP : SubClosed i₀ P) (Γ : XSystem S α ι) (rc : Subst S α α) (hinv : XPhaseOkBut Γ rc)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ) (hdata : XPreRun P Γ rc lv)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧ XPreRun P Λ rc' lv ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ₁, rc₁, hrun, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hle₁, hr₁, ht₁⟩ :=
    exists_preResolved_of_preData i₀ hP Γ rc hinv hrc hsat hdata
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂, hle₂, hr₂, ht₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁ ⟨hinv₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁
      hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂, hdata₂,
    MeasLe.trans hle₂ hle₁, le_trans hr₂ hr₁, MultiLe.trans ht₂ ht₁⟩

/-- **And its form where no quadruple anywhere is missing an equation**, which is what the
progression lemma's second and third cases hand it. -/
theorem exists_prioResolved_seq (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (hinv : XPhaseOk Γ rc) (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ q : SVal S α ι, rSet Γ rc lv q.2 = ∅) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧
      (∀ q : SVal S α ι, rSet Λ rc' lv q.2 = ∅) ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ₁, Λ, rc', hrun, hpre₁, hdisc, hres, hok, hrc', hsat', hdata, hle, hr, ht⟩ :=
    exists_prioResolved_seq_of_preData i₀ (subClosed_true i₀) Γ rc hinv.toXPhaseOkBut hrc hsat
      (xPreRun_true hinv.toteqn hempty)
      (fun _ hrun' _ => xTotStratEqns_of_preStar hinv.wf hinv.strat hrun' hinv.toteqn)
  exact ⟨Λ₁, Λ, rc', hrun, hpre₁, hdisc, hres, hok, hrc', hsat',
    fun q => hdata.rSet_eq_empty trivial, hle, hr, ht⟩

/-- **The pre-resolution phase of the progression lemma's first case.** `Relate` has fired, so the
quadruples are missing an equation only *above* the value it fired at — read over the equations the
system had before the step, which is the half Proposition 4.29 covers (finding 69) — and the system
has exactly one value not pre-resolved with exactly one constraint asking for it. The first step is
then free (`exists_pre_step_of_single`) and brings everything the system leaves not pre-resolved
strictly below that value, which is the class the rest of the phase runs in. -/
theorem exists_preResolved_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (rc : Subst S α α)
    {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} (hinv : XPhaseOkBut Γ rc) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ ∧ XPreResolved Λ ∧
      XPhaseOkBut Λ rc' ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv Λ ∧
      XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
        ∀ i, Normal R (q.2 i)) Λ rc' lv ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  have hdiag : ∀ {υ : S.Srt} (u : Val S α ι υ), XItem.norm u ∈ Γ → ∀ i j : ι, u i = u j :=
    fun _ _ i j => by rw [Subsingleton.elim i j]
  by_cases hpre : XPreResolved Γ
  · -- a pre-resolved system leaves nothing not pre-resolved, so the phase is empty
    refine ⟨Γ, rc, .refl Γ, hpre, hinv, hrc, hsat,
      ⟨Ψ, heqn, fun q hq => hempty q.1 q.2 hq.1 hq.2, fun q hq => ?_⟩,
      MeasLe.refl _, le_refl _, MultiLe.refl⟩
    rw [xNps_eq_empty_of_preResolved hpre] at hq
    exact absurd hq (Set.notMem_empty _)
  obtain ⟨Δ, rc₁, hstep, hrc₁, hsat₁, hle₁, hr₁, ht₁, hlevels, havoids, hnps, Ψ', heqn', htr⟩ :=
    exists_pre_step_of_single i₀ hinv.wf hinv.strat hinv.tot heqn hrc hsat
      hinv.sep hinv.levels hinv.avoids hsingle hone hΦ hpre
  have hokΔ := hinv.step hstep hlevels havoids
  have hdataΔ : XPreRun (fun q : SVal S α ι => IsProperSubterm (q.2 i₀) (Val.isubst lv t₀ i₀) ∧
        ∀ i, Normal R (q.2 i)) Δ rc₁ lv :=
    ⟨Ψ', heqn', fun q hq => htr q.1 q.2 (hempty q.1 q.2 hq.1 hq.2), fun q hq =>
      ⟨hnps q hq, fun i => normal_of_mem_xNps hsat₁ hokΔ.nps
        (fun u _ j k => by rw [Subsingleton.elim j k]) hq i⟩⟩
  obtain ⟨Λ, rc₂, hrun, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ, hleΛ, hrΛ, htΛ⟩ :=
    exists_preResolved_of_preData i₀
      ((subClosed_properSubterm i₀ (Val.isubst lv t₀)).and (subClosed_normal i₀ R)) Δ rc₁
      hokΔ hrc₁ hsat₁ hdataΔ
  exact ⟨Λ, rc₂, XPreStar.head hstep hrun, hpreΛ, hokΛ, hrcΛ, hsatΛ, hdataΛ,
    MeasLe.trans hleΛ hle₁, le_trans hrΛ hr₁, MultiLe.trans htΛ ht₁⟩

/-- **The priority phase of the progression lemma's first case**, run as the thesis runs it: the
pre-resolution rules to saturation and then `Discard` to exhaustion, all of it inside `sst(t₀)`.
Proposition 4.29 comes back at the pre-resolved end — that is `xTotStratEqns_relate`, and it is
what the `Discard` phase that follows reads. -/
theorem exists_prioResolved_seq_of_single (i₀ : ι) (Γ Ψ : XSystem S α ι) (rc : Subst S α α)
    {τ₀ : S.Srt} {t₀ : Val S α ι τ₀} (hinv : XPhaseOkBut Γ rc) (heqn : XEqnsOk Ψ Γ)
    (hrc : RcOk rc Γ) (hsat : XSatBy E R false rc lv Γ)
    (hempty : ∀ (ν : S.Srt) (u : Val S α ι ν), IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
      (∀ i, Normal R (u i)) → rStar Γ rc lv (xFactsStrat Γ) Ψ u = ∅)
    (hsingle : ∀ p ∈ xNps Γ, p = (⟨τ₀, t₀⟩ : XVal S α ι))
    (hone : ∀ Y Z : α τ₀, XItem.ded Y t₀ ∈ Γ → XItem.ded Z t₀ ∈ Γ → Y = Z)
    (hΦ : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XRule Γ N u →
      ∀ (i : ι) (y : α υ), u i ≠ Term.var y)
    (htoteqn : ∀ Λ₁ : XSystem S α ι, XPreStar Γ Λ₁ → XPreResolved Λ₁ → XTotStratEqns Λ₁) :
    ∃ (Λ₁ Λ : XSystem S α ι) (rc' : Subst S α α), XPreStar Γ Λ₁ ∧ XPreResolved Λ₁ ∧
      XDiscardStar Λ₁ Λ ∧ XPrioResolved Λ ∧ XPhaseOk Λ rc' ∧ RcOk rc' Λ ∧
      XSatBy E R false rc' lv Λ ∧
      MeasLe R (measOf R rc' lv Λ) (measOf R rc lv Γ) ∧ rFun Λ rc' lv ≤ rFun Γ rc lv ∧
      MultiLe R (tMulti R lv Λ) (tMulti R lv Γ) := by
  obtain ⟨Λ₁, rc₁, hrun, hpre₁, hinv₁, hrc₁, hsat₁, hdata₁, hle₁, hr₁, ht₁⟩ :=
    exists_preResolved_of_single i₀ Γ Ψ rc hinv heqn hrc hsat hempty hsingle hone hΦ
  obtain ⟨Λ, rc₂, hdisc, hres, hinv₂, hrc₂, hsat₂, -, hle₂, hr₂, ht₂⟩ :=
    exists_discarded_of_preData i₀ Λ₁ rc₁ ⟨hinv₁, htoteqn Λ₁ hrun hpre₁⟩ hpre₁ hrc₁ hsat₁
      hdata₁
  exact ⟨Λ₁, Λ, rc₂, hrun, hpre₁, hdisc, hres, hinv₂, hrc₂, hsat₂,
    MeasLe.trans hle₂ hle₁, le_trans hr₂ hr₁, MultiLe.trans ht₂ ht₁⟩

end Seq

end Procedure
