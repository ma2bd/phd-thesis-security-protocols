import Procedure.FreeVars

/-!
# §4.4's conclusion: Proposition 4.30 by well-founded induction on `>_c`

The chapter's completeness proof has two layers. The lower one is §4.4's ten per-rule lemmas and the
two progression lemmas, which say that a satisfied system that is not resolved admits a **phase** —
a main rule on a pre-resolved system followed by pre-resolution to the end — carrying the solution
along and lowering the measure. The upper one is one line of the thesis: "sachant que `>_c` est bien
fondé, on conclut". That line is this file.

What it takes as a hypothesis is exactly the progression lemma's conclusion, with the invariants the
cases need left abstract (`Inv`): from a pre-resolved satisfied system that is not resolved, a
standard derivation to a pre-resolved satisfied system of strictly smaller measure. What it returns
is Proposition 4.30 for derivations respecting the priorities, which in this encoding is what
`XStdStar` records (`Procedure/Vnps.lean` says why the rest of Table 4.3's order belongs with §4.5):
a **resolved** system, reachable by a standard derivation, that the solution still satisfies. The
stopping condition — the thesis' `lem:comp_std` — is what turns that into a derivation standard in
the full sense, and it is a separate argument on the *length* of the derivation, not on the measure.

The proof is `wellFounded_measLt`'s induction, so it needs the one hypothesis that makes the measure
well founded: `R` has the subterm property (§4.4's `SubtermProperty`, which a subterm-convergent
system has).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Composing standard derivations -/

section Standard

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α}

/-- **Two standard derivations compose.** A phase is appended to whatever precedes it, which is how
`XStdStar` is built, so this is an induction on the second one. -/
theorem XStdStar.trans {Γ Δ Θ : XSystem S α ι} (h : XStdStar R Γ Δ) (h' : XStdStar R Δ Θ) :
    XStdStar R Γ Θ := by
  induction h' with
  | refl => exact h
  | phase _ hpre hstep hrun hres ih => exact .phase ih hpre hstep hrun hres

end Standard

/-! ## `lem:comp_prio`'s third case, dispatched on the minimal term

The case picks a term of the system whose instance still reduces and is **minimal** for the subterm
order, and reads the rule off its shape: a non-variable term is a redex at the root and `Narrowing`
fires there (`exists_narrowing_of_redex`); a variable that no constraint asks for may simply be
normalised (`comp_norm_free_vars`); and a variable some constraint asks for is where the `Context`
rules fire, which is the one branch this file takes as a hypothesis — finding 54 is its data chain.
The dichotomy that makes the dispatch sound is `exists_mem_xSt_min_cases`: minimising the instance's
size and *then* asking whether a non-variable term attains the minimum, so that in the variable
branch no non-variable term of the system computes the same value. -/

section Case3

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R : Rules S α} {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **The third case of the progression lemma**: a system some of whose terms still reduce admits a
main step, or a move of the assignment alone, that keeps the solution and lowers the measure. The
`Context` branch is the hypothesis `hcontext`; `hfresh` is §4.1's renaming convention and `hsep` the
separation of the kinds of variable. -/
theorem exists_progress_of_tMulti_ne_zero {Γ : XSystem S α ι} (i₀ : ι)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (hres : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hcontext : ∀ (τ₀ : S.Srt) (X₀ x₀ : α τ₀),
      XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ → ¬ Normal R (lv τ₀ x₀ i₀) →
      (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      (∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
        (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XMainStep R Γ Δ ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
          MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ))
    (hne : tMulti R lv Γ ≠ 0) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      (Δ = Γ ∨ XMainStep R Γ Δ) ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ) := by
  classical
  rcases exists_mem_xSt_min_cases i₀ hne with ⟨f, ws, hst, hred, hminw⟩ | hvar
  · -- a non-variable term: `Narrowing` at the redex it carries
    obtain ⟨q, hq, hoccur⟩ := Set.mem_iUnion₂.mp hst
    obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
    have hargs : ∀ i, Normal R ((ws i).subst fun υ y => lv υ y i₀) := by
      intro i
      refine hminw ⟨S.argSort f i, ws i⟩ ?_ ?_
      · exact mem_xSt_of_mem_subterms hst (by
          rw [Term.subterms_app]
          exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, Term.self_mem_subterms _⟩))
      · change IsProperSubterm ((ws i).subst fun υ y => lv υ y i₀)
          ((Term.app f rfl ws).subst fun υ y => lv υ y i₀)
        rw [Term.subst_app]
        exact IsProperSubterm.direct rfl (fun j => (ws j).subst fun υ y => lv υ y i₀) i
    obtain ⟨Δ, lv', hstep, hrc', hsat', hlt⟩ :=
      exists_narrowing_of_redex i₀ hsub hRE hRvar hfresh hwf hstrat hres hrc hnps hlevel hsat
        hsep hit hqit hoccur hargs hred
    exact ⟨Δ, rc, lv', Or.inr hstep, hrc', hsat', hlt⟩
  obtain ⟨τ₀, x₀, hst, hnn, hminw, hsame⟩ := hvar
  by_cases hded : ∃ X₀ : α τ₀, XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ
  · -- a variable a constraint asks for: the `Context` rules
    obtain ⟨X₀, hit⟩ := hded
    obtain ⟨Δ, rc', lv', hstep, hrc', hsat', hlt⟩ := hcontext τ₀ X₀ x₀ hit hnn hminw hsame
    exact ⟨Δ, rc', lv', Or.inr hstep, hrc', hsat', hlt⟩
  · -- a variable no constraint asks for: normalise its value, the system not moving
    have hfree : ∀ (υ : S.Srt) (X : α υ) (t : Val S α ι υ), XItem.ded X t ∈ Γ →
        (⟨τ₀, x₀⟩ : Sigma α) ∉ Val.vars t := by
      intro υ X t hmem hc
      obtain ⟨y, rfl⟩ := hres.varRhs _ hmem
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
      have hy : (⟨τ₀, x₀⟩ : Sigma α) = ⟨υ, y⟩ := by simpa using hi
      have hυ : υ = τ₀ := (congrArg Sigma.fst hy).symm
      subst hυ
      have hxy : y = x₀ := by simpa using hy.symm
      subst hxy
      exact hded ⟨X, hmem⟩
    have hmem : ∃ it ∈ Γ, ∃ q ∈ XItem.measVals it, (⟨τ₀, x₀⟩ : Sigma α) ∈ Val.vars q.2 := by
      obtain ⟨q, hq, hoccur⟩ := Set.mem_iUnion₂.mp hst
      obtain ⟨it, hit, hqit⟩ := List.mem_flatMap.mp (by simpa using hq)
      refine ⟨it, hit, q, hqit, Set.mem_iUnion.mpr ⟨i₀, ?_⟩⟩
      refine Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hoccur ?_)
      rw [Term.varFinset_var]
      exact Finset.mem_singleton_self _
    obtain ⟨lv', hsat', hlt⟩ :=
      comp_norm_free_vars hRE hterm hstrat hnps hres hsat hfree hmem i₀ hnn
    exact ⟨Γ, rc, lv', Or.inl rfl, hrc, hsat', hlt⟩

end Case3

/-! ## The three cases together

`lem:comp_prio` opens on three questions in turn: is some closed reduced value **missing an
equation** (then `Relate`), are all the system's first-order terms already **reduced** (then an
equality constraint is left and `Constrain` solves it), or does some term still reduce (then the
third case's dispatch). This is that case analysis, with the `Context` branch still a hypothesis.

What the thesis does *after* this — run the priority rules to saturation, which needs their
termination (§4.5) and the `ℝ`-emptiness this step leaves below the value it fired at — is what
separates this from `lem:comp_prio` itself. -/

section Cases

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  [∀ τ : S.Srt, Infinite (α τ)] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **A satisfied system that is not resolved admits a main step, or a move of the assignment, that
keeps the solution and lowers the measure.** The three cases of `lem:comp_prio` are `Relate` at a
value missing an equation, `Constrain` at the equality constraint a reduced system still owes, and
the third case's dispatch. -/
theorem exists_main_of_not_resolved {Γ : XSystem S α ι} (i₀ : ι)
    (hsub : SubtermProperty R) (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hER : ∀ p ∈ E, Conv R p.lhs p.rhs) (hconf : Confluent R) (hterm : Terminating R)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R →
      ∀ y : α υ, l' ≠ Term.var y)
    (hfresh : ∀ (υ : S.Srt) (l₀ r₀ : Term S α υ) (σ₀ : Subst S α α),
      (⟨υ, l₀, r₀⟩ : Rule S α) ∈ R →
      ∃ (l r : Term S α υ) (σ : Subst S α α), (⟨υ, l, r⟩ : Rule S α) ∈ R ∧
        l.subst σ = l₀.subst σ₀ ∧ (∀ p ∈ l.varFinset, p ∉ xVars Γ) ∧
        ↑r.varFinset ⊆ (↑l.varFinset : Set (Sigma α)))
    (hwf : XSysWF Γ) (hstrat : XStrat Γ) (htot : XTotStratSys Γ) (hres : XPreResolved Γ)
    (hrc : RcOk rc Γ) (hnps : XNpsOk Γ)
    (hlevel : ∀ p ∈ xDed Γ, maxpar Γ (rc p.1 p.2) ≤ dedLevel Γ p)
    (hsat : XSatBy E R false rc lv Γ) (hsep : ∀ p ∈ xValVars Γ, p ∉ xIntro Γ)
    (hnormrules : ∀ (υ : S.Srt) (M : Term S α υ) (t : Val S α ι υ), XRule Γ M t →
      ∀ i, Normal R (Val.isubst lv t i))
    (hfin : RFinite Γ rc lv)
    (hfinrel : ∀ (υ : S.Srt) (X₀ : α υ) (M₀ : Term S α υ) (t₀ : Val S α ι υ)
      (rc' : Subst S α α),
      RFinite (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv)
    (hfinmain : ∀ Δ : XSystem S α ι, XMainStep R Γ Δ → RFinite Δ rc lv)
    (hcontext : ∀ (τ₀ : S.Srt) (X₀ x₀ : α τ₀),
      XItem.ded X₀ (fun _ => Term.var x₀) ∈ Γ → ¬ Normal R (lv τ₀ x₀ i₀) →
      (∀ w ∈ xSt Γ i₀, IsProperSubterm (w.2.subst fun υ y => lv υ y i₀) (lv τ₀ x₀ i₀) →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      (∀ w ∈ xSt Γ i₀, (∀ y : α w.1, w.2 ≠ Term.var y) →
        (⟨w.1, w.2.subst fun υ y => lv υ y i₀⟩ : STerm S α) = ⟨τ₀, lv τ₀ x₀ i₀⟩ →
        Normal R (w.2.subst fun υ y => lv υ y i₀)) →
      ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XMainStep R Γ Δ ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
          MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ))
    (hnotres : ¬ XResolved E R Γ) :
    ∃ (Δ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      (Δ = Γ ∨ XMainStep R Γ Δ) ∧ RcOk rc' Δ ∧ XSatBy E R false rc' lv' Δ ∧
        MeasLt R (measOf R rc' lv' Δ) (measOf R rc lv Γ) := by
  classical
  by_cases hmiss : ∃ q : SVal S α ι, (rSet Γ rc lv q.2).Nonempty
  · -- **case 1**: a value misses an equation, and `Relate` retires the quadruple it misses
    obtain ⟨υ, X₀, M₀, t₀, rc', hstep, hrc', hsat', hlt, -⟩ :=
      exists_relate_of_rSet_nonempty i₀ hwf hrc htot hnormrules hfin hfinrel hsat hmiss
    exact ⟨_, rc', lv, Or.inr hstep, hrc', hsat', hlt⟩
  by_cases hz : tMulti R lv Γ = 0
  · -- **case 2**: everything is reduced, so what is left is an equality constraint
    obtain ⟨Δ, hstep, hrc', hsat', hlt, -⟩ :=
      exists_constrain_of_not_resolved hER hconf hwf hrc htot hsep hfin hfinmain hsat hres
        hnotres hz
    exact ⟨Δ, rc, lv, Or.inr hstep, hrc', hsat', hlt⟩
  · -- **case 3**: some term still reduces, and the dispatch picks the rule
    exact exists_progress_of_tMulti_ne_zero i₀ hsub hRE hterm hRvar hfresh hwf hstrat hres hrc
      hnps hlevel hsat hsep hcontext hz

end Cases

/-! ## Proposition 4.30, modulo the progression lemma -/

section Complete

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- **Proposition 4.30 for derivations respecting the priorities**: a solution of a pre-resolved
system is a solution of a *resolved* one reachable from it by a standard derivation. The content is
the hypothesis — one phase, lowering the measure, which is `lem:comp_prio` — and what this adds is
the induction that iterates it, `>_c` being well founded. `Inv` stands for whatever the cases of
`lem:comp_prio` ask of the system besides pre-resolvedness: it is carried, never read. -/
theorem exists_resolved_of_phase {Inv : XSystem S α ι → Prop} (hsub : SubtermProperty R)
    (hphase : ∀ (rc₀ : Subst S α α) (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ₀ : XSystem S α ι),
      Inv Γ₀ → XPreResolved Γ₀ → RcOk rc₀ Γ₀ → XSatBy E R false rc₀ lv₀ Γ₀ →
      ¬ XResolved E R Γ₀ →
      ∃ (Λ : XSystem S α ι) (rc₁ : Subst S α α) (lv₁ : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Γ₀ Λ ∧ Inv Λ ∧ XPreResolved Λ ∧ RcOk rc₁ Λ ∧ XSatBy E R false rc₁ lv₁ Λ ∧
        MeasLt R (measOf R rc₁ lv₁ Λ) (measOf R rc₀ lv₀ Γ₀))
    {Γ : XSystem S α ι} (hinv : Inv Γ) (hpre : XPreResolved Γ) (hrc : RcOk rc Γ)
    (hsat : XSatBy E R false rc lv Γ) :
    ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XStdStar R Γ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ := by
  refine (wellFounded_measLt (ι := ι) hsub).induction
    (C := fun m => ∀ (Δ : XSystem S α ι) (rc₀ : Subst S α α)
      (lv₀ : ∀ τ : S.Srt, α τ → Val S α ι τ), measOf R rc₀ lv₀ Δ = m → Inv Δ → XPreResolved Δ →
      RcOk rc₀ Δ → XSatBy E R false rc₀ lv₀ Δ →
      ∃ (Λ : XSystem S α ι) (rc' : Subst S α α) (lv' : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XStdStar R Δ Λ ∧ XResolved E R Λ ∧ RcOk rc' Λ ∧ XSatBy E R false rc' lv' Λ)
    (measOf R rc lv Γ) ?_ Γ rc lv rfl hinv hpre hrc hsat
  intro m ih Δ rc₀ lv₀ hm hinvΔ hpreΔ hrcΔ hsatΔ
  by_cases hres : XResolved E R Δ
  · exact ⟨Δ, rc₀, lv₀, .refl Δ, hres, hrcΔ, hsatΔ⟩
  obtain ⟨Λ, rc₁, lv₁, hstd, hinvΛ, hpreΛ, hrcΛ, hsatΛ, hlt⟩ :=
    hphase rc₀ lv₀ Δ hinvΔ hpreΔ hrcΔ hsatΔ hres
  obtain ⟨Λ', rc₂, lv₂, hstd', hresΛ', hrcΛ', hsatΛ'⟩ :=
    ih (measOf R rc₁ lv₁ Λ) (hm ▸ hlt) Λ rc₁ lv₁ rfl hinvΛ hpreΛ hrcΛ hsatΛ
  exact ⟨Λ', rc₂, lv₂, hstd.trans hstd', hresΛ', hrcΛ', hsatΛ'⟩

end Complete

end Procedure
