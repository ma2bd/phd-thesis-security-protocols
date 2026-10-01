import Procedure.Coalesce

/-!
# §4.4's `Relate`: the equation the step records

`Relate` is the one rule that lowers the measure's **third** component. It picks a rule `M₀ ⊩ t₀` of
the frame and appends a fresh constraint `X₀ ⊩ t₀`, the equation `X₀ ≐ M₀` and the normalisation
condition `t₀ ∈ 𝒩`; what that retires is one of the quadruples the equations owed.

The step is guessed **at** such a quadruple: a rule `M₀ ⊩ t₀` and a derivation `M₂ ⊢ t₂` that
compute the same value without any small family of the system's equations identifying their recipes.
The assignment then gives `X₀` the derivation's own recipe, so the equation the step records is
exactly the one the quadruple was missing — and the quadruple is gone.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Rule

variable [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **A rule of `Φ^S` is a rule of the frame.** -/
theorem xRule_of_mem_xFactsStrat {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}
    (h : (⟨τ, M, t⟩ : XFact S α ι) ∈ xFactsStrat Γ) : XRule Γ M t := by
  obtain ⟨it, hit, -, hfact⟩ := h
  have hmem : (⟨τ, M, t⟩ : XFact S α ι) ∈ xFacts Term.idSubst (dsubstVars S α ι) Γ :=
    List.mem_map.mpr ⟨it, hit, hfact⟩
  rcases mem_xFacts_iff.mp hmem with ⟨y, u, rfl, hu, hit'⟩ | ⟨N, u, rfl, hu, hit'⟩
  · rw [Val.isubst_dsubstVars] at hu
    subst hu
    exact Or.inl ⟨y, rfl, hit'⟩
  · rw [Val.isubst_dsubstVars] at hu
    subst hu
    rw [Term.subst_id]
    exact Or.inr hit'

end Rule

/-! ## The thesis' lemma -/

section Relate

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι] {E R : Rules S α} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- **The thesis' `Relate` lemma**, in the three conclusions this development has: the step applies,
the assignment survives it, and the measure *drops*. The step is guessed at a quadruple the
equations owed — `hq` — and the assignment it leaves gives the fresh `X₀` the derivation's own
recipe, so that the equation the step records identifies the quadruple's two recipes and the
quadruple is retired. Nothing else changes: the appended items offer no rule, so the third
component's other sets only shrink. -/
theorem comp_relate {τ : S.Srt} {X₀ : α τ} {M₀ M₂ : Term S α τ} {t₀ t₂ : Val S α ι τ}
    (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (hrc : RcOk rc Γ) (hstrat : XTotStratSys Γ)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ)
    (hnorm : ∀ i : ι, Normal R (Val.isubst lv t₀ i))
    (hfin : RFinite Γ rc lv)
    (hfin' : ∀ rc' : Subst S α α,
      RFinite (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv)
    (hq : ((M₀, t₀, M₂, t₂) : Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ)
      ∈ rSet Γ rc lv (Val.isubst lv t₀))
    (hsat : XSatBy E R false rc lv Γ) :
    XMainStep R Γ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
      ∃ rc' : Subst S α α,
        RcOk rc' (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
        XSatBy E R false rc' lv
          (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
        (∀ q : SVal S α ι,
          rSet (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv q.2
            ⊆ rSet Γ rc lv q.2) ∧
        (∀ (υ : S.Srt) (u : Val S α ι υ),
          rStar (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv
              (xFactsStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
              (Γ.filter XItem.isEqn) u
            ⊆ rSet Γ rc lv u) ∧
        MeasLt R
          (measOf R rc' lv (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
            XItem.norm t₀]))
          (measOf R rc lv Γ) ∧
        (∀ p : Sigma α, p ≠ (⟨τ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2) ∧
        XRecipe Γ (rc' τ X₀) := by
  classical
  obtain ⟨hfact₀, hded₂, -, ht₂, hmiss⟩ := hq
  refine ⟨.relate X₀ (xRule_of_mem_xFactsStrat hfact₀) hX₀, ?_⟩
  -- the assignment gives the fresh variable the derivation's own recipe
  set rc' : Subst S α α := compSo (oneSubst X₀ M₂) rc with hrc'def
  have hrcne : ∀ p : Sigma α, p ≠ (⟨τ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2 := by
    intro p hp
    rw [hrc'def, compSo, oneSubst_of_ne X₀ M₂ p.2 hp, Term.subst_var]
  have hagree : ∀ p ∈ xVars Γ, rc' p.1 p.2 = rc p.1 p.2 :=
    fun p hp => hrcne p fun hc => hX₀ (hc ▸ hp)
  have hrcX₀ : rc' τ X₀ = M₂.subst rc := by rw [hrc'def, compSo, oneSubst_self]
  -- it is a legal recipe, and it derives the value the constraint asks for
  have hded₂syn : XDed (xFacts Term.idSubst (dsubstVars S α ι) Γ) M₂ t₂ :=
    hded₂.mono fun q hq' => by
      obtain ⟨it, hit, -, hfact⟩ := hq'
      exact List.mem_map.mpr ⟨it, hit, hfact⟩
  have hM₂open : XRecipeOpen Γ M₂ := xRecipeOpen_of_xDed hwf hded₂syn
  have hrecipe : XRecipe Γ (rc' τ X₀) := by
    rw [hrcX₀]
    exact xRecipe_subst hrc hsat hM₂open
  have hfactseq : xFacts rc' lv Γ = xFacts rc lv Γ :=
    xFacts_congr_rc fun it hit p hp => hagree p (mem_xVars_of_mem_recipeVars hit hp)
  have hded : XDed (xFacts rc' lv Γ) (rc' τ X₀) (Val.isubst lv t₀) := by
    rw [hfactseq, hrcX₀, ← ht₂]
    exact XDed.inst_of_syn_of_cons (V := xPars Γ ∪ xDed Γ) hrc
      (fun υ x s _ hit => xDed_of_xSatBy hsat hit)
      (hded₂syn.mono fun q hq' => by
        obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hq'
        refine List.mem_map.mpr ⟨it, hit, ?_⟩
        cases it with
        | ded Y s => exact absurd hfact (by simp [XItem.fact])
        | _ => exact hfact) hM₂open.2
  refine ⟨rc', ?_, XSatBy.relate hagree hrecipe hded hnorm hsat, ?_⟩
  · intro q hq'
    rw [xPars_append, xPars_eq_empty (Γ := [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]) (fun it hit => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
        rcases hit with rfl | rfl | rfl <;> rfl), Set.union_empty] at hq'
    have hqv : q ∈ xVars Γ := by
      obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hq'
      refine mem_xVars_of_mem_xIntro (Set.mem_biUnion hit (XItem.mem_intro_of_bound ?_))
      cases it <;> simp_all [XItem.par, XItem.bound]
    rw [hagree q hqv]
    exact hrc q hq'
  -- the quadruple the step retires, and the family that retires it
  have hbound : ∀ p : Sigma α, p ∈ xPars Γ ∪ xDed Γ → p ∈ xVars Γ := by
    rintro p (hp | hp)
    · obtain ⟨it, hit, hb⟩ := List.mem_map.mp hp
      refine mem_xVars_of_mem_xIntro (Set.mem_biUnion hit (XItem.mem_intro_of_bound ?_))
      cases it <;> simp_all [XItem.par, XItem.bound]
    · obtain ⟨it, hit, hb⟩ := List.mem_map.mp hp
      refine mem_xVars_of_mem_xIntro (Set.mem_biUnion hit (XItem.mem_intro_of_bound ?_))
      cases it <;> simp_all [XItem.dedVar, XItem.bound]
  have hM₂eq : M₂.subst rc' = M₂.subst rc :=
    Term.subst_congr fun p hp => hagree p (hbound p (hM₂open.2 (Finset.mem_coe.mpr hp)))
  have hFvars : ∀ q ∈ xFactsStrat Γ, ↑(q.2.1).varFinset ⊆ xPars Γ ∪ xDed Γ :=
    fun q hq => varFinset_subset_of_mem_xFactsStrat hwf hq
  have hfactsub : xFactsStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
      XItem.norm t₀]) ⊆ xFactsStrat Γ := by
    rintro q ⟨it, hit, -, hfact⟩
    rcases List.mem_append.mp hit with hj | hj
    · exact ⟨it, hj, hstrat it hj, hfact⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl <;> exact absurd hfact (by simp [XItem.fact])
  -- the quadruples read over the equations the system had *before* the step (finding 69)
  have hleΨ : ∀ (υ : S.Srt) (u : Val S α ι υ),
      rStar (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv
          (xFactsStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
          (Γ.filter XItem.isEqn) u
        ⊆ rSet Γ rc lv u := by
    intro υ u
    rw [rStar_congr_levels xLevelsOk_relate]
    refine subset_trans (rStar_mono_facts hfactsub) ?_
    rw [rStar_congr_rc (fun it hit => (List.mem_filter.mp hit).1) hFvars hagree,
      rStar_filter_isEqn]
    exact subset_rfl
  have hle : ∀ q : SVal S α ι,
      rSet (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv q.2
        ⊆ rSet Γ rc lv q.2 := fun q =>
    subset_trans (rStar_anti_eqns fun _ _ _ _ h =>
      List.mem_append_left _ (List.mem_filter.mp h).1) (hleΨ q.1 q.2)
  -- the quadruple is no longer missing: the equation the step records identifies its recipes
  have hqout : ((M₀, t₀, M₂, t₂) : Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ)
      ∉ rSet (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv
        (Val.isubst lv t₀) := by
    rintro ⟨-, -, -, -, hmiss'⟩
    refine hmiss' ⟨[XItem.eqn [] (Term.var X₀) M₀], fun x hx => ?_, ?_, ?_⟩
    · rw [List.mem_singleton.mp hx]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · have hitem : XItem.eqn [] (M₂.subst rc') (M₀.subst rc')
          ∈ xSubstSo rc' ([XItem.eqn [] (Term.var X₀) M₀] : XSystem S α ι) := by
        refine List.mem_map.mpr ⟨XItem.eqn [] (Term.var X₀) M₀, List.mem_singleton_self _, ?_⟩
        rw [XItem.substSo, Term.subst_var, hrcX₀, ← hM₂eq]
      have h := XEqv.step (Γ := xSubstSo rc' ([XItem.eqn [] (Term.var X₀) M₀] : XSystem S α ι))
        (Zs := []) (M := M₂.subst rc') (N := M₀.subst rc') hitem Term.idSubst fun υ y _ => rfl
      rw [Term.subst_id, Term.subst_id] at h
      exact h.symm
    · dsimp only
      rw [xSubstSo, List.map_cons, List.map_nil, maxparEqns_cons, maxparEqns_nil, XItem.substSo,
        XItem.maxparEqn, Term.subst_var, hrcX₀, ← hM₂eq]
      omega
  refine ⟨hle, hleΨ, ?_, hrcne, hrecipe⟩
  refine measLt_relate hnorm hfin (hfin' rc') hstrat
    (xTotStratSys_relate hwf hwf' hstrat) hle ⟨τ, Val.isubst lv t₀⟩ ?_
  refine Set.ncard_lt_ncard ⟨hle ⟨τ, Val.isubst lv t₀⟩, fun hc => hqout (hc ?_)⟩
    (hfin.sets ⟨τ, Val.isubst lv t₀⟩)
  exact ⟨hfact₀, hded₂, rfl, ht₂, hmiss⟩

/-! ## `lem:comp_prio`'s first case

The progression lemma opens by asking whether some closed `R`-reduced `t` has `R(λ,Σ,t) ≠ ∅`. If one
does, a **subterm-minimal** one does (`exists_rSet_nonempty_min`), and `Relate` applies there: the
quadruple it retires is the one that was missing, and minimality is what makes the missing sets
empty at every *strict* subterm — which is the hypothesis the rules that run after it ask for. This
is that case, assembled. -/

section Prio

variable [∀ τ : S.Srt, Infinite (α τ)] {Γ : XSystem S α ι}

/-- **The first case of the progression lemma**: a system missing an equation admits a `Relate`
step, at a value minimal for the subterm order — the assignment survives it, the measure drops, and
below that value nothing is missing any more. The normality hypothesis is the thesis' reading of
`ℝ(λ,Σ,t)` at *`R`-reduced* `t` only: it is the environment rules' values that index the set, and
along a standard derivation those are reduced. -/
theorem exists_relate_of_rSet_nonempty [Subsingleton ι] (i₀ : ι) (hwf : XSysWF Γ)
    (hrc : RcOk rc Γ)
    (hstrat : XTotStratSys Γ)
    (hsat : XSatBy E R false rc lv Γ)
    (hne : ∃ q : SVal S α ι, (∀ i, Normal R (q.2 i)) ∧ (rSet Γ rc lv q.2).Nonempty) :
    ∃ (υ : S.Srt) (X₀ : α υ) (M₀ : Term S α υ) (t₀ : Val S α ι υ) (rc' : Subst S α α),
      XMainStep R Γ (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
        RcOk rc' (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
        XSatBy E R false rc' lv
          (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) ∧
        MeasLt R (measOf R rc' lv
            (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
          (measOf R rc lv Γ) ∧
        XRule Γ M₀ t₀ ∧ (⟨υ, X₀⟩ : Sigma α) ∉ xVars Γ ∧
        (∀ p : Sigma α, p ≠ (⟨υ, X₀⟩ : Sigma α) → rc' p.1 p.2 = rc p.1 p.2) ∧
        XRecipe Γ (rc' υ X₀) ∧
        ∀ (ν : S.Srt) (u : Val S α ι ν), (∀ i, Normal R (u i)) →
          IsProperSubterm (u i₀) (Val.isubst lv t₀ i₀) →
          rStar (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv
              (xFactsStrat (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀,
                XItem.norm t₀])) (Γ.filter XItem.isEqn) u = ∅ := by
  classical
  have hfin : RFinite Γ rc lv := rFinite_all i₀ Γ rc lv
  have hfin' : ∀ (υ : S.Srt) (X₀ : α υ) (M₀ : Term S α υ) (t₀ : Val S α ι υ)
      (rc' : Subst S α α),
      RFinite (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) rc' lv :=
    fun υ X₀ M₀ t₀ rc' => rFinite_all i₀ _ rc' lv
  -- a minimal *reduced* value missing an equation, and the quadruple it misses
  obtain ⟨q, hqn, hq, hmin⟩ := exists_rSet_nonempty_min_on i₀ hne
  obtain ⟨⟨M₁, t₁, M₂, t₂⟩, hfact, hded, hval₁, hval₂, hno⟩ := hq
  -- the rule whose value indexes the set, and that value is reduced because the index is
  have hrule₁ : XRule Γ M₁ t₁ := xRule_of_mem_xFactsStrat hfact
  have hnorm : ∀ i, Normal R (Val.isubst lv t₁ i) := fun i => hval₁ ▸ hqn i
  obtain ⟨X₀, hX₀⟩ := exists_fresh_sigma (xVars_finite Γ) q.1
  have hq' : ((M₁, t₁, M₂, t₂) :
      Term S α q.1 × Val S α ι q.1 × Term S α q.1 × Val S α ι q.1)
      ∈ rSet Γ rc lv (Val.isubst lv t₁) := by
    rw [hval₁]
    exact ⟨hfact, hded, hval₁, hval₂, hno⟩
  obtain ⟨hstep, rc', hrc', hsat', -, hsub, hlt, hrcne, hrecipe⟩ :=
    comp_relate hwf (hwf.relate hrule₁ fun hc => hX₀ (mem_xVars_of_mem_xIntro hc)) hrc hstrat
      hX₀ hnorm hfin (fun rc'' => hfin' q.1 X₀ M₁ t₁ rc'') hq' hsat
  refine ⟨q.1, X₀, M₁, t₁, rc', hstep, hrc', hsat', hlt, hrule₁, hX₀, hrcne, hrecipe,
    fun ν u hun hu => ?_⟩
  refine Set.subset_eq_empty (hsub ν u) (hmin ν u hun ?_)
  rwa [hval₁] at hu

end Prio

end Relate

end Procedure
