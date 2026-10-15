import Compute.Search
import Procedure.TermPrinc

/-!
# §4.5's readings of the steps the enumerators make

`lem:term_princ` reads a main step through `XTermSide`: the rule it fires at, its unifier, and for
the two `Context` rules the position of the block and — for `Context-1` — the `Discard` that takes
the rule it adds away again. A step the enumerators make satisfies those readings, and this file
says so, rule by rule, from each enumerator's data: `Constrain`'s and `Relate`'s readings are the
rule's own premises, `Narrowing`'s adds the subterm property, `Context-2`'s the position the
enumerator cuts at (`zoneCuts`), and `Context-1`'s is stated with the three phase-level conditions
the search supplies.

Every lemma gives the reading over `renClosureInj R₀.toRules`, the rule set the enumerators step
over; the search reads the measure at a renamed copy `ℛ` of `R₀` with the same closure
(`renClosureInj_rulesRen`).
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Constrain

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [Inhabited ι] [Subsingleton ι]

/-- **`Constrain`'s reading**, at any pair of systems the phase goes on to. -/
theorem stepConstrain_termSide {R : Rules S α} (i : ι) {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepConstrain fuel Γ) (Λ₁ Λ : XSystem S α ι) : XTermSide R i Γ Δ Λ₁ Λ := by
  rw [stepConstrain_eq, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  obtain ⟨Γ₁, it, Γ₂⟩ := s
  dsimp only at h ⊢
  cases it with
  | eq u v =>
    change Δ ∈ constrainAt fuel Γ₁ u v Γ₂ at h
    cases hu : unifyT fuel (eqnOf u v) [] with
    | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
    | outOfFuel => rw [constrainAt_outOfFuel hu] at h; exact absurd h (by simp)
    | success σ =>
      rw [constrainAt_success hu] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue =>
        rw [List.mem_singleton] at h
        subst h
        obtain ⟨hmgu, -, -, -, -⟩ := unify_spec hu
        refine xTermSide_constrain_of_rule i ?_ fun j => ?_
        · exact (isubst_diag_eq_iff (default : ι)).mpr
            (hmgu.unifies _ (List.mem_cons_self ..))
        · rw [val_apply_eq u j (default : ι), val_apply_eq v j (default : ι)]
          exact hmgu
  | _ => exact absurd h (by simp)

end Constrain

section Relate

variable [Kinds S] [DecidableEq (Sigma α)] [Fresh S α] [Fintype ι]

/-- **`Relate`'s reading** is the rule. -/
theorem stepRelate_termSide {R : Rules S α} (i : ι) {Γ Δ : XSystem S α ι} (h : Δ ∈ stepRelate Γ)
    (Λ₁ Λ : XSystem S α ι) : XTermSide R i Γ Δ Λ₁ Λ := by
  rw [stepRelate, List.mem_flatMap] at h
  obtain ⟨itR, hitR, h⟩ := h
  cases itR with
  | know M t =>
    rw [relateAt_know, List.mem_singleton] at h
    subst h
    exact xTermSide_relate_of_rule i _ hitR fun hc =>
      Fresh.fresh_notMem (xVarsFinset Γ) _ (mem_xVarsFinset.mpr hc)
  | _ => exact absurd h (by simp [relateAt])

end Relate

section Narrowing

variable [Kinds S] [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Inhabited ι]
  [Fintype ι] [Subsingleton ι] [∀ τ : S.Srt, Infinite (α τ)]

/-- **`Narrowing`'s reading at a redex and a copy of a rule**, from the step's own premises and the
subterm property. -/
theorem narrowOne_termSide {R : Rules S α} (i : ι) (hsubt : SubtermProperty R) {fuel : Nat}
    {Γ : XSystem S α ι} {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)}
    {Δ : XSystem S α ι}
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort ρ.head), l ≠ Term.var y)
    (hst : ⟨S.resSort ρ.head, redex ρ⟩ ∈ xSt Γ (default : ι))
    (h : Δ ∈ narrowOne fuel Γ ρ l) (Λ₁ Λ : XSystem S α ι) : XTermSide R i Γ Δ Λ₁ Λ := by
  cases hu : unifyT fuel [(⟨S.resSort ρ.head, redex ρ, l⟩ : Rule S α)] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [narrowOne_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [narrowOne_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue htests =>
      obtain ⟨hnorm, -, -, -, -, -⟩ := htests
      rw [List.mem_singleton] at h
      subst h
      obtain ⟨hmgu, -, -, -, -⟩ := unify_spec hu
      refine xTermSide_narrowing_of_rule i hsubt hR hl ?_ (forall₂_narrowSys ρ Γ)
        (fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp) ?_ ?_ hmgu ⟨default, hst⟩
      · exact hmgu.unifies _ (List.mem_cons_self ..)
      · intro p hp
        have := unify_dom_subset hu hp
        rw [eqnVars_cons, eqnVars_nil, Finset.union_empty] at this
        exact this
      · intro υ t ht j hc
        have hfalse := hnorm (XItem.norm t) ht
        rw [normHits, decide_eq_false_iff_not] at hfalse
        refine hfalse ?_
        rw [Term.mem_subtermsFinset, val_apply_eq t default j]
        exact hc

variable [Fresh S α]

/-- **And the enumerator's steps have it.** -/
theorem stepNarrow_termSide {R₀ : RuleList S α} (i : ι) (hsubt : SubtermProperty R₀.toRules)
    {fuel : Nat} {Γ Δ : XSystem S α ι} (h : Δ ∈ stepNarrow fuel R₀ Γ) (Λ₁ Λ : XSystem S α ι) :
    XTermSide (renClosureInj R₀.toRules) i Γ Δ Λ₁ Λ := by
  rw [stepNarrow, List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨q, hq, h⟩ := h
  have hst := mem_xStList hq
  obtain ⟨υ₀, l₀, r₀⟩ := p
  obtain ⟨υ, t⟩ := q
  cases t with
  | var x => exact absurd h (by simp [narrowAt])
  | app f hf args =>
    subst hf
    by_cases hsort : υ₀ = S.resSort f
    · subst hsort
      rw [narrowAt_app] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue htests =>
        exact narrowOne_termSide i (subtermProperty_renClosureInj hsubt)
          (mem_renClosureInj_subst (subset_renClosureInj hp) (isRen_ruleRen Γ l₀)
            (injOnVars_ruleRen Γ l₀))
          (fun y => ne_var_of_isApp htests.1 _ y) hst h Λ₁ Λ
    · rw [narrowAt_of_ne fuel Γ rfl args hsort] at h
      exact absurd h (by simp)

end Narrowing

/-! ## The two `Context` rules

The enumerators cut the system at a zone end and build their step from a premise bundle
(`context₂At_prem`, `context₁At_prem`); the bundle and the cut are what the reading needs — and, for
`Context-1`, what the phase owes: the rule it adds gone by the end, the `Discard` at its
position. -/

section Context

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Subsingleton ι]

/-- **A `Context-2` step the enumerator makes**, as its data: the cut — a zone end — and the
premise bundle at it. -/
theorem stepContext₂_prem {R₀ : RuleList S α} {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (ctx' : Term S (Hole S α) τ₀) (rcp : Subst S (Hole S α) α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
      (μ : Subst S α α) (xs : List (Sigma α)),
      Γ = Γ₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) ∧
      Δ = xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ ∧
      XContext₂Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d ctx' rcp tv Ys μ xs := by
  rw [stepContext₂, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨ctx', hctx, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  obtain ⟨σ, rfl, hprem⟩ := context₂At_prem
    (mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
      (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1))
    (pubTerm_of_mem_ctxList hctx) (inst_of_mem_ctxList hctx) (by rw [← hΓ]; exact hcs) h
  exact ⟨c.1, c.2, p.1, _, _, d, ctx', _, _, _, _, _, hΓ, hzone, rfl, hprem⟩

/-- **And its reading**, which is the bundle's with the cut. -/
theorem stepContext₂_termSide {R₀ : RuleList S α} (i : ι) {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) (Λ₁ Λ : XSystem S α ι) :
    XTermSide (renClosureInj R₀.toRules) i Γ Δ Λ₁ Λ := by
  obtain ⟨Γ₁, Γ₂, τ₀, l, r, d, ctx', rcp, tv, Ys, μ, xs, rfl, hzone, rfl, hprem⟩ :=
    stepContext₂_prem h
  exact xTermSide_context₂_of_rule i d hprem.hproper hprem.hR hprem.hrules hprem.hunif
    hprem.hsupp hprem.hxs hprem.hqfresh
    (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc))) hprem.hmgu hprem.hμfix hzone

/-- **A `Context-1` step the enumerator makes**, as its data. -/
theorem stepContext₁_prem {R₀ : RuleList S α} {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₁ fuel R₀ Γ) :
    ∃ (Γ₁ Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
      (μ : Subst S α α) (xs : List (Sigma α)),
      Γ = Γ₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p) ∧
      Δ = xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ ∧
      XContext₁Prem (renClosureInj R₀.toRules) Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs := by
  rw [stepContext₁, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  obtain ⟨σ, rfl, hprem⟩ := context₁At_prem
    (mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
      (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1)) (by rw [← hΓ]; exact hcs) h
  exact ⟨c.1, c.2, p.1, _, _, d, _, _, _, _, _, _, _, hΓ, hzone, rfl, hprem⟩


/-- **The same with the search's data**: the cut's first half is the first half of the cut, and the
rule carried is the block's, as the target holds it. -/
theorem stepContext₁Data_prem {R₀ : RuleList S α} {fuel : Nat} {Γ c₁ Δ : XSystem S α ι}
    {it : XItem S α ι} (h : (c₁, it, Δ) ∈ stepContext₁Data fuel R₀ Γ) :
    ∃ (Γ₂ : XSystem S α ι) (τ₀ : S.Srt) (l r : Term S α τ₀) (d : Decomp l)
      (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
      (tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ) (Ys : (q : Sigma (Hole S α)) → α q.1)
      (μ : Subst S α α) (xs : List (Sigma α)),
      Γ = c₁ ++ Γ₂ ∧ (∀ p ∈ xDed Γ₂, nPars c₁ < dedLevel (c₁ ++ Γ₂) p) ∧
      it = XItem.know (d.ctx.subst rcp') (Val.isubst (diag μ) (fun _ => r)) ∧
      Δ = xSubstFo μ (c₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ ∧
      XContext₁Prem (renClosureInj R₀.toRules) c₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs := by
  rw [stepContext₁Data, List.mem_flatMap] at h
  obtain ⟨c, hc, h⟩ := h
  have hΓ : Γ = c.1 ++ c.2 := eq_of_mem_zoneCuts hc
  have hzone := zone_of_mem_zoneCuts hc
  rw [List.mem_flatMap] at h
  obtain ⟨p, hp, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨d, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨cs, hcs, h⟩ := h
  obtain ⟨σ, rfl, rfl, rfl, hprem⟩ := context₁AtData_prem
    (mem_renClosureInj_subst (subset_renClosureInj (R := R₀.toRules) hp)
      (isRen_ruleRen Γ p.2.1) (injOnVars_ruleRen Γ p.2.1)) (by rw [← hΓ]; exact hcs) h
  exact ⟨c.2, p.1, _, _, d, _, _, _, _, _, _, _, hΓ, hzone, rfl, rfl, hprem⟩
end Context

section ContextSide

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι]

/-- **`Context-1`'s reading from its bundle**, with what the phase owes: the rule the step adds is
gone by the phase's end — or was there already — and the `Discard` that takes it away is at the
block's position. -/
theorem xTermSide_context₁_of_prem {R : Rules S α} (i : ι) {Γ₁ Γ₂ Δ Δ' Δ'' : XSystem S α ι}
    {τ₀ : S.Srt} {l r : Term S α τ₀} {d : Decomp l} {rcp rcp' : Subst S (Hole S α) α}
    {zc : Subst S α α} {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    {Ys : (q : Sigma (Hole S α)) → α q.1} {μ : Subst S α α} {xs : List (Sigma α)}
    (hprem : XContext₁Prem R Γ₁ Γ₂ (r := r) d rcp rcp' zc tv Ys μ xs)
    (hzone : ∀ p ∈ xDed Γ₂, nPars Γ₁ < dedLevel (Γ₁ ++ Γ₂) p)
    (hpol : XPolicyRun (xFrameList Γ₁).length Δ Δ')
    (hdisc : xNarr R Δ' i = xNarr R (Γ₁ ++ Γ₂) i → cCount Δ' = cCount (Γ₁ ++ Γ₂) →
      xLevelSum R Δ' = xLevelSum R (Γ₁ ++ Γ₂) →
      ∀ (Λ₁ Λ₂ : XSystem S α ι) (τ : S.Srt) (M : Term S α τ) (t : Val S α ι τ),
        Δ = Λ₁ ++ XItem.know M t :: Λ₂ → (xFrameList Λ₁).length = (xFrameList Γ₁).length →
        ∃ N : Term S α τ, XDiscardable Λ₁ M t Λ₂ N)
    (hcut : XDiscardStep Δ Δ'')
    (hlen : ∀ Λ₁ Λ₂ : XSystem S α ι, ∀ (υ₀ : S.Srt) (M₀ N₀ : Term S α υ₀)
      (t₀ : Val S α ι υ₀), Δ = Λ₁ ++ XItem.know M₀ t₀ :: Λ₂ →
      Δ'' = Λ₁ ++ XItem.eqn ([] : List (Sigma α)) N₀ M₀ :: Λ₂ →
      (xFrameList Λ₁).length = (xFrameList Γ₁).length) :
    XTermSide R i (Γ₁ ++ Γ₂)
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) Δ Δ' :=
  xTermSide_context₁_of_rule i d hprem.hproper hprem.hR hprem.hr hprem.hrules hprem.hsame
    hprem.hunif hprem.hsupp hprem.hxs hprem.hqfresh
    (fun q hq hc => hprem.hYnew q hq (Or.inl (Or.inl hc))) hprem.hmgu hprem.hμfix hpol hdisc hzone
    hcut hlen

end ContextSide

/-! ## The four main rules that add no environment rule keep their count

What the search used to test at run time (`xKnowSize Θ ≤ xKnowSize Γ`, the stopping condition's
reading at the pre-resolved system being for the rules that add no rule) is a theorem about the
enumerators: `Relate` appends a constraint, an equation and a normalisation condition, `Constrain`
retires an equality constraint for records and a condition, `Narrowing` replaces nodes and appends
conditions and records, and `Context-2` inserts a rule-free block. -/

section KnowSize

/-- `Narrowing`'s normalisation conditions are no rules. -/
theorem xKnowSize_xNorms (ρ : ElemRepl S α) : xKnowSize (xNorms (ι := ι) ρ) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  rw [xNorms, List.mem_ofFn] at hit
  obtain ⟨j, rfl⟩ := hit
  simp [XItem.isKnow]

theorem xKnowSize_le_of_mem_stepRelate [Fresh S α] [DecidableEq (Sigma α)] [Fintype ι]
    {Γ Δ : XSystem S α ι} (h : Δ ∈ stepRelate Γ) : xKnowSize Δ ≤ xKnowSize Γ := by
  rw [stepRelate, List.mem_flatMap] at h
  obtain ⟨itR, -, h⟩ := h
  cases itR with
  | know M t =>
    rw [relateAt_know, List.mem_singleton] at h
    subst h
    rw [xKnowSize_append, xKnowSize_cons_of_not_know rfl, xKnowSize_cons_of_not_know rfl,
      xKnowSize_cons_of_not_know rfl, xKnowSize_nil]
    omega
  | _ => exact absurd h (by simp [relateAt])

theorem xKnowSize_le_of_mem_stepConstrain [DecidableEq (Sigma α)] [DecidableEq S.Op]
    [Inhabited ι] {fuel : Nat} {Γ Δ : XSystem S α ι} (h : Δ ∈ stepConstrain fuel Γ) :
    xKnowSize Δ ≤ xKnowSize Γ := by
  rw [stepConstrain_eq, List.mem_flatMap] at h
  obtain ⟨s, hs, h⟩ := h
  have hΓ : Γ = s.1 ++ s.2.1 :: s.2.2 := eq_of_mem_splits hs
  rw [hΓ]
  obtain ⟨Γ₁, it, Γ₂⟩ := s
  cases it with
  | eq u v =>
    dsimp only at h
    cases hu : unifyT fuel (eqnOf u v) [] with
    | fail => rw [constrainAt_fail hu] at h; exact absurd h (by simp)
    | outOfFuel => rw [constrainAt_outOfFuel hu] at h; exact absurd h (by simp)
    | success σ =>
      rw [constrainAt_success hu] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue =>
        rw [List.mem_singleton] at h
        subst h
        rw [xKnowSize_append (Γ := xSubstFo _ _), xKnowSize_records, xKnowSize_substFo,
          xKnowSize_append, xKnowSize_append, xKnowSize_cons_of_not_know rfl, xKnowSize_nil,
          xKnowSize_append, xKnowSize_cons_of_not_know rfl]
        dsimp only
        omega
  | _ => exact absurd h (by simp)

theorem xKnowSize_le_of_mem_narrowOne [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] {fuel : Nat} {Γ Δ : XSystem S α ι}
    {ρ : ElemRepl S α} {l : Term S α (S.resSort ρ.head)} (h : Δ ∈ narrowOne fuel Γ ρ l) :
    xKnowSize Δ ≤ xKnowSize Γ := by
  cases hu : unifyT fuel [⟨S.resSort ρ.head, redex ρ, l⟩] [] with
  | fail => rw [narrowOne_fail hu] at h; exact absurd h (by simp)
  | outOfFuel => rw [narrowOne_outOfFuel hu] at h; exact absurd h (by simp)
  | success σ =>
    rw [narrowOne_success hu] at h
    split at h
    case isFalse => exact absurd h (by simp)
    case isTrue =>
      rw [List.mem_singleton] at h
      subst h
      rw [xKnowSize_append (Γ := xSubstFo _ _), xKnowSize_records, xKnowSize_substFo,
        xKnowSize_append, xKnowSize_of_narrows (forall₂_narrowSys ρ Γ), xKnowSize_xNorms]
      omega

theorem xKnowSize_le_of_mem_stepNarrow [DecidableEq S.Srt] [DecidableEq S.Op]
    [DecidableEq (Sigma α)] [Inhabited ι] [Fintype ι] [Fresh S α] {R₀ : RuleList S α}
    {fuel : Nat} {Γ Δ : XSystem S α ι} (h : Δ ∈ stepNarrow fuel R₀ Γ) :
    xKnowSize Δ ≤ xKnowSize Γ := by
  rw [stepNarrow, List.mem_flatMap] at h
  obtain ⟨p, -, h⟩ := h
  rw [List.mem_flatMap] at h
  obtain ⟨q, -, h⟩ := h
  obtain ⟨υ₀, l₀, r₀⟩ := p
  obtain ⟨υ, t⟩ := q
  cases t with
  | var x => exact absurd h (by simp [narrowAt])
  | app f hf args =>
    subst hf
    by_cases hsort : υ₀ = S.resSort f
    · subst hsort
      rw [narrowAt_app] at h
      split at h
      case isFalse => exact absurd h (by simp)
      case isTrue => exact xKnowSize_le_of_mem_narrowOne h
    · rw [narrowAt_of_ne fuel Γ rfl args hsort] at h
      exact absurd h (by simp)

theorem xKnowSize_le_of_mem_stepContext₂ [Kinds S] [DecidablePred (Kinds.Pub (S := S))]
    [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι]
    [Fintype ι] [Subsingleton ι] {R₀ : RuleList S α} {fuel : Nat} {Γ Δ : XSystem S α ι}
    (h : Δ ∈ stepContext₂ fuel R₀ Γ) : xKnowSize Δ ≤ xKnowSize Γ := by
  obtain ⟨Γ₁, Γ₂, τ₀, l, r, d, ctx', rcp, tv, Ys, μ, xs, rfl, -, rfl, -⟩ := stepContext₂_prem h
  rw [xKnowSize_append (Γ := xSubstFo _ _), xKnowSize_records, xKnowSize_substFo,
    xKnowSize_append, xKnowSize_append, xKnowSize_append, Decomp.block₂, xKnowSize_append,
    xKnowSize_append, xKnowSize_constraints, xKnowSize_norms, xKnowSize_cons_of_not_know rfl,
    xKnowSize_nil]
  omega

/-- **The four enumerators add no rule.** -/
theorem xKnowSize_le_of_mem_mainSteps₄ [Kinds S] [DecidablePred (Kinds.Pub (S := S))]
    [DecidableEq S.Srt] [DecidableEq S.Op] [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι]
    [Fintype ι] [Subsingleton ι] {R₀ : RuleList S α} {fuel : Nat} {Γ Θ : XSystem S α ι}
    (h : Θ ∈ mainSteps₄ fuel R₀ Γ) : xKnowSize Θ ≤ xKnowSize Γ := by
  rw [mainSteps₄, List.mem_append, List.mem_append, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact xKnowSize_le_of_mem_stepConstrain h
  · exact xKnowSize_le_of_mem_stepNarrow h
  · exact xKnowSize_le_of_mem_stepRelate h
  · exact xKnowSize_le_of_mem_stepContext₂ h

end KnowSize

end Compute
