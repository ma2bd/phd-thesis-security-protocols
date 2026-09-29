import Procedure.Vnps

/-!
# §4.3.5's last two statements: the rules and the equations a standard derivation generates

Propositions 4.26 and 4.27 say what the environment rules and the equations of a system reached by a
standard derivation look like: each of them is *totally stratified* — it needs a parameter published
later than the constraint of any of its variables — unless it is the one the last `Context` or
`Relate` step has just created and the system is not pre-resolved yet. §4.4's measure and §4.5's
termination both rest on this.

The thesis' proof has two halves. One is bookkeeping: the condition survives every rule, because the
recipes only ever get substituted by images legal at each variable's own arity. The other is the
`Context-1` case, where the rule the step *adds* is not totally stratified until the pre-resolution
phase that follows has finished — and that is where Corollary 4.25 is used.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Totally stratified recipes

The definition the two `prop:total_strat_*` are about: a recipe is *totally stratified* when it
needs a parameter published later than the constraint of any of its variables. On such recipes the
stratification pre-order is total — `M ⪯ N` is then just `maxpar(M) ≤ maxpar(N)` — which is what
§4.4's measure rests on. And the condition survives the substitutions the rules apply: that is the
first line of the thesis' proof of Proposition 4.26, and the arithmetic behind it is the same
two-system reading of a step's record as Lemma 4.23's. -/

section TotStrat

variable [DecidableEq (Sigma α)]

/-- **Totally stratified** (the definition following Proposition 4.26). -/
def XTotStrat (Γ : XSystem S α ι) {τ : S.Srt} (M : Term S α τ) : Prop :=
  maxar Γ M < maxpar Γ M

/-- The condition read on an item: the environment rules are the `pub` and `know` items, the recipe
of a `pub` item being the parameter it publishes. -/
def XItem.TotStratOk (Γ : XSystem S α ι) : XItem S α ι → Prop
  | .pub (τ := τ) w _ => XTotStrat Γ (Term.var w : Term S α τ)
  | .know M _ => XTotStrat Γ M
  | _ => True

/-- **Every environment rule of the system is totally stratified**: condition (i) of
Proposition 4.26, read on the whole system. -/
def XTotStratSys (Γ : XSystem S α ι) : Prop := ∀ it ∈ Γ, XItem.TotStratOk Γ it

/-- **On a totally stratified recipe the pre-order is the comparison of the parameter levels**, so
`⪯` is total there. -/
theorem xPrec_iff_of_totStrat {Γ : XSystem S α ι} {τ τ' : S.Srt} {M : Term S α τ}
    {N : Term S α τ'} (hM : XTotStrat Γ M) :
    XPrec Γ M N ↔ maxpar Γ M ≤ maxpar Γ N := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun p hp => Or.inr ?_⟩⟩
  have h1 : dedLevel Γ p ≤ maxar Γ M := dedLevel_le_maxar hp
  rw [XTotStrat] at hM
  omega

variable [Kinds S]

/-- **Total stratification survives a step's record**: the images are legal at each variable's own
arity, so no variable of the new recipe has a constraint later than a parameter the old one already
needed. -/
theorem xTotStrat_subst {Γ Γ' : XSystem S α ι} {ρ : Subst S α α} (hwf' : XSysWF Γ')
    (hlev : XLevelsOk Γ Γ') (hrec : XRecordOk Γ Γ' ρ) {τ : S.Srt} {M : Term S α τ}
    (hopen : ∀ p ∈ M.varFinset, p ∈ xPars Γ ∨ p ∈ xDed Γ) (hM : XTotStrat Γ M) :
    XTotStrat Γ' (M.subst ρ) := by
  rw [XTotStrat] at hM
  have hmaxpar : maxpar Γ M ≤ maxpar Γ' (M.subst ρ) := by
    have h1 : maxpar Γ M ≤ maxpar Γ (M.subst ρ) := maxpar_le_maxpar_subst hrec.1 M
    have h2 : maxpar Γ (M.subst ρ) = maxpar Γ' (M.subst ρ) :=
      Finset.sup_congr rfl fun q _ => (hlev.1 q).symm
    omega
  have hle : maxar Γ' (M.subst ρ) ≤ maxar Γ M := by
    rw [maxar_subst]
    refine Finset.sup_le fun p hp => ?_
    rcases hopen p hp with hpar | hded
    · -- a parameter is left alone, and no constraint introduces it
      have hfix : ρ p.1 p.2 = Term.var p.2 := hrec.1 p hpar
      have hpos : 0 < parLevel Γ' p := by
        rw [hlev.1 p]
        exact (parLevel_pos_iff Γ p).mpr hpar
      have hnd : p ∉ xDed Γ' := fun hc =>
        hwf'.not_mem_xDed ((parLevel_pos_iff Γ' p).mp hpos) hc
      rw [hfix, maxar_var, dedLevel_eq_zero_of_not_mem hnd]
      exact Nat.zero_le _
    · -- and a constraint's variable receives a recipe legal at its own arity
      exact le_trans (hrec.2 p hded).2 (dedLevel_le_maxar hp)
  rw [XTotStrat]
  omega

end TotStrat

/-! ## What a rule does to the environment rules

Every rule but `Context-1` leaves the environment rules as they were, with their recipes
substituted by what the step records: nothing else happens to them, since `Discard` only removes
one and the `Context` rules' blocks carry at most the one `Context-1` adds. That, together with the
levels of the old constraints not moving, is all it takes for total stratification to travel. -/

section Keeps

variable {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

variable [DecidableEq (Sigma α)]

variable [Kinds S]

/-- A `pub` item is totally stratified by itself: it publishes a parameter, and a parameter is no
constraint's variable. -/
theorem totStratOk_pub (hwf : XSysWF Γ) {τ : S.Srt} {w : α τ} {t : Val S α ι τ}
    (hit : XItem.pub w t ∈ Γ) : XTotStrat Γ (Term.var w : Term S α τ) := by
  have hpar : (⟨τ, w⟩ : Sigma α) ∈ xPars Γ := mem_xPars_of_mem hit
  have hnd : (⟨τ, w⟩ : Sigma α) ∉ xDed Γ := fun hc => hwf.not_mem_xDed hpar hc
  rw [XTotStrat, maxar_var, maxpar_var, dedLevel_eq_zero_of_not_mem hnd]
  exact (parLevel_pos_iff Γ _).mpr hpar

/-- The identity is a legal record whenever the levels have not moved. -/
theorem xRecordOk_idSubst (hwf : XSysWF Γ) (hlev : XLevelsOk Γ Γ') :
    XRecordOk Γ Γ' Term.idSubst := by
  refine ⟨fun p _ => rfl, fun p hp => ?_⟩
  have hnp : p ∉ xPars Γ := fun hc => hwf.not_mem_xDed hc hp
  have h0 : parLevel Γ p = 0 := by
    by_contra hc
    exact hnp ((parLevel_pos_iff Γ p).mp (by omega))
  rw [Term.idSubst, maxpar_var, maxar_var, hlev.1 p, h0]
  exact ⟨Nat.zero_le _, hlev.2 p hp⟩

/-- **Total stratification travels to the next system.** -/
theorem xTotStratSys_of_keeps (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hrec : XRecordOk Γ Γ' ρ) (hknow : XKnowFrom Γ Γ' ρ) (htot : XTotStratSys Γ) :
    XTotStratSys Γ' := by
  intro it hit
  cases it with
  | pub w t => exact totStratOk_pub hwf' hit
  | know M t =>
    obtain ⟨M₀, t₀, hmem, rfl⟩ := hknow M t hit
    refine xTotStrat_subst hwf' hlev hrec ?_ (htot _ hmem)
    intro p hp
    exact (hwf.xRecipeOpen_of_xRule (Or.inr hmem)).2 (Finset.mem_coe.mpr hp)
  | _ => trivial

/-- **A pre-resolution step keeps the environment rules totally stratified.** -/
theorem xTotStratSys_of_step [Nonempty ι] (hwf : XSysWF Γ) (hwf' : XSysWF Γ')
    (hstrat : XStrat Γ) (hstep : XStep Γ (some Γ')) (htot : XTotStratSys Γ) :
    XTotStratSys Γ' := by
  obtain ⟨ρ, hlev, hrec, hknow, -⟩ := exists_xPrecOf_xVnps_of_step hwf hwf' hstrat hstep
  exact xTotStratSys_of_keeps hwf hwf' hlev hrec hknow htot

/-- **And so does a whole run of them.** -/
theorem xTotStratSys_of_preStar [Nonempty ι] (hwf : XSysWF Γ) (hstrat : XStrat Γ)
    (hrun : XPreStar Γ Γ') (htot : XTotStratSys Γ) : XTotStratSys Γ' := by
  induction hrun with
  | refl => exact htot
  | @tail Δ Θ hrun hstep ih =>
    exact xTotStratSys_of_step (xSysWF_of_preStar hwf hrun)
      (xSysWF_of_step (xSysWF_of_preStar hwf hrun) hstep)
      (xStrat_of_preStar hwf hstrat hrun) hstep ih

end Keeps

/-! ## The rules that substitute no recipe

`Relate`, `Discard`, `Constrain`, `Context-2` and `Narrowing` leave every recipe as it was; all that
has to be checked of them is that no old constraint gains arity and no parameter moves. -/

section MainRules

variable {Γ Γ' : XSystem S α ι} {μ : Subst S α α} {xs : List (Sigma α)}

/-- A narrowed environment rule keeps its recipe. -/
theorem exists_val_of_narrows_know {ρ₀ : ElemRepl S α} {it : XItem S α ι} {τ : S.Srt}
    {M : Term S α τ} {t' : Val S α ι τ} (h : XItem.Narrows ρ₀ it (XItem.know M t')) :
    ∃ t₀ : Val S α ι τ, it = XItem.know M t₀ := by
  cases h with
  | know M h => exact ⟨_, rfl⟩

variable [Kinds S] [DecidableEq (Sigma α)]

/-- Total stratification travels through a rule that substitutes no recipe. -/
theorem xTotStratSys_of_id (hwf : XSysWF Γ) (hwf' : XSysWF Γ') (hlev : XLevelsOk Γ Γ')
    (hknow : XKnowFrom Γ Γ' Term.idSubst) (htot : XTotStratSys Γ) : XTotStratSys Γ' :=
  xTotStratSys_of_keeps hwf hwf' hlev (xRecordOk_idSubst hwf hlev) hknow htot

/-- **Relate** appends a constraint, an equation and a normalisation condition. -/
theorem xTotStratSys_relate {τ : S.Srt} {X₀ : α τ} {M₀ : Term S α τ} {t₀ : Val S α ι τ}
    (hwf : XSysWF Γ)
    (hwf' : XSysWF (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]))
    (htot : XTotStratSys Γ) :
    XTotStratSys (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  have hpar : ∀ jt ∈ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
      XItem.par jt = none := by
    intro jt hjt
    rcases List.mem_cons.mp hjt with rfl | hjt
    · rfl
    · rcases List.mem_cons.mp hjt with rfl | hjt
      · rfl
      · rcases List.mem_cons.mp hjt with rfl | hjt
        · rfl
        · exact absurd hjt (by simp)
  refine xTotStratSys_of_id hwf hwf' ⟨fun q => ?_, fun p hp => ?_⟩ (fun M t hmem => ?_) htot
  · have h1 := parLevel_insert_block hpar Γ [] q
    simpa using h1
  · exact le_of_eq (dedLevel_append_of_mem Γ _ p hp)
  · rcases List.mem_append.mp hmem with hj | hj
    · exact ⟨M, t, hj, by rw [Term.subst_id]⟩
    · rcases List.mem_cons.mp hj with heq | hj
      · exact absurd heq (by simp)
      · rcases List.mem_cons.mp hj with heq | hj
        · exact absurd heq (by simp)
        · rcases List.mem_cons.mp hj with heq | hj
          · exact absurd heq (by simp)
          · exact absurd hj (by simp)

/-- **Discard** replaces an environment rule by the equation between the two recipes. -/
theorem xTotStratSys_discard {τ : S.Srt} {M N : Term S α τ} {t : Val S α ι τ}
    {Γ₁ Γ₂ : XSystem S α ι} (hwf : XSysWF (Γ₁ ++ XItem.know M t :: Γ₂))
    (hwf' : XSysWF (Γ₁ ++ XItem.eqn [] N M :: Γ₂))
    (htot : XTotStratSys (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XTotStratSys (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  have hf := forall₂_replace (Γ₁ := Γ₁) (Γ₂ := Γ₂) (it := XItem.know M t)
    (it' := XItem.eqn [] N M) rfl rfl
  refine xTotStratSys_of_id hwf hwf'
    ⟨fun q => parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hf) q,
      fun p _ => le_of_eq (dedLevel_forall₂ hf p)⟩ (fun M' t' hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · exact ⟨M', t', List.mem_append_left _ hj, by rw [Term.subst_id]⟩
  · rcases List.mem_cons.mp hj with heq | hj
    · exact absurd heq (by simp)
    · exact ⟨M', t', List.mem_append_right _ (List.mem_cons_of_mem _ hj), by rw [Term.subst_id]⟩

/-- **Constrain** drops the equation it solves, adds a normalisation condition, substitutes the
values and records the unifier. -/
theorem xTotStratSys_constrain {τ : S.Srt} {u v : Val S α ι τ} {Γ₁ Γ₂ : XSystem S α ι}
    (hwf : XSysWF (Γ₁ ++ XItem.eq u v :: Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ))
    (htot : XTotStratSys (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XTotStratSys (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  have hnorm : ∀ jt ∈ [XItem.norm (ι := ι) u], XItem.par jt = none := by
    intro jt hjt
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    rfl
  have hnormd : ∀ (p : Sigma α), ∀ jt ∈ [XItem.norm (ι := ι) u],
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain rfl : jt = XItem.norm u := by simpa using hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  refine xTotStratSys_of_id hwf hwf' ⟨fun q => ?_, fun p hp => ?_⟩ (fun M t hmem => ?_) htot
  · -- the levels of the parameters are those of the old system
    have h1 : parLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) q
        = parLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) q := by
      have h2 := parLevel_insert_substFo (Γ₁ := Γ₁ ++ Γ₂ ++ [XItem.norm u])
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
        (by simp) q
      simpa using h2
    have h3 : parLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) q = parLevel (Γ₁ ++ Γ₂) q := by
      have h4 := parLevel_insert_block hnorm (Γ₁ ++ Γ₂) [] q
      simpa using h4
    have h5 : parLevel (Γ₁ ++ Γ₂) q = parLevel (Γ₁ ++ XItem.eq u v :: Γ₂) q := by
      rw [parLevel, parLevel, parLevel?_insert (it := XItem.eq u v) (by simp [XItem.par]) Γ₁ Γ₂ q]
    rw [h1, h3, h5]
  · -- and no constraint of the old system gains arity
    have hpold : p ∈ xDed (Γ₁ ++ Γ₂) := by
      obtain ⟨jt, hjt, hjd⟩ := List.mem_map.mp hp
      rcases List.mem_append.mp hjt with hj | hj
      · exact List.mem_map.mpr ⟨jt, List.mem_append_left _ hj, hjd⟩
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hjd (by simp [XItem.dedVar])
        · exact List.mem_map.mpr ⟨jt, List.mem_append_right _ hj, hjd⟩
    have h1 : dedLevel (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) p
        = dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p := by
      have h2 := dedLevel_insert_substFo (Γ₁ := Γ₁ ++ Γ₂ ++ [XItem.norm u])
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
        (by simp) (by simp) (p := p) (by
          have h6 : p ∈ xDed (Γ₁ ++ Γ₂) := hpold
          simp only [xDed_append] at h6 ⊢
          tauto)
      simpa using h2
    have h3 : dedLevel (Γ₁ ++ Γ₂ ++ [XItem.norm u]) p = dedLevel (Γ₁ ++ Γ₂) p := by
      have h4 := dedLevel_insert_block (hnormd p) (Γ₁ ++ Γ₂) []
      simpa using h4
    have h5 : dedLevel (Γ₁ ++ Γ₂) p = dedLevel (Γ₁ ++ XItem.eq u v :: Γ₂) p := by
      rw [dedLevel, dedLevel, dedLevel?_insert (it := XItem.eq u v) (by simp [XItem.par])
        (by simp [XItem.dedVar]) Γ₁ Γ₂]
    rw [h1, h3, h5]
  · -- and its environment rules are the old ones
    rcases List.mem_append.mp hmem with hj | hj
    · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
      refine ⟨M, t₀, ?_, by rw [Term.subst_id]⟩
      rcases List.mem_append.mp hj' with hk | hk
      · rcases List.mem_append.mp hk with hk | hk
        · exact List.mem_append_left _ hk
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hk)
      · simp at hk
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

/-- The block `Context-2` inserts carries no environment rule. -/
theorem not_mem_know_block₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ} :
    XItem.know M t ∉ d.block₂ (ι := ι) Ys rcp ctx' := by
  intro h
  rw [Decomp.block₂] at h
  rcases List.mem_append.mp h with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · simp at hj

/-- **Context-2** inserts a block with no environment rule in it. -/
theorem xTotStratSys_context₂ {τ₀ : S.Srt} {l : Term S α τ₀} (d : Decomp l)
    {Ys : (q : Sigma (Hole S α)) → α q.1} {rcp : Subst S (Hole S α) α}
    {ctx' : Term S (Hole S α) τ₀} {Γ₁ Γ₂ : XSystem S α ι}
    (hYnew : ∀ q ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) ∉ xIntro (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs})
    (hwf : XSysWF (Γ₁ ++ Γ₂))
    (hwf' : XSysWF (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ))
    (htot : XTotStratSys (Γ₁ ++ Γ₂)) :
    XTotStratSys (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  have hfr : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx', ∀ p : Sigma α,
      XItem.dedVar jt = some p → p ∉ xDed (Γ₁ ++ Γ₂) := by
    intro jt hjt p hp hc
    obtain ⟨q, hq, rfl⟩ := dedVar_of_mem_block₂ d jt hjt p hp
    exact hYnew q (List.mem_append_left _ hq)
      (Or.inl (xBound_subset_xIntro _ (xDed_subset_xBound _ hc)))
  refine xTotStratSys_of_id hwf hwf'
    ⟨fun q => parLevel_insert_substFo (par_eq_none_of_mem_block₂ d) q,
      fun p hp => le_of_eq (dedLevel_insert_substFo (par_eq_none_of_mem_block₂ d) hfr hp)⟩
    (fun M t hmem => ?_) htot
  rcases List.mem_append.mp hmem with hj | hj
  · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
    refine ⟨M, t₀, ?_, by rw [Term.subst_id]⟩
    rcases List.mem_append.mp hj' with hk | hk
    · rcases List.mem_append.mp hk with hk | hk
      · exact List.mem_append_left _ hk
      · exact absurd hk (not_mem_know_block₂ d)
    · exact List.mem_append_right _ hk
  · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
    exact absurd heq (by simp)

/-- **Narrowing** replaces a term inside the values, and leaves every recipe alone. -/
theorem xTotStratSys_narrowing {ρ₀ : ElemRepl S α} {Γ Γ'' : XSystem S α ι}
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'') (hwf : XSysWF Γ)
    (hwf' : XSysWF (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ))
    (htot : XTotStratSys Γ) :
    XTotStratSys (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  have hNpar : ∀ jt ∈ xNorms (ι := ι) ρ₀, XItem.par jt = none := by
    intro jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    rfl
  have hNded : ∀ (p : Sigma α), ∀ jt ∈ xNorms (ι := ι) ρ₀,
      XItem.par jt = none ∧ XItem.dedVar jt ≠ some p := by
    intro p jt hjt
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hjt
    exact ⟨rfl, by simp [XItem.dedVar]⟩
  have hsel : List.Forall₂ (fun it jt => XItem.par it = XItem.par jt ∧
      XItem.dedVar it = XItem.dedVar jt) Γ Γ'' :=
    hnar.imp fun _ _ hit => ⟨(XItem.par_narrows hit).symm, (XItem.dedVar_narrows hit).symm⟩
  refine xTotStratSys_of_id hwf hwf' ⟨fun q => ?_, fun p hp => ?_⟩ (fun M t hmem => ?_) htot
  · have h1 : parLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo (ι := ι) xs μ) q
        = parLevel (Γ'' ++ xNorms ρ₀) q := by
      have h2 := parLevel_insert_substFo (Γ₁ := Γ'' ++ xNorms ρ₀)
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs) (by simp) q
      simpa using h2
    have h3 : parLevel (Γ'' ++ xNorms (ι := ι) ρ₀) q = parLevel Γ'' q := by
      have h4 := parLevel_insert_block hNpar Γ'' [] q
      simpa using h4
    rw [h1, h3, parLevel_forall₂ (List.Forall₂.imp (fun _ _ hit => hit.1) hsel) q]
  · have hp'' : p ∈ xDed Γ'' := by
      rw [xDed_forall₂ hnar]
      exact hp
    have h1 : dedLevel (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo (ι := ι) xs μ) p
        = dedLevel (Γ'' ++ xNorms ρ₀) p := by
      have h2 := dedLevel_insert_substFo (Γ₁ := Γ'' ++ xNorms ρ₀)
        (Γ₂ := ([] : XSystem S α ι)) (Δ := ([] : XSystem S α ι)) (μ := μ) (xs := xs)
        (by simp) (by simp) (p := p) (by
          simp only [xDed_append] at *
          tauto)
      simpa using h2
    have h3 : dedLevel (Γ'' ++ xNorms (ι := ι) ρ₀) p = dedLevel Γ'' p := by
      have h4 := dedLevel_insert_block (hNded p) Γ'' []
      simpa using h4
    rw [h1, h3, dedLevel_forall₂ hsel p]
  · rcases List.mem_append.mp hmem with hj | hj
    · obtain ⟨t₀, hj', rfl⟩ := mem_know_of_mem_xSubstFo hj
      rcases List.mem_append.mp hj' with hk | hk
      · obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hk
        obtain ⟨t₁, rfl⟩ := exists_val_of_narrows_know hnarrow
        exact ⟨M, t₁, hit, by rw [Term.subst_id]⟩
      · obtain ⟨i, heq⟩ := List.mem_ofFn.mp hk
        exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)

end MainRules

/-! ## The environment rules travel

Lemma 4.21 says the *facts* of a system are facts of the next; the `Context-1` case of
Proposition 4.26 needs the syntactic half of that for the environment rules: each of them is still
one, with its recipe and its value substituted by what the step records. -/

section RuleTo

variable {Γ Γ' : XSystem S α ι} {ρ μ : Subst S α α}

/-- **Every environment rule travels**, its recipe substituted by what the step records and its
value by the unifier. -/
def XRuleTo (Γ Γ' : XSystem S α ι) (ρ μ : Subst S α α) : Prop :=
  ∀ {τ : S.Srt} (M : Term S α τ) (t : Val S α ι τ), XRule Γ M t →
    XRule Γ' (M.subst ρ) (Val.isubst (diag μ) t)

theorem xRuleTo_rfl (Γ : XSystem S α ι) : XRuleTo Γ Γ Term.idSubst Term.idSubst := by
  intro τ M t hrule
  rw [Term.subst_id, isubst_diag_id]
  exact hrule

theorem XRuleTo.trans {Γ'' : XSystem S α ι} {ρ' μ' : Subst S α α} (h : XRuleTo Γ Γ' ρ μ)
    (h' : XRuleTo Γ' Γ'' ρ' μ') : XRuleTo Γ Γ'' (compSo ρ ρ') (compSo μ μ') := by
  intro τ M t hrule
  have h1 := h' _ _ (h M t hrule)
  rw [Term.subst_subst] at h1
  have h2 : Val.isubst (diag μ') (Val.isubst (diag μ) t) = Val.isubst (diag (compSo μ μ')) t := by
    funext i
    rw [isubst_diag_apply, isubst_diag_apply, isubst_diag_apply, Term.subst_subst]
    rfl
  rw [h2] at h1
  exact h1

/-- It is enough to carry the two kinds of item an environment rule can be. -/
theorem xRuleTo_of_items
    (hpub : ∀ (υ : S.Srt) (w : α υ) (u : Val S α ι υ), XItem.pub w u ∈ Γ →
      ρ υ w = Term.var w ∧ XItem.pub w (Val.isubst (diag μ) u) ∈ Γ')
    (hknow : ∀ (υ : S.Srt) (N : Term S α υ) (u : Val S α ι υ), XItem.know N u ∈ Γ →
      XItem.know (N.subst ρ) (Val.isubst (diag μ) u) ∈ Γ') : XRuleTo Γ Γ' ρ μ := by
  intro τ M t hrule
  rcases hrule with ⟨w, rfl, hmem⟩ | hmem
  · obtain ⟨h1, h2⟩ := hpub _ w t hmem
    exact Or.inl ⟨w, by rw [Term.subst_var, h1], h2⟩
  · exact Or.inr (hknow _ M t hmem)

theorem mem_of_mem_cons_ne {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (h : jt ∈ Γ₁ ++ it :: Γ₂) (hne : jt ≠ it) : jt ∈ Γ₁ ++ Γ₂ := by
  rcases List.mem_append.mp h with hj | hj
  · exact List.mem_append_left _ hj
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd rfl hne
    · exact List.mem_append_right _ hj

theorem mem_insert_one {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι} (h : jt ∈ Γ₁ ++ Γ₂) :
    jt ∈ Γ₁ ++ it :: Γ₂ := by
  rcases List.mem_append.mp h with hj | hj
  · exact List.mem_append_left _ hj
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)

theorem mem_insert_block {Γ₁ Γ₂ Δ : XSystem S α ι} {jt : XItem S α ι} (h : jt ∈ Γ₁ ++ Γ₂) :
    jt ∈ Γ₁ ++ Δ ++ Γ₂ := by
  rcases List.mem_append.mp h with hj | hj
  · exact List.mem_append_left _ (List.mem_append_left _ hj)
  · exact List.mem_append_right _ hj

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A pre-resolution step carries the environment rules.** -/
theorem exists_xRuleTo_of_step (hwf : XSysWF Γ) (hstep : XStep Γ (some Γ')) :
    ∃ ρ μ : Subst S α α, XRuleTo Γ Γ' ρ μ := by
  classical
  cases hstep with
  | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
    have hlist : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
    have hlist' : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
        = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
    rw [hlist] at hwf
    rw [hlist, hlist']
    have hX₂ : (⟨τ, X₂⟩ : Sigma α)
        ∈ xDed ((Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃) :=
      List.mem_map.mpr ⟨XItem.ded X₂ t, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨oneSubst X₂ (Term.var X₁), Term.idSubst, xRuleTo_of_items (fun υ w u hmem => ?_)
      (fun υ N u hmem => ?_)⟩
    · refine ⟨oneSubst_of_ne X₂ (Term.var X₁) w fun hc =>
        hwf.not_mem_xDed (hc ▸ mem_xPars_of_mem hmem) hX₂, ?_⟩
      rw [isubst_diag_id]
      exact List.mem_map.mpr ⟨XItem.pub w u,
        mem_insert_one (mem_of_mem_cons_ne hmem (by simp)), rfl⟩
    · rw [isubst_diag_id]
      exact List.mem_map.mpr ⟨XItem.know N u,
        mem_insert_one (mem_of_mem_cons_ne hmem (by simp)), rfl⟩
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    have hXded : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨oneSubst X (Term.app f hf fun i => Term.var (Xs i)), Term.idSubst,
      xRuleTo_of_items (fun υ w u hmem => ?_) (fun υ N u hmem => ?_)⟩
    · refine ⟨oneSubst_of_ne X _ w fun hc =>
        hwf.not_mem_xDed (hc ▸ mem_xPars_of_mem hmem) hXded, ?_⟩
      rw [isubst_diag_id]
      exact List.mem_map.mpr ⟨XItem.pub w u,
        mem_insert_one (mem_insert_block (mem_of_mem_cons_ne hmem (by simp))), rfl⟩
    · rw [isubst_diag_id]
      exact List.mem_map.mpr ⟨XItem.know N u,
        mem_insert_one (mem_insert_block (mem_of_mem_cons_ne hmem (by simp))), rfl⟩
  | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp =>
    have hXded : (⟨τ, X⟩ : Sigma α)
        ∈ xDed (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
      List.mem_map.mpr ⟨XItem.ded X (fun j => Term.app f hf fun i => ts i j),
        List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    refine ⟨oneSubst X M, μ, xRuleTo_of_items (fun υ w u hmem => ?_) (fun υ N u hmem => ?_)⟩
    · refine ⟨oneSubst_of_ne X M w fun hc =>
        hwf.not_mem_xDed (hc ▸ mem_xPars_of_mem hmem) hXded, ?_⟩
      refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.pub w u, ?_, rfl⟩)
      exact List.mem_map.mpr ⟨XItem.pub w u,
        mem_insert_one (mem_of_mem_cons_ne hmem (by simp)), rfl⟩
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨XItem.know (N.subst (oneSubst X M)) u, ?_,
        rfl⟩)
      exact List.mem_map.mpr ⟨XItem.know N u,
        mem_insert_one (mem_of_mem_cons_ne hmem (by simp)), rfl⟩

end RuleTo

/-! ## What a deduction's recipe is made of

The `Context-1` case of Proposition 4.26 rests on a step the thesis takes as evident: a deduction
`M ⊩_{Φ,π} t` writes `M` as a public context over the recipes of the rules it uses and the variables
of the constraints it uses, and `t` as the same context over their values. Read on the variables —
which is all the proof uses — it is a short induction on the deduction. -/

section Ded

variable [Kinds S] [DecidableEq (Sigma α)] {Γ : XSystem S α ι}

/-- **Every variable of a deduction's recipe** is a variable of the recipe of a rule it uses — whose
variables are among the recipe's own — or the variable of a constraint it uses, whose value the
deduced value contains. -/
theorem varFinset_of_xDed :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFactsSyn Γ) M t →
      ∀ p ∈ M.varFinset,
        (∃ (υ : S.Srt) (N : Term S α υ) (s : Val S α ι υ), XRule Γ N s ∧ p ∈ N.varFinset ∧
            N.varFinset ⊆ M.varFinset) ∨
          ∃ s : Val S α ι p.1, XItem.ded p.2 s ∈ Γ ∧ Val.vars s ⊆ Val.vars t := by
  intro τ M t h
  induction h with
  | @fact υ N u hmem =>
    intro p hp
    rcases mem_xFactsSyn_iff.mp hmem with ⟨w, rfl, hw⟩ | hk | ⟨X, rfl, hX⟩
    · exact Or.inl ⟨υ, Term.var w, u, Or.inl ⟨w, rfl, hw⟩, hp, subset_rfl⟩
    · exact Or.inl ⟨υ, N, u, Or.inr hk, hp, subset_rfl⟩
    · refine Or.inr ?_
      rw [Term.varFinset_var, Finset.mem_singleton] at hp
      subst hp
      exact ⟨u, hX, subset_rfl⟩
  | @app υ f hf hpub Ms ts hded ih =>
    intro p hp
    rw [Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rcases ih i p hp with ⟨ω, N, s, hrule, hpN, hsub⟩ | ⟨s, hmem, hsub⟩
    · refine Or.inl ⟨ω, N, s, hrule, hpN, fun q hq => ?_⟩
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hsub hq⟩
    · refine Or.inr ⟨s, hmem, fun q hq => ?_⟩
      rw [Val.vars_app]
      exact Set.mem_iUnion.mpr ⟨i, hsub hq⟩

/-- The recipe of an environment rule is totally stratified, whichever kind of item carries it. -/
theorem xTotStrat_of_xRule (htot : XTotStratSys Γ) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hrule : XRule Γ M t) : XTotStrat Γ M := by
  rcases hrule with ⟨w, rfl, hmem⟩ | hmem
  · exact htot _ hmem
  · exact htot _ hmem

/-- **The heart of Proposition 4.26's `Context-1` case.** In a pre-resolved stratified system all of
whose rules are totally stratified, a recipe that deduces a value the value of one rule `M₀ ⊩ t₀`
already carries has every variable's arity below the parameters of the recipe and of `M₀` together:
a variable of the recipe belongs to a rule it uses, whose total stratification bounds it, or to a
constraint — and then, the system being pre-resolved, that constraint is the one Definition 4.6 puts
below `M₀`. -/
theorem dedLevel_lt_of_xDed [Nonempty ι] (hwf : XSysWF Γ) (hpre : XPreResolved Γ)
    (hstrat : XStrat Γ) (htot : XTotStratSys Γ) {τ₀ : S.Srt} {M₀ : Term S α τ₀}
    {t₀ : Val S α ι τ₀} (hrule₀ : XRule Γ M₀ t₀) {τ : S.Srt} {M : Term S α τ}
    {t : Val S α ι τ} (hded : XDed (xFactsSyn Γ) M t) (hval : Val.vars t ⊆ Val.vars t₀)
    {p : Sigma α} (hp : p ∈ M.varFinset) :
    dedLevel Γ p < max (maxpar Γ M) (maxpar Γ M₀) := by
  classical
  rcases varFinset_of_xDed hded p hp with ⟨υ, N, s, hrule, hpN, hsub⟩ | ⟨s, hmem, hsub⟩
  · -- a variable of a rule the deduction uses
    have h1 : dedLevel Γ p ≤ maxar Γ N := dedLevel_le_maxar hpN
    have h2 : XTotStrat Γ N := xTotStrat_of_xRule htot hrule
    have h3 : maxpar Γ N ≤ maxpar Γ M := Finset.sup_mono hsub
    rw [XTotStrat] at h2
    have h4 : maxpar Γ M ≤ max (maxpar Γ M) (maxpar Γ M₀) := le_max_left _ _
    omega
  · -- the variable of a constraint it uses, which the rule's value already carries
    obtain ⟨x, hx⟩ := hpre.varRhs _ hmem
    subst hx
    have hxs : (⟨p.1, x⟩ : Sigma α) ∈ Val.vars t₀ := by
      refine hval (hsub ?_)
      exact Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, by
        rw [Term.varFinset_var]
        exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)⟩
    obtain ⟨Z, hZcov, hZdisj⟩ := (xRuleOk_of_xRule hstrat hrule₀).2 _ hxs
    obtain ⟨jt, hjt, hjd, hjcov⟩ := hZcov
    obtain ⟨sZ, rfl⟩ := exists_val_of_dedVar hjd
    have hjcov' : (⟨p.1, x⟩ : Sigma α) ∈ Val.vars sZ := hjcov
    have hpZ : p = Z := eq_of_covers_of_preResolved hpre hmem hjt hjcov'
    have h5 : maxpar Γ M₀ ≤ max (maxpar Γ M) (maxpar Γ M₀) := le_max_right _ _
    have h6 : XTotStrat Γ M₀ := xTotStrat_of_xRule htot hrule₀
    rw [XTotStrat] at h6
    rcases hZdisj with hin | hlt
    · have h7 : dedLevel Γ p ≤ maxar Γ M₀ := dedLevel_le_maxar (hpZ ▸ hin)
      omega
    · rw [← hpZ] at hlt
      omega

end Ded

end Procedure
