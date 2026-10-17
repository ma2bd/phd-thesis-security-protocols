import Procedure.TermSize

/-!
# The refining phases, counted (§4.6)

`Procedure/TermSize.lean` reduces §4.6's hypothesis (P) to one number: along a standard derivation
respecting the stopping condition the first-order dag is at most
`|Σ₀|¹_st + (narr(Σ₀) + u)·|ℛ|_st`, with `u` the **refining** phases — those whose step records a
value variable of the system it fired on (`XRefines`). This file is the count of `u`, as far as
§4.5's own lemmas carry it.

What they carry is the thesis' own sentence, with the escape its proof needs and its remark omits:

> Une phase raffinante consomme un couple `(tᵢ, lᵢ)` de `Nmatch(Σ)` — si `tᵢ` n'était pas une
> instance de `lᵢ`, son image `tᵢσ'` en est une (procedure.tex:7869–7871).

A refining phase whose first three components stand still **drops the fourth or the fifth**
(`xNmatch_lt_or_xNres_lt_of_phaseAt`). The reasoning is the contrapositive of the branch data §4.5
already proves: with the first and the fourth components equal, every `tᵢ` *is* an instance of `lᵢ`
(`exists_matcher_context₂`, `exists_matcher_context₁`), and then the dichotomy finding 130 put in
place of §4.5's convention on the unifier (`suppl_or_xNres_lt_context₂`/`₁`) says that either the
unifier's support lies in the rewrite rule's own variables — so it fixes every variable of the
system, and the step refines nothing — or the fifth component drops. The fifth is where the thesis'
remark is silent; it is the branch where the step's problem forces two of the system's variables
together, which no `Nmatch` pair pays for.

The other three main rules never refine while their own component stands still: `Narrowing` drops
the first, `Constrain` the second, and `Relate` has no unifier at all and so writes no record.

The count that follows is unconditional: a segment's refining phases are at most
`nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st`, read at the system it starts from
(`refining_le_of_termSeg`). What (P) is left waiting on is the number of segments — the phases that
drop `ℓ`, since `narr` and `c` never rise and so bound their own boundaries by `narr(Σ₀)` and
`c(Σ₀)`.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## What a `Context` block binds, and what a refining step records -/

section Records

variable {μ : Subst S α α} {xs : List (Sigma α)}

/-- **A record of `σ` is a record the unifier wrote**: the item a record list holds at a variable
is the one at that variable, the item's own bound variable identifying it. -/
theorem mem_of_solFo_mem_xRecordsFo {p : Sigma α} {t : Val S α ι p.1}
    (h : XItem.solFo p.2 t ∈ xRecordsFo (ι := ι) xs μ) : p ∈ xs := by
  obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
  have hb : some q = some p :=
    calc some q = XItem.bound (XItem.solFo (ι := ι) q.2 fun _ => μ q.1 q.2) := rfl
      _ = XItem.bound (XItem.solFo (ι := ι) p.2 t) := by rw [heq]
      _ = some p := rfl
  rw [Option.some.inj hb] at hq
  exact hq

end Records


section Blocks

variable [Kinds S] [DecidableEq (Sigma α)] {τ₀ : S.Srt} {l : Term S α τ₀}
  {μ : Subst S α α} {xs : List (Sigma α)}

/-- **The rule-free part of a `Context` block records nothing**: its items are constraints,
normality conditions and one equation, and a record is none of those. This is
`not_know_mem_blockFree` at the other item the fourth component's pullback has to rule out — the
step's own records are written by `xRecordsFo`, outside the block. -/
theorem not_solFo_mem_blockFree (d : Decomp l) {Ys : (q : Sigma (Hole S α)) → α q.1}
    {Zs : List (Sigma α)} {ω : S.Srt} {A B : Term S α ω} {υ : S.Srt}
    (x : α υ) (u : Val S α ι υ) :
    XItem.solFo x u ∉ d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B] := fun hjt => by
  rcases List.mem_append.mp hjt with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
    · obtain ⟨q, -, heq⟩ := List.mem_map.mp hj
      exact absurd heq (by simp)
  · simp at hj

/-- **A `Context` block binds only the step's own fresh variables**: the constraint variables `Yⱼ`
and the equation's binders, which are the `Ys` family at the decomposition's variable holes. So
`hYnew` — the rule's premise that those are fresh for the system — says the block binds nothing the
system's values mention. -/
theorem xIntro_blockFree_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (Zs : List (Sigma α)) {ω : S.Srt} (A B : Term S α ω)
    (hZs : ∀ p ∈ Zs, ∃ q ∈ d.ys ++ d.zs, p = (⟨q.1, Ys q⟩ : Sigma α)) :
    xIntro (d.constraints (ι := ι) Ys ++ d.norms ++ [XItem.eqn Zs A B])
      ⊆ {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩} := by
  intro p hp
  obtain ⟨it, hit, hpit⟩ := Set.mem_iUnion₂.mp hp
  rcases List.mem_append.mp hit with hj | hj
  · rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
      rw [XItem.intro_ded, Set.mem_singleton_iff] at hpit
      exact ⟨q, List.mem_append_left _ hq, hpit⟩
    · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hj
      exact absurd hpit (by simp [XItem.intro, XItem.bound])
  · rw [List.mem_singleton] at hj
    subst hj
    exact hZs p hpit

/-- `Context-2`'s block is that shape, and its binders are the `z`-holes' family. -/
theorem xIntro_block₂_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp : Subst S (Hole S α) α) (ctx' : Term S (Hole S α) τ₀) :
    xIntro (d.block₂ (ι := ι) Ys rcp ctx')
      ⊆ {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩} :=
  xIntro_blockFree_subset d Ys _ _ _ fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨q, List.mem_append_right _ hq, rfl⟩

/-- **And `Context-1`'s**, whose one extra item is the environment rule it derives — which binds
nothing. -/
theorem xIntro_block₁_subset (d : Decomp l) (Ys : (q : Sigma (Hole S α)) → α q.1)
    (rcp rcp' : Subst S (Hole S α) α) (r : Term S α τ₀) :
    xIntro (d.block₁ (ι := ι) Ys rcp rcp' r)
      ⊆ {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩} := by
  intro p hp
  obtain ⟨it, hit, hpit⟩ := Set.mem_iUnion₂.mp hp
  rw [Decomp.block₁] at hit
  rcases List.mem_append.mp hit with hj | hj
  · refine xIntro_blockFree_subset d Ys (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')
      (fun p' hp' => ?_) (Set.mem_iUnion₂.mpr ⟨it, List.mem_append_left _ hj, hpit⟩)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
    exact ⟨q, List.mem_append_right _ hq, rfl⟩
  · rcases List.mem_cons.mp hj with rfl | hj
    · exact absurd hpit (by simp [XItem.intro, XItem.bound])
    · rw [List.mem_singleton] at hj
      subst hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpit
      exact ⟨q, List.mem_append_right _ hq, rfl⟩

/-- **A phase that refines nothing records no variable of the system.** By the rule's own premise a
recorded variable is a variable of one of the `tᵢ` — the system's own values — or of one of the
`lᵢ`, and the `lᵢ`'s are fresh; so a recorded variable the system already had would make the step's
target hold a record at a value variable of the source, which is what `XRefines` says. -/
theorem not_mem_xVars_of_not_xRefines {Γ₁ Γ₂ B : XSystem S α ι} (d : Decomp l)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {rcp : Subst S (Hole S α) α}
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls,
      p ∈ Val.vars (tv q.1 q.2) ∪ (↑(q.2).varFinset : Set (Sigma α)))
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (href : ¬ XRefines (Γ₁ ++ Γ₂) (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ)) :
    ∀ p ∈ xs, p ∉ xVars (Γ₁ ++ Γ₂) := by
  intro p hp hx
  obtain ⟨q, hq, hpq⟩ := hxs p hp
  refine href ⟨p, ?_, fun _ => μ p.1 p.2,
    List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩
  rcases hpq with hpv | hpl
  · exact Set.mem_biUnion (hrules q hq) hpv
  · exact absurd hx (hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
      (Finset.mem_coe.mp hpl))

end Blocks

section Refines

variable [DecidableEq (Sigma α)] {μ : Subst S α α} {xs : List (Sigma α)}

/-- **A refining step records a variable of its own support.** `XRefines` says the step's target
holds a record at a value variable of its source; such a record cannot be one the *source* carried,
§4.1's separation of the kinds of variable forbidding a value to mention a variable the system binds
(`XSysOk.sep`), and the block the step inserts binds only its own fresh variables. So the variable
is one the step's unifier records — and §4.1's separation read at the step's **target** then says
the unifier moves it (`ne_var_of_mem_xs_of_sep`), which is what the branch data is contradicted
with. -/
theorem exists_mem_xs_of_xRefines {Γ₁ Γ₂ B : XSystem S α ι}
    (hsep : ∀ p ∈ xValVars (Γ₁ ++ Γ₂), p ∉ xIntro (Γ₁ ++ Γ₂))
    (hB : ∀ p ∈ xIntro B, p ∉ xValVars (Γ₁ ++ Γ₂))
    (href : XRefines (Γ₁ ++ Γ₂) (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo xs μ)) :
    ∃ p ∈ xs, p ∈ xValVars (Γ₁ ++ Γ₂) := by
  obtain ⟨p, hp, t, hit⟩ := href
  rcases List.mem_append.mp hit with hc | hc
  · exfalso
    have hintro : p ∈ xIntro (xSubstFo μ (Γ₁ ++ B ++ Γ₂)) :=
      mem_xIntro_of_mem hc (XItem.mem_intro_of_bound rfl)
    rw [xIntro_substFo, xIntro_append, xIntro_append] at hintro
    rcases hintro with h | h
    · rcases h with h | h
      · exact hsep p hp (by rw [xIntro_append]; exact Or.inl h)
      · exact hB p h hp
    · exact hsep p hp (by rw [xIntro_append]; exact Or.inr h)
  · exact ⟨p, mem_of_solFo_mem_xRecordsFo hc, hp⟩

end Refines

/-! ## The fifth component: how far it can rise

The count above leaves the phases that drop the **fifth** component unbounded. They are bounded by
the same two facts the fourth component's count rests on, read for `Nres`: a phase that refines
nothing does not raise it (`xNres_le_of_phaseAt_keep`), and any phase of a segment raises it by at
most `|ℛ|_st` (`xNres_le_add_of_phaseAt`), the rise being the variables of the rewrite rule's
left-hand side that the step imports.

The second is where §2.2's unifier earns its keep. The step's unifier is only known to be *some*
most general unifier of its problem; `exists_mgu` builds one whose support and whose images lie
inside the problem's own variables, and `ncard_varImg_le_of_mgu_oriented` counts the step's against
it. So the first-order variables the step leaves are at most those the system had together with the
problem's, and the problem's are the system's values' together with the `lᵢ`'s — at most `|ℛ|_st` of
the latter, a variable of `l` being a node of it.
-/

section Nres

variable [DecidableEq (Sigma α)] [Finite ι] {R : Rules S α}
  {μ : Subst S α α} {xs : List (Sigma α)}

omit [Finite ι] in
/-- **The variables of a simultaneous `Context` problem are the values' and the `lᵢ`'s.** -/
theorem mem_eqnVars_map {L : List (Sigma (Hole S α))}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {i : ι} {p : Sigma α}
    (hp : p ∈ eqnVars (L.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α))) :
    ∃ q ∈ L, p ∈ (tv q.1 q.2 i).varFinset ∪ (q.2).varFinset := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    rw [List.map_cons, eqnVars_cons] at hp
    simp only [Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · exact ⟨a, List.mem_cons_self .., Finset.mem_union_left _ h⟩
    · exact ⟨a, List.mem_cons_self .., Finset.mem_union_right _ h⟩
    · obtain ⟨q, hq, hqp⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqp⟩

omit [Finite ι] in
/-- **A variable of a rewrite rule's left-hand side is a node of `ℛ`**, so a left-hand side has at
most `|ℛ|_st` variables — which is the rise the fifth component can take at a step that imports
them. -/
theorem ncard_varFinset_le_xStRules {τ₀ : S.Srt} {l r : Term S α τ₀} (hR : R.Finite)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) :
    ((↑l.varFinset : Set (Sigma α))).ncard ≤ (xStRules R).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun p => (⟨p.1, Term.var p.2⟩ : STerm S α))
    (fun p hp => Set.mem_biUnion hRmem
      (Or.inl (Term.var_mem_subterms (Finset.mem_coe.mp hp)))) (fun p hp p' hp' hpp => ?_)
    (xStRules_finite hR)
  have hv := congrArg (fun w : STerm S α => w.2.varFinset) hpp
  simp only [Term.varFinset_var] at hv
  exact Finset.singleton_injective hv

/-- **The fifth component at a block step, read against the problem's variables.** -/
theorem xNres_le_union_of_block_mgu {eqs : List (Rule S α)} {Γ₁ Γ₂ B : XSystem S α ι}
    (hμ : Mgu μ eqs)
    (hB : ∀ p ∈ xNresSet B, p ∈ xNresSet (Γ₁ ++ Γ₂) ∪ (↑(eqnVars eqs) : Set (Sigma α))) :
    xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      ≤ (xNresSet (Γ₁ ++ Γ₂) ∪ (↑(eqnVars eqs) : Set (Sigma α))).ncard := by
  classical
  obtain ⟨σ, hσ, hsupp, himg, -, -⟩ := exists_mgu ⟨μ, hμ.unifies⟩
  have hN : (xNresSet (Γ₁ ++ Γ₂) ∪ (↑(eqnVars eqs) : Set (Sigma α))).Finite :=
    (xNresSet_finite _).union (eqnVars eqs).finite_toSet
  refine le_trans (Set.ncard_le_ncard xNresSet_subset_imgVars
    (imgVars_finite ((xNresSet_finite _).union (xNresSet_finite _)))) ?_
  unfold imgVars
  refine ncard_varImg_le_of_mgu_oriented hμ hσ (fun p hp q hq => ?_) (fun p hp => ?_) hN
  · refine Or.inr (Finset.mem_coe.mpr (himg p ?_ q hq))
    by_contra hc
    exact hp (hsupp p hc)
  · rcases hp with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (hB p h)

/-- **And so it rises by at most the problem's own new variables.** -/
theorem xNres_le_add_of_block_mgu {eqs : List (Rule S α)} {Γ₁ Γ₂ B : XSystem S α ι}
    {W : Set (Sigma α)} (hW : W.Finite) (hμ : Mgu μ eqs)
    (hB : ∀ p ∈ xNresSet B, p ∈ xNresSet (Γ₁ ++ Γ₂) ∪ (↑(eqnVars eqs) : Set (Sigma α)))
    (hsub : (↑(eqnVars eqs) : Set (Sigma α)) ⊆ xNresSet (Γ₁ ++ Γ₂) ∪ W) :
    xNres (xSubstFo μ (Γ₁ ++ B ++ Γ₂) ++ xRecordsFo (ι := ι) xs μ)
      ≤ xNres (Γ₁ ++ Γ₂) + W.ncard := by
  refine le_trans (xNres_le_union_of_block_mgu hμ hB) (le_trans (Set.ncard_le_ncard
    (Set.union_subset Set.subset_union_left hsub) ((xNresSet_finite _).union hW)) ?_)
  exact Set.ncard_union_le _ _

end Nres

/-! ## A refining phase moves the fourth or the fifth component -/

section Dichotomy

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A refining phase whose first three components stand still drops the fourth or the fifth.**
This is the thesis' "une phase raffinante consomme un couple `(tᵢ, lᵢ)` de `Nmatch(Σ)`"
(procedure.tex:7869–7871) with the escape its proof needs and its remark omits.

The reasoning is the contrapositive of the branch data §4.5 already proves. Were the fourth
component equal too, every `tᵢ` would be an instance of `lᵢ` — that is what the first and the
fourth components give together (`exists_matcher_context₂`, `exists_matcher_context₁`, the latter
read at the phase's end through the pullback clause (3) of a standard derivation supplies) — and
then the dichotomy finding 130 put in place of §4.5's convention on the unifier
(`suppl_or_xNres_lt_context₂`/`₁`) leaves two branches: the unifier's support lies in the rewrite
rule's own variables, which are fresh, so it fixes every variable of the system and the step
records none of them (`exists_mem_xs_of_xRefines`, `ne_var_of_mem_xs_of_sep`); or the fifth
component drops, which is the branch no `Nmatch` pair pays for — the step's problem forcing two of
the system's own variables together.

The other three main rules cannot refine with their own component standing still: `Narrowing`
drops the first, `Constrain` the second — it consumes the equality constraint it solves — and
`Relate` applies no unifier, so its target holds no record its source did not. -/
theorem xNmatch_lt_or_xNres_lt_of_phaseAt (i : ι) (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermPhaseAt R Z i Γ Θ Δ Δ')
    (hnar : xNarr R Δ' i = xNarr R Γ i) (hc : cCount Δ' = cCount Γ)
    (hl : xLevelSum R Δ' = xLevelSum R Γ) (href : XRefines Γ Θ) :
    xNmatch R Δ' i < xNmatch R Γ i ∨ xNres Δ' < xNres Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have hokΔ : XSysOk Δ := hoktgt.preStar hphase
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  have hmid : XTermPreStep R i Θ Δ :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps hphase.toPrioStar
  have hcut : XTermPreStep R i Δ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hokΔ.wf hokΔ.strat hokΔ.nps hdis.toPrioStar
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    exfalso
    obtain ⟨p, hp, t, hit⟩ := href
    rcases List.mem_append.mp hit with hmem | hmem
    · exact hok.sep p hp (mem_xIntro_of_mem hmem (XItem.mem_intro_of_bound rfl))
    · simp at hmem
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₂ (R := R) d Ys rcp ctx' hnorm
    have htn := htail.pre.narr
    have heqΘ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
        = xNarr R (Γ₁ ++ Γ₂) i := by omega
    have hnmle : xNmatch R Δ' i ≤ xNmatch R (Γ₁ ++ Γ₂) i :=
      le_trans (htail.nmatch (by omega)) (xNmatch_le_context₂ i hR d Ys rcp ctx' hnorm heqΘ)
    by_cases hnmeq : xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i
    · have hnm : xNmatch R (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) i
          = xNmatch R (Γ₁ ++ Γ₂) i := by
        have h1 := htail.nmatch (show xNarr R Δ' i = xNarr R _ i by omega)
        have h2 := xNmatch_le_context₂ i hR d Ys rcp ctx' hnorm heqΘ
        omega
      rcases hsuppl (exists_matcher_context₂ i hR d hproper hRmem hnorm hrules hunif
        heqΘ hnm) with hs | hlt
      · exfalso
        have hBfresh : ∀ p' ∈ xIntro (d.block₂ (ι := ι) Ys rcp ctx'),
            p' ∉ xValVars (Γ₁ ++ Γ₂) := by
          intro p' hp' hval
          obtain ⟨q, hq, rfl⟩ := xIntro_block₂_subset d Ys rcp ctx' hp'
          exact hYnew q hq (mem_xVars_of_mem_xValVars hval)
        obtain ⟨p, hpxs, hpval⟩ := exists_mem_xs_of_xRefines hok.sep hBfresh href
        obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp
          (hs p (ne_var_of_mem_xs_of_sep hoktgt.sep p hpxs))
        exact hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
          (Finset.mem_coe.mp hpq) (mem_xVars_of_mem_xValVars hpval)
      · exact Or.inr (lt_of_le_of_lt htail.pre.nres hlt)
    · exact Or.inl (lt_of_le_of_ne hnmle hnmeq)
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hr' : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hr
    have hstepnarr := xNarr_le_of_context₁ (R := R) d Ys rcp rcp' hr' hnorm
    have htn := htail.pre.narr
    have hmn := hmid.pre.narr
    have hcn := hcut.pre.narr
    have heqΘ : xNarr R (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) i
        = xNarr R (Γ₁ ++ Γ₂) i := by omega
    obtain ⟨ν, hν⟩ := exists_pull_context₁ i hR d hproper
      (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr' hnorm) heqΘ hoktgt.wf hoktgt.strat
      hoktgt.nps hphase (by omega) hpol (hdisc hnar hc hl)
    have hnmle : xNmatch R Δ' i ≤ xNmatch R (Γ₁ ++ Γ₂) i :=
      xNmatch_le_of_rules (μ := compSo μ ν) hR hν
    by_cases hnmeq : xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i
    · rcases hsuppl (exists_matcher_context₁ i hR hproper hRmem hrules hunif
        (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr' hnorm) heqΘ ⟨ν, hν⟩ hnmeq) with hs | hlt
      · exfalso
        have hBfresh : ∀ p' ∈ xIntro (d.block₁ (ι := ι) Ys rcp rcp' r),
            p' ∉ xValVars (Γ₁ ++ Γ₂) := by
          intro p' hp' hval
          obtain ⟨q, hq, rfl⟩ := xIntro_block₁_subset d Ys rcp rcp' r hp'
          exact hYnew q hq (mem_xVars_of_mem_xValVars hval)
        obtain ⟨p, hpxs, hpval⟩ := exists_mem_xs_of_xRefines hok.sep hBfresh href
        obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp
          (hs p (ne_var_of_mem_xs_of_sep hoktgt.sep p hpxs))
        exact hqfresh q (List.mem_append_left _ (List.mem_append_left _ hq)) p
          (Finset.mem_coe.mp hpq) (mem_xVars_of_mem_xValVars hpval)
      · exact Or.inr (lt_of_le_of_lt htail.pre.nres hlt)
    · exact Or.inl (lt_of_le_of_ne hnmle hnmeq)

omit [Nonempty ι] in
/-- **`lem:term_princ`'s fourth component at a phase**: once the first three stand still, the number
of matches a `Context` rule has still to try does not rise. The thesis reads this component at the
phase's end and not at the step, the rule `Context-1` adds putting a pair into `Nmatch` that only
the `Discard` taking the rule away again brings back down — which is why this case goes through the
pullback clause (3) of a standard derivation supplies (`exists_pull_context₁`). `Narrowing` and
`Constrain` cannot arise here, each dropping a component the hypotheses hold fixed. -/
theorem xNmatch_le_of_phaseAt (i : ι) (hR : R.Finite)
    {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermPhaseAt R Z i Γ Θ Δ Δ')
    (hnar : xNarr R Δ' i = xNarr R Γ i) (hc : cCount Δ' = cCount Γ)
    (hl : xLevelSum R Δ' = xLevelSum R Γ) :
    xNmatch R Δ' i ≤ xNmatch R Γ i := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have hokΔ : XSysOk Δ := hoktgt.preStar hphase
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  have hmid : XTermPreStep R i Θ Δ :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps hphase.toPrioStar
  have hcut : XTermPreStep R i Δ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hokΔ.wf hokΔ.strat hokΔ.nps hdis.toPrioStar
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have hstep := (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre
    have h1 := htail.pre.narr
    have h2 := hstep.narr
    exact le_trans (htail.nmatch (by omega)) (xNmatch_le_relate i hR hrule (by omega))
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₂ (R := R) d Ys rcp ctx' hnorm
    have htn := htail.pre.narr
    exact le_trans (htail.nmatch (by omega))
      (xNmatch_le_context₂ i hR d Ys rcp ctx' hnorm (by omega))
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hr' : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hr
    have hstepnarr := xNarr_le_of_context₁ (R := R) d Ys rcp rcp' hr' hnorm
    have htn := htail.pre.narr
    have hmn := hmid.pre.narr
    have hcn := hcut.pre.narr
    obtain ⟨ν, hν⟩ := exists_pull_context₁ i hR d hproper
      (xNarrSet_subset_of_context₁ d Ys rcp rcp' hr' hnorm) (by omega) hoktgt.wf hoktgt.strat
      hoktgt.nps hphase (by omega) hpol (hdisc hnar hc hl)
    exact xNmatch_le_of_rules (μ := compSo μ ν) hR hν

omit [Finite ι] [Nonempty ι] in
/-- **The second component never rises along a phase**, whatever the step: `Narrowing` and the two
`Context` rules leave the equality constraints of `𝒞` as they were, `Relate` adds none, `Constrain`
consumes the one it solves, and the priority rules keep the count exactly. With the first component
(`xNarr_le_of_phaseAt`) this is what makes the segment boundaries of a derivation few: a run has at
most `narr(Σ₀)` phases that drop the first and at most `c(Σ₀)` that drop the second, both read at
the system it starts from. -/
theorem cCount_le_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') : cCount Δ' ≤ cCount Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  have hc := htail.pre.c
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    rw [hc, cCount_narrowing hnarr]
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have h0 : cCount ([XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
        XItem.norm t₀] : XSystem S α ι) = 0 := by
      rw [cCount, List.countP_eq_zero]
      intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl <;> simp [XItem.isEq]
    rw [hc, cCount_append, h0]
    omega
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    rw [hc, cCount_context₂ d Ys rcp ctx' μ xs]
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    rw [hc, cCount_context₁ d Ys rcp rcp' r μ xs]

omit [Nonempty ι] in
/-- **The fifth component does not rise at a phase that refines nothing.** With the first two
components standing still the step is a `Relate` or a `Context` rule, and a `Context` step that
records no variable of the system has its unifier fixing the system's values, so each `tᵢ` is an
instance of `lᵢ` (`ls_subst_eq_of_fix`); finding 130's dichotomy then gives either the
support inside the `lᵢ`, and with it `lem:subst_phiN`'s own bound
(`xNres_le_context₂`/`₁`), or a strict drop. -/
theorem xNres_le_of_phaseAt_keep (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') (hnar : xNarr R Δ' i = xNarr R Γ i)
    (hc : cCount Δ' = cCount Γ) (href : ¬ XRefines Γ Θ) : xNres Δ' ≤ xNres Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    exact le_trans htail.pre.nres (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre.nres
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnoref := not_mem_xVars_of_not_xRefines d hrules hxs hqfresh href
    have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
      fun p hp => hsupp p fun hx => hnoref p hx hp
    have hinst : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i :=
      fun q hq => ⟨μ, (ls_subst_eq_of_fix d hfix hrules hunif hq).2⟩
    rcases hsuppl hinst with hs | hlt
    · exact le_trans htail.pre.nres (xNres_le_context₂ d
        (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif)
    · exact le_trans htail.pre.nres (le_of_lt hlt)
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hnoref := not_mem_xVars_of_not_xRefines d hrules hxs hqfresh href
    have hfix : ∀ p ∈ xVars (Γ₁ ++ Γ₂), μ p.1 p.2 = Term.var p.2 :=
      fun p hp => hsupp p fun hx => hnoref p hx hp
    have hinst : ∀ q ∈ d.ls, ∃ ν : Subst S α α, (q.2).subst ν = tv q.1 q.2 i :=
      fun q hq => ⟨μ, (ls_subst_eq_of_fix d hfix hrules hunif hq).2⟩
    rcases hsuppl hinst with hs | hlt
    · exact le_trans htail.pre.nres (xNres_le_context₁ d
        (himg_of_supp_lsVars d i hs hqfresh hrules hunif) hrules hunif hr)
    · exact le_trans htail.pre.nres (le_of_lt hlt)

omit [Nonempty ι] in
/-- **And at any phase of a segment the fifth component rises by at most `|ℛ|_st`.** `Relate` leaves
it alone; a `Context` step's first-order variables are the system's together with its problem's
(`xNres_le_add_of_block_mgu`, off §2.2's own unifier), and its problem's are the values' — already
the system's — and the `lᵢ`'s, which are variables of the rewrite rule's left-hand side and so at
most `|ℛ|_st` in number (`ncard_varFinset_le_xStRules`). -/
theorem xNres_le_add_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') (hnar : xNarr R Δ' i = xNarr R Γ i)
    (hc : cCount Δ' = cCount Γ) : xNres Δ' ≤ xNres Γ + (xStRules R).ncard := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    exact le_trans (le_trans htail.pre.nres (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre.nres) (Nat.le_add_right _ _)
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    refine le_trans htail.pre.nres (le_trans (xNres_le_add_of_block_mgu
      (W := (↑l.varFinset : Set (Sigma α))) l.varFinset.finite_toSet hmgu (fun p hp => ?_)
      (fun p hp => ?_)) (Nat.add_le_add_left (ncard_varFinset_le_xStRules hR hRmem) _))
    · refine Or.inr (Finset.mem_coe.mpr ?_)
      obtain ⟨q, hq, hpq⟩ :=
        Set.mem_iUnion₂.mp (mem_lsVars_of_mem_xNresSet_block₂ d Ys rcp ctx' hp)
      exact (varFinset_subset_eqnVars (List.mem_map_of_mem hq)).2 (Finset.mem_coe.mp hpq)
    · obtain ⟨q, hq, hpq⟩ := mem_eqnVars_map (i := i) (Finset.mem_coe.mp hp)
      rcases Finset.mem_union.mp hpq with hcase | hcase
      · exact Or.inl (vals_subset_xNresSet d hrules hq
          (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hcase⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms
          (d.mem_subterms_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq))) hcase))
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    refine le_trans htail.pre.nres (le_trans (xNres_le_add_of_block_mgu
      (W := (↑l.varFinset : Set (Sigma α))) l.varFinset.finite_toSet hmgu (fun p hp => ?_)
      (fun p hp => ?_)) (Nat.add_le_add_left (ncard_varFinset_le_xStRules hR hRmem) _))
    · refine Or.inr (Finset.mem_coe.mpr ?_)
      obtain ⟨q, hq, hpq⟩ :=
        Set.mem_iUnion₂.mp (mem_lsVars_of_mem_xNresSet_block₁ d Ys rcp rcp' hr hp)
      exact (varFinset_subset_eqnVars (List.mem_map_of_mem hq)).2 (Finset.mem_coe.mp hpq)
    · obtain ⟨q, hq, hpq⟩ := mem_eqnVars_map (i := i) (Finset.mem_coe.mp hp)
      rcases Finset.mem_union.mp hpq with hcase | hcase
      · exact Or.inl (vals_subset_xNresSet d hrules hq
          (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hcase⟩))
      · exact Or.inr (Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms
          (d.mem_subterms_of_mem_pars
            (List.mem_append_left _ (List.mem_append_left _ hq))) hcase))

omit [Nonempty ι] in
/-- **The third component never rises at a phase that keeps the first two.** With `narr` and `c`
standing still the step is a `Relate` or a `Context` rule — `Narrowing` drops the first and
`Constrain` the second — and `lem:secrets` and `lem:comp_ell` bound it at each of those
(`xLevelSum_le_relate`, `xLevelSum_le_context₂`, `xLevelSum_le_context₁`, the last read at the
thesis' detour `Σ₁'`, the block cut at the rule the step adds), the priority rules carrying it to
the phase's end. So a **segment boundary** is well defined: at every phase one of `narr`, `c`, `ℓ`
drops, or all three stand still and the phase is inside a segment. -/
theorem xLevelSum_le_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') (hnar : xNarr R Δ' i = xNarr R Γ i)
    (hc : cCount Δ' = cCount Γ) : xLevelSum R Δ' ≤ xLevelSum R Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have hstep := (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre
    have h1 := htail.pre.narr
    have h2 := hstep.narr
    exact le_trans (htail.level (by omega)) (xLevelSum_le_relate i hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀ (by omega))
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₂ (R := R) d Ys rcp ctx' hnorm
    have htn := htail.pre.narr
    refine le_trans (htail.level (by omega)) (xLevelSum_le_context₂ i d hok.wf hoktgt.wf
      hok.strat (fun q hq hcc => ?_) hnorm (by omega))
    exact hYnew q (List.mem_append_left _ hq)
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hcc)))
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hr' : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hr
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hnorm₀ := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.constraints Ys ++ d.norms ++
        [XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp')]) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₁ (R := R) d Ys rcp rcp' hr' hnorm
    have htn := htail.pre.narr
    refine le_trans (htail.level (by omega)) (xLevelSum_le_context₁ i d hr' hrules hsame hunif
      hok.wf (xSysWF_block_cut hoktgt.wf) hok.strat (fun q hq hcc => ?_) hnorm₀
      ((xNarr_blockFree_of_context₁ (R := R) d Ys rcp rcp' hr').trans (by omega)))
    exact hYnew q (List.mem_append_left _ hq)
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hcc)))

end Dichotomy

/-! ## The frame, and the fourth component read off it

The bound above reads `P` and `Q` at the systems the segments start from, and the immediate readings
`nmatch(Σ) ≤ |Σ|¹_st·|ℛ|_st` and `nres(Σ) ≤ |Σ|¹_st` would make them depend on the **current size**,
which is what (P) is about. This section replaces the first by a reading off the **frame**:
`nmatch(Σ) ≤ card(Φ)·|ℛ|_st` (`xNmatch_le_knowSize`), a pair of `Nmatch` being a value of an
environment rule together with a strict subterm of a left-hand side — and the frame does not grow
inside a segment (`xKnowSize_le_of_phaseAt`). Only `Context-1` adds a rule, and when the first three
components stand still the rule it adds is discardable — which is what `XTermSide.context₁` carries
from §4.5's own case — so clause (3) of a standard derivation has the phase's `Discard` run remove
it first (`exists_cut_frame_context₁`, `XPolicyRun`). So `card(Φ)` grows by at most one per
separator, and `P` is a function of `Σ₀` and `s`.
-/

section Frame

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

omit [Subsingleton ι] [Finite ι] in
/-- **A pre-resolution run keeps the number of environment rules**: none of its three rules reads or
writes `Φ`. -/
theorem xKnowSize_of_preStar {Γ Δ : XSystem S α ι} (h : XPreStar Γ Δ) :
    xKnowSize Δ = xKnowSize Γ := by
  induction h with
  | refl => rfl
  | tail h hstep ih => rw [xKnowSize_of_xStep hstep, ih]

omit [Subsingleton ι] [Finite ι] in
/-- **And a `Discard` run only lowers it.** -/
theorem xKnowSize_le_of_discardStar {Γ Δ : XSystem S α ι} (h : XDiscardStar Γ Δ) :
    xKnowSize Δ ≤ xKnowSize Γ := by
  induction h with
  | refl => exact le_rfl
  | tail h hstep ih => exact le_trans (le_of_lt (xKnowSize_of_xDiscardStep hstep)) ih

/-- The value an environment rule carries, at the index everything is read at. -/
def knowVal (i : ι) : XItem S α ι → Option (STerm S α)
  | .know (τ := τ) _ t => some ⟨τ, t i⟩
  | _ => none

/-- **The values of the frame's rules**, which is the set `Nmatch(Σ)`'s first components run
over. -/
def xRuleVals (Γ : XSystem S α ι) (i : ι) : Set (STerm S α) :=
  {q | ∃ (M : Term S α q.1) (t : Val S α ι q.1), XItem.know M t ∈ Γ ∧ t i = q.2}

omit [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] in
/-- **There are at most as many as there are rules.** -/
theorem ncard_xRuleVals_le (Γ : XSystem S α ι) (i : ι) :
    (xRuleVals Γ i).ncard ≤ xKnowSize Γ := by
  classical
  have hsub : ∀ q ∈ xRuleVals Γ i, (some q : Option (STerm S α)) ∈
      {o : Option (STerm S α) | o ∈ (Γ.filter XItem.isKnow).map (knowVal i)} := by
    intro q hq
    obtain ⟨M, t, hmem, ht⟩ := hq
    refine List.mem_map.mpr ⟨XItem.know M t, List.mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩
    change some (⟨q.1, t i⟩ : STerm S α) = some q
    rw [ht]
  refine le_trans (Set.ncard_le_ncard_of_injOn (fun q => (some q : Option (STerm S α)))
    hsub (fun _ _ _ _ h => Option.some_injective _ h) (List.finite_toSet _)) ?_
  have hset : {o : Option (STerm S α) | o ∈ (Γ.filter XItem.isKnow).map (knowVal i)}
      = ↑((Γ.filter XItem.isKnow).map (knowVal i)).toFinset := by ext o; simp
  rw [hset, Set.ncard_coe_finset]
  refine le_trans (List.toFinset_card_le _) ?_
  rw [List.length_map, xKnowSize, List.countP_eq_length_filter]

omit [Kinds S] [Subsingleton ι] [Finite ι] in
/-- **`lem:term_princ`'s fourth component, read off the frame**: a pair of `Nmatch(Σ)` is the value
of an environment rule together with a strict subterm of a left-hand side of `ℛ`, so there are at
most `card(Φ)·|ℛ|_st` of them. The thesis' own reading is `nmatch(Σ) ≤ |Σ|¹_st·|ℛ|_st`
(`xNmatchSet_subset`); this one does not mention the size. -/
theorem xNmatch_le_knowSize (hR : R.Finite) (Γ : XSystem S α ι) (i : ι) :
    xNmatch R Γ i ≤ xKnowSize Γ * (xStRules R).ncard := by
  have hfin : (xRuleVals Γ i).Finite := by
    refine Set.Finite.subset (xSt_finite Γ i) ?_
    intro q hq
    obtain ⟨M, t, hrule, ht⟩ := hq
    have hm : (⟨q.1, t i⟩ : STerm S α) ∈ xSt Γ i :=
      mem_xSt_of_mem_measVals (Γ := Γ) hrule
        (by rw [XItem.measVals]; exact List.mem_singleton_self _) i
    rwa [ht] at hm
  have hsub : xNmatchSet R Γ i ⊆ xRuleVals Γ i ×ˢ xStRules R := by
    rintro ⟨⟨τ₁, u₁⟩, ⟨τ₂, u₂⟩⟩ ⟨⟨M, t, hrule, -, ht⟩, ⟨p, hp, hsubt⟩, -⟩
    exact ⟨⟨M, t, hrule, ht⟩, mem_xStRules_of_isProperSubterm_lhs hp hsubt⟩
  refine le_trans (Set.ncard_le_ncard hsub (hfin.prod (xStRules_finite hR))) ?_
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul_right _ (ncard_xRuleVals_le Γ i)

/-- **The frame does not grow at a phase inside a segment.** `Narrowing` and `Constrain` drop a
component the hypotheses fix; `Relate` and `Context-2` add no rule at all; and the rule `Context-1`
adds is discardable once the first three components stand still — that is what §4.5's own case
records on the step (`XTermSide.context₁`'s `hdisc`) — so clause (3) of a standard derivation has
the phase's `Discard` run remove it first and the count comes back down. -/
theorem xKnowSize_le_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') (hnar : xNarr R Δ' i = xNarr R Γ i)
    (hc : cCount Δ' = cCount Γ) (hl : xLevelSum R Δ' = xLevelSum R Γ) :
    xKnowSize Δ' ≤ xKnowSize Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  have hrun : xKnowSize Δ' ≤ xKnowSize Θ := by
    rw [← xKnowSize_of_preStar hphase]
    exact xKnowSize_le_of_discardStar hdis
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr ht₀ hsupp hrm
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exfalso
    have h1 := cCount_constrain (Γ₁ := Γ₁) (Γ₂ := Γ₂) (u := u) (v := v) μ xs
    have := htail.pre.c
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have h0 : xKnowSize ([XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
        XItem.norm t₀] : XSystem S α ι) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl <;> simp [XItem.isKnow]
    rw [xKnowSize_append, h0] at hrun
    omega
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hb : xKnowSize (d.block₂ (ι := ι) Ys rcp ctx') = 0 := by
      unfold Decomp.block₂
      rw [xKnowSize_append, xKnowSize_append, xKnowSize_constraints, xKnowSize_norms, xKnowSize,
        List.countP_cons_of_neg (p := XItem.isKnow) (by simp [XItem.isKnow]), List.countP_nil]
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append,
      xKnowSize_append, hb] at hrun
    rw [xKnowSize_append]
    omega
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hr' : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hr
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₁ Ys rcp rcp' r) (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₁ (R := R) d Ys rcp rcp' hr' hnorm
    have htn := htail.pre.narr
    have hmidnarr := xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      hphase.toPrioStar
    have hokΔ : XSysOk Δ := hoktgt.preStar hphase
    have hcutn : XTermPreStep R i Δ Δ' :=
      xTermPreStep_of_prioStar (R := R) i hR hokΔ.wf hokΔ.strat hokΔ.nps hdis.toPrioStar
    have hm1 := hmidnarr.pre.narr
    have hm2 := hcutn.pre.narr
    obtain ⟨ρ, ν, Λ₁, Λ₂, hΔ, hlenΛ, -, -⟩ := exists_cut_frame_context₁ (R := R) i hR d
      hoktgt.wf hoktgt.strat hoktgt.nps hphase (by omega)
    have hnv : ∀ y : α τ₀, ((d.ctx.subst rcp').subst ρ) ≠ Term.var y :=
      Term.subst_ne_var_of_ne_var (Term.subst_ne_var_of_ne_var hproper)
    obtain ⟨N, hN⟩ := hdisc hnar hc hl Λ₁ Λ₂ τ₀ _ _ hΔ hlenΛ
    obtain ⟨N', -, hrun'⟩ := hpol.2 Λ₁ Λ₂ τ₀ _ _ hΔ hlenΛ hnv ⟨N, hN⟩
    have hcut : xKnowSize Δ' ≤ xKnowSize Λ₁ + xKnowSize Λ₂ := by
      refine le_trans (xKnowSize_le_of_discardStar hrun') ?_
      rw [xKnowSize_append, xKnowSize_cons_of_not_know (by simp [XItem.isKnow])]
    have hΔsize : xKnowSize Δ = xKnowSize Λ₁ + (1 + xKnowSize Λ₂) := by
      rw [hΔ, xKnowSize_append, xKnowSize_cons]
      simp [XItem.isKnow]
    have hpre := xKnowSize_of_preStar hphase
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append,
      xKnowSize_append, xKnowSize_block₁ d Ys rcp rcp' r] at hpre
    rw [xKnowSize_append]
    omega

omit [Subsingleton ι] [Finite ι] in
/-- **A phase adds at most one environment rule**: only `Context-1` adds one at all, and the
priority rules only remove. -/
theorem xKnowSize_le_succ_of_phaseAt (i : ι) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') : xKnowSize Δ' ≤ xKnowSize Γ + 1 := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have hrun : xKnowSize Δ' ≤ xKnowSize Θ := by
    rw [← xKnowSize_of_preStar hphase]
    exact xKnowSize_le_of_discardStar hdis
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    have h0 : xKnowSize (xNorms (ι := ι) e) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hit
      simp [XItem.isKnow]
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append, h0,
      xKnowSize_of_narrows hnarr] at hrun
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    have h0 : xKnowSize ([XItem.norm u] : XSystem S α ι) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      rw [List.mem_singleton] at hit
      subst hit
      simp [XItem.isKnow]
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append,
      xKnowSize_append, h0] at hrun
    rw [xKnowSize_append, xKnowSize_cons]
    simp only [XItem.isKnow]
    omega
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have h0 : xKnowSize ([XItem.ded X₀ t₀, XItem.eqn ([] : List (Sigma α)) (Term.var X₀) M₀,
        XItem.norm t₀] : XSystem S α ι) = 0 := by
      refine List.countP_eq_zero.mpr fun it hit => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl <;> simp [XItem.isKnow]
    rw [xKnowSize_append, h0] at hrun
    omega
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hb : xKnowSize (d.block₂ (ι := ι) Ys rcp ctx') = 0 := by
      unfold Decomp.block₂
      rw [xKnowSize_append, xKnowSize_append, xKnowSize_constraints, xKnowSize_norms, xKnowSize,
        List.countP_cons_of_neg (p := XItem.isKnow) (by simp [XItem.isKnow]), List.countP_nil]
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append,
      xKnowSize_append, hb] at hrun
    rw [xKnowSize_append]
    omega
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    rw [xKnowSize_append, xKnowSize_records, xKnowSize_substFo, xKnowSize_append,
      xKnowSize_append, xKnowSize_block₁ d Ys rcp rcp' r] at hrun
    rw [xKnowSize_append]
    omega

end Frame

/-! ## Inside one segment: the refining phases counted

The dichotomy turns into a count as soon as a run stays inside one **segment** — the first three
components standing still at every phase of it. Two counts carry it: the phases that drop the
fourth component and those that drop the fifth. The fourth never rises inside a segment
(`xNmatch_le_of_phaseAt`), so the first count is paid by `nmatch(Σ)` at the segment's start; the
fifth never rises at a phase that refines nothing (`xNres_le_of_phaseAt_keep`) and rises by at most
`|ℛ|_st` at any phase (`xNres_le_add_of_phaseAt`), so the second is paid by `nres(Σ)` together with
`|ℛ|_st` per phase of the first. The refining phases of a segment are therefore at most
`nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st`, read at its starting system and nothing else
(`refining_le_of_termSeg`).

What is left of §4.6's (P) is the **number of segments**. `narr` and `c` never rise at any phase
(`xNarr_le_of_phaseAt`, `cCount_le_of_phaseAt`), so boundaries of those two kinds are at most
`narr(Σ₀)` and `c(Σ₀)`; the only other boundary is a drop of `ℓ`, and that is the count the thesis'
remark leaves open, a kept `Context-1` rule being what forces one.
-/

section Segment

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A run of phases inside one segment**, with two counts: `a` the phases that drop the **fourth**
component and `b` those that drop the **fifth**. Their sum bounds the refining phases, which is what
`XTermSeg.cons` says: by the dichotomy a refining phase of a segment drops one of the two, so it is
counted here, and a phase that refines nothing is the third constructor and counts for neither. -/
inductive XTermSeg (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) :
    ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XTermSeg R Z i 0 0 Γ Γ
  | /-- A phase that refines no variable of its source. -/
    keep {a b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i a b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (href : ¬ XRefines Δ Θ) : XTermSeg R Z i a b Γ Λ
  | /-- One that consumes a match the fourth component counts. -/
    nmatch {a b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i a b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (hlt : xNmatch R Λ i < xNmatch R Δ i) : XTermSeg R Z i (a + 1) b Γ Λ
  | /-- And one that drops the fifth, which no match pays for. -/
    nres {a b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i a b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (hlt : xNres Λ < xNres Δ) : XTermSeg R Z i a (b + 1) Γ Λ

omit [Nonempty ι] in
/-- **The fourth component pays for the first count**: it never rises inside a segment
(`xNmatch_le_of_phaseAt`) and each of the `a` phases drops it. -/
theorem nmatch_le_of_termSeg (i : ι) (hR : R.Finite) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : a + xNmatch R Λ i ≤ xNmatch R Γ i := by
  induction h with
  | refl Γ => simp
  | keep h hph hnar hc hl href ih =>
    have := xNmatch_le_of_phaseAt i hR hph hnar hc hl
    omega
  | nmatch h hph hnar hc hl hlt ih => omega
  | nres h hph hnar hc hl hlt ih =>
    have := xNmatch_le_of_phaseAt i hR hph hnar hc hl
    omega

omit [Nonempty ι] in
/-- **And the fifth pays for the second, up to what the first count imports.** The fifth never rises
at a phase that refines nothing (`xNres_le_of_phaseAt_keep`) and rises by at most `|ℛ|_st` at any
phase of a segment (`xNres_le_add_of_phaseAt`), so the `b` drops are paid by its value at the
segment's start together with `|ℛ|_st` per phase of the first count. -/
theorem nres_le_of_termSeg (i : ι) (hR : R.Finite) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) :
    b + xNres Λ ≤ xNres Γ + a * (xStRules R).ncard := by
  induction h with
  | refl Γ => simp
  | keep h hph hnar hc hl href ih =>
    have := xNres_le_of_phaseAt_keep i hR hph hnar hc href
    omega
  | @nmatch a b Γ Δ Θ Δ₀ Λ h hph hnar hc hl hlt ih =>
    have h1 := xNres_le_add_of_phaseAt i hR hph hnar hc
    have e : (a + 1) * (xStRules R).ncard = a * (xStRules R).ncard + (xStRules R).ncard := by
      ring
    omega
  | nres h hph hnar hc hl hlt ih => omega

omit [Nonempty ι] in
/-- **So a segment's refining phases are bounded by its starting system alone**: at most
`nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st`, with nothing left conditional. This is as far as §4.5's
own lemmas carry §4.6's hypothesis (P): what is left is the **number of segments**, which is the
number of phases that drop `ℓ` — `narr` and `c` never rise, so the other two kinds of boundary are
at most `narr(Σ₀)` and `c(Σ₀)` — and that is the count the thesis' remark leaves open, a kept
`Context-1` rule being what forces an `ℓ` drop. -/
theorem refining_le_of_termSeg (i : ι) (hR : R.Finite) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) :
    a + b ≤ xNmatch R Γ i + xNres Γ + xNmatch R Γ i * (xStRules R).ncard := by
  have h1 := nmatch_le_of_termSeg i hR h
  have h2 := nres_le_of_termSeg i hR h
  have h3 : a * (xStRules R).ncard ≤ xNmatch R Γ i * (xStRules R).ncard :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **And every phase inside the segment extends such a run**, which is the dichotomy read as a
classification: a refining phase drops the fourth component or the fifth, so it increments one of
the two counts, and a phase that refines nothing leaves both alone. -/
theorem XTermSeg.cons (i : ι) (hR : R.Finite) {a b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Δ) (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ)
    (hnar : xNarr R Λ i = xNarr R Δ i) (hc : cCount Λ = cCount Δ)
    (hl : xLevelSum R Λ = xLevelSum R Δ) :
    ∃ a' b' : ℕ, XTermSeg R Z i a' b' Γ Λ ∧ a ≤ a' ∧ b ≤ b' ∧ a' + b' ≤ a + b + 1 ∧
      (XRefines Δ Θ → a + b < a' + b') := by
  classical
  by_cases href : XRefines Δ Θ
  · rcases xNmatch_lt_or_xNres_lt_of_phaseAt i hR hph hnar hc hl href with hlt | hlt
    · exact ⟨a + 1, b, h.nmatch hph hnar hc hl hlt, by omega, le_rfl, by omega, fun _ => by omega⟩
    · exact ⟨a, b + 1, h.nres hph hnar hc hl hlt, le_rfl, by omega, by omega, fun _ => by omega⟩
  · exact ⟨a, b, h.keep hph hnar hc hl href, le_rfl, le_rfl, by omega,
      fun hcc => absurd hcc href⟩

omit [Nonempty ι] in
/-- **The frame does not grow along a segment**, by `xKnowSize_le_of_phaseAt` at each of its
phases. -/
theorem xKnowSize_le_of_termSeg (i : ι) (hR : R.Finite) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : xKnowSize Λ ≤ xKnowSize Γ := by
  induction h with
  | refl Γ => exact le_rfl
  | keep h hph hnar hc hl href ih =>
    exact le_trans (xKnowSize_le_of_phaseAt i hR hph hnar hc hl) ih
  | nmatch h hph hnar hc hl hlt ih =>
    exact le_trans (xKnowSize_le_of_phaseAt i hR hph hnar hc hl) ih
  | nres h hph hnar hc hl hlt ih =>
    exact le_trans (xKnowSize_le_of_phaseAt i hR hph hnar hc hl) ih

end Segment

/-! ## The whole run: the segments and their boundaries

The per-segment count becomes a count for a whole derivation once the run is cut into segments.
`XTermRunS` is that cutting: a sequence of segments separated by single phases, with `s` the
separators and `u` the refining phases, the separators included. Since no phase raises `narr` or
`c`, and none raises `ℓ` while those two stand still (`xLevelSum_le_of_phaseAt`), the separators can
always be taken to be the phases at which one of the three **drops** — `XTermRunS.snoc` is that
reading, extending the current segment when the three stand still and opening a new one otherwise.

The bound is then `u ≤ (s + 1)·(P + Q + P·|ℛ|_st) + s`, with `P` and `Q` bounding the fourth and
the fifth components at the systems the segments start from. This is §4.6's hypothesis (P) reduced
to its last unknown: `s`. Two of the three kinds of separator are already paid for by `Σ₀` — at most
`narr(Σ₀)` and `c(Σ₀)` of them, those two components never rising — so what is left is the phases
that drop `ℓ`, and the thesis' remark says what would bound them.
-/

section Run

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A run of phases cut into segments**: `s` separators, `u` refining phases counting the
separators, and `P`, `Q` bounding the fourth and the fifth components at every system a segment
starts from. -/
inductive XTermRunS (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) (P Q : ℕ) :
    ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | /-- A run that is one segment. -/
    last {a b : ℕ} {Γ Λ : XSystem S α ι} (hseg : XTermSeg R Z i a b Γ Λ)
      (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q) : XTermRunS R Z i P Q 0 (a + b) Γ Λ
  | /-- One segment, the phase that separates it from the next, and the rest of the run. -/
    cons {s u a b : ℕ} {Γ Δ Θ Δ₀ Λ Ξ : XSystem S α ι} (hseg : XTermSeg R Z i a b Γ Δ)
      (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q) (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ)
      (h : XTermRunS R Z i P Q s u Λ Ξ) :
      XTermRunS R Z i P Q (s + 1) (a + b + 1 + u) Γ Ξ

omit [Nonempty ι] in
/-- **The refining phases of such a run**: one segment's worth per segment, and one more per
separator. With `P` and `Q` read at the systems the segments start from, this is as far as §4.5's
lemmas carry §4.6's hypothesis (P) — the only unknown left is `s`. -/
theorem refining_le_of_termRunS (i : ι) (hR : R.Finite) {P Q s u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q s u Γ Λ) :
    u ≤ (s + 1) * (P + Q + P * (xStRules R).ncard) + s := by
  induction h with
  | @last a b Γ Λ hseg hP hQ =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (0 + 1) * (P + Q + P * (xStRules R).ncard)
        = P + Q + P * (xStRules R).ncard := by ring
    omega
  | @cons s u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph h ih =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (s + 1 + 1) * (P + Q + P * (xStRules R).ncard)
        = (s + 1) * (P + Q + P * (xStRules R).ncard) + (P + Q + P * (xStRules R).ncard) := by
      ring
    omega

/-- **And every phase extends such a run**, with a new separator only where one of the first three
components drops: at a phase that keeps all three, `XTermSeg.cons` extends the current segment, and
otherwise the phase becomes the separator and a fresh segment opens at its target. The counts move
as they should — one more separator at most, and strictly more refining phases when the phase
refines. -/
theorem XTermRunS.snoc (i : ι) (hR : R.Finite) {P Q s u : ℕ} {Γ Δ : XSystem S α ι}
    (h : XTermRunS R Z i P Q s u Γ Δ) :
    ∀ {Θ Δ₀ Λ : XSystem S α ι}, XTermPhaseAt R Z i Δ Θ Δ₀ Λ → xNmatch R Λ i ≤ P →
      xNres Λ ≤ Q → ∃ s' u' : ℕ, XTermRunS R Z i P Q s' u' Γ Λ ∧ s ≤ s' ∧ s' ≤ s + 1 ∧ u ≤ u' ∧
        (XRefines Δ Θ → u < u') := by
  classical
  induction h with
  | @last a b Γ Δ hseg hP₀ hQ₀ =>
    intro Θ Δ₀ Λ hph hP hQ
    by_cases hkeep : xNarr R Λ i = xNarr R Δ i ∧ cCount Λ = cCount Δ ∧
        xLevelSum R Λ = xLevelSum R Δ
    · obtain ⟨a', b', hseg', ha, hb, hab, href⟩ :=
        hseg.cons i hR hph hkeep.1 hkeep.2.1 hkeep.2.2
      exact ⟨0, a' + b', .last hseg' hP₀ hQ₀, le_rfl, by omega, by omega, fun hc => href hc⟩
    · exact ⟨0 + 1, a + b + 1 + 0, .cons hseg hP₀ hQ₀ hph (.last (.refl Λ) hP hQ),
        by omega, by omega, by omega, fun _ => by omega⟩
  | @cons s u a b Γ Δ₁ Θ₁ Δ₂ Λ₁ Ξ hseg hP₀ hQ₀ hph₁ h ih =>
    intro Θ Δ₀ Λ hph hP hQ
    obtain ⟨s', u', hrun, hs, hs', hu, href⟩ := ih hph hP hQ
    exact ⟨s' + 1, a + b + 1 + u', .cons hseg hP₀ hQ₀ hph₁ hrun, by omega, by omega, by omega,
      fun hc => by have := href hc; omega⟩

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **Counted runs compose**, read as an induction on the second leg. -/
theorem XTermRunP.trans_aux {i : ι} {n₂ u₂ : ℕ} {Δ Λ : XSystem S α ι}
    (h₂ : XTermRunP R Z i n₂ u₂ Δ Λ) :
    ∀ {n₁ u₁ : ℕ} {Γ : XSystem S α ι}, XTermRunP R Z i n₁ u₁ Γ Δ →
      XTermRunP R Z i (n₁ + n₂) (u₁ + u₂) Γ Λ := by
  induction h₂ with
  | refl Γ' => intro n₁ u₁ Γ h₁; simpa using h₁
  | narrowing h hph hdrop ih =>
    intro n₁ u₁ Γ h₁
    have hr := (ih h₁).narrowing hph hdrop
    rwa [Nat.add_assoc] at hr
  | refining h hph href ih =>
    intro n₁ u₁ Γ h₁
    have hr := (ih h₁).refining hph href
    rwa [Nat.add_assoc] at hr
  | keep h hph hnar href ih =>
    intro n₁ u₁ Γ h₁
    exact (ih h₁).keep hph hnar href

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **The same, in the order a composition reads**: the first leg then the second. -/
theorem XTermRunP.trans {i : ι} {n₁ u₁ n₂ u₂ : ℕ} {Γ Δ Λ : XSystem S α ι}
    (h₁ : XTermRunP R Z i n₁ u₁ Γ Δ) (h₂ : XTermRunP R Z i n₂ u₂ Δ Λ) :
    XTermRunP R Z i (n₁ + n₂) (u₁ + u₂) Γ Λ := h₂.trans_aux h₁

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **A segment is a counted run**, its refining phases among the two counts: a phase that drops the
fourth or the fifth component is a refining one or a `keep`, and the classification is by excluded
middle on `XRefines`. -/
theorem XTermSeg.toRunP (i : ι) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : ∃ n u : ℕ, XTermRunP R Z i n u Γ Λ ∧ u ≤ a + b := by
  classical
  induction h with
  | refl Γ => exact ⟨0, 0, .refl Γ, by omega⟩
  | keep h hph hnar hc hl href ih =>
    obtain ⟨n, u, hrun, hu⟩ := ih
    exact ⟨n, u, hrun.keep hph hnar href, hu⟩
  | @nmatch a b Γ Δ Θ Δ₀ Λ h hph hnar hc hl hlt ih =>
    obtain ⟨n, u, hrun, hu⟩ := ih
    by_cases href : XRefines Δ Θ
    · exact ⟨n, u + 1, hrun.refining hph href, by omega⟩
    · exact ⟨n, u, hrun.keep hph hnar href, by omega⟩
  | @nres a b Γ Δ Θ Δ₀ Λ h hph hnar hc hl hlt ih =>
    obtain ⟨n, u, hrun, hu⟩ := ih
    by_cases href : XRefines Δ Θ
    · exact ⟨n, u + 1, hrun.refining hph href, by omega⟩
    · exact ⟨n, u, hrun.keep hph hnar href, by omega⟩

omit [Nonempty ι] in
/-- **And so is a segmented run**, the separators classified the same way. -/
theorem XTermRunS.toRunP (i : ι) (hR : R.Finite) {P Q s u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q s u Γ Λ) : ∃ n u' : ℕ, XTermRunP R Z i n u' Γ Λ ∧ u' ≤ u := by
  classical
  induction h with
  | last hseg hP hQ =>
    obtain ⟨n, u, hrun, hu⟩ := hseg.toRunP i
    exact ⟨n, u, hrun, hu⟩
  | @cons s u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph h ih =>
    obtain ⟨n₁, u₁, hrun₁, hu₁⟩ := hseg.toRunP i
    obtain ⟨n₂, u₂, hrun₂, hu₂⟩ := ih
    rcases lt_or_eq_of_le (xNarr_le_of_phaseAt i hR hph) with hlt | heq
    · exact ⟨n₁ + 1 + n₂, u₁ + u₂, (hrun₁.narrowing hph hlt).trans hrun₂, by omega⟩
    · by_cases href : XRefines Δ Θ
      · exact ⟨n₁ + n₂, u₁ + 1 + u₂, (hrun₁.refining hph href).trans hrun₂, by omega⟩
      · exact ⟨n₁ + n₂, u₁ + u₂, (hrun₁.keep hph heq href).trans hrun₂, by omega⟩

/-- **The first-order dag along a segmented run**, with the refining phases replaced by what pays
for them. This is `prop:terminaison`'s second clause with every quantity but one read at the run's
own data: the narrowings from `narr(Σ₀)`, the refining phases from the segments. -/
theorem ncard_xStSys_le_of_termRunS (i : ι) (hR : R.Finite) {P Q s u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q s u Γ Λ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((s + 1) * (P + Q + P * (xStRules R).ncard) + s))
        * (xStRules R).ncard := by
  obtain ⟨n, u', hrun, hu⟩ := h.toRunP i hR
  have h1 := ncard_xStSys_le_of_termRunP_narr i hR hrun
  have h2 := refining_le_of_termRunS i hR h
  have h3 : (xNarr R Γ i + u') * (xStRules R).ncard
      ≤ (xNarr R Γ i + ((s + 1) * (P + Q + P * (xStRules R).ncard) + s))
        * (xStRules R).ncard := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **And a standard derivation respecting the stopping condition is a segmented run**, as soon as
its fourth and fifth components stay under `P` and `Q` — which `nmatch(Σ) ≤ |Σ|¹_st·|ℛ|_st` and
`nres(Σ) ≤ |Σ|¹_st` make a bound on the sizes along the derivation. Every phase extends the
decomposition (`XTermRunS.snoc`), opening a new segment only where one of the first three components
drops. -/
theorem exists_termRunS_of_stdTermStar (i : ι) (hR : R.Finite) {P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hPQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ →
      xNmatch R Ξ i ≤ P ∧ xNres Ξ ≤ Q) :
    ∃ s u : ℕ, XTermRunS R Z i P Q s u Γ Λ := by
  induction h with
  | refl => exact ⟨0, 0 + 0, .last (.refl Γ) (hPQ Γ (.refl Γ)).1 (hPQ Γ (.refl Γ)).2⟩
  | @tail Δ Λ h hph ih =>
    obtain ⟨s, u, hrun⟩ := ih
    obtain ⟨Θ, Δ₀, hat⟩ := exists_phaseAt_of_stdTermPhase (hok.stdTermStar h) hph
    obtain ⟨s', u', hrun', -, -, -, -⟩ :=
      hrun.snoc i hR hat (hPQ Λ (h.tail hph)).1 (hPQ Λ (h.tail hph)).2
    exact ⟨s', u', hrun'⟩

/-- **§4.6's hypothesis (P), reduced to the separators of a standard derivation.** Along a standard
derivation respecting the stopping condition, from a system the invariants hold of and whose fourth
and fifth components stay under `P` and `Q`,
`|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (s+1)·(P + Q + P·|ℛ|_st) + s)·|ℛ|_st`,
where `s` counts the phases at which one of the first three components of §4.5's measure drops.
Two of those three never rise at all, so at most `narr(Σ₀) + c(Σ₀)` of the separators are of their
kinds; the rest drop `ℓ`, and that is the one count (P) is still waiting on. -/
theorem exists_termRunS_ncard_le_of_stdTermStar (i : ι) (hR : R.Finite) {P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hPQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ →
      xNmatch R Ξ i ≤ P ∧ xNres Ξ ≤ Q) :
    ∃ s u : ℕ, XTermRunS R Z i P Q s u Γ Λ ∧ (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((s + 1) * (P + Q + P * (xStRules R).ncard) + s))
        * (xStRules R).ncard := by
  obtain ⟨s, u, hrun⟩ := exists_termRunS_of_stdTermStar i hR hok h hPQ
  exact ⟨s, u, hrun, ncard_xStSys_le_of_termRunS i hR hrun⟩

omit [Nonempty ι] in
/-- **The frame grows by at most one per separator along a run.** Inside a segment it does not grow
at all, and a phase adds at most one rule. -/
theorem xKnowSize_le_of_termRunS (i : ι) (hR : R.Finite) {P Q s u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q s u Γ Λ) : xKnowSize Λ ≤ xKnowSize Γ + s := by
  induction h with
  | last hseg hP hQ =>
    have := xKnowSize_le_of_termSeg i hR hseg
    omega
  | @cons s u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph h ih =>
    have h1 := xKnowSize_le_of_termSeg i hR hseg
    have h2 := xKnowSize_le_succ_of_phaseAt (R := R) (Z := Z) i hph
    omega

omit [Nonempty ι] in
/-- **So the fourth component is bounded by the input and the separators**, and not by the current
size: `nmatch(Σ) ≤ (card(Φ₀) + s)·|ℛ|_st` at every system the run reaches. This is the step the
thesis' remark takes to bring its three quantities back to one — `P` is a function of `Σ₀` and
`s`. -/
theorem xNmatch_le_of_termRunS (i : ι) (hR : R.Finite) {P Q s u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q s u Γ Λ) :
    xNmatch R Λ i ≤ (xKnowSize Γ + s) * (xStRules R).ncard :=
  le_trans (xNmatch_le_knowSize hR Λ i)
    (Nat.mul_le_mul_right _ (xKnowSize_le_of_termRunS i hR h))

end Run

end Procedure
