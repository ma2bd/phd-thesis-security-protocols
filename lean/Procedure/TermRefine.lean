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

From there the count is unconditional. A segment's refining phases are at most
`nmatch(Σ) + nres(Σ) + nmatch(Σ)·|ℛ|_st`, read at the system it starts from
(`refining_le_of_termSeg`); a whole derivation is a sequence of segments separated by the phases
that drop one of the first three components (`XTermRunS`), and every quantity in the resulting
polynomial is read at the input except the number of separators of the **third** kind
(`ncard_xStSys_le_of_stdTermStar_of_resources`). That number — the phases that drop `ℓ` — is what
(P) is still waiting on, and the thesis' remark says what would bound it.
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

/-- **And at a fresh copy of a rule the bound stays `|ℛ|_st`**: the count is taken at the
**singleton** rule set holding the copy, which is all the statement above asks of a rule set, and
`ncard_subterms_le_xStRules_of_mem_renClosureInj` turns the copy's own dag back into `ℛ`'s. -/
theorem ncard_varFinset_le_xStRules_renClosureInj {τ₀ : S.Srt} {l r : Term S α τ₀} (hR : R.Finite)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R) :
    ((↑l.varFinset : Set (Sigma α))).ncard ≤ (xStRules R).ncard := by
  refine le_trans (ncard_varFinset_le_xStRules (R := ({⟨τ₀, l, r⟩} : Rules S α))
    (Set.finite_singleton _) rfl) ?_
  rw [xStRules_singleton]
  exact ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem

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

/-! ### What a step that imports a rewrite rule costs the fifth component -/

section NresRule

variable [Kinds S] [DecidableEq (Sigma α)] [Finite ι] {R : Rules S α}

omit [Kinds S] [Finite ι] in
/-- **A rule of `ℛ` has at most `|ℛ|_st` variables between its two sides**, each being a node of
it. This is what a step that imports a rewrite rule costs the fifth component. -/
theorem ncard_varFinset_union_le_xStRules {τ₀ : S.Srt} {l r : Term S α τ₀} (hR : R.Finite)
    (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) :
    ((↑(l.varFinset ∪ r.varFinset) : Set (Sigma α))).ncard ≤ (xStRules R).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun p => (⟨p.1, Term.var p.2⟩ : STerm S α))
    (fun p hp => ?_) (fun p _ p' _ hpp => ?_) (xStRules_finite hR)
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hp) with hc | hc
    · exact Set.mem_biUnion hRmem (Or.inl (Term.var_mem_subterms hc))
    · exact Set.mem_biUnion hRmem (Or.inr (Term.var_mem_subterms hc))
  · have hv := congrArg (fun w : STerm S α => w.2.varFinset) hpp
    simp only [Term.varFinset_var] at hv
    exact Finset.singleton_injective hv

omit [Kinds S] [Finite ι] in
/-- **And at a fresh copy, again at the singleton rule set.** -/
theorem ncard_varFinset_union_le_xStRules_renClosureInj {τ₀ : S.Srt} {l r : Term S α τ₀}
    (hR : R.Finite) (hRmem : (⟨τ₀, l, r⟩ : Rule S α) ∈ renClosureInj R) :
    ((↑(l.varFinset ∪ r.varFinset) : Set (Sigma α))).ncard ≤ (xStRules R).ncard := by
  refine le_trans (ncard_varFinset_union_le_xStRules (R := ({⟨τ₀, l, r⟩} : Rules S α))
    (Set.finite_singleton _) rfl) ?_
  rw [xStRules_singleton]
  exact ncard_subterms_le_xStRules_of_mem_renClosureInj hR hRmem

omit [Kinds S] [Finite ι] in
/-- **The fifth component's set is read off the values**, so a system whose values are among
another's has no more of them. -/
theorem xNresSet_subset_of_measVals {Γ Δ : XSystem S α ι}
    (h : ∀ w ∈ Γ.flatMap XItem.measVals, w ∈ Δ.flatMap XItem.measVals) :
    xNresSet Γ ⊆ xNresSet Δ := fun _ hp =>
  let ⟨w, hw, hpw⟩ := Set.mem_iUnion₂.mp hp
  Set.mem_iUnion₂.mpr ⟨w, h w hw, hpw⟩

omit [Kinds S] [Finite ι] in
/-- **A narrowed system's first-order variables are the old ones and the reduct's**: the
replacement rewrites inside the values, and `varFinset_synReplaces` says a variable of what it
leaves was there before or comes from the reduct. -/
theorem xNresSet_narrows {e : ElemRepl S α} {Γ Γ' : XSystem S α ι}
    (h : List.Forall₂ (XItem.Narrows e) Γ Γ') :
    xNresSet Γ' ⊆ xNresSet Γ ∪ (↑e.target.varFinset : Set (Sigma α)) := by
  intro p hp
  obtain ⟨w', hw', hpw⟩ := Set.mem_iUnion₂.mp hp
  obtain ⟨it', hit', hw'it⟩ := List.mem_flatMap.mp hw'
  obtain ⟨it, hit, hrel⟩ := exists_mem_of_forall₂_right h hit'
  obtain ⟨w, hw, hall⟩ := measVals_narrows hrel w' hw'it
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpw
  rcases varFinset_synReplaces (hall j) (Finset.mem_coe.mp hj) with hc | ⟨hc, -⟩
  · exact Or.inl (vars_subset_xNresSet_of_mem_flatMap (List.mem_flatMap.mpr ⟨it, hit, hw⟩)
      (Set.mem_iUnion.mpr ⟨j, Finset.mem_coe.mpr hc⟩))
  · exact Or.inr (Finset.mem_coe.mpr hc)

omit [Kinds S] [Finite ι] in
/-- **A node of `st¹(Φ;𝒞)` has its variables among the system's**, which is how the redex a
`Narrowing` fires at is paid for by the system it fires in. -/
theorem varFinset_subset_xNresSet_of_mem_xSt {Γ : XSystem S α ι} {j : ι} {q : STerm S α}
    (hq : q ∈ xSt Γ j) : (↑q.2.varFinset : Set (Sigma α)) ⊆ xNresSet Γ := by
  obtain ⟨v, hv, hqv⟩ := Set.mem_iUnion₂.mp hq
  intro p hp
  refine vars_subset_xNresSet_of_mem_flatMap hv (Set.mem_iUnion.mpr ⟨j, ?_⟩)
  exact Finset.mem_coe.mpr (Term.varFinset_subset_of_mem_subterms hqv (Finset.mem_coe.mp hp))

end NresRule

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
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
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
      rcases hsuppl (exists_matcher_context₂_renClosureInj i hR d hproper hRmem hnorm hrules hunif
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
      hoktgt.nps hphase (by omega) hpol
      (hdisc (by rwa [xNarr_renClosureInj, xNarr_renClosureInj]) hc
        (by rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj]))
    have hnmle : xNmatch R Δ' i ≤ xNmatch R (Γ₁ ++ Γ₂) i :=
      xNmatch_le_of_rules (μ := compSo μ ν) hR hν
    by_cases hnmeq : xNmatch R Δ' i = xNmatch R (Γ₁ ++ Γ₂) i
    · rcases hsuppl (exists_matcher_context₁_renClosureInj i hR hproper hRmem hrules hunif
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
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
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
      hoktgt.nps hphase (by omega) hpol
      (hdisc (by rwa [xNarr_renClosureInj, xNarr_renClosureInj]) hc
        (by rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj]))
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
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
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
/-- **At *any* phase the fifth component rises by at most `|ℛ|_st`.** `Constrain` and `Relate` do
not raise it at all — the first unifies two of the system's own values, the second adds none — while
`Narrowing` and the two `Context` rules raise it only by the variables of the rewrite rule they
import, at most `|ℛ|_st` of them (`ncard_varFinset_le_xStRules`,
`ncard_varFinset_union_le_xStRules`). Every case goes through §2.2's own unifier, whose support and
images stay inside its problem's variables (`xNres_le_union_of_block_mgu`); at `Narrowing` the
problem's are the redex's — nodes of the system it fires in — and the rule's.

With `xNres_le_of_phaseAt_keep` this is what pays for the fifth component along a whole derivation:
it rises only at the separators and at the phases that lower the fourth. -/
theorem xNres_le_add_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') : xNres Δ' ≤ xNres Γ + (xStRules R).ncard := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing _ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    have hnil : Γ₁ ++ xNorms (ι := ι) e = Γ₁ ++ [] ++ xNorms (ι := ι) e := by simp
    have hstep := xNres_le_union_of_block_mgu (μ := μ) (xs := xs) (Γ₁ := Γ₁)
      (Γ₂ := xNorms (ι := ι) e) (B := ([] : XSystem S α ι)) hmgu
      (fun p hp => absurd hp (by simp [xNresSet]))
    rw [← hnil] at hstep
    have hnorms : xNresSet (Γ₁ ++ xNorms (ι := ι) e) ⊆ xNresSet Γ₁ := by
      refine xNresSet_subset_of_measVals fun w hw => ?_
      obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
      rcases List.mem_append.mp hit with hcc | hcc
      · exact List.mem_flatMap.mpr ⟨it, hcc, hwit⟩
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hcc
        exact absurd hwit (by simp [XItem.measVals])
    refine le_trans htail.pre.nres (le_trans hstep (le_trans
      (Set.ncard_le_ncard (fun p hp => ?_) ((xNresSet_finite _).union (Finset.finite_toSet _)))
      (le_trans (Set.ncard_union_le _ _)
        (Nat.add_le_add_left (ncard_varFinset_union_le_xStRules_renClosureInj hR hRmem) _))))
    rcases hp with hp | hp
    · rcases xNresSet_narrows hnarr (hnorms hp) with hcc | hcc
      · exact Or.inl hcc
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hcc)))
    · have hp' := Finset.mem_coe.mp hp
      rw [eqnVars_cons, eqnVars_nil] at hp'
      simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hp'
      rcases hp' with hcc | hcc
      · exact Or.inl (varFinset_subset_xNresSet_of_mem_xSt
          (xNarrSet_subset_xSt (R := R) _ i (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀))
          (Finset.mem_coe.mpr hcc))
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_union_left _ hcc))
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    have hnil : Γ₁ ++ Γ₂ ++ [XItem.norm u] = Γ₁ ++ [] ++ (Γ₂ ++ [XItem.norm u]) := by simp
    have hstep := xNres_le_union_of_block_mgu (μ := μ) (xs := xs) (Γ₁ := Γ₁)
      (Γ₂ := Γ₂ ++ [XItem.norm u]) (B := ([] : XSystem S α ι)) hmgu
      (fun p hp => absurd hp (by simp [xNresSet]))
    rw [← hnil] at hstep
    refine le_trans htail.pre.nres (le_trans hstep (le_trans
      (Set.ncard_le_ncard (fun p hp => ?_) (xNresSet_finite _)) (Nat.le_add_right _ _)))
    rcases hp with hp | hp
    · refine xNresSet_subset_of_measVals (fun w hw => ?_) hp
      obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hw
      refine List.mem_flatMap.mpr ⟨it, ?_, hwit⟩
      rcases List.mem_append.mp hit with hcc | hcc
      · exact List.mem_append_left _ hcc
      · rcases List.mem_append.mp hcc with hcc' | hcc'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hcc')
        · rw [List.mem_singleton] at hcc'
          subst hcc'
          exact absurd hwit (by simp [XItem.measVals])
    · have hp' := Finset.mem_coe.mp hp
      rw [eqnVars_cons, eqnVars_nil] at hp'
      simp only [Finset.mem_union, Finset.notMem_empty, or_false] at hp'
      have hmem : (XItem.eq u v : XItem S α ι) ∈ Γ₁ ++ XItem.eq u v :: Γ₂ :=
        List.mem_append_right _ (List.mem_cons_self ..)
      rcases hp' with hcc | hcc
      · exact vars_subset_xNresSet_of_mem_flatMap (q := (⟨τ, u⟩ : XVal S α ι))
          (List.mem_flatMap.mpr ⟨_, hmem, by simp [XItem.measVals]⟩)
          (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hcc⟩)
      · exact vars_subset_xNresSet_of_mem_flatMap (q := (⟨τ, v⟩ : XVal S α ι))
          (List.mem_flatMap.mpr ⟨_, hmem, by simp [XItem.measVals]⟩)
          (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hcc⟩)
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    exact le_trans (le_trans htail.pre.nres (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre.nres) (Nat.le_add_right _ _)
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    refine le_trans htail.pre.nres (le_trans (xNres_le_add_of_block_mgu
      (W := (↑l.varFinset : Set (Sigma α))) l.varFinset.finite_toSet hmgu (fun p hp => ?_)
      (fun p hp => ?_))
      (Nat.add_le_add_left (ncard_varFinset_le_xStRules_renClosureInj hR hRmem) _))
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
      (fun p hp => ?_))
      (Nat.add_le_add_left (ncard_varFinset_le_xStRules_renClosureInj hR hRmem) _))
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
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') (hnar : xNarr R Δ' i = xNarr R Γ i) :
    xLevelSum R Δ' ≤ xLevelSum R Γ := by
  obtain ⟨side, hok, -, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnarr ht₀ hsupp hrm =>
    exfalso
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
    have := htail.pre.narr
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exact le_trans htail.level (xLevelSum_le_constrain i hok.wf hoktgt.wf hok.strat)
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    have hstep := (xTermPreStep_relate (R := R) i hR X₀ hrule hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀).pre
    have h1 := htail.pre.narr
    have h2 := hstep.narr
    exact le_trans (htail.level) (xLevelSum_le_relate (R := R) i hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀)
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    have hnorm := xStNorm_image_of_block (d := d) (Γ₁ := Γ₁) (Γ₂ := Γ₂) (i := i) (tv := tv)
      (B := d.block₂ Ys rcp ctx') (xs := xs)
      (fun it hit => List.mem_append_left _ (List.mem_append_right _ hit)) hsupp hxs hunif
    have hstepnarr := xNarr_le_of_context₂ (R := R) d Ys rcp ctx' hnorm
    have htn := htail.pre.narr
    refine le_trans (htail.level) (xLevelSum_le_context₂ i d hok.wf hoktgt.wf
      hok.strat fun q hq hcc => ?_)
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
    refine le_trans (htail.level) (xLevelSum_le_context₁ i d hr' hrules hsame hunif
      hok.wf (xSysWF_block_cut hoktgt.wf) hok.strat fun q hq hcc => ?_)
    exact hYnew q (List.mem_append_left _ hq)
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hcc)))


omit [Nonempty ι] in
/-- **§4.6's per-phase inequality, with no condition at all.** Four of the five main rules do not
raise the third component (the clauses above, unconditional since `Secr` is read over `Φ`), and the
priority rules do not either; a `Narrowing` raises it by at most what its own map leaves unmatched —
the nodes of `ℛ` the unifier instantiates and, twice, the source nodes the replacement moves, which
are narrowable (`xLevelSum_le_narrowing`). So

```
ℓ(Σ') ≤ ℓ(Σ) + (|ℛ|_st + 2·narr(Σ))·(k₀+1)
```

at **every** phase, which is the `c` §4.6's count was waiting for. -/
theorem xLevelSum_le_add_of_phaseAt (i : ι) (hR : R.Finite) {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') :
    xLevelSum R Δ' ≤ xLevelSum R Γ
      + ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) := by
  obtain ⟨side, hok, hpre, hoktgt, -, hphase, -, hdis, -⟩ := h
  have htail : XTermPreStep R i Θ Δ' :=
    xTermPreStep_of_prioStar (R := R) i hR hoktgt.wf hoktgt.strat hoktgt.nps
      (hphase.toPrioStar.trans hdis.toPrioStar)
  cases side with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
    exact le_trans htail.level (xLevelSum_le_narrowing_renClosureInj hR hok.wf hoktgt.wf
      hok.strat hpre hRmem hnar (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀) hmgu)
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    exact le_trans (le_trans htail.level
      (xLevelSum_le_constrain i hok.wf hoktgt.wf hok.strat)) (Nat.le_add_right _ _)
  | @relate Γ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    exact le_trans (le_trans htail.level (xLevelSum_le_relate (R := R) i hok.wf
      (hok.relate hrule hX₀).wf hok.strat hX₀)) (Nat.le_add_right _ _)
  | @context₂ Γ₁ Γ₂ _ _ τ₀ l r d hproper Ys rcp ctx' tv μ xs hRmem hmgu hrules hunif hsupp hxs
      hqfresh hYnew hsuppl hzone =>
    refine le_trans (le_trans htail.level (xLevelSum_le_context₂ i d hok.wf hoktgt.wf
      hok.strat fun q hq hcc => ?_)) (Nat.le_add_right _ _)
    exact hYnew q (List.mem_append_left _ hq)
      (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hcc)))
  | @context₁ Γ₁ Γ₂ _ _ Δ'' τ₀ l r d hproper Ys rcp rcp' tv μ xs hRmem hmgu hr hrules hsame
      hunif hsupp hxs hqfresh hYnew hsuppl hpol hdisc hzone hcutstep hlen =>
    have hr' : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : STerm S α) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : STerm S α) ≠ ⟨q.1, q.2⟩) := hr
    refine le_trans (le_trans htail.level (xLevelSum_le_context₁ i d hr' hrules hsame hunif
      hok.wf (xSysWF_block_cut hoktgt.wf) hok.strat fun q hq hcc => ?_)) (Nat.le_add_right _ _)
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
    have h1 := xNarr_lt_of_narrowing (R := R) hnarr (xNarrSet_renClosureInj (R := R) _ i ▸ ht₀)
      hsupp (hrm.imp id closedRed_renClosureInj_iff.mp)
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
    obtain ⟨N, hN⟩ := hdisc (by rwa [xNarr_renClosureInj, xNarr_renClosureInj]) hc
      (by rwa [xLevelSum_renClosureInj, xLevelSum_renClosureInj]) Λ₁ Λ₂ τ₀ _ _ hΔ hlenΛ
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

/-! ## The parameters, and why `k₀` is read at the input

The bound a phase's rise in `ℓ` is measured against is `card(T)·(k₀+1)`, and `k₀ = nPars(Σ)` is read
at the system the phase ends in. It is in fact the **same** number all along: only a `pub` item
publishes a parameter, and no rule of the procedure writes one — the frame's parameters are those
the initial system names. So `nPars` is an invariant of a phase, hence of a whole run, and the `k₀`
of the per-phase bound is `nPars(Σ₀)`.
-/

section Pars

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A pre-resolution step publishes no parameter**: `Coalesce` and `Imitate` substitute recipes,
`Project` solves a constraint, and none of their blocks holds a `pub` item. -/
theorem nPars_of_xStep {Γ Δ : XSystem S α ι} (h : XStep Γ (some Δ)) : nPars Δ = nPars Γ := by
  cases h with
  | coalesce hne => exact nPars_coalesce
  | imitate hf hpub hXs hXsnd => exact nPars_imitate
  | project hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact nPars_project

/-- **Nor does `Discard`**, which turns an environment rule into an equation. -/
theorem nPars_of_prioStep {Γ Δ : XSystem S α ι} (h : XPrioStep Γ Δ) : nPars Δ = nPars Γ := by
  cases h with
  | pre h => exact nPars_of_xStep h
  | discard hded hN hprec => exact nPars_discard

/-- **So a priority run keeps the number of parameters.** -/
theorem nPars_of_prioStar {Γ Δ : XSystem S α ι} (h : XPrioStar Γ Δ) : nPars Δ = nPars Γ := by
  induction h with
  | refl => rfl
  | tail h hstep ih => rw [nPars_of_prioStep hstep, ih]


/-- **A main step publishes no parameter either**, one case per rule: the blocks the two `Context`
rules insert hold none (`par_eq_none_of_mem_block₂`, `par_eq_none_of_mem_block₁`), `Narrowing` only
rewrites values and adds normality conditions, `Constrain` retires an equality, and `Relate` adds a
constraint, an equation and a normality condition. -/
theorem nPars_eq_of_side {i : ι} {Γ Θ Δ Δ' : XSystem S α ι} (h : XTermSide R i Γ Θ Δ Δ') :
    nPars Θ = nPars Γ := by
  have hnorms : ∀ (e : ElemRepl S α), ∀ it ∈ (xNorms (ι := ι) e), XItem.par it = none := by
    intro e it hit
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hit
    rfl
  cases h with
  | @narrowing Γ₀ Γ₁ _ _ e l μ xs hRmem hmgu hnar ht₀ hsupp hrm =>
    rw [nPars_append, nPars_substFo, nPars_append,
      nPars_eq_zero_of_par_none (hnorms e),
      nPars_eq_zero_of_par_none par_eq_none_of_mem_records, nPars_of_narrows hnar]
    omega
  | @constrain Γ₁ Γ₂ _ _ τ u v μ xs hmgu hsupp =>
    simp [nPars_eq_zero_of_par_none par_eq_none_of_mem_records,
      nPars_cons_of_par_none (it := XItem.eq (ι := ι) u v) rfl,
      nPars_cons_of_par_none (it := XItem.norm (ι := ι) u) rfl]
  | @relate Γ₀ _ _ τ X₀ M₀ t₀ hrule hX₀ =>
    rw [nPars_append]
    simp [nPars_cons_of_par_none (it := XItem.ded (ι := ι) X₀ t₀) rfl,
      nPars_cons_of_par_none (it := XItem.eqn (ι := ι) [] (Term.var X₀) M₀) rfl,
      nPars_cons_of_par_none (it := XItem.norm (ι := ι) t₀) rfl]
  | context₂ d hproper hRmem hmgu hrules hunif hsupp hxs hqfresh hYnew hsuppl hzone =>
    exact nPars_block (par_eq_none_of_mem_block₂ d)
  | context₁ d hproper hRmem hmgu hr hrules hsame hunif hsupp hxs hqfresh hYnew hsuppl hpol
      hdisc hzone hcut hlen =>
    exact nPars_block (par_eq_none_of_mem_block₁ d)

/-- **So `k₀` does not move along a phase.** -/
theorem nPars_eq_of_phaseAt {i : ι} {Γ Θ Δ Δ' : XSystem S α ι}
    (h : XTermPhaseAt R Z i Γ Θ Δ Δ') : nPars Δ' = nPars Γ := by
  rw [nPars_of_prioStar (h.phase.toPrioStar.trans h.dis.toPrioStar), nPars_eq_of_side h.side]

end Pars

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
    have h1 := xNres_le_add_of_phaseAt i hR hph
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

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **The first component is constant along a segment**, every phase of one keeping it. -/
theorem xNarr_eq_of_termSeg (i : ι) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : xNarr R Λ i = xNarr R Γ i := by
  induction h with
  | refl Γ => rfl
  | keep h hph hnar hc hl href ih => rw [hnar, ih]
  | nmatch h hph hnar hc hl hlt ih => rw [hnar, ih]
  | nres h hph hnar hc hl hlt ih => rw [hnar, ih]

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **And so is the second.** -/
theorem cCount_eq_of_termSeg (i : ι) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : cCount Λ = cCount Γ := by
  induction h with
  | refl Γ => rfl
  | keep h hph hnar hc hl href ih => rw [hc, ih]
  | nmatch h hph hnar hc hl hlt ih => rw [hc, ih]
  | nres h hph hnar hc hl hlt ih => rw [hc, ih]

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **And so is the third**, by construction: a segment is a run along which the first three
components all stand still, so the third is the same at both ends. This is what makes the rises of
`ℓ` happen only at the separators (`levelDrops_le_of_termRunS`). -/
theorem xLevelSum_eq_of_termSeg (i : ι) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : xLevelSum R Λ = xLevelSum R Γ := by
  induction h with
  | refl Γ => rfl
  | keep h hph hnar hc hl href ih => rw [hl, ih]
  | nmatch h hph hnar hc hl hlt ih => rw [hl, ih]
  | nres h hph hnar hc hl hlt ih => rw [hl, ih]

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **`k₀` does not move along a segment either**, the phases keeping it one by one. -/
theorem nPars_eq_of_termSeg (i : ι) {a b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i a b Γ Λ) : nPars Λ = nPars Γ := by
  induction h with
  | refl Γ => rfl
  | keep h hph hnar hc hl href ih => rw [nPars_eq_of_phaseAt hph, ih]
  | nmatch h hph hnar hc hl hlt ih => rw [nPars_eq_of_phaseAt hph, ih]
  | nres h hph hnar hc hl hlt ih => rw [nPars_eq_of_phaseAt hph, ih]

end Segment

/-! ## The whole run: the segments and their separators

The per-segment count becomes a count for a whole derivation once the run is cut into segments.
`XTermRunS` is that cutting: a sequence of segments separated by single phases, the separators
classified by the component they drop — `sn`, `sc`, `sl` for the first, the second and the third —
and `u` the refining phases, the separators included. The classification is exhaustive, because
none of the three components ever rises: not `narr` (`xNarr_le_of_phaseAt`), not `c`
(`cCount_le_of_phaseAt`), and not `ℓ` while those two stand still (`xLevelSum_le_of_phaseAt`). So a
phase keeps all three, and `XTermSeg.cons` extends the current segment, or drops one of them and
opens a new one — which is `XTermRunS.snoc`.

The bound is then `u ≤ (σ + 1)·(P + Q + P·|ℛ|_st) + σ` with `σ = sn + sc + sl`
(`refining_le_of_termRunS`), and it carries to the first-order dag
(`ncard_xStSys_le_of_termRunS`). Everything in it but `sl` comes back to the input:

* `sn ≤ narr(Σ₀)` and `sc ≤ c(Σ₀)` (`narr_le_of_termRunS`, `cCount_le_of_termRunS`);
* `P`, the fourth component, is `card(Φ)·|ℛ|_st` (`xNmatch_le_knowSize`) with
  `card(Φ) ≤ card(Φ₀) + σ` (`xKnowSize_le_of_termRunS`), the frame growing only at a separator;
* `Q`, the fifth, is `nres(Σ₀) + ((σ+1)·P + σ)·|ℛ|_st` (`xNres_le_of_termRunS`), it rising by at
  most `|ℛ|_st` at any phase and not at all at one that refines nothing.

`ncard_xStSys_le_of_stdTermStar_of_resources` is the assembly: the polynomial, at a standard
derivation respecting the stopping condition, with `sl` its only free quantity. Bounding `sl`
polynomially is what the thesis' remark leaves open, and what it says would do it.
-/

section Run

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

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

/-- **A run of phases cut into segments**, with the separators classified by the component they
drop — `sn` for the first, `sc` for the second, `sl` for the third — and `u` the refining phases,
the separators included. `P` and `Q` bound the fourth and the fifth components at the systems the
segments start from. The classification is exhaustive (`XTermRunS.snoc`): a phase keeps all three or
drops one of them, since none of the three ever rises. -/
inductive XTermRunS (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) (P Q : ℕ) :
    ℕ → ℕ → ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | /-- A run that is one segment. -/
    last {a b : ℕ} {Γ Λ : XSystem S α ι} (hseg : XTermSeg R Z i a b Γ Λ)
      (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q) : XTermRunS R Z i P Q 0 0 0 (a + b) Γ Λ
  | /-- A segment, a phase that drops the **first** component, and the rest of the run. -/
    consNarr {sn sc sl u a b : ℕ} {Γ Δ Θ Δ₀ Λ Ξ : XSystem S α ι}
      (hseg : XTermSeg R Z i a b Γ Δ) (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hdrop : xNarr R Λ i < xNarr R Δ i)
      (h : XTermRunS R Z i P Q sn sc sl u Λ Ξ) :
      XTermRunS R Z i P Q (sn + 1) sc sl (a + b + 1 + u) Γ Ξ
  | /-- One that drops the **second**. -/
    consC {sn sc sl u a b : ℕ} {Γ Δ Θ Δ₀ Λ Ξ : XSystem S α ι}
      (hseg : XTermSeg R Z i a b Γ Δ) (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hdrop : cCount Λ < cCount Δ)
      (h : XTermRunS R Z i P Q sn sc sl u Λ Ξ) :
      XTermRunS R Z i P Q sn (sc + 1) sl (a + b + 1 + u) Γ Ξ
  | /-- And one that drops the **third**. -/
    consL {sn sc sl u a b : ℕ} {Γ Δ Θ Δ₀ Λ Ξ : XSystem S α ι}
      (hseg : XTermSeg R Z i a b Γ Δ) (hP : xNmatch R Γ i ≤ P) (hQ : xNres Γ ≤ Q)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hdrop : xLevelSum R Λ < xLevelSum R Δ)
      (h : XTermRunS R Z i P Q sn sc sl u Λ Ξ) :
      XTermRunS R Z i P Q sn sc (sl + 1) (a + b + 1 + u) Γ Ξ

omit [Nonempty ι] in
/-- **The refining phases of such a run**: one segment's worth per segment, and one more per
separator. With `P` and `Q` read at the systems the segments start from, this is §4.6's hypothesis
(P) with every quantity but the separators accounted for. -/
theorem refining_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    u ≤ (sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard) + (sn + sc + sl) := by
  induction h with
  | @last a b Γ Λ hseg hP hQ =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (0 + 0 + 0 + 1) * (P + Q + P * (xStRules R).ncard)
        = P + Q + P * (xStRules R).ncard := by ring
    omega
  | @consNarr sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hdrop h ih =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (sn + 1 + sc + sl + 1) * (P + Q + P * (xStRules R).ncard)
        = (sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard)
          + (P + Q + P * (xStRules R).ncard) := by ring
    omega
  | @consC sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hdrop h ih =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (sn + (sc + 1) + sl + 1) * (P + Q + P * (xStRules R).ncard)
        = (sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard)
          + (P + Q + P * (xStRules R).ncard) := by ring
    omega
  | @consL sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := refining_le_of_termSeg i hR hseg
    have h2 : xNmatch R Γ i * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ hP
    have e : (sn + sc + (sl + 1) + 1) * (P + Q + P * (xStRules R).ncard)
        = (sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard)
          + (P + Q + P * (xStRules R).ncard) := by ring
    omega

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **The first kind of separator is paid for by the input**: the first component never rises, and
each of them drops it. -/
theorem narr_le_of_termRunS (i : ι) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    sn + xNarr R Λ i ≤ xNarr R Γ i := by
  induction h with
  | last hseg hP hQ =>
    have h1 := xNarr_eq_of_termSeg i hseg
    omega
  | consNarr hseg hP hQ hph hdrop h ih =>
    have h1 := xNarr_eq_of_termSeg i hseg
    omega
  | consC hseg hP hQ hph hnar hdrop h ih =>
    have h1 := xNarr_eq_of_termSeg i hseg
    omega
  | consL hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := xNarr_eq_of_termSeg i hseg
    omega

omit [Finite ι] [Nonempty ι] in
/-- **And so is the second**: the number of equality constraints never rises either. -/
theorem cCount_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    sc + cCount Λ ≤ cCount Γ := by
  induction h with
  | last hseg hP hQ =>
    have h1 := cCount_eq_of_termSeg i hseg
    omega
  | consNarr hseg hP hQ hph hdrop h ih =>
    have h1 := cCount_eq_of_termSeg i hseg
    have h2 := cCount_le_of_phaseAt i hR hph
    omega
  | consC hseg hP hQ hph hnar hdrop h ih =>
    have h1 := cCount_eq_of_termSeg i hseg
    omega
  | consL hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := cCount_eq_of_termSeg i hseg
    omega

omit [Nonempty ι] in
/-- **The frame grows by at most one per separator along a run.** Inside a segment it does not grow
at all, and a phase adds at most one rule. -/
theorem xKnowSize_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    xKnowSize Λ ≤ xKnowSize Γ + (sn + sc + sl) := by
  induction h with
  | last hseg hP hQ =>
    have := xKnowSize_le_of_termSeg i hR hseg
    omega
  | consNarr hseg hP hQ hph hdrop h ih =>
    have h1 := xKnowSize_le_of_termSeg i hR hseg
    have h2 := xKnowSize_le_succ_of_phaseAt (R := R) (Z := Z) i hph
    omega
  | consC hseg hP hQ hph hnar hdrop h ih =>
    have h1 := xKnowSize_le_of_termSeg i hR hseg
    have h2 := xKnowSize_le_succ_of_phaseAt (R := R) (Z := Z) i hph
    omega
  | consL hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := xKnowSize_le_of_termSeg i hR hseg
    have h2 := xKnowSize_le_succ_of_phaseAt (R := R) (Z := Z) i hph
    omega

omit [Nonempty ι] in
/-- **So the fourth component is bounded by the input and the separators**, and not by the current
size: `nmatch(Σ) ≤ (card(Φ₀) + s)·|ℛ|_st` at every system the run reaches. -/
theorem xNmatch_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    xNmatch R Λ i ≤ (xKnowSize Γ + (sn + sc + sl)) * (xStRules R).ncard :=
  le_trans (xNmatch_le_knowSize hR Λ i)
    (Nat.mul_le_mul_right _ (xKnowSize_le_of_termRunS i hR h))

omit [Nonempty ι] in
/-- **And the fifth is bounded by the input, the separators and `P`.** It rises by at most
`|ℛ|_st` at a separator (`xNres_le_add_of_phaseAt`) and by at most `P·|ℛ|_st` across a segment, the
phases of a segment that raise it being the ones that lower the fourth
(`nres_le_of_termSeg`). -/
theorem xNres_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    xNres Λ ≤ xNres Γ
      + ((sn + sc + sl + 1) * P + (sn + sc + sl)) * (xStRules R).ncard := by
  induction h with
  | @last a b Γ Λ hseg hP hQ =>
    have h1 := nres_le_of_termSeg i hR hseg
    have h2 : a * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ (by have := nmatch_le_of_termSeg i hR hseg; omega)
    have e : ((0 + 0 + 0 + 1) * P + (0 + 0 + 0)) * (xStRules R).ncard
        = P * (xStRules R).ncard := by ring
    omega
  | @consNarr sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hdrop h ih =>
    have h1 := nres_le_of_termSeg i hR hseg
    have h2 : a * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ (by have := nmatch_le_of_termSeg i hR hseg; omega)
    have h3 := xNres_le_add_of_phaseAt i hR hph
    have e : ((sn + 1 + sc + sl + 1) * P + (sn + 1 + sc + sl)) * (xStRules R).ncard
        = ((sn + sc + sl + 1) * P + (sn + sc + sl)) * (xStRules R).ncard
          + P * (xStRules R).ncard + (xStRules R).ncard := by ring
    omega
  | @consC sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hdrop h ih =>
    have h1 := nres_le_of_termSeg i hR hseg
    have h2 : a * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ (by have := nmatch_le_of_termSeg i hR hseg; omega)
    have h3 := xNres_le_add_of_phaseAt i hR hph
    have e : ((sn + (sc + 1) + sl + 1) * P + (sn + (sc + 1) + sl)) * (xStRules R).ncard
        = ((sn + sc + sl + 1) * P + (sn + sc + sl)) * (xStRules R).ncard
          + P * (xStRules R).ncard + (xStRules R).ncard := by ring
    omega
  | @consL sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := nres_le_of_termSeg i hR hseg
    have h2 : a * (xStRules R).ncard ≤ P * (xStRules R).ncard :=
      Nat.mul_le_mul_right _ (by have := nmatch_le_of_termSeg i hR hseg; omega)
    have h3 := xNres_le_add_of_phaseAt i hR hph
    have e : ((sn + sc + (sl + 1) + 1) * P + (sn + sc + (sl + 1))) * (xStRules R).ncard
        = ((sn + sc + sl + 1) * P + (sn + sc + sl)) * (xStRules R).ncard
          + P * (xStRules R).ncard + (xStRules R).ncard := by ring
    omega

/-- **And every phase extends such a run**, opening a new separator only where one of the first
three components drops: at a phase that keeps all three, `XTermSeg.cons` extends the current
segment, and otherwise the phase becomes a separator of the kind the dropped component names. None
of the three ever rises (`xNarr_le_of_phaseAt`, `cCount_le_of_phaseAt`, `xLevelSum_le_of_phaseAt`),
so the three cases are exhaustive. -/
theorem XTermRunS.snoc (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ} {Γ Δ : XSystem S α ι}
    (h : XTermRunS R Z i P Q sn sc sl u Γ Δ) :
    ∀ {Θ Δ₀ Λ : XSystem S α ι}, XTermPhaseAt R Z i Δ Θ Δ₀ Λ → xNmatch R Λ i ≤ P →
      xNres Λ ≤ Q → ∃ sn' sc' sl' u' : ℕ, XTermRunS R Z i P Q sn' sc' sl' u' Γ Λ ∧
        sn ≤ sn' ∧ sc ≤ sc' ∧ sl ≤ sl' ∧
        sn' + sc' + sl' ≤ sn + sc + sl + 1 ∧ u ≤ u' ∧ (XRefines Δ Θ → u < u') := by
  classical
  induction h with
  | @last a b Γ Δ hseg hP₀ hQ₀ =>
    intro Θ Δ₀ Λ hph hP hQ
    by_cases hn : xNarr R Λ i = xNarr R Δ i
    · by_cases hcc : cCount Λ = cCount Δ
      · by_cases hll : xLevelSum R Λ = xLevelSum R Δ
        · obtain ⟨a', b', hseg', ha, hb, hab, href⟩ := hseg.cons i hR hph hn hcc hll
          exact ⟨0, 0, 0, a' + b', .last hseg' hP₀ hQ₀, le_rfl, le_rfl, le_rfl, by omega,
            by omega, fun hc => href hc⟩
        · have := xLevelSum_le_of_phaseAt i hR hph hn
          exact ⟨0, 0, 0 + 1, a + b + 1 + 0,
            .consL hseg hP₀ hQ₀ hph hn hcc (by omega) (.last (.refl Λ) hP hQ),
            le_rfl, le_rfl, by omega, by omega, by omega, fun _ => by omega⟩
      · have := cCount_le_of_phaseAt i hR hph
        exact ⟨0, 0 + 1, 0, a + b + 1 + 0,
          .consC hseg hP₀ hQ₀ hph hn (by omega) (.last (.refl Λ) hP hQ),
          le_rfl, by omega, le_rfl, by omega, by omega, fun _ => by omega⟩
    · have := xNarr_le_of_phaseAt i hR hph
      exact ⟨0 + 1, 0, 0, a + b + 1 + 0,
        .consNarr hseg hP₀ hQ₀ hph (by omega) (.last (.refl Λ) hP hQ),
        by omega, le_rfl, le_rfl, by omega, by omega, fun _ => by omega⟩
  | @consNarr sn sc sl u a b Γ Δ₁ Θ₁ Δ₂ Λ₁ Ξ hseg hP₀ hQ₀ hph₁ hdrop h ih =>
    intro Θ Δ₀ Λ hph hP hQ
    obtain ⟨sn', sc', sl', u', hrun, h1, h2, h3, h4, hu, href⟩ := ih hph hP hQ
    exact ⟨sn' + 1, sc', sl', a + b + 1 + u', .consNarr hseg hP₀ hQ₀ hph₁ hdrop hrun,
      by omega, by omega, by omega, by omega, by omega, fun hc => by have := href hc; omega⟩
  | @consC sn sc sl u a b Γ Δ₁ Θ₁ Δ₂ Λ₁ Ξ hseg hP₀ hQ₀ hph₁ hnar hdrop h ih =>
    intro Θ Δ₀ Λ hph hP hQ
    obtain ⟨sn', sc', sl', u', hrun, h1, h2, h3, h4, hu, href⟩ := ih hph hP hQ
    exact ⟨sn', sc' + 1, sl', a + b + 1 + u', .consC hseg hP₀ hQ₀ hph₁ hnar hdrop hrun,
      by omega, by omega, by omega, by omega, by omega, fun hc => by have := href hc; omega⟩
  | @consL sn sc sl u a b Γ Δ₁ Θ₁ Δ₂ Λ₁ Ξ hseg hP₀ hQ₀ hph₁ hnar hc hdrop h ih =>
    intro Θ Δ₀ Λ hph hP hQ
    obtain ⟨sn', sc', sl', u', hrun, h1, h2, h3, h4, hu, href⟩ := ih hph hP hQ
    exact ⟨sn', sc', sl' + 1, a + b + 1 + u', .consL hseg hP₀ hQ₀ hph₁ hnar hc hdrop hrun,
      by omega, by omega, by omega, by omega, by omega, fun hcc => by have := href hcc; omega⟩

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **A segmented run is a counted one**, the separators classified by `XTermRunP`'s own
reading. -/
theorem XTermRunS.toRunP (i : ι) {P Q sn sc sl u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    ∃ n u' : ℕ, XTermRunP R Z i n u' Γ Λ ∧ u' ≤ u := by
  classical
  induction h with
  | last hseg hP hQ =>
    obtain ⟨n, u, hrun, hu⟩ := hseg.toRunP i
    exact ⟨n, u, hrun, hu⟩
  | @consNarr sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hdrop h ih =>
    obtain ⟨n₁, u₁, hrun₁, hu₁⟩ := hseg.toRunP i
    obtain ⟨n₂, u₂, hrun₂, hu₂⟩ := ih
    exact ⟨n₁ + 1 + n₂, u₁ + u₂, (hrun₁.narrowing hph hdrop).trans hrun₂, by omega⟩
  | @consC sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hdrop h ih =>
    obtain ⟨n₁, u₁, hrun₁, hu₁⟩ := hseg.toRunP i
    obtain ⟨n₂, u₂, hrun₂, hu₂⟩ := ih
    by_cases href : XRefines Δ Θ
    · exact ⟨n₁ + n₂, u₁ + 1 + u₂, (hrun₁.refining hph href).trans hrun₂, by omega⟩
    · exact ⟨n₁ + n₂, u₁ + u₂, (hrun₁.keep hph hnar href).trans hrun₂, by omega⟩
  | @consL sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hc hdrop h ih =>
    obtain ⟨n₁, u₁, hrun₁, hu₁⟩ := hseg.toRunP i
    obtain ⟨n₂, u₂, hrun₂, hu₂⟩ := ih
    by_cases href : XRefines Δ Θ
    · exact ⟨n₁ + n₂, u₁ + 1 + u₂, (hrun₁.refining hph href).trans hrun₂, by omega⟩
    · exact ⟨n₁ + n₂, u₁ + u₂, (hrun₁.keep hph hnar href).trans hrun₂, by omega⟩

/-- **The first-order dag along a segmented run**, with the refining phases replaced by what pays
for them. -/
theorem ncard_xStSys_le_of_termRunS (i : ι) (hR : R.Finite) {P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard) + (sn + sc + sl)))
        * (xStRules R).ncard := by
  obtain ⟨n, u', hrun, hu⟩ := h.toRunP i
  have h1 := ncard_xStSys_le_of_termRunP_narr i hR hrun
  have h2 := refining_le_of_termRunS i hR h
  have h3 : (xNarr R Γ i + u') * (xStRules R).ncard
      ≤ (xNarr R Γ i + ((sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard) + (sn + sc + sl)))
        * (xStRules R).ncard := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **And a standard derivation respecting the stopping condition is a segmented run**, as soon as
its fourth and fifth components stay under `P` and `Q`. Every phase extends the decomposition
(`XTermRunS.snoc`), opening a new segment only where one of the first three components drops. -/
theorem exists_termRunS_of_stdTermStar (i : ι) (hR : R.Finite) {P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hPQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ →
      xNmatch R Ξ i ≤ P ∧ xNres Ξ ≤ Q) :
    ∃ sn sc sl u : ℕ, XTermRunS R Z i P Q sn sc sl u Γ Λ := by
  induction h with
  | refl => exact ⟨0, 0, 0, 0 + 0, .last (.refl Γ) (hPQ Γ (.refl Γ)).1 (hPQ Γ (.refl Γ)).2⟩
  | @tail Δ Λ h hph ih =>
    obtain ⟨sn, sc, sl, u, hrun⟩ := ih
    obtain ⟨Θ, Δ₀, hat⟩ := exists_phaseAt_of_stdTermPhase (hok.stdTermStar h) hph
    obtain ⟨sn', sc', sl', u', hrun', -, -, -, -, -, -⟩ :=
      hrun.snoc i hR hat (hPQ Λ (h.tail hph)).1 (hPQ Λ (h.tail hph)).2
    exact ⟨sn', sc', sl', u', hrun'⟩

/-- **§4.6's hypothesis (P), with the `ℓ`-separators as its only input.** Along a standard
derivation respecting the stopping condition, from a system the invariants hold of and whose fourth
and fifth components stay under `P` and `Q`,
`|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (s+1)·(P + Q + P·|ℛ|_st) + s)·|ℛ|_st` with `s = sn + sc + sl` the
separators, and the first two kinds are paid for by the input: `sn ≤ narr(Σ₀)`
(`narr_le_of_termRunS`) and `sc ≤ c(Σ₀)` (`cCount_le_of_termRunS`). `P` and `Q` come back to the
same data (`xNmatch_le_of_termRunS`, `xNres_le_of_termRunS`), so the one quantity left to bound in
terms of `Σ₀` is `sl`, the phases that drop the third component — which is where the thesis' remark
leaves the question. -/
theorem exists_termRunS_ncard_le_of_stdTermStar (i : ι) (hR : R.Finite) {P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hPQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ →
      xNmatch R Ξ i ≤ P ∧ xNres Ξ ≤ Q) :
    ∃ sn sc sl u : ℕ, XTermRunS R Z i P Q sn sc sl u Γ Λ ∧
      sn + xNarr R Λ i ≤ xNarr R Γ i ∧ sc + cCount Λ ≤ cCount Γ ∧
      (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
        + (xNarr R Γ i + ((sn + sc + sl + 1) * (P + Q + P * (xStRules R).ncard) + (sn + sc + sl)))
          * (xStRules R).ncard := by
  obtain ⟨sn, sc, sl, u, hrun⟩ := exists_termRunS_of_stdTermStar i hR hok h hPQ
  exact ⟨sn, sc, sl, u, hrun, narr_le_of_termRunS i hrun, cCount_le_of_termRunS i hR hrun,
    ncard_xStSys_le_of_termRunS i hR hrun⟩

/-- **§4.6's hypothesis (P), with the `ℓ`-separators as its only input.** Along a standard
derivation respecting the stopping condition, from a system the invariants hold of, and given a
bound `F` on the number of environment rules and `Q` on the first-order variables at the systems it
passes through,
`|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(F·|ℛ|_st + Q + F·|ℛ|²_st) + σ)·|ℛ|_st`
with `σ = narr(Σ₀) + c(Σ₀) + sl` — every quantity read at the input except `sl`, the number of
phases that drop the third component of §4.5's measure.

The two hypotheses come back to the same data rather than to the current size, which is the point:
`F` by `xKnowSize_le_of_termRunS` (the frame grows by at most one per separator, since inside a
segment the rule a `Context-1` phase adds is discarded again) and `Q` by `xNres_le_of_termRunS`.
The fourth component needs no hypothesis at all — `xNmatch_le_knowSize` reads it off `F`.

So the polynomial is exhibited and every link is proved; the one input left is `sl`, and the thesis'
remark says what would bound it: the pieces of a refinement pattern stay deducible by recipes `⪯ M`
for every rule mentioning them, so they are never secrets, so the levels that can drop are those of
the nodes of `Σ₀` and of the `narr(Σ₀)` narrowings. -/
theorem ncard_xStSys_le_of_stdTermStar_of_resources (i : ι) (hR : R.Finite) {F Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hF : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ → xKnowSize Ξ ≤ F)
    (hQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ → xNres Ξ ≤ Q) :
    ∃ sl : ℕ, (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i
          + ((xNarr R Γ i + cCount Γ + sl + 1)
              * (F * (xStRules R).ncard + Q
                  + F * (xStRules R).ncard * (xStRules R).ncard)
            + (xNarr R Γ i + cCount Γ + sl))) * (xStRules R).ncard := by
  obtain ⟨sn, sc, sl, u, hrun⟩ := exists_termRunS_of_stdTermStar
    (P := F * (xStRules R).ncard) (Q := Q) i hR hok h
    (fun Ξ hΞ => ⟨le_trans (xNmatch_le_knowSize hR Ξ i)
      (Nat.mul_le_mul_right _ (hF Ξ hΞ)), hQ Ξ hΞ⟩)
  refine ⟨sl, le_trans (ncard_xStSys_le_of_termRunS i hR hrun) ?_⟩
  have h1 := narr_le_of_termRunS i hrun
  have h2 := cCount_le_of_termRunS i hR hrun
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _)) _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

/-! ## The `ℓ`-separators, counted against the third component itself

What the bound above still reads at the run rather than at the input is `sl`, the phases that drop
`ℓ`. The right way to count them is the obvious one — a quantity that drops by at least one each
time is spent — and the only reason it is not immediate is that `ℓ` can **rise**: at a phase that
drops the first or the second component the thesis itself allows `Secr` to grow
(procedure.tex:7291–7293), and the level re-read afterwards is bounded only by the dag of the system
one is in, which is what (P) is about.

But the rises are confined: inside a segment the third component does not move at all (it is part of
a segment's definition, `xLevelSum_eq_of_termSeg`), so `ℓ` can only rise at a **separator**, and
there are at most `narr(Σ₀) + c(Σ₀)` of those that are not themselves `ℓ`-drops. So a bound `B` on
the rise at one phase gives

```
sl ≤ ℓ(Σ₀) + (narr(Σ₀) + c(Σ₀))·B
```

and, `ℓ(Σ₀)` being at most `card(Secr(Σ₀))·(k₀+1) ≤ |Σ₀|¹_st·(nPars(Σ₀)+1)`, the last input of (P)
is read at the input too. `B` is what the definition of `Secr` has to deliver: the secrets a single
phase can add, which are the nodes it creates — the reduct of a narrowing and the pieces of a
refinement pattern — so that a clause of `Secr` excluding the interior of `σ`'s records leaves only
the narrowing's own reduct, `|ℛ|_st` nodes worth `k₀+1` levels each.
-/

omit [Nonempty ι] in
/-- **The phases that drop `ℓ` are paid for by `ℓ` itself**, given a bound `B` on what one phase can
add to it: the third component does not move inside a segment, each `ℓ`-separator spends one unit of
it, and each of the other separators adds at most `B`. -/
theorem levelDrops_le_of_termRunS (i : ι) (hR : R.Finite) {B P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι}
    (hrise : ∀ {Δ Θ Δ₀ Λ' : XSystem S α ι}, XTermPhaseAt R Z i Δ Θ Δ₀ Λ' →
      xLevelSum R Λ' ≤ xLevelSum R Δ + B)
    (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    sl + xLevelSum R Λ ≤ xLevelSum R Γ + sn * B := by
  induction h with
  | last hseg hP hQ =>
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have e : 0 * B = 0 := Nat.zero_mul B
    omega
  | @consNarr sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hdrop h ih =>
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have h2 := hrise hph
    have e : (sn + 1) * B = sn * B + B := by ring
    omega
  | @consC sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hdrop h ih =>
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have h2 := xLevelSum_le_of_phaseAt i hR hph hnar
    omega
  | @consL sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hc hdrop h ih =>
    have h1 := xLevelSum_eq_of_termSeg i hseg
    omega

/-- **The same bound for an arbitrary per-phase rise.** Given any bound `B` on what one phase adds
to the third component, and bounds `F` and `Q` on the frame and the unresolved variables along the
derivation, every input is read at `Σ₀`: with `σ = narr(Σ₀) + c(Σ₀) + ℓ(Σ₀) + narr(Σ₀)·B`,

```
|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(F·|ℛ|_st + Q + F·|ℛ|²_st) + σ)·|ℛ|_st
```

This is the shape of the argument; `ncard_xStSys_le_closed_of_stdTermStar` is the same bound with
`B`, `F` and `Q` discharged, which is (P) itself. -/
theorem ncard_xStSys_le_of_stdTermStar_of_rise (i : ι) (hR : R.Finite) {B F Q σ : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hrise : ∀ {Δ Θ Δ₀ Λ' : XSystem S α ι}, XTermPhaseAt R Z i Δ Θ Δ₀ Λ' →
      xLevelSum R Λ' ≤ xLevelSum R Δ + B)
    (hF : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ → xKnowSize Ξ ≤ F)
    (hQ : ∀ Ξ : XSystem S α ι, XStdTermStar R Z i Γ Ξ → xNres Ξ ≤ Q)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i
          + ((σ + 1) * (F * (xStRules R).ncard + Q
                + F * (xStRules R).ncard * (xStRules R).ncard)
            + σ)) * (xStRules R).ncard := by
  obtain ⟨sn, sc, sl, u, hrun⟩ := exists_termRunS_of_stdTermStar
    (P := F * (xStRules R).ncard) (Q := Q) i hR hok h
    (fun Ξ hΞ => ⟨le_trans (xNmatch_le_knowSize hR Ξ i)
      (Nat.mul_le_mul_right _ (hF Ξ hΞ)), hQ Ξ hΞ⟩)
  refine le_trans (ncard_xStSys_le_of_termRunS i hR hrun) ?_
  have h1 := narr_le_of_termRunS i hrun
  have h2 := cCount_le_of_termRunS i hR hrun
  have h3 := levelDrops_le_of_termRunS (B := B) i hR hrise hrun
  have h4 : sn * B ≤ xNarr R Γ i * B := Nat.mul_le_mul_right _ (by omega)
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _)) _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

omit [Subsingleton ι] [Finite ι] [Nonempty ι] in
/-- **Nor along a whole run**, so the `k₀` the per-phase bound is read at is `nPars(Σ₀)`. -/
theorem nPars_eq_of_termRunS (i : ι) {P Q sn sc sl u : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) : nPars Λ = nPars Γ := by
  induction h with
  | last hseg hP hQ => exact nPars_eq_of_termSeg i hseg
  | consNarr hseg hP hQ hph hdrop h ih =>
    rw [ih, nPars_eq_of_phaseAt hph, nPars_eq_of_termSeg i hseg]
  | consC hseg hP hQ hph hnar hdrop h ih =>
    rw [ih, nPars_eq_of_phaseAt hph, nPars_eq_of_termSeg i hseg]
  | consL hseg hP hQ hph hnar hc hdrop h ih =>
    rw [ih, nPars_eq_of_phaseAt hph, nPars_eq_of_termSeg i hseg]

omit [Nonempty ι] in
/-- **The same count with the rise proved**: `xLevelSum_le_add_of_phaseAt` bounds what one phase
adds by `(|ℛ|_st + 2·narr(Σ))·(k₀+1)`, and along a run neither `narr` nor `k₀` rises, so one bound
`B` serves for every phase of it. -/
theorem levelDrops_le_of_termRunS_le (i : ι) (hR : R.Finite) {B P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ) :
    ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B →
      sl + xLevelSum R Λ ≤ xLevelSum R Γ + sn * B := by
  induction h with
  | last hseg hP hQ =>
    intro hB
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have e : 0 * B = 0 := Nat.zero_mul B
    omega
  | @consNarr sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hdrop h ih =>
    intro hB
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have hn := xNarr_eq_of_termSeg i hseg
    have hp := nPars_eq_of_termSeg i hseg
    have h2 := xLevelSum_le_add_of_phaseAt i hR hph
    rw [hn, hp] at h2
    have hpΛ : nPars Λ = nPars Γ := by rw [nPars_eq_of_phaseAt hph, hp]
    have hB' : ((xStRules R).ncard + 2 * xNarr R Λ i) * (nPars Λ + 1) ≤ B := by
      rw [hpΛ]
      exact le_trans (Nat.mul_le_mul_right _ (by omega)) hB
    have e : (sn + 1) * B = sn * B + B := by ring
    have := ih hB'
    omega
  | @consC sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hdrop h ih =>
    intro hB
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have hn := xNarr_eq_of_termSeg i hseg
    have hp := nPars_eq_of_termSeg i hseg
    have h2 := xLevelSum_le_of_phaseAt i hR hph hnar
    have hpΛ : nPars Λ = nPars Γ := by rw [nPars_eq_of_phaseAt hph, hp]
    have hB' : ((xStRules R).ncard + 2 * xNarr R Λ i) * (nPars Λ + 1) ≤ B := by
      rw [hpΛ, hnar, hn]
      exact hB
    have := ih hB'
    omega
  | @consL sn sc sl u a b Γ Δ Θ Δ₀ Λ Ξ hseg hP hQ hph hnar hc' hdrop h ih =>
    intro hB
    have h1 := xLevelSum_eq_of_termSeg i hseg
    have hn := xNarr_eq_of_termSeg i hseg
    have hp := nPars_eq_of_termSeg i hseg
    have hpΛ : nPars Λ = nPars Γ := by rw [nPars_eq_of_phaseAt hph, hp]
    have hB' : ((xStRules R).ncard + 2 * xNarr R Λ i) * (nPars Λ + 1) ≤ B := by
      rw [hpΛ, hnar, hn]
      exact hB
    have := ih hB'
    omega

omit [Nonempty ι] in
/-- **The separators of a run are read at the input**: the first two kinds by `narr(Σ₀)` and
`c(Σ₀)`, the third by `ℓ(Σ₀)` and the rises the narrowings pay for. -/
theorem separators_le_of_termRunS_closed (i : ι) (hR : R.Finite) {B σ P Q sn sc sl u : ℕ}
    {Γ Λ : XSystem S α ι} (h : XTermRunS R Z i P Q sn sc sl u Γ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ) :
    sn + sc + sl ≤ σ := by
  have h1 := narr_le_of_termRunS i h
  have h2 := cCount_le_of_termRunS i hR h
  have h3 := levelDrops_le_of_termRunS_le (B := B) i hR h hB
  have h4 : sn * B ≤ xNarr R Γ i * B := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **And then `P` and `Q` are read at the input too**, by a bootstrap along the derivation: the run
to the previous system bounds the frame by `card(Φ₀) + σ` and the unresolved variables by
`nres(Σ₀) + ((σ+1)P + σ)·|ℛ|_st`, and one phase more adds at most one rule and `|ℛ|_st` variables
(`xKnowSize_le_succ_of_phaseAt`, `xNres_le_add_of_phaseAt`) — which is why the two bounds carry that
slack. So no hypothesis about the systems the derivation passes through is needed any more: the
counted run exists outright. -/
theorem exists_termRunS_of_stdTermStar_closed (i : ι) (hR : R.Finite) {B σ P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q) :
    ∃ sn sc sl u : ℕ, XTermRunS R Z i P Q sn sc sl u Γ Λ := by
  induction h with
  | refl =>
    refine ⟨0, 0, 0, 0 + 0, .last (.refl Γ) ?_ ?_⟩
    · refine le_trans (xNmatch_le_knowSize hR Γ i) (le_trans (Nat.mul_le_mul_right _ ?_) hPb)
      omega
    · have h0 : 0 ≤ ((σ + 1) * P + σ) * (xStRules R).ncard := Nat.zero_le _
      omega
  | @tail Δ Λ h hph ih =>
    obtain ⟨sn, sc, sl, u, hrun⟩ := ih
    obtain ⟨Θ, Δ₀, hat⟩ := exists_phaseAt_of_stdTermPhase (hok.stdTermStar h) hph
    have hs := separators_le_of_termRunS_closed i hR hrun hB hσ
    have hPΛ : xNmatch R Λ i ≤ P := by
      refine le_trans (xNmatch_le_knowSize hR Λ i) (le_trans (Nat.mul_le_mul_right _ ?_) hPb)
      have hk := xKnowSize_le_of_termRunS i hR hrun
      have hk2 := xKnowSize_le_succ_of_phaseAt (R := R) (Z := Z) i hat
      omega
    have hQΛ : xNres Λ ≤ Q := by
      have hn := xNres_le_of_termRunS i hR hrun
      have hn2 := xNres_le_add_of_phaseAt i hR hat
      have hmono : ((sn + sc + sl + 1) * P + (sn + sc + sl)) * (xStRules R).ncard
          ≤ ((σ + 1) * P + σ) * (xStRules R).ncard := by
        refine Nat.mul_le_mul_right _ ?_
        have : (sn + sc + sl + 1) * P ≤ (σ + 1) * P := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    obtain ⟨sn', sc', sl', u', hrun', -, -, -, -, -, -⟩ := hrun.snoc i hR hat hPΛ hQΛ
    exact ⟨sn', sc', sl', u', hrun'⟩

/-- **§4.6's hypothesis (P).** Along a standard derivation respecting the stopping condition, from a
system the invariants hold of, and with **no hypothesis left**,
```
|Σ|¹_st ≤ |Σ₀|¹_st + (narr(Σ₀) + (σ+1)·(P + Q + P·|ℛ|_st) + σ)·|ℛ|_st
```
with `σ = narr(Σ₀) + c(Σ₀) + ℓ(Σ₀) + narr(Σ₀)·B`, `B = (|ℛ|_st + 2·narr(Σ₀))·(k₀+1)`,
`P = (card(Φ₀)+σ+1)·|ℛ|_st` and `Q = nres(Σ₀) + ((σ+1)P+σ)·|ℛ|_st + |ℛ|_st` — every one of them
read at `Σ₀` and `ℛ`. The chain is: the third component never rises except at a `Narrowing`, and
there it rises by at most `B` (`xLevelSum_le_add_of_phaseAt`); so the phases that drop it are at
most `ℓ(Σ₀) + narr(Σ₀)·B` (`levelDrops_le_of_termRunS_le`), which bounds the separators
(`separators_le_of_termRunS_closed`), which bounds the frame and the unresolved variables by a
bootstrap along the derivation (`exists_termRunS_of_stdTermStar_closed`), which bounds the refining
phases, which bounds the dag (`ncard_xStSys_le_of_termRunS`). -/
theorem ncard_xStSys_le_closed_of_stdTermStar (i : ι) (hR : R.Finite) {B σ P Q : ℕ}
    {Γ Λ : XSystem S α ι} (hok : XSysOk Γ) (h : XStdTermStar R Z i Γ Λ)
    (hB : ((xStRules R).ncard + 2 * xNarr R Γ i) * (nPars Γ + 1) ≤ B)
    (hσ : xNarr R Γ i + cCount Γ + xLevelSum R Γ + xNarr R Γ i * B ≤ σ)
    (hPb : (xKnowSize Γ + σ + 1) * (xStRules R).ncard ≤ P)
    (hQb : xNres Γ + ((σ + 1) * P + σ) * (xStRules R).ncard + (xStRules R).ncard ≤ Q) :
    (xStSys Λ i).ncard ≤ (xStSys Γ i).ncard
      + (xNarr R Γ i + ((σ + 1) * (P + Q + P * (xStRules R).ncard) + σ))
        * (xStRules R).ncard := by
  obtain ⟨sn, sc, sl, u, hrun⟩ :=
    exists_termRunS_of_stdTermStar_closed i hR hok h hB hσ hPb hQb
  have hs := separators_le_of_termRunS_closed i hR hrun hB hσ
  refine le_trans (ncard_xStSys_le_of_termRunS i hR hrun) ?_
  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left ?_ _)) _
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)

end Run

end Procedure
