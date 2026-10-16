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

end Dichotomy

/-! ## Inside one segment: the refining phases counted against the fourth component

The dichotomy turns into a count as soon as a run stays inside one **segment** — the first three
components standing still at every phase of it. The fourth component then never rises
(`xNmatch_le_of_phaseAt`) and every refining phase drops it or drops the fifth, so the refining
phases are at most `nmatch(Σ₀)` plus the phases that drop the fifth
(`refining_le_of_termSeg`). What is left of §4.6's (P), after this, is the fifth component's drops
and the segments themselves: `narr` and `c` never rise at all, so a derivation has at most
`narr(Σ₀)` and `c(Σ₀)` of those two boundaries, and the remaining boundary is a drop of `ℓ` — which
is where the thesis' remark leaves the question, a kept `Context-1` rule being what forces one.
-/

section Segment

variable [Kinds S] [DecidableEq (Sigma α)] [Subsingleton ι] [Finite ι] [Nonempty ι]
  {R : Rules S α} {Z : (q : Sigma (Hole S α)) → α q.1}

/-- **A run of phases inside one segment**, with two counts: `u` bounds the refining phases and `b`
counts those that drop the **fifth** component. The three constructors are the dichotomy's three
cases — a phase that refines nothing, one that drops the fourth component, and one that drops the
fifth — and `XTermSeg.cons` is the fact that they are exhaustive. -/
inductive XTermSeg (R : Rules S α) (Z : (q : Sigma (Hole S α)) → α q.1) (i : ι) :
    ℕ → ℕ → XSystem S α ι → XSystem S α ι → Prop
  | /-- The empty run. -/
    refl (Γ : XSystem S α ι) : XTermSeg R Z i 0 0 Γ Γ
  | /-- A phase that refines no variable of its source. -/
    keep {u b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i u b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (href : ¬ XRefines Δ Θ) : XTermSeg R Z i u b Γ Λ
  | /-- One that consumes a match the fourth component counts. -/
    nmatch {u b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i u b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (hlt : xNmatch R Λ i < xNmatch R Δ i) : XTermSeg R Z i (u + 1) b Γ Λ
  | /-- And one that drops the fifth, which no match pays for. -/
    nres {u b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι} (h : XTermSeg R Z i u b Γ Δ)
      (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ) (hnar : xNarr R Λ i = xNarr R Δ i)
      (hc : cCount Λ = cCount Δ) (hl : xLevelSum R Λ = xLevelSum R Δ)
      (hlt : xNres Λ < xNres Δ) : XTermSeg R Z i (u + 1) (b + 1) Γ Λ

omit [Nonempty ι] in
/-- **The fourth component pays for the run**, one unit per counted phase that is not one of the
`b` drops of the fifth. -/
theorem nmatch_le_of_termSeg (i : ι) (hR : R.Finite) {u b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i u b Γ Λ) : u + xNmatch R Λ i ≤ xNmatch R Γ i + b := by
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
/-- **So inside a segment the refining phases are at most `nmatch(Σ₀) + b`.** -/
theorem refining_le_of_termSeg (i : ι) (hR : R.Finite) {u b : ℕ} {Γ Λ : XSystem S α ι}
    (h : XTermSeg R Z i u b Γ Λ) : u ≤ xNmatch R Γ i + b := by
  have := nmatch_le_of_termSeg i hR h
  omega

/-- **And every phase inside the segment extends such a run**, which is the dichotomy read as a
classification: a refining phase increments the first count, by dropping the fourth component or
the fifth, and a phase that refines nothing leaves both counts alone. -/
theorem XTermSeg.cons (i : ι) (hR : R.Finite) {u b : ℕ} {Γ Δ Θ Δ₀ Λ : XSystem S α ι}
    (h : XTermSeg R Z i u b Γ Δ) (hph : XTermPhaseAt R Z i Δ Θ Δ₀ Λ)
    (hnar : xNarr R Λ i = xNarr R Δ i) (hc : cCount Λ = cCount Δ)
    (hl : xLevelSum R Λ = xLevelSum R Δ) :
    ∃ u' b' : ℕ, XTermSeg R Z i u' b' Γ Λ ∧ u ≤ u' ∧ b ≤ b' ∧ b' ≤ b + 1 ∧
      (XRefines Δ Θ → u < u') := by
  classical
  by_cases href : XRefines Δ Θ
  · rcases xNmatch_lt_or_xNres_lt_of_phaseAt i hR hph hnar hc hl href with hlt | hlt
    · exact ⟨u + 1, b, h.nmatch hph hnar hc hl hlt, by omega, le_rfl, by omega, fun _ => by omega⟩
    · exact ⟨u + 1, b + 1, h.nres hph hnar hc hl hlt, by omega, by omega, le_rfl,
        fun _ => by omega⟩
  · exact ⟨u, b, h.keep hph hnar hc hl href, le_rfl, le_rfl, by omega, fun hcc => absurd hcc href⟩

end Segment

end Procedure
