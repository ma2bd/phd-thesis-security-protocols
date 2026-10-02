import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Prod.Lex
import Preliminaires.SubtermConvergent
import Procedure.TotStrat

/-!
# §4.4's semantic termination measure

Proposition 4.30 (completeness of standard derivations) is proved against a well-founded measure on
the pairs `(λ, Σ)` with `θ, λ ⊨ Σ`. The thesis' measure has four components, controlling in turn

* the reductions still possible in the first-order terms of `Σ` (`tMulti`),
* the environment rules that are not totally stratified (`sCount`),
* the equations `Relate` still has to add (§4.4's `r`, in the next file),
* and the equality constraints of `𝒞` (`cCount`),

compared lexicographically from left to right. This file builds the first, the second and the
fourth, with the order theory the first one needs.

## The order on the terms

The thesis compares first-order terms by `→*_R ⪰_st`: `t` is above `t'` when some reduct of `t` has
`t'` as a subterm. It is a preorder because a reduction may be pushed below a subterm
(`⪰_st →_R ⊆ →_R ⪰_st`), and the strict part `(>_st) ∪ (→⁺_R ⪰_st)` is well founded. Rather than
Dershowitz's general lemma, the proof here reads a pair off each term — the number of reducible
positions of §2.7's `μ`, then the size — which decreases lexicographically: a reduction step
decreases `μ` (Proposition 2.8's measure) and taking a subterm does not increase it, while a proper
subterm is smaller. The multiset extension is then well founded by the same transport, over
mathlib's Dershowitz–Manna ordering on `Multiset (ℕ ×ₗ ℕ)`.
-/

namespace Procedure

open Preliminaires Specification

/-- A first-order term with its sort, which is what the measure's first component collects. -/
abbrev STerm (S : Signature) (α : S.Srt → Type) : Type := (τ : S.Srt) × Term S α τ

section Below

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-- **The thesis' `→*_R ⪰_st`**, read from below: `q` is a subterm of a reduct of `p`. -/
def Below (R : Rules S α) (q p : STerm S α) : Prop :=
  ∃ u : Term S α p.1, Relation.ReflTransGen (Step R) p.2 u ∧ q ∈ u.subterms

/-- **And its strict part**: either a proper subterm, or a subterm of a proper reduct. -/
def BelowLt (R : Rules S α) (q p : STerm S α) : Prop :=
  (∃ u : Term S α p.1, Relation.TransGen (Step R) p.2 u ∧ q ∈ u.subterms) ∨
    IsProperSubterm q.2 p.2

theorem Below.refl (p : STerm S α) : Below R p p :=
  ⟨p.2, Relation.ReflTransGen.refl, Term.self_mem_subterms p.2⟩

theorem below_of_belowLt {q p : STerm S α} (h : BelowLt R q p) : Below R q p := by
  rcases h with ⟨u, hred, hq⟩ | hsub
  · exact ⟨u, hred.to_reflTransGen, hq⟩
  · exact ⟨p.2, Relation.ReflTransGen.refl, mem_subterms_of_isProperSubterm hsub⟩

/-- A subterm of a term, as a member of `st(t)`. -/
theorem mem_subterms_of_subOrSelf {τ τ' : S.Srt} {a : Term S α τ} {b : Term S α τ'}
    (h : SubOrSelf a b) : (⟨τ, a⟩ : STerm S α) ∈ b.subterms := by
  cases h with
  | refl _ => exact Term.self_mem_subterms _
  | proper hp => exact mem_subterms_of_isProperSubterm hp

/-- **A rewrite inside a subterm is a rewrite of the term**, and the reduct keeps the new subterm:
the thesis' `⪰_st →_R ⊆ →_R ⪰_st`, which is what makes `→*_R ⪰_st` transitive. -/
theorem exists_step_of_isProperSubterm {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (hsub : IsProperSubterm u s) : ∀ {u' : Term S α τ}, Step R u u' →
      ∃ s' : Term S α τ', Step R s s' ∧ IsProperSubterm u' s' := by
  induction hsub with
  | @direct υ f hf ts i =>
    intro u' h
    refine ⟨.app f hf (Function.update ts i u'), by simpa using Step.congr_update hf ts i h, ?_⟩
    have hd := IsProperSubterm.direct hf (Function.update ts i u') i
    rwa [Function.update_self] at hd
  | @nested υ f hf ts i υ' a hi ih =>
    intro u' h
    obtain ⟨v, hstep, hv⟩ := ih h
    refine ⟨.app f hf (Function.update ts i v), by simpa using Step.congr_update hf ts i hstep,
      hv.trans ?_⟩
    have hd := IsProperSubterm.direct hf (Function.update ts i v) i
    rwa [Function.update_self] at hd

theorem exists_step_of_subOrSelf {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (hsub : SubOrSelf u s) {u' : Term S α τ} (h : Step R u u') :
    ∃ s' : Term S α τ', Step R s s' ∧ SubOrSelf u' s' := by
  cases hsub with
  | refl _ => exact ⟨u', h, SubOrSelf.refl _⟩
  | proper hp =>
    obtain ⟨s', hstep, hs⟩ := exists_step_of_isProperSubterm hp h
    exact ⟨s', hstep, SubOrSelf.proper hs⟩

/-- **And so is a run of rewrites**, of any length … -/
theorem exists_reflTransGen_of_subOrSelf {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (hsub : SubOrSelf u s) {u' : Term S α τ} (h : Relation.ReflTransGen (Step R) u u') :
    ∃ s' : Term S α τ', Relation.ReflTransGen (Step R) s s' ∧ SubOrSelf u' s' := by
  induction h with
  | refl => exact ⟨s, Relation.ReflTransGen.refl, hsub⟩
  | @tail b c _ hstep ih =>
    obtain ⟨s', hred, hb⟩ := ih
    obtain ⟨s'', hstep', hc⟩ := exists_step_of_subOrSelf hb hstep
    exact ⟨s'', hred.tail hstep', hc⟩

/-- … a non-empty one included, which is what the strict part needs. -/
theorem exists_transGen_of_subOrSelf {τ τ' : S.Srt} {u : Term S α τ} {s : Term S α τ'}
    (hsub : SubOrSelf u s) {u' : Term S α τ} (h : Relation.TransGen (Step R) u u') :
    ∃ s' : Term S α τ', Relation.TransGen (Step R) s s' ∧ SubOrSelf u' s' := by
  induction h with
  | single hstep =>
    obtain ⟨s', hstep', hs⟩ := exists_step_of_subOrSelf hsub hstep
    exact ⟨s', Relation.TransGen.single hstep', hs⟩
  | @tail b c _ hstep ih =>
    obtain ⟨s', hred, hb⟩ := ih
    obtain ⟨s'', hstep', hc⟩ := exists_step_of_subOrSelf hb hstep
    exact ⟨s'', hred.tail hstep', hc⟩

/-- **The thesis' relation is a preorder**, which is the point of the lemmas above. -/
theorem Below.trans {r q p : STerm S α} (hrq : Below R r q) (hqp : Below R q p) :
    Below R r p := by
  obtain ⟨u, hpu, hqu⟩ := hqp
  obtain ⟨v, hqv, hrv⟩ := hrq
  obtain ⟨u', huu', hvu'⟩ :=
    exists_reflTransGen_of_subOrSelf (subOrSelf_of_mem_subterms hqu) hqv
  exact ⟨u', hpu.trans huu', Term.subterms_subset (mem_subterms_of_subOrSelf hvu') hrv⟩

/-- **A strict step down after any step down is strict.** -/
theorem BelowLt.trans_below {r q p : STerm S α} (hrq : Below R r q) (hqp : BelowLt R q p) :
    BelowLt R r p := by
  obtain ⟨v, hqv, hrv⟩ := hrq
  rcases hqp with ⟨u, hpu, hqu⟩ | hst
  · -- `q` is below a proper reduct of `p`: the reduction survives
    obtain ⟨u', huu', hvu'⟩ :=
      exists_reflTransGen_of_subOrSelf (subOrSelf_of_mem_subterms hqu) hqv
    exact Or.inl ⟨u', hpu.trans_left huu',
      Term.subterms_subset (mem_subterms_of_subOrSelf hvu') hrv⟩
  · -- `q` is a proper subterm of `p`: either nothing reduces, or the reduction survives
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hqv with rfl | hpos
    · exact Or.inr (IsProperSubterm.of_subOrSelf (subOrSelf_of_mem_subterms hrv) hst)
    · obtain ⟨p', hpp', hvp'⟩ := exists_transGen_of_subOrSelf (SubOrSelf.proper hst) hpos
      exact Or.inl ⟨p', hpp', Term.subterms_subset (mem_subterms_of_subOrSelf hvp') hrv⟩

/-- The pair the well-foundedness proof reads off a term: the number of reducible positions, then
the size. -/
noncomputable def muSize (R : Rules S α) (p : STerm S α) : ℕ ×ₗ ℕ :=
  toLex (mu R p.2, p.2.size)

/-- A subterm has no more reducible positions than the term. -/
theorem mu_le_of_mem_subterms {τ : S.Srt} {t : Term S α τ} {q : STerm S α}
    (hq : q ∈ t.subterms) : mu R q.2 ≤ mu R t := by
  cases subOrSelf_of_mem_subterms hq with
  | refl _ => exact le_rfl
  | proper hp => exact mu_le_of_isProperSubterm hp

/-- **A strict step down decreases the pair.** -/
theorem muSize_lt_of_belowLt (hsub : SubtermProperty R) {q p : STerm S α} (h : BelowLt R q p) :
    muSize R q < muSize R p := by
  have hmu : ∀ {υ : S.Srt} {a b : Term S α υ}, Relation.TransGen (Step R) a b →
      mu R b < mu R a := by
    intro υ a b hred
    induction hred with
    | single hstep => exact mu_lt_of_step hsub hstep
    | tail _ hstep ih => exact lt_trans (mu_lt_of_step hsub hstep) ih
  rcases h with ⟨u, hred, hq⟩ | hst
  · -- a proper reduction: the first component already decreases
    refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
    exact lt_of_le_of_lt (mu_le_of_mem_subterms hq) (hmu hred)
  · -- a proper subterm: no more reducible positions, and strictly smaller
    refine Prod.Lex.toLex_lt_toLex.mpr ?_
    rcases lt_or_eq_of_le (mu_le_of_isProperSubterm (R := R) hst) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, Term.size_lt_of_isProperSubterm hst⟩

/-- **A strict reduction changes the term**: the pair drops, so the two cannot be equal. This is
what turns a reduction "in some steps" into the strict inequality the multiset order asks for. -/
theorem ne_of_transGen (hsub : SubtermProperty R) {τ : S.Srt} {a b : Term S α τ}
    (h : Relation.TransGen (Step R) a b) : b ≠ a := by
  rintro rfl
  exact absurd (muSize_lt_of_belowLt hsub
    (Or.inl ⟨b, h, Term.self_mem_subterms b⟩ : BelowLt R ⟨τ, b⟩ ⟨τ, b⟩)) (lt_irrefl _)

/-- **So the strict part of the thesis' preorder is well founded.** -/
theorem wellFounded_belowLt (hsub : SubtermProperty R) : WellFounded (BelowLt R) :=
  Subrelation.wf (fun h => muSize_lt_of_belowLt hsub h)
    (InvImage.wf (muSize R) (wellFounded_lt (α := ℕ ×ₗ ℕ)))

/-- A strict step down after a strict step down is strict. -/
theorem BelowLt.trans {r q p : STerm S α} (hrq : BelowLt R r q) (hqp : BelowLt R q p) :
    BelowLt R r p := BelowLt.trans_below (below_of_belowLt hrq) hqp

end Below

/-! ## The multiset extension -/

section Multi

variable {S : Signature} {α : S.Srt → Type} {R : Rules S α}

/-- **The multiset extension of the thesis' strict order**, read as Dershowitz and Manna do: some
terms of `N` are replaced by finitely many terms, each strictly below one of them. -/
def MultiLt (R : Rules S α) (M N : Multiset (STerm S α)) : Prop :=
  ∃ X Y Z : Multiset (STerm S α), Z ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧
    ∀ y ∈ Y, ∃ z ∈ Z, BelowLt R y z

/-- **And it is well founded**: `(μ, size)` maps it into mathlib's Dershowitz–Manna ordering over
`ℕ ×ₗ ℕ`, which is well founded because that order is. -/
theorem wellFounded_multiLt (hsub : SubtermProperty R) : WellFounded (MultiLt R) := by
  refine Subrelation.wf (r := InvImage Multiset.IsDershowitzMannaLT (Multiset.map (muSize R)))
    ?_ (InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT)
  rintro M N ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩
  refine ⟨X.map (muSize R), Y.map (muSize R), Z.map (muSize R), ?_, by simp, by simp, ?_⟩
  · simpa using hZ
  · intro y hy
    obtain ⟨y', hy', rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨z, hz, hlt⟩ := hYZ y' hy'
    exact ⟨muSize R z, Multiset.mem_map_of_mem _ hz, muSize_lt_of_belowLt hsub hlt⟩

/-- **And the extension is transitive**, which the well-foundedness does not give: this is
Dershowitz and Manna's own argument, which mathlib has for the extension of a `Preorder`'s `<`
(`Multiset.IsDershowitzMannaLT.trans`) and which is replayed here over `BelowLt`, our order not
being a `Preorder`'s. The witness is `X₁ ∩ X₂`, with the terms `N` lost on the right and the terms
it still had on the left. -/
theorem MultiLt.trans {M N P : Multiset (STerm S α)} (h : MultiLt R M N) (h' : MultiLt R N P) :
    MultiLt R M P := by
  classical
  obtain ⟨X₁, Y₁, Z₁, -, rfl, rfl, hYZ₁⟩ := h
  obtain ⟨X₂, Y₂, Z₂, hZ₂, hXZXY, rfl, hYZ₂⟩ := h'
  rw [add_comm X₁, add_comm X₂] at hXZXY
  refine ⟨X₁ ∩ X₂, Y₁ + (Y₂ - Z₁), Z₂ + (Z₁ - Y₂), ?_, ?_, ?_, ?_⟩
  · simp [hZ₂]
  · rwa [← add_assoc, add_right_comm, Multiset.inter_add_sub_of_add_eq_add]
  · rw [← add_assoc, add_right_comm, add_left_inj, Multiset.inter_comm,
      Multiset.inter_add_sub_of_add_eq_add]
    rwa [eq_comm]
  simp only [Multiset.mem_add, or_imp, forall_and]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, hyz⟩ := hYZ₁ y hy
    by_cases hzY : z ∈ Y₂
    · obtain ⟨w, hw, hzw⟩ := hYZ₂ z hzY
      exact ⟨w, Or.inl hw, hyz.trans hzw⟩
    · refine ⟨z, Or.inr ?_, hyz⟩
      rwa [Multiset.mem_sub, Multiset.count_eq_zero_of_notMem hzY, Multiset.count_pos]
  · obtain ⟨z, hz, hyz⟩ := hYZ₂ y (Multiset.mem_of_le (Multiset.sub_le_self ..) hy)
    exact ⟨z, Or.inl hz, hyz⟩

/-- **Dropping terms makes the multiset no greater**: a sub-multiset is either the multiset itself
or strictly below it, taking `Y` empty in Dershowitz and Manna's reading. -/
theorem multiLt_or_eq_of_le {M N : Multiset (STerm S α)} (h : M ≤ N) :
    M = N ∨ MultiLt R M N := by
  obtain ⟨Z, rfl⟩ := exists_add_of_le h
  by_cases hZ : Z = 0
  · rw [hZ]
    exact Or.inl (by simp)
  · exact Or.inr ⟨M, 0, Z, hZ, by simp, rfl, by simp⟩

/-- **Replacing terms by terms strictly below them** makes the multiset strictly smaller, which is
what `Narrowing` does. -/
theorem multiLt_of_replace {X Y Z : Multiset (STerm S α)} (hZ : Z ≠ 0)
    (h : ∀ y ∈ Y, ∃ z ∈ Z, BelowLt R y z) : MultiLt R (X + Y) (X + Z) := ⟨X, Y, Z, hZ, rfl, rfl, h⟩

/-- **The multiset extension's non-strict part**, which is what a rule that changes the terms of one
item and leaves the others produces. -/
def MultiLe (R : Rules S α) (M N : Multiset (STerm S α)) : Prop := M = N ∨ MultiLt R M N

theorem MultiLe.refl {M : Multiset (STerm S α)} : MultiLe R M M := Or.inl rfl

theorem MultiLe.of_le {M N : Multiset (STerm S α)} (h : M ≤ N) : MultiLe R M N :=
  multiLt_or_eq_of_le h

theorem MultiLe.of_lt {M N : Multiset (STerm S α)} (h : MultiLt R M N) : MultiLe R M N := Or.inr h

theorem MultiLe.trans_lt {M N P : Multiset (STerm S α)} (h : MultiLe R M N)
    (h' : MultiLt R N P) : MultiLt R M P := by
  rcases h with rfl | hlt
  · exact h'
  · exact hlt.trans h'

theorem MultiLe.trans {M N P : Multiset (STerm S α)} (h : MultiLe R M N) (h' : MultiLe R N P) :
    MultiLe R M P := by
  rcases h with rfl | hlt
  · exact h'
  · rcases h' with rfl | hlt'
    · exact Or.inr hlt
    · exact Or.inr (hlt.trans hlt')

/-- Both parts are stable under adding a common multiset, and compose with it. -/
theorem MultiLt.add {M N M' N' : Multiset (STerm S α)} (h : MultiLt R M N)
    (h' : MultiLt R M' N') : MultiLt R (M + M') (N + N') := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  obtain ⟨X', Y', Z', hZ', rfl, rfl, hYZ'⟩ := h'
  refine ⟨X + X', Y + Y', Z + Z', ?_, by rw [add_add_add_comm], by rw [add_add_add_comm], ?_⟩
  · intro hc
    refine hZ (Multiset.le_zero.mp ?_)
    rw [← hc]
    exact Multiset.le_add_right _ _
  · intro y hy
    rcases Multiset.mem_add.mp hy with hy' | hy'
    · obtain ⟨z, hz, hlt⟩ := hYZ y hy'
      exact ⟨z, Multiset.mem_add.mpr (Or.inl hz), hlt⟩
    · obtain ⟨z, hz, hlt⟩ := hYZ' y hy'
      exact ⟨z, Multiset.mem_add.mpr (Or.inr hz), hlt⟩

theorem MultiLt.add_left {M N : Multiset (STerm S α)} (K : Multiset (STerm S α))
    (h : MultiLt R M N) : MultiLt R (K + M) (K + N) := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  exact ⟨K + X, Y, Z, hZ, by rw [add_assoc], by rw [add_assoc], hYZ⟩

theorem MultiLt.add_right {M N : Multiset (STerm S α)} (h : MultiLt R M N)
    (K : Multiset (STerm S α)) : MultiLt R (M + K) (N + K) := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  refine ⟨X + K, Y, Z, hZ, ?_, ?_, hYZ⟩ <;> rw [add_right_comm]

theorem MultiLe.add {M N M' N' : Multiset (STerm S α)} (h : MultiLe R M N) (h' : MultiLe R M' N') :
    MultiLe R (M + M') (N + N') := by
  rcases h with rfl | h
  · rcases h' with rfl | h'
    · exact .refl
    · exact .of_lt (h'.add_left M)
  · rcases h' with rfl | h'
    · exact .of_lt (h.add_right M')
    · exact .of_lt (h.add h')

/-- **And one strict step anywhere makes the sum strict**, which is how a rule that reduces one term
is read on the whole system. -/
theorem multiLt_add_of_le_of_lt {M N M' N' : Multiset (STerm S α)} (h : MultiLe R M N)
    (h' : MultiLt R M' N') : MultiLt R (M + M') (N + N') := by
  rcases h with rfl | h
  · exact h'.add_left M
  · exact h.add h'

theorem multiLt_add_of_lt_of_le {M N M' N' : Multiset (STerm S α)} (h : MultiLt R M N)
    (h' : MultiLe R M' N') : MultiLt R (M + M') (N + N') := by
  rcases h' with rfl | h'
  · exact h.add_right M'
  · exact h.add h'

/-! ### Two families of terms, compared term by term

`Narrowing` replaces every term of the system by a reduct. The comparison of the two multisets is
read off the index set they are both images of: where the term did not change it contributes the
same element to both, and where it did, the new one is strictly below the old — and the filter keeps
the
old one as soon as it keeps the new, since what is below an `R`-reduced term is `R`-reduced.
-/

section Pointwise

variable {β : Type} {R : Rules S α}

/-- A member of `st(t)` is `t` or a proper subterm of it. -/
theorem eq_or_isProperSubterm_of_mem_subterms :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : STerm S α}, q ∈ t.subterms →
      q = ⟨τ, t⟩ ∨ IsProperSubterm q.2 t
  | _, .var x, q, hq => Or.inl (by simpa using hq)
  | _, .app f hf ts, q, hq => by
    rw [Term.subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · exact Or.inl rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      rcases eq_or_isProperSubterm_of_mem_subterms hi with rfl | hp
      · exact Or.inr (IsProperSubterm.direct hf ts i)
      · exact Or.inr (hp.trans (IsProperSubterm.direct hf ts i))

/-- A term below another one is either it or strictly below it. -/
theorem eq_or_belowLt_of_below {q p : STerm S α} (h : Below R q p) : q = p ∨ BelowLt R q p := by
  obtain ⟨u, hred, hq⟩ := h
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hred with rfl | hpos
  · rcases eq_or_isProperSubterm_of_mem_subterms hq with rfl | hp
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hp)
  · exact Or.inr (Or.inl ⟨u, hpos, hq⟩)

/-- And what is below an `R`-reduced term is `R`-reduced: such a term does not reduce, so its only
reduct is itself, and a subterm of a normal term is normal. -/
theorem normal_of_below {q p : STerm S α} (h : Below R q p) (hp : Normal R p.2) :
    Normal R q.2 := by
  obtain ⟨u, hred, hq⟩ := h
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hred with rfl | hpos
  · rcases eq_or_isProperSubterm_of_mem_subterms hq with rfl | hsub
    · exact hp
    · exact hp.of_isProperSubterm hsub
  · obtain ⟨c, hstep, -⟩ := Relation.TransGen.head'_iff.mp hpos
    exact absurd hstep (hp c)

open Classical in
/-- **Two families of terms over one index set, compared term by term**: the reducible ones of the
first are no more than those of the second. -/
theorem multiLe_map_filter {I : Multiset β} {f g : β → STerm S α}
    (hle : ∀ x ∈ I, Below R (g x) (f x)) :
    MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (I.map g))
      (Multiset.filter (fun p => ¬ Normal R p.2) (I.map f)) := by
  -- split the index set at the terms the change leaves alone
  have hsplit : I.filter (fun x => g x = f x) + I.filter (fun x => ¬ (g x = f x)) = I :=
    Multiset.filter_add_not _ I
  have hcommon : Multiset.filter (fun p => ¬ Normal R p.2)
        ((I.filter fun x => g x = f x).map g)
      = Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => g x = f x).map f) :=
    congrArg _ (Multiset.map_congr rfl fun x hx => (Multiset.mem_filter.mp hx).2)
  -- and the terms that changed are strictly below the ones they replace
  have hmain : MultiLe R
      (Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => ¬ (g x = f x)).map g))
      (Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => ¬ (g x = f x)).map f)) := by
    by_cases hZ : Multiset.filter (fun p => ¬ Normal R p.2)
        ((I.filter fun x => ¬ (g x = f x)).map f) = 0
    · -- nothing reducible was replaced, so nothing reducible appeared
      refine Or.inl ?_
      rw [hZ]
      refine Multiset.eq_zero_of_forall_notMem fun y hy => ?_
      obtain ⟨hy', hyn⟩ := Multiset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy'
      have hfn : ¬ Normal R (f x).2 := fun hc =>
        hyn (normal_of_below (hle x (Multiset.mem_of_mem_filter hx)) hc)
      have hmem : f x ∈ Multiset.filter (fun p => ¬ Normal R p.2)
          ((I.filter fun x => ¬ (g x = f x)).map f) :=
        Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem _ hx, hfn⟩
      rw [hZ] at hmem
      exact absurd hmem (by simp)
    · refine Or.inr ⟨0, _, _, hZ, (zero_add _).symm, (zero_add _).symm, fun y hy => ?_⟩
      obtain ⟨hy', hyn⟩ := Multiset.mem_filter.mp hy
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy'
      have hbelow := hle x (Multiset.mem_of_mem_filter hx)
      have hfn : ¬ Normal R (f x).2 := fun hc => hyn (normal_of_below hbelow hc)
      refine ⟨f x, Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem _ hx, hfn⟩, ?_⟩
      rcases eq_or_belowLt_of_below hbelow with heq | hlt
      · exact absurd heq (Multiset.mem_filter.mp hx).2
      · exact hlt
  rw [← hsplit, Multiset.map_add, Multiset.map_add, Multiset.filter_add, Multiset.filter_add,
    hcommon]
  exact MultiLe.add MultiLe.refl hmain

open Classical in
/-- **And strictly, when one of them actually changed** at an index the filter keeps. -/
theorem multiLt_map_filter {I : Multiset β} {f g : β → STerm S α}
    (hle : ∀ x ∈ I, Below R (g x) (f x))
    (hwit : ∃ x ∈ I, g x ≠ f x ∧ ¬ Normal R (f x).2) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (I.map g))
      (Multiset.filter (fun p => ¬ Normal R p.2) (I.map f)) := by
  obtain ⟨x₀, hx₀, hne₀, hn₀⟩ := hwit
  have hsplit : I.filter (fun x => g x = f x) + I.filter (fun x => ¬ (g x = f x)) = I :=
    Multiset.filter_add_not _ I
  have hcommon : Multiset.filter (fun p => ¬ Normal R p.2)
        ((I.filter fun x => g x = f x).map g)
      = Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => g x = f x).map f) :=
    congrArg _ (Multiset.map_congr rfl fun x hx => (Multiset.mem_filter.mp hx).2)
  -- the witness keeps the changed part non-empty
  have hZ : Multiset.filter (fun p => ¬ Normal R p.2)
      ((I.filter fun x => ¬ (g x = f x)).map f) ≠ 0 := by
    intro hc
    have hmem : f x₀ ∈ Multiset.filter (fun p => ¬ Normal R p.2)
        ((I.filter fun x => ¬ (g x = f x)).map f) :=
      Multiset.mem_filter.mpr
        ⟨Multiset.mem_map_of_mem _ (Multiset.mem_filter.mpr ⟨hx₀, hne₀⟩), hn₀⟩
    rw [hc] at hmem
    exact absurd hmem (by simp)
  have hmain : MultiLt R
      (Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => ¬ (g x = f x)).map g))
      (Multiset.filter (fun p => ¬ Normal R p.2) ((I.filter fun x => ¬ (g x = f x)).map f)) := by
    refine ⟨0, _, _, hZ, (zero_add _).symm, (zero_add _).symm, fun y hy => ?_⟩
    obtain ⟨hy', hyn⟩ := Multiset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy'
    have hbelow := hle x (Multiset.mem_of_mem_filter hx)
    have hfn : ¬ Normal R (f x).2 := fun hc => hyn (normal_of_below hbelow hc)
    refine ⟨f x, Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem _ hx, hfn⟩, ?_⟩
    rcases eq_or_belowLt_of_below hbelow with heq | hlt
    · exact absurd heq (Multiset.mem_filter.mp hx).2
    · exact hlt
  rw [← hsplit, Multiset.map_add, Multiset.map_add, Multiset.filter_add, Multiset.filter_add,
    hcommon]
  exact multiLt_add_of_le_of_lt MultiLe.refl hmain

open Classical in
/-- **And the same for a family of families**, which is how a system's terms are read: item by item,
each item's values by the assignment. -/
theorem multiLe_bind_filter {I : Multiset β} {F G : β → Multiset (STerm S α)}
    (h : ∀ x ∈ I, MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (G x))
      (Multiset.filter (fun p => ¬ Normal R p.2) (F x))) :
    MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (I.bind G))
      (Multiset.filter (fun p => ¬ Normal R p.2) (I.bind F)) := by
  induction I using Multiset.induction_on with
  | empty => exact MultiLe.refl
  | cons a I ih =>
    rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.filter_add, Multiset.filter_add]
    exact MultiLe.add (h a (Multiset.mem_cons_self a I))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

open Classical in
/-- **And strictly, as soon as one member of the family drops strictly.** This is the shape the
first component takes when the assignment moves at the value of one item only. -/
theorem multiLt_bind_filter {I : Multiset β} {F G : β → Multiset (STerm S α)}
    (h : ∀ x ∈ I, MultiLe R (Multiset.filter (fun p => ¬ Normal R p.2) (G x))
      (Multiset.filter (fun p => ¬ Normal R p.2) (F x)))
    (hwit : ∃ x ∈ I, MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (G x))
      (Multiset.filter (fun p => ¬ Normal R p.2) (F x))) :
    MultiLt R (Multiset.filter (fun p => ¬ Normal R p.2) (I.bind G))
      (Multiset.filter (fun p => ¬ Normal R p.2) (I.bind F)) := by
  obtain ⟨x₀, hx₀, hlt⟩ := hwit
  obtain ⟨I', rfl⟩ := Multiset.exists_cons_of_mem hx₀
  rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.filter_add, Multiset.filter_add]
  exact multiLt_add_of_lt_of_le hlt
    (multiLe_bind_filter fun x hx => h x (Multiset.mem_cons_of_mem hx))

end Pointwise

end Multi

/-! ## The components of the measure

The first component collects the first-order terms of `Σλ` that are still reducible: the value of
every environment rule — the frame's `pub` items and the derived `know` items — of every constraint,
and the two sides of every equality and disequality constraint. The normalisation conditions and the
records of `σ` are not in it, as in the thesis.
-/

section Components

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- The first-order terms an item puts at the top of an environment rule or a constraint. -/
def XItem.measVals : XItem S α ι → List ((τ : S.Srt) × Val S α ι τ)
  | .ded (τ := τ) _ t => [⟨τ, t⟩]
  | .know (τ := τ) _ t => [⟨τ, t⟩]
  | .eq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | .neq (τ := τ) u v => [⟨τ, u⟩, ⟨τ, v⟩]
  | _ => []

/-- Those terms of the whole system, instantiated by `λ`, component by component. -/
noncomputable def valTerms [Fintype ι] (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : Multiset (STerm S α) :=
  (↑(Γ.flatMap XItem.measVals) : Multiset ((τ : S.Srt) × Val S α ι τ)).bind
    fun q => (Finset.univ.val : Multiset ι).map fun i => (⟨q.1, Val.isubst lv q.2 i⟩ : STerm S α)

open Classical in
/-- **The thesis' `t(λ,Σ)`**: those of them that are not `R`-reduced. -/
noncomputable def tMulti [Fintype ι] (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : Multiset (STerm S α) :=
  (valTerms lv Γ).filter fun p => ¬ Normal R p.2

/-! ### How the terms move

A rule's lemma reads the first component off `Σλ`, so what matters is the multiset of λ-instances:
appending items adds theirs, the records a step keeps carry none, substituting the recipes changes
none, and a unifier the assignment absorbs changes none either — which is why the component is so
often unchanged.
-/

section Terms

/-- What an item puts at the top, read through a unifier: the images of what it put there. -/
theorem measVals_substFo (μ : Subst S α α) (it : XItem S α ι) :
    XItem.measVals (XItem.substFo μ it)
      = (XItem.measVals it).map fun q => ⟨q.1, Val.isubst (diag μ) q.2⟩ := by
  cases it <;> simp [XItem.substFo, XItem.measVals]

variable [Fintype ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {μ : Subst S α α}

/-- The terms one item puts at the top, instantiated. -/
noncomputable def itemTerms (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (it : XItem S α ι) :
    Multiset (STerm S α) :=
  (↑(XItem.measVals it) : Multiset ((τ : S.Srt) × Val S α ι τ)).bind
    fun q => (Finset.univ.val : Multiset ι).map fun i => (⟨q.1, Val.isubst lv q.2 i⟩ : STerm S α)

theorem valTerms_cons (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (it : XItem S α ι)
    (Γ : XSystem S α ι) : valTerms lv (it :: Γ) = itemTerms lv it + valTerms lv Γ := by
  rw [valTerms, valTerms, itemTerms, List.flatMap_cons, ← Multiset.coe_add, Multiset.add_bind]

open Classical in
theorem tMulti_cons (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (it : XItem S α ι)
    (Γ : XSystem S α ι) :
    tMulti R lv (it :: Γ)
      = Multiset.filter (fun p => ¬ Normal R p.2) (itemTerms lv it) + tMulti R lv Γ := by
  classical
  rw [tMulti, tMulti, valTerms_cons, Multiset.filter_add]

theorem valTerms_append (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ Δ : XSystem S α ι) :
    valTerms lv (Γ ++ Δ) = valTerms lv Γ + valTerms lv Δ := by
  rw [valTerms, valTerms, valTerms, List.flatMap_append, ← Multiset.coe_add, Multiset.add_bind]

theorem tMulti_append (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ Δ : XSystem S α ι) : tMulti R lv (Γ ++ Δ) = tMulti R lv Γ + tMulti R lv Δ := by
  classical
  rw [tMulti, tMulti, tMulti, valTerms_append, Multiset.filter_add]

/-- The records of `σ` carry no term the measure reads. -/
@[simp] theorem valTerms_xRecordsFo (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (xs : List (Sigma α)) (μ : Subst S α α) : valTerms lv (xRecordsFo (ι := ι) xs μ) = 0 := by
  rw [valTerms]
  have h : (xRecordsFo (ι := ι) xs μ).flatMap XItem.measVals = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    obtain ⟨it, hit, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
    exact absurd hq' (by simp [XItem.measVals])
  rw [h]
  simp

@[simp] theorem tMulti_xRecordsFo (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (xs : List (Sigma α)) (μ : Subst S α α) : tMulti R lv (xRecordsFo (ι := ι) xs μ) = 0 := by
  classical
  rw [tMulti, valTerms_xRecordsFo]
  simp

/-- Substituting the recipes changes no value, so no term either. -/
theorem valTerms_xSubstSo (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (ρ : Subst S α α)
    (Γ : XSystem S α ι) : valTerms lv (xSubstSo ρ Γ) = valTerms lv Γ := by
  rw [valTerms, valTerms, xSubstSo, List.flatMap_map]
  refine congrArg _ (congrArg _ (List.flatMap_congr fun it _ => ?_))
  cases it <;> simp [XItem.substSo, XItem.measVals]

theorem tMulti_xSubstSo (R : Rules S α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (ρ : Subst S α α)
    (Γ : XSystem S α ι) : tMulti R lv (xSubstSo ρ Γ) = tMulti R lv Γ := by
  classical
  rw [tMulti, tMulti, valTerms_xSubstSo]

/-- And a unifier the assignment absorbs changes no term of `Σλ`. -/
theorem valTerms_xSubstFo (hlv : compFo μ lv = lv) (Γ : XSystem S α ι) :
    valTerms lv (xSubstFo μ Γ) = valTerms lv Γ := by
  have hlist : (xSubstFo μ Γ).flatMap XItem.measVals
      = (Γ.flatMap XItem.measVals).map fun q => ⟨q.1, Val.isubst (diag μ) q.2⟩ := by
    rw [xSubstFo, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun it _ => measVals_substFo μ it
  rw [valTerms, valTerms, hlist, ← Multiset.map_coe, Multiset.bind_map]
  refine Multiset.bind_congr fun q _ => ?_
  rw [isubst_diag, hlv]

theorem tMulti_xSubstFo (R : Rules S α) (hlv : compFo μ lv = lv) (Γ : XSystem S α ι) :
    tMulti R lv (xSubstFo μ Γ) = tMulti R lv Γ := by
  classical
  rw [tMulti, tMulti, valTerms_xSubstFo hlv]

/-- **Item by item, the terms of one system are those of another**: what the rules that replace an
item in place need, `Coalesce`, `Project`, `Discard` and `Constrain` among them. -/
theorem valTerms_le_forall₂ {Δ Γ : XSystem S α ι}
    (h : List.Forall₂ (fun jt it => itemTerms lv jt ≤ itemTerms lv it) Δ Γ) :
    valTerms lv Δ ≤ valTerms lv Γ := by
  induction h with
  | nil => exact le_rfl
  | cons hit _ ih =>
    rw [valTerms_cons, valTerms_cons]
    exact add_le_add hit ih

open Classical in
theorem tMulti_le_forall₂ {R : Rules S α} {Δ Γ : XSystem S α ι}
    (h : List.Forall₂ (fun jt it => itemTerms lv jt ≤ itemTerms lv it) Δ Γ) :
    tMulti R lv Δ ≤ tMulti R lv Γ := by
  rw [tMulti, tMulti]
  exact Multiset.filter_le_filter _ (valTerms_le_forall₂ h)

end Terms

/-- Whether an item is an equality constraint. -/
def XItem.isEq : XItem S α ι → Bool
  | .eq _ _ => true
  | _ => false

/-- **The thesis' `c(Σ)`**: the number of equality constraints. -/
def cCount (Γ : XSystem S α ι) : ℕ := Γ.countP XItem.isEq

/-- An item that is not an equality constraint does not count. -/
theorem cCount_cons_of_not_isEq {it : XItem S α ι} (h : XItem.isEq it = false)
    (Γ : XSystem S α ι) : cCount (it :: Γ) = cCount Γ := by
  rw [cCount, List.countP_cons, h, cCount]
  simp

/-- Replacing an item by one of the same kind leaves the count alone. -/
theorem cCount_replace {Γ₁ Γ₂ : XSystem S α ι} {it jt : XItem S α ι}
    (h : XItem.isEq jt = XItem.isEq it) :
    cCount (Γ₁ ++ jt :: Γ₂) = cCount (Γ₁ ++ it :: Γ₂) := by
  rw [cCount, cCount, List.countP_append, List.countP_append, List.countP_cons,
    List.countP_cons, h]

@[simp] theorem cCount_append (Γ Δ : XSystem S α ι) :
    cCount (Γ ++ Δ) = cCount Γ + cCount Δ := List.countP_append ..

@[simp] theorem cCount_xRecordsFo (xs : List (Sigma α)) (μ : Subst S α α) :
    cCount (xRecordsFo (ι := ι) xs μ) = 0 := by
  refine List.countP_eq_zero.mpr fun it hit => ?_
  obtain ⟨p, -, rfl⟩ := List.mem_map.mp hit
  simp [XItem.isEq]

/-- Substituting the recipes changes no equality constraint. -/
@[simp] theorem cCount_xSubstSo (ρ : Subst S α α) (Γ : XSystem S α ι) :
    cCount (xSubstSo ρ Γ) = cCount Γ := by
  rw [cCount, cCount, xSubstSo, List.countP_map]
  refine List.countP_congr fun it _ => ?_
  cases it <;> rfl

/-- Nor does substituting the values, the constraint staying an equality constraint. -/
@[simp] theorem cCount_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    cCount (xSubstFo μ Γ) = cCount Γ := by
  rw [cCount, cCount, xSubstFo, List.countP_map]
  refine List.countP_congr fun it _ => ?_
  cases it <;> rfl

section Strat

variable [DecidableEq (Sigma α)]

open Classical in
/-- **The thesis' `s(Σ)`**: the number of environment rules that are *not* totally stratified — the
cardinal of `Φ - Φ^S`. Proposition 4.28 says it is `0` or `1` on a system a standard derivation
reaches. -/
noncomputable def sCount (Γ : XSystem S α ι) : ℕ :=
  Γ.countP fun it => !decide (XItem.TotStratOk Γ it)

/-- **A system whose environment rules are all totally stratified has nothing to count**: with
Proposition 4.28, this is how the second component is read on a system a standard derivation
reaches. -/
theorem sCount_eq_zero_of_totStratSys {Γ : XSystem S α ι} (h : XTotStratSys Γ) : sCount Γ = 0 := by
  classical
  refine List.countP_eq_zero.mpr fun it hit => ?_
  simp only [decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
  exact not_not_intro (h it hit)

end Strat

end Components

/-! ## The equations still missing

The third component counts, for each closed `R`-reduced value `t`, the pairs of environment rules
that the system's equations do not yet identify: a rule `M₁ ▷ t₁` of `Φ^S` and a deduction
`M₂ ▷ t₂` over `Φ^S`, both computing `t` under the assignment, such that no sub-family of `Ψ`
identifies `M₁λ` with `M₂λ` *without* using a parameter published later than the two recipes
need. `Relate` is the rule that removes one such pair, which is why the component is there.

Both finiteness facts the thesis states in a line — for a fixed `t` there are finitely many values
`t₂` with `t₂λ = t`, and finitely many recipes deducing each of them — are carried here as the
hypothesis `RFinite`, to be discharged separately: `rFun` is `0` where they fail, so every statement
that reads the component asks for the witness.
-/

section MaxparEqns

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]
  {Γ : XSystem S α ι}

/-- The `maxpar` of an equation: the greater of its two recipes'. -/
def XItem.maxparEqn (Γ : XSystem S α ι) : XItem S α ι → ℕ
  | .eqn _ M N => max (maxpar Γ M) (maxpar Γ N)
  | _ => 0

/-- The greatest of them over a family of equations: the thesis' `maxpar(Ψ₀)`. -/
def maxparEqns (Γ Δ : XSystem S α ι) : ℕ := (Δ.map (XItem.maxparEqn Γ)).foldr max 0

@[simp] theorem maxparEqns_nil : maxparEqns Γ ([] : XSystem S α ι) = 0 := rfl

@[simp] theorem maxparEqns_cons (Γ : XSystem S α ι) (it : XItem S α ι) (Δ : XSystem S α ι) :
    maxparEqns Γ (it :: Δ) = max (XItem.maxparEqn Γ it) (maxparEqns Γ Δ) := rfl

/-- Every equation of the family is below it. -/
theorem le_maxparEqns_of_mem {Γ : XSystem S α ι} :
    ∀ {Δ : XSystem S α ι} {it : XItem S α ι}, it ∈ Δ → XItem.maxparEqn Γ it ≤ maxparEqns Γ Δ
  | _ :: Δ, it, hit => by
    rcases List.mem_cons.mp hit with rfl | hit
    · exact le_max_left _ _
    · exact le_trans (le_maxparEqns_of_mem hit) (le_max_right _ _)

/-- And a bound on each of them bounds the family. -/
theorem maxparEqns_le {Γ : XSystem S α ι} {n : ℕ} :
    ∀ {Δ : XSystem S α ι}, (∀ it ∈ Δ, XItem.maxparEqn Γ it ≤ n) → maxparEqns Γ Δ ≤ n
  | [], _ => Nat.zero_le n
  | it :: Δ, h => by
    rw [maxparEqns_cons, max_le_iff]
    refine ⟨h it (List.mem_cons_self ..), maxparEqns_le fun jt hjt => ?_⟩
    exact h jt (List.mem_cons_of_mem _ hjt)

theorem maxparEqns_append (Γ : XSystem S α ι) :
    ∀ (Δ₁ Δ₂ : XSystem S α ι),
      maxparEqns Γ (Δ₁ ++ Δ₂) = max (maxparEqns Γ Δ₁) (maxparEqns Γ Δ₂)
  | [], Δ₂ => by simp
  | it :: Δ₁, Δ₂ => by
    rw [List.cons_append, maxparEqns_cons, maxparEqns_cons, maxparEqns_append Γ Δ₁ Δ₂, max_assoc]

/-- A family read through a map on its items, item by item. -/
theorem maxparEqns_map_le {Γ : XSystem S α ι} {f : XItem S α ι → XItem S α ι}
    {Δ : XSystem S α ι} (h : ∀ it ∈ Δ, XItem.maxparEqn Γ (f it) ≤ XItem.maxparEqn Γ it) :
    maxparEqns Γ (Δ.map f) ≤ maxparEqns Γ Δ := by
  refine maxparEqns_le fun jt hjt => ?_
  obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hjt
  exact le_trans (h it hit) (le_maxparEqns_of_mem hit)

end MaxparEqns

section Missing

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S] [DecidableEq (Sigma α)]

/-- **The thesis' `Φ^S`**: the environment rules whose recipe is totally stratified, as facts read
syntactically. -/
def xFactsStrat (Γ : XSystem S α ι) : Set (XFact S α ι) :=
  {q | ∃ it ∈ Γ, XItem.TotStratOk Γ it ∧
    XItem.fact Term.idSubst (dsubstVars S α ι) it = some q}

/-- **The excused recipe, carried along a step's record.** A phase a `Context-1` step opens keeps
one recipe out of the frame, and each pre-resolution step of that phase substitutes its own record
into it. This is the very map `xTotStratBut_of_step` already carries the excused rule along by, so
reading that lemma's conclusion as `XTotStratBut Γ' (eSubst ρ e)` is a matter of notation; it is an
`abbrev` so that the two spellings are interchangeable. -/
abbrev eSubst (ρ : Subst S α α) (e : Option ((τ : S.Srt) × Term S α τ)) :
    Option ((τ : S.Srt) × Term S α τ) :=
  e.map fun q => ⟨q.1, (q.2).subst ρ⟩

/-- **The thesis' `Φ₁` with one recipe kept out.** The frame the phase a `Context-1` step opens
reads `Rfun*` over is the cut *minus the rule that step created*. Keeping it out of the **frame**,
rather than out of the cut by an arity side condition, is finding 76: this development
reconstructs the frame from the system (`xFactsStrat`), where the thesis' `Φ₁σ′` is the image of a
fixed subset of `Φ`, and the two readings part company exactly at a rule that is not totally
stratified in the old system while its image is in the new one — which Proposition 4.28(ii)
permits. With the exclusion inside the frame the inclusion `lem:rfun` rests on is clean and needs
no arity condition at all. -/
def xFactsAway (Γ : XSystem S α ι) (k : ℕ) (e : Option ((τ : S.Srt) × Term S α τ)) :
    Set (XFact S α ι) :=
  {q | q ∈ xFactsStrat Γ ∧ maxpar Γ q.2.1 ≤ k ∧
    some (⟨q.1, q.2.1⟩ : (τ : S.Srt) × Term S α τ) ≠ e}

/-- **The thesis' `Φ₁`**: the rules of `Φ^S` whose recipes need at most `k` parameters. This is
the frame the phase of `lem:comp_prio`'s third case reads `Rfun*` over, `k` being the bound
Corollaries 4.26 and 4.27 put on the arity of what the step leaves unresolved. Restricting the
frame only makes more quadruples missing, so the emptiness it asks for is stronger than
`R(λ,Σ,t) = ∅` — which is why the first two cases, where the frame is unrestricted, can hand it
over (`rStar_mono_facts`). -/
abbrev xFactsBelow (Γ : XSystem S α ι) (k : ℕ) : Set (XFact S α ι) := xFactsAway Γ k none

/-- **The thesis' `R*(λ, Φ₀, Ψ₀, t)`**: the quadruples `(M₁,t₁,M₂,t₂)` the equations still owe. -/
def rStar (Γ : XSystem S α ι) (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (F : Set (XFact S α ι)) (Ψ : XSystem S α ι) {τ : S.Srt} (t : Val S α ι τ) :
    Set (Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ) :=
  {q | (⟨τ, q.1, q.2.1⟩ : XFact S α ι) ∈ F ∧ XDed F q.2.2.1 q.2.2.2 ∧
    Val.isubst lv q.2.1 = t ∧ Val.isubst lv q.2.2.2 = t ∧
    ¬ ∃ Ψ₀ : XSystem S α ι, Ψ₀ ⊆ Ψ ∧
      XEqv (xSubstSo rc Ψ₀) ((q.1).subst rc) ((q.2.2.1).subst rc) ∧
      maxparEqns Γ (xSubstSo rc Ψ₀) ≤
        max (maxpar Γ ((q.1).subst rc)) (maxpar Γ ((q.2.2.1).subst rc))}

/-- **The thesis' `R(λ, Σ, t)`**: `R*` read at the system's own totally stratified rules and its own
equations. -/
def rSet (Γ : XSystem S α ι) (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {τ : S.Srt} (t : Val S α ι τ) :
    Set (Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ) :=
  rStar Γ rc lv (xFactsStrat Γ) Γ t

/-- The index of the third component: a value, the thesis' closed `R`-reduced `t`. -/
abbrev SVal (S : Signature) (α : S.Srt → Type) (ι : Type) : Type := (τ : S.Srt) × Val S α ι τ

/-- **What the third component asks of a pair `(λ, Σ)`**: each set of missing equations is finite,
and only finitely many values have one. -/
structure RFinite (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : Prop where
  /-- Each set is finite, so its cardinal counts it. -/
  sets : ∀ q : SVal S α ι, (rSet Γ rc lv q.2).Finite
  /-- And only finitely many values have a missing equation. -/
  support : {q : SVal S α ι | (rSet Γ rc lv q.2).Nonempty}.Finite

open Classical in
/-- **The thesis' `r(λ,Σ)`**, as a finitely supported function — `0` where the finiteness of the
support fails, so that the definition is total and `RFinite` is asked for where it is used. -/
noncomputable def rFun (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : SVal S α ι →₀ ℕ :=
  if h : {q : SVal S α ι | (rSet Γ rc lv q.2).Nonempty}.Finite then
    Finsupp.onFinset h.toFinset (fun q => (rSet Γ rc lv q.2).ncard) (by
      intro q hq
      rw [Set.Finite.mem_toFinset]
      exact Set.nonempty_of_ncard_ne_zero hq)
  else 0

theorem rFun_apply (Γ : XSystem S α ι) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (h : RFinite Γ rc lv) (q : SVal S α ι) :
    rFun Γ rc lv q = (rSet Γ rc lv q.2).ncard := by
  classical
  rw [rFun]
  split
  · rfl
  · exact absurd h.support (by assumption)

/-- **The third component is no greater when the quadruples are**: an inclusion into an image gives
the inequality of the counts, the sets being finite. -/
theorem rFun_le_of_subset {Γ Γ' : XSystem S α ι} {rc rc' : Subst S α α}
    {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} (hfin : RFinite Γ rc lv) (hfin' : RFinite Γ' rc' lv')
    (f : ∀ {τ : S.Srt}, Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ →
      Term S α τ × Val S α ι τ × Term S α τ × Val S α ι τ)
    (h : ∀ q : SVal S α ι, rSet Γ' rc' lv' q.2 ⊆ f '' rSet Γ rc lv q.2) :
    rFun Γ' rc' lv' ≤ rFun Γ rc lv := by
  refine Finsupp.le_def.mpr fun q => ?_
  rw [rFun_apply Γ' hfin' q, rFun_apply Γ hfin q]
  exact le_trans (Set.ncard_le_ncard (h q) ((hfin.sets q).image f))
    (Set.ncard_image_le (hfin.sets q))

/-- **And it drops when one quadruple is retired**: the sets grow nowhere and lose an element
somewhere, which is what `Relate` does — the equation it records identifies the two recipes the
quadruple was about. -/
theorem rFun_lt_of_subset_of_lt {Γ Γ' : XSystem S α ι} {rc rc' : Subst S α α}
    {lv lv' : ∀ τ : S.Srt, α τ → Val S α ι τ} (hfin : RFinite Γ rc lv) (hfin' : RFinite Γ' rc' lv')
    (hle : ∀ q : SVal S α ι, rSet Γ' rc' lv' q.2 ⊆ rSet Γ rc lv q.2) (q₀ : SVal S α ι)
    (hlt : (rSet Γ' rc' lv' q₀.2).ncard < (rSet Γ rc lv q₀.2).ncard) :
    rFun Γ' rc' lv' < rFun Γ rc lv := by
  refine lt_of_le_of_ne (rFun_le_of_subset hfin hfin' id fun q => ?_) fun hc => ?_
  · rw [Set.image_id]
    exact hle q
  · rw [← rFun_apply Γ' hfin' q₀, ← rFun_apply Γ hfin q₀, hc] at hlt
    exact absurd hlt (lt_irrefl _)

end Missing

/-! ## Counting the derivations of a value

The thesis justifies the finiteness of `R(λ,Σ,t)` in one sentence — "car d'une part `Φ^S` est fini,
et d'autre part il existe un nombre fini de `t₂` tels que `t₂λ = t`, puis un nombre fini de `M₂`
tels que `M₂ ▷_{Φ^S} t₂`" — and these are those two counts (finding 45). The second is the one with
content: the *instance* a derivation computes says whether the derivation can end with a public
application and, if it does, what its arguments' instances are, so the count is a structural
induction on that instance over a finite set of facts. -/

section Counting

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- The elements a list of options carries are finitely many. -/
theorem finite_some_mem {β : Type} (l : List (Option β)) : {q : β | some q ∈ l}.Finite := by
  classical
  refine Set.Finite.ofFinset (l.filterMap id).toFinset fun q => ?_
  simp [List.mem_filterMap]

/-- **The facts a system offers are finitely many**, being read off its items. -/
theorem xFacts_finite (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : XSystem S α ι) : (xFacts rc lv Γ).Finite :=
  finite_some_mem (Γ.map (XItem.fact rc lv))

/-- **And so are its totally stratified ones.** -/
theorem xFactsStrat_finite [DecidableEq (Sigma α)] (Γ : XSystem S α ι) :
    (xFactsStrat Γ).Finite := by
  refine Set.Finite.subset
    (finite_some_mem (Γ.map (XItem.fact Term.idSubst (dsubstVars S α ι)))) ?_
  intro q hq
  obtain ⟨it, hit, -, hfact⟩ := hq
  exact List.mem_map.mpr ⟨it, hit, hfact⟩

/-- The pairs a fact of a finite set offers are finitely many. -/
theorem facts_pairs_finite {F : Set (XFact S α ι)} (hF : F.Finite) (τ : S.Srt) :
    {p : Term S α τ × Val S α ι τ | (⟨τ, p.1, p.2⟩ : XFact S α ι) ∈ F}.Finite := by
  refine Set.Finite.of_finite_image (f := fun p : Term S α τ × Val S α ι τ =>
    (⟨τ, p.1, p.2⟩ : XFact S α ι)) (hF.subset ?_) ?_
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hp
  · intro p₁ _ p₂ _ h
    simpa using h

variable [Kinds S]

/-- **Finitely many derivations compute a given value**, read at the one index: a derivation of a
*variable* instance can only be a fact, and one of an application is either a fact or that
application over derivations of the arguments' instances. -/
theorem finite_xDed_eq [Subsingleton ι] {F : Set (XFact S α ι)} (hF : F.Finite) (i₀ : ι)
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} :
    ∀ {τ : S.Srt} (u : Term S α τ),
      {p : Term S α τ × Val S α ι τ | XDed F p.1 p.2 ∧ Val.isubst lv p.2 i₀ = u}.Finite := by
  intro τ u
  induction u with
  | var x =>
    -- only a fact can compute a variable
    refine (facts_pairs_finite hF _).subset ?_
    intro p hp
    obtain ⟨M, t₂⟩ := p
    obtain ⟨hded, hval⟩ := hp
    cases hded with
    | fact h => exact h
    | app hf hpub Ms ts hall =>
      rw [Val.isubst, Term.subst_app] at hval
      exact absurd hval (by simp)
  | @app τ' f hf us ih =>
    refine (Set.Finite.union (facts_pairs_finite hF _)
      (((Set.Finite.pi fun i => ih i).image fun g =>
        ((Term.app f hf fun i => (g i).1 : Term S α τ'),
          (fun j => Term.app f hf fun i => (g i).2 j : Val S α ι τ'))))).subset ?_
    intro p hp
    obtain ⟨M, t₂⟩ := p
    obtain ⟨hded, hval⟩ := hp
    cases hded with
    | fact h => exact Or.inl h
    | @app τ'' g hg hpub Ms ts hall =>
      refine Or.inr ?_
      -- the instance's head is the derivation's, and its arguments are theirs
      rw [Val.isubst, Term.subst_app] at hval
      obtain ⟨hgf, hus⟩ :
          g = f ∧ HEq (fun i => (ts i i₀).subst fun υ y => lv υ y i₀) us := by
        subst hg
        simpa using hval
      subst hgf
      obtain rfl : (fun i => (ts i i₀).subst fun υ y => lv υ y i₀) = us := eq_of_heq hus
      refine ⟨fun i => (Ms i, ts i), fun i _ => ⟨hall i, rfl⟩, ?_⟩
      refine Prod.ext rfl ?_
      funext j
      rw [Subsingleton.elim j i₀]

variable [DecidableEq (Sigma α)]

/-- **Each set of missing equations is finite**: its first pair is one of the system's facts and its
second is a derivation computing the same value, and both are finitely many. -/
theorem rFinite_sets [Subsingleton ι] (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (q : SVal S α ι) : (rSet Γ rc lv q.2).Finite := by
  refine (Set.Finite.image (fun x : (Term S α q.1 × Val S α ι q.1) ×
      (Term S α q.1 × Val S α ι q.1) => (x.1.1, x.1.2, x.2.1, x.2.2))
    (Set.Finite.prod (facts_pairs_finite (xFactsStrat_finite Γ) q.1)
      (finite_xDed_eq (lv := lv) (xFactsStrat_finite Γ) i₀ (q.2 i₀)))).subset ?_
  intro p hp
  obtain ⟨hfact, hded, hval₁, hval₂, -⟩ := hp
  exact ⟨((p.1, p.2.1), (p.2.2.1, p.2.2.2)), ⟨hfact, hded, congrFun hval₂ i₀⟩, rfl⟩

/-- **And only finitely many values have one**: a value with a missing equation is the instance of
one of the system's own facts. -/
theorem rFinite_support (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    {q : SVal S α ι | (rSet Γ rc lv q.2).Nonempty}.Finite := by
  refine ((xFactsStrat_finite Γ).image fun F =>
    (⟨F.1, Val.isubst lv F.2.2⟩ : SVal S α ι)).subset ?_
  intro q hq
  obtain ⟨p, hfact, -, hval₁, -, -⟩ := hq
  refine ⟨⟨q.1, p.1, p.2.1⟩, hfact, ?_⟩
  change (⟨q.1, Val.isubst lv p.2.1⟩ : SVal S α ι) = q
  rw [hval₁]

/-- **The third component's finiteness, discharged.** The thesis' two counting arguments
(finding 45) are `facts_pairs_finite` and `finite_xDed_eq`, so the hypothesis every per-rule lemma
carries holds of every pair `(λ, Σ)`. -/
theorem rFinite_all [Subsingleton ι] (i₀ : ι) (Γ : XSystem S α ι) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) : RFinite Γ rc lv :=
  ⟨rFinite_sets i₀ Γ rc lv, rFinite_support Γ rc lv⟩

end Counting


/-! ## The measure, and its well-foundedness -/

section MeasC

variable {S : Signature} {α : S.Srt → Type} {ι : Type} {R : Rules S α}

/-- **§4.4's measure of a pair `(λ, Σ)`**: the four components, compared lexicographically from
left to right. -/
structure MeasC (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- The reductions still possible in the first-order terms. -/
  tPart : Multiset (STerm S α)
  /-- The environment rules that are not totally stratified. -/
  sPart : ℕ
  /-- The equations `Relate` still has to add. -/
  rPart : SVal S α ι →₀ ℕ
  /-- The equality constraints. -/
  cPart : ℕ

/-- The measure as a tuple, which is where the lexicographic order lives. -/
def MeasC.tuple (m : MeasC S α ι) :
    Multiset (STerm S α) × ℕ × (SVal S α ι →₀ ℕ) × ℕ := (m.tPart, m.sPart, m.rPart, m.cPart)

/-- **The thesis' `>_c`**, read as `<`: the lexicographic order of the four components. -/
def MeasLt (R : Rules S α) : MeasC S α ι → MeasC S α ι → Prop :=
  InvImage (Prod.Lex (MultiLt R) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))) MeasC.tuple

/-- **And it is well founded**, each component being: the multiset extension of §4.4's term order,
the numbers, and the finitely supported functions under the pointwise order. -/
theorem wellFounded_measLt (hsub : SubtermProperty R) : WellFounded (MeasLt (ι := ι) R) :=
  InvImage.wf _ ((wellFounded_multiLt hsub).prod_lex
    (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt)))

/-- **The measure's non-strict comparison**, the thesis' `≥_c` read as `≤`. -/
def MeasLe (R : Rules S α) (m m' : MeasC S α ι) : Prop := m = m' ∨ MeasLt R m m'

theorem MeasLe.refl (m : MeasC S α ι) : MeasLe R m m := Or.inl rfl

theorem MeasLe.of_lt {m m' : MeasC S α ι} (h : MeasLt R m m') : MeasLe R m m' := Or.inr h

/-- **The order is transitive**, which the well-foundedness does not give and which composing a
phase needs: a main rule's strict drop followed by the pre-resolution run's. Each component is
transitive — the multiset extension by `MultiLt.trans` — and the lexicographic order of transitive
relations is transitive. -/
theorem MeasLt.trans {m m' m'' : MeasC S α ι} (h : MeasLt R m m') (h' : MeasLt R m' m'') :
    MeasLt R m m'' := by
  have htm : IsTrans (Multiset (STerm S α)) (MultiLt R) := ⟨fun _ _ _ => MultiLt.trans⟩
  exact Prod.Lex.trans h h'

theorem MeasLt.trans_le {m m' m'' : MeasC S α ι} (h : MeasLt R m m') (h' : MeasLe R m' m'') :
    MeasLt R m m'' := by
  rcases h' with rfl | hlt
  · exact h
  · exact h.trans hlt

theorem MeasLe.trans_lt {m m' m'' : MeasC S α ι} (h : MeasLe R m m') (h' : MeasLt R m' m'') :
    MeasLt R m m'' := by
  rcases h with rfl | hlt
  · exact h'
  · exact hlt.trans h'

theorem MeasLe.trans {m m' m'' : MeasC S α ι} (h : MeasLe R m m') (h' : MeasLe R m' m'') :
    MeasLe R m m'' := by
  rcases h with rfl | hlt
  · exact h'
  · exact Or.inr (hlt.trans_le h')

/-! ### Reading the comparison off the components

A rule's lemma compares the four components; these are the four ways the lexicographic order lets
that conclude, and the `≤` version each priority rule produces.
-/

theorem measLt_of_t {m m' : MeasC S α ι} (h : MultiLt R m.tPart m'.tPart) : MeasLt R m m' :=
  Prod.Lex.left _ _ h

theorem measLt_of_s {m m' : MeasC S α ι} (ht : m.tPart = m'.tPart) (h : m.sPart < m'.sPart) :
    MeasLt R m m' := by
  rw [MeasLt, InvImage, MeasC.tuple, MeasC.tuple, ht]
  exact Prod.Lex.right _ (Prod.Lex.left _ _ h)

theorem measLt_of_r {m m' : MeasC S α ι} (ht : m.tPart = m'.tPart) (hs : m.sPart = m'.sPart)
    (h : m.rPart < m'.rPart) : MeasLt R m m' := by
  rw [MeasLt, InvImage, MeasC.tuple, MeasC.tuple, ht, hs]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ h))

theorem measLt_of_c {m m' : MeasC S α ι} (ht : m.tPart = m'.tPart) (hs : m.sPart = m'.sPart)
    (hr : m.rPart = m'.rPart) (h : m.cPart < m'.cPart) : MeasLt R m m' := by
  rw [MeasLt, InvImage, MeasC.tuple, MeasC.tuple, ht, hs, hr]
  exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ h))

/-- **Componentwise, the measure is no greater**: every component compared at large is enough, the
lexicographic order reading the first strict one. -/
theorem measLe_of_components {m m' : MeasC S α ι}
    (ht : m.tPart = m'.tPart ∨ MultiLt R m.tPart m'.tPart) (hs : m.sPart ≤ m'.sPart)
    (hr : m.rPart ≤ m'.rPart) (hc : m.cPart ≤ m'.cPart) : MeasLe R m m' := by
  rcases ht with ht | ht
  · rcases lt_or_eq_of_le hs with hs' | hs'
    · exact .of_lt (measLt_of_s ht hs')
    · rcases lt_or_eq_of_le hr with hr' | hr'
      · exact .of_lt (measLt_of_r ht hs' hr')
      · rcases lt_or_eq_of_le hc with hc' | hc'
        · exact .of_lt (measLt_of_c ht hs' hr' hc')
        · exact Or.inl (by
            cases m
            cases m'
            simp_all)
  · exact .of_lt (measLt_of_t ht)

/-- **The measure drops when the fourth component does** and the first three do not grow: this is
what `Constrain` produces. -/
theorem measLt_of_le_of_lt_c {m m' : MeasC S α ι} (ht : MultiLe R m.tPart m'.tPart)
    (hs : m.sPart ≤ m'.sPart) (hr : m.rPart ≤ m'.rPart) (hc : m.cPart < m'.cPart) :
    MeasLt R m m' := by
  rcases ht with ht | ht
  · rcases lt_or_eq_of_le hs with hs' | hs'
    · exact measLt_of_s ht hs'
    · rcases lt_or_eq_of_le hr with hr' | hr'
      · exact measLt_of_r ht hs' hr'
      · exact measLt_of_c ht hs' hr' hc
  · exact measLt_of_t ht

/-- **And when the third does**, which is what `Relate` produces. -/
theorem measLt_of_le_of_lt_r {m m' : MeasC S α ι} (ht : MultiLe R m.tPart m'.tPart)
    (hs : m.sPart ≤ m'.sPart) (hr : m.rPart < m'.rPart) : MeasLt R m m' := by
  rcases ht with ht | ht
  · rcases lt_or_eq_of_le hs with hs' | hs'
    · exact measLt_of_s ht hs'
    · exact measLt_of_r ht hs' hr
  · exact measLt_of_t ht

variable [Kinds S] [DecidableEq (Sigma α)] [Fintype ι]

/-- **`m_c(λ, Σ)`**: the measure of a pair, as §4.4 defines it. -/
noncomputable def measOf (R : Rules S α) (rc : Subst S α α)
    (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : XSystem S α ι) : MeasC S α ι :=
  ⟨tMulti R lv Γ, sCount Γ, rFun Γ rc lv, cCount Γ⟩

end MeasC

end Procedure
