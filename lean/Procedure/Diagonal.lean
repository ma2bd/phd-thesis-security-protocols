import Procedure.Extended

/-!
# Packaging most general unifiers for Chapter 4's rules

The rules that unify — `Project`, `Constrain`, `Narrowing` and the two `Context` rules — ask for a
first-order substitution `μ` that unifies one or more pairs of terms, together with its listed
support `xs` and the side conditions of §4.1. This file packages §2.2's most general unifier
(`exists_mgu`) into the exact shape those rules expect.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type}

section Unifier

/-- **The unifier the rules ask for exists**, as soon as the assignment identifies the two terms.
§2.2's algorithm gives a most general unifier whose support *and* images lie inside the two terms'
variables — §4.1's convention in both halves — and its support, listed, is the `xs` the rules
record. What comes out is exactly the list of side conditions `XStep.project`, `XMainStep.constrain`
and their fellows carry, the last clause being the one they ask of the *assignment*: it absorbs the
unifier (`compFo_of_mgu`), so the rules that unify do not move the values. -/
theorem exists_unifier_of_subst_eq [DecidableEq (Sigma α)]
    {lv : Subst S α α} {τ : S.Srt} {u v : Term S α τ}
    (heq : u.subst lv = v.subst lv) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      u.subst μ = v.subst μ ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ ↑u.varFinset ∪ ↑v.varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ ↑u.varFinset ∪ ↑v.varFinset) ∧
      compFo μ lv = lv ∧ Mgu μ [(⟨τ, u, v⟩ : Rule S α)] := by
  classical
  set eqs : List (Rule S α) := [(⟨τ, u, v⟩ : Rule S α)] with heqs
  have hvars : ∀ p : Sigma α, p ∈ eqnVars eqs ↔ p ∈ ↑u.varFinset ∪ ↑v.varFinset := by
    intro p
    rw [heqs, eqnVars_cons]
    simp [eqnVars]
  have hunif : UnifiesAll lv eqs := by
    intro e he
    rw [List.mem_singleton.mp he]
    exact heq
  obtain ⟨μ, hm, hsupp, himg, -⟩ := exists_mgu ⟨_, hunif⟩
  refine ⟨μ, ((eqnVars eqs).filter fun p => μ p.1 p.2 ≠ Term.var p.2).toList,
    hm.unifies _ (List.mem_singleton_self _),
    fun p hp => ?_, fun p hp => ?_, Finset.nodup_toList _, fun p hp q hq => ?_,
    fun p hp q hq => ?_, compFo_of_mgu hm hunif, hm⟩
  · by_cases hpv : p ∈ eqnVars eqs
    · by_contra hc
      exact hp (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hpv, hc⟩))
    · exact hsupp p hpv
  · exact (hvars p).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
  · obtain ⟨hpv, hpne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    intro hcq
    obtain ⟨-, hqne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hcq)
    exact hqne (Term.eq_var_of_subst_eq_self (hm.idempotent p.1 p.2) q hq)
  · exact (hvars q).mp
      (himg p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1 q hq)

/-- **The matcher extends the assignment to the rewrite rule's own variables**, and then the value
of an environment rule and the part of the rule it matched are identified — which is what the
unifier of a `Narrowing` or `Context` step is taken of (the thesis' `t_{jᵢ}λ = lᵢμ₀`). Freshness
makes the two sides independent: the value's variables are the system's, the matched term's are the
rule's. -/
theorem subst_updVars_eq_of_match [DecidableEq (Sigma α)]
    {lv : Subst S α α} {V : Finset (Sigma α)} {σ : Subst S α α}
    {τ : S.Srt} {t m : Term S α τ} (ht : ∀ p ∈ t.varFinset, p ∉ V)
    (hm : ∀ p ∈ m.varFinset, p ∈ V) (heq : t.subst lv = m.subst σ) :
    t.subst (updVars lv V σ) = m.subst (updVars lv V σ) := by
  rw [subst_updVars_of_not_mem ht, subst_updVars_of_subset hm, heq]

/-- **The variables of the problem a list of pairs poses are the pairs' own.** -/
theorem mem_eqnVars_map_iff [DecidableEq (Sigma α)]
    (es : List ((τ : S.Srt) × Term S α τ × Term S α τ)) (p : Sigma α) :
    p ∈ eqnVars (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) ↔
      ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset := by
  rw [mem_eqnVars_iff]
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact ⟨e', he', by simpa using hp⟩
  · rintro ⟨e, he, hp⟩
    exact ⟨⟨e.1, e.2.1, e.2.2⟩, List.mem_map.mpr ⟨e, he, rfl⟩, by simpa using hp⟩

/-- **The same for a *system* of term equations, read off a most general unifier of it.** The two
`Context` rules unify `n` pairs at once (their premise `hunif` runs over the decomposition's `lᵢ`).
Everything the rules then read off the unifier — support, images, absorption and most generality —
comes from three facts about it and nothing else: that it is most general, and that its support and
its images stay inside the problem's variables. -/
theorem unifier_data_of_mgu [DecidableEq (Sigma α)]
    (es : List ((τ : S.Srt) × Term S α τ × Term S α τ)) (μ : Subst S α α)
    (hm : Mgu μ (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)))
    (hsupp : μ.SuppIn (eqnVars (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α))))
    (himg : μ.ImgIn (eqnVars (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)))) :
    ∃ xs : List (Sigma α),
      (∀ e ∈ es, e.2.1.subst μ = e.2.2.subst μ) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧
      (∀ lv₂ : Subst S α α, (∀ e ∈ es, e.2.1.subst lv₂ = e.2.2.subst lv₂) →
        compFo μ lv₂ = lv₂) ∧
      Mgu μ (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) := by
  classical
  set eqs : List (Rule S α) := es.map (fun e => ⟨e.1, e.2.1, e.2.2⟩) with heqs
  have hvars : ∀ p : Sigma α,
      p ∈ eqnVars eqs ↔ ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset := by
    rw [heqs]
    exact mem_eqnVars_map_iff es
  refine ⟨((eqnVars eqs).filter fun p => μ p.1 p.2 ≠ Term.var p.2).toList,
    fun e he => hm.unifies ⟨e.1, e.2.1, e.2.2⟩ (by rw [heqs]; exact List.mem_map.mpr ⟨e, he, rfl⟩),
    fun p hp => ?_, fun p hp => ?_, Finset.nodup_toList _, fun p hp q hq => ?_,
    fun p hp q hq => ?_, fun lv₂ heq₂ => compFo_of_mgu hm fun e he => ?_, hm⟩
  · by_cases hpv : p ∈ eqnVars eqs
    · by_contra hc
      exact hp (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hpv, hc⟩))
    · exact hsupp p hpv
  · exact (hvars p).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
  · obtain ⟨hpv, hpne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    intro hcq
    obtain ⟨-, hqne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hcq)
    exact hqne (Term.eq_var_of_subst_eq_self (hm.idempotent p.1 p.2) q hq)
  · exact (hvars q).mp (himg p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1 q hq)
  · rw [heqs] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact heq₂ e' he'

/-- **And such a unifier always exists**: §2.2's algorithm on the list, which is what the rules'
construction used before a `Context` step was made to choose the oriented one. -/
theorem exists_unifier_of_subst_eqs [DecidableEq (Sigma α)]
    {lv : Subst S α α} (es : List ((τ : S.Srt) × Term S α τ × Term S α τ))
    (heq : ∀ e ∈ es, e.2.1.subst lv = e.2.2.subst lv) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      (∀ e ∈ es, e.2.1.subst μ = e.2.2.subst μ) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧
      (∀ lv₂ : Subst S α α, (∀ e ∈ es, e.2.1.subst lv₂ = e.2.2.subst lv₂) →
        compFo μ lv₂ = lv₂) ∧
      Mgu μ (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) := by
  classical
  have hunif : UnifiesAll lv (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact heq e' he'
  obtain ⟨μ, hm, hsupp, himg, -⟩ := exists_mgu ⟨_, hunif⟩
  obtain ⟨xs, h⟩ := unifier_data_of_mgu es μ hm hsupp himg
  exact ⟨μ, xs, h⟩

end Unifier

end Procedure
