import Procedure.Extended

/-!
# Finding 48's bridge: with one index, a value is a term

The rules that unify — `Project`, `Constrain`, `Narrowing` and the two `Context` rules — ask for a
first-order substitution `μ` that unifies two **values**, read diagonally: `t(diag μ) = u(diag μ)`.
That is the thesis' setting, where a value is a term (`ι = Unit`) or a pair of terms only in the
*semantics* of §3.1.4, never in the unification. In this encoding a value is an `ι`-indexed family,
and a diagonal substitution cannot unify two families that differ index by index — so the
step-existence halves, which have to *produce* the unifier, need `ι` to be a subsingleton.

This file is that bridge, and nothing more: with one index a value is its own component, so
unifying values is unifying terms, and `Val.vars` is a `varFinset`. Where the index is needed it is
an argument rather than an instance, so the lemmas apply at whatever index is at hand.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Diagonal

variable [Subsingleton ι]

/-- **A value is constant**, there being one index. -/
theorem val_apply_eq {τ : S.Srt} (u : Val S α ι τ) (i j : ι) : u i = u j := by
  rw [Subsingleton.elim i j]

/-- So it is the diagonal value of its own component. -/
theorem val_eq_diag {τ : S.Srt} (u : Val S α ι τ) (i₀ : ι) : u = fun _ => u i₀ :=
  funext fun j => val_apply_eq u j i₀

/-- And its variables are that component's. -/
theorem vars_eq_varFinset [DecidableEq (Sigma α)] {τ : S.Srt} (u : Val S α ι τ) (i₀ : ι) :
    Val.vars u = ↑(u i₀).varFinset := by
  ext p
  rw [Val.vars, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    rwa [val_apply_eq u j i₀] at hj
  · exact fun hp => ⟨i₀, hp⟩

/-- **Reading a value under an assignment is substituting in its component.** -/
theorem isubst_eq_subst {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} (u : Val S α ι τ)
    (i₀ j : ι) : Val.isubst lv u j = (u i₀).subst fun υ y => lv υ y i₀ := by
  rw [Subsingleton.elim j i₀]
  rfl

/-- **And under a diagonal substitution it is substituting with that substitution.** -/
theorem isubst_diag_eq (μ : Subst S α α) {τ : S.Srt} (u : Val S α ι τ) (i₀ j : ι) :
    Val.isubst (diag μ) u j = (u i₀).subst μ := by
  rw [Subsingleton.elim j i₀]
  rfl

/-- **So unifying two values is unifying their components**: this is what the step-existence halves
need of the unifier, and what lets the mgu of §2.2 be used where the rules ask for a `μ` that
identifies two values. -/
theorem isubst_diag_eq_iff {μ : Subst S α α} {τ : S.Srt} {u v : Val S α ι τ} (i₀ : ι) :
    Val.isubst (diag μ) u = Val.isubst (diag μ) v ↔ (u i₀).subst μ = (v i₀).subst μ := by
  constructor
  · intro h
    have h1 := congrFun h i₀
    rwa [isubst_diag_eq μ u i₀ i₀, isubst_diag_eq μ v i₀ i₀] at h1
  · intro h
    funext j
    rw [isubst_diag_eq μ u i₀ j, isubst_diag_eq μ v i₀ j]
    exact h

/-- The same for an assignment of values, which is the form satisfaction gives it in. -/
theorem isubst_eq_iff {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {u v : Val S α ι τ}
    (i₀ : ι) : Val.isubst lv u = Val.isubst lv v ↔
      (u i₀).subst (fun υ y => lv υ y i₀) = (v i₀).subst fun υ y => lv υ y i₀ := by
  constructor
  · intro h
    have h1 := congrFun h i₀
    rwa [isubst_eq_subst u i₀ i₀, isubst_eq_subst v i₀ i₀] at h1
  · intro h
    funext j
    rw [isubst_eq_subst u i₀ j, isubst_eq_subst v i₀ j]
    exact h

/-- **The unifier the rules ask for exists**, as soon as the assignment identifies the two values.
With one index the problem is a first-order one, so §2.2's algorithm gives a most general unifier
whose support *and* images lie inside the two values' variables — §4.1's convention in both halves
(finding 52) — and its support, listed, is the `xs` the rules record. What comes out is exactly the
list of side conditions `XStep.project`, `XMainStep.constrain` and their fellows carry, the last
clause being the one they ask of the *assignment*: it absorbs the unifier (`compFo_of_mgu`, read at
the one index), so the rules that unify do not move the values. -/
theorem exists_unifier_of_isubst_eq [DecidableEq (Sigma α)] [Nonempty ι]
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {u v : Val S α ι τ}
    (heq : Val.isubst lv u = Val.isubst lv v) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      Val.isubst (diag μ) u = Val.isubst (diag μ) v ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v) ∧
      compFo μ lv = lv ∧ ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)] := by
  classical
  set i₀ := Classical.arbitrary ι with hi₀
  set eqs : List (Rule S α) := [(⟨τ, u i₀, v i₀⟩ : Rule S α)] with heqs
  -- the variables of the problem are the two values'
  have hvars : ∀ p : Sigma α, p ∈ eqnVars eqs ↔ p ∈ Val.vars u ∪ Val.vars v := by
    intro p
    rw [heqs, eqnVars_cons, vars_eq_varFinset u i₀, vars_eq_varFinset v i₀]
    simp [eqnVars]
  -- the assignment is a unifier of it, read at the one index
  have hunif : UnifiesAll (fun υ y => lv υ y i₀) eqs := by
    intro e he
    rw [List.mem_singleton.mp he]
    exact (isubst_eq_iff i₀).mp heq
  obtain ⟨μ, hm, hsupp, himg, -⟩ := exists_mgu ⟨_, hunif⟩
  refine ⟨μ, ((eqnVars eqs).filter fun p => μ p.1 p.2 ≠ Term.var p.2).toList,
    (isubst_diag_eq_iff i₀).mpr (hm.unifies _ (List.mem_singleton_self _)),
    fun p hp => ?_, fun p hp => ?_, Finset.nodup_toList _, fun p hp q hq => ?_,
    fun p hp q hq => ?_, compFo_of_mgu hm fun i => ?_, fun i => ?_⟩
  · -- off the support the unifier is the identity
    by_cases hpv : p ∈ eqnVars eqs
    · by_contra hc
      exact hp (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hpv, hc⟩))
    · exact hsupp p hpv
  · exact (hvars p).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1
  · -- an image mentions no variable of the support, the unifier being idempotent
    obtain ⟨hpv, hpne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
    intro hcq
    obtain ⟨-, hqne⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hcq)
    exact hqne (Term.eq_var_of_subst_eq_self (hm.idempotent p.1 p.2) q hq)
  · exact (hvars q).mp
      (himg p (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).1 q hq)
  · -- the assignment is the *same* unifier at every index, so it absorbs the most general one
    have : (fun (υ : S.Srt) (z : α υ) => lv υ z i) = fun υ z => lv υ z i₀ := by
      funext υ z
      rw [Subsingleton.elim i i₀]
    rw [this]
    exact hunif
  · -- and it is a *most general* unifier of the pair, read at any index — from which finding 89's
    -- reading of it follows, `MguClosed.of_mgu`
    rw [Subsingleton.elim i i₀]
    exact hm

/-- **The matcher extends the assignment to the rewrite rule's own variables**, and then the value
of an environment rule and the part of the rule it matched are identified — which is what the
unifier of a `Narrowing` or `Context` step is taken of (the thesis' `t_{jᵢ}λ = lᵢμ₀`, read as one
equation between *values*). Freshness makes the two sides independent: the value's variables are
the system's, the matched term's are the rule's. -/
theorem isubst_updVars_eq_of_match [DecidableEq (Sigma α)]
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {V : Finset (Sigma α)} {σ : Subst S α α} (i₀ : ι)
    {τ : S.Srt} {t : Val S α ι τ} {m : Term S α τ} (ht : ∀ p ∈ Val.vars t, p ∉ V)
    (hm : ∀ p ∈ m.varFinset, p ∈ V) (heq : Val.isubst lv t i₀ = m.subst σ) :
    Val.isubst (updVars lv V (diag σ)) t
      = Val.isubst (updVars lv V (diag σ)) (fun _ => m) := by
  have hmv : ∀ p ∈ Val.vars (fun _ => m : Val S α ι τ), p ∈ V := by
    intro p hp
    rw [Val.vars, Set.mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    exact hm p (Finset.mem_coe.mp hi)
  rw [isubst_updVars_of_not_mem ht, isubst_updVars_of_subset hmv]
  funext j
  rw [val_apply_eq (Val.isubst lv t) j i₀, heq]
  rfl

/-- **The variables of the problem a list of pairs poses are the pairs' own**, there being one
index. -/
theorem mem_eqnVars_map_iff [DecidableEq (Sigma α)]
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ)) (i₀ : ι) (p : Sigma α) :
    p ∈ eqnVars (es.map fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α)) ↔
      ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 := by
  rw [mem_eqnVars_iff]
  constructor
  · rintro ⟨e, he, hp⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    refine ⟨e', he', ?_⟩
    rw [vars_eq_varFinset e'.2.1 i₀, vars_eq_varFinset e'.2.2 i₀]
    simpa using hp
  · rintro ⟨e, he, hp⟩
    refine ⟨⟨e.1, e.2.1 i₀, e.2.2 i₀⟩, List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [vars_eq_varFinset e.2.1 i₀, vars_eq_varFinset e.2.2 i₀] at hp
    simpa using hp

/-- **The same for a *system* of value equations, read off a most general unifier of it.** The two
`Context` rules unify `n` pairs at once (their premise `hunif` runs over the decomposition's `lᵢ`),
and with one index each pair is one first-order equation, so §2.2's algorithm applies to the list
unchanged. Everything the rules then read off the unifier — support, images, absorption and most
generality at every index — comes from three facts about it and nothing else: that it is most
general, and that its support and its images stay inside the problem's variables. So the step is
stated that way, and *which* most general unifier the layer hands over is left open: `exists_mgu`
gives one always, and `exists_mgu_imgIn` gives the **oriented** one when each left side is an
instance of its right side, which is the choice §4.5 needs a `Context` step to make (finding
130). -/
theorem unifier_data_of_mgu [DecidableEq (Sigma α)]
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ)) (i₀ : ι) (μ : Subst S α α)
    (hm : Mgu μ (es.map fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α)))
    (hsupp : μ.SuppIn (eqnVars (es.map fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α))))
    (himg : μ.ImgIn (eqnVars (es.map fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α)))) :
    ∃ xs : List (Sigma α),
      (∀ e ∈ es, Val.isubst (diag μ) e.2.1 = Val.isubst (diag μ) e.2.2) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) → compFo μ lv₂ = lv₂) ∧
      ∀ i : ι, Mgu μ (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)) := by
  classical
  set eqs : List (Rule S α) := es.map (fun e => ⟨e.1, e.2.1 i₀, e.2.2 i₀⟩) with heqs
  -- the variables of the problem are the pairs'
  have hvars : ∀ p : Sigma α,
      p ∈ eqnVars eqs ↔ ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 := by
    rw [heqs]
    exact mem_eqnVars_map_iff es i₀
  refine ⟨((eqnVars eqs).filter fun p => μ p.1 p.2 ≠ Term.var p.2).toList,
    fun e he => (isubst_diag_eq_iff i₀).mpr (hm.unifies ⟨e.1, e.2.1 i₀, e.2.2 i₀⟩
      (by rw [heqs]; exact List.mem_map.mpr ⟨e, he, rfl⟩)),
    fun p hp => ?_, fun p hp => ?_, Finset.nodup_toList _, fun p hp q hq => ?_,
    fun p hp q hq => ?_, fun lv₂ heq₂ => compFo_of_mgu hm fun i e he => ?_, fun i => ?_⟩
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
  · -- and every assignment that identifies the pairs absorbs the most general unifier
    rw [heqs] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    have h1 := congrFun (heq₂ e' he') i
    rw [Val.isubst, Val.isubst] at h1
    change Term.subst (fun υ z => lv₂ υ z i) (e'.2.1 i₀)
      = Term.subst (fun υ z => lv₂ υ z i) (e'.2.2 i₀)
    rw [val_apply_eq e'.2.1 i₀ i, val_apply_eq e'.2.2 i₀ i]
    exact h1
  · -- and it is a *most general* unifier of the list, read at any index
    rw [Subsingleton.elim i i₀]
    rw [heqs] at hm
    exact hm

/-- **And such a unifier always exists**: §2.2's algorithm on the list, which is what the rules'
construction used before finding 130 asked a `Context` step to choose its unifier. -/
theorem exists_unifier_of_isubst_eqs [DecidableEq (Sigma α)] [Nonempty ι]
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (heq : ∀ e ∈ es, Val.isubst lv e.2.1 = Val.isubst lv e.2.2) :
    ∃ (μ : Subst S α α) (xs : List (Sigma α)),
      (∀ e ∈ es, Val.isubst (diag μ) e.2.1 = Val.isubst (diag μ) e.2.2) ∧
      (∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ xs, ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧ xs.Nodup ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs) ∧
      (∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) → compFo μ lv₂ = lv₂) ∧
      ∀ i : ι, Mgu μ (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)) := by
  classical
  set i₀ := Classical.arbitrary ι with hi₀
  have hunif : UnifiesAll (fun υ y => lv υ y i₀)
      (es.map fun e => (⟨e.1, e.2.1 i₀, e.2.2 i₀⟩ : Rule S α)) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact (isubst_eq_iff i₀).mp (heq e' he')
  obtain ⟨μ, hm, hsupp, himg, -⟩ := exists_mgu ⟨_, hunif⟩
  obtain ⟨xs, h⟩ := unifier_data_of_mgu es i₀ μ hm hsupp himg
  exact ⟨μ, xs, h⟩

end Diagonal

end Procedure
