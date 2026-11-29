import Compute.Unify
import Procedure.Diagonal

/-!
# The unifier the construction records

§4.4's cases that unify read their unifier at `exists_mgu`, an abstract existence: *some* most
general unifier, with *some* listing of its support. That is not enough for the search, which
records the support the way §2.2's algorithm produces it; and the two readings may differ by more
than an order, a variable-variable equation having two unifiers, one per orientation — which for the
two `Context` rules is the difference between meeting their premise `hμfix` and not.

So the construction has to name the algorithm, and this file is the bridge: `exists_unifier_of_…`'s
list of side conditions, read at the substitution and the record list `unify` computes.

It sits between the two sides of the development for that reason — §2.2's algorithm is a
preliminary, and `Procedure`'s own construction needs it — so both the enumerators of
`Compute/Steps.lean` and the chapter's `Context` case read their unifier from here.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [DecidableEq (Sigma α)]

/-- The variables of the unification problem a pair of values poses, at one index, are the two
values' own — there being one index. -/
theorem mem_vars_of_mem_eqnVars_single [Subsingleton ι] {τ : S.Srt} (u v : Val S α ι τ) (i₀ : ι)
    {p : Sigma α} (hp : p ∈ eqnVars [(⟨τ, u i₀, v i₀⟩ : Rule S α)]) :
    p ∈ Val.vars u ∪ Val.vars v := by
  rw [eqnVars_cons, eqnVars_nil] at hp
  simp only [Finset.union_empty, Finset.mem_union] at hp
  rcases hp with hp | hp
  · exact Or.inl (by rw [vars_eq_varFinset u i₀]; exact hp)
  · exact Or.inr (by rw [vars_eq_varFinset v i₀]; exact hp)

section Problem

variable [DecidableEq S.Op] [Inhabited ι]

/-- The unification problem an equation poses: one equation, there being one index. -/
def eqnOf {τ : S.Srt} (u v : Val S α ι τ) : Eqns S α := [⟨τ, u default, v default⟩]

/-! ### The unifier the construction records

`exists_unifier_of_isubst_eq` builds the datum a rule that unifies needs from `exists_mgu`, an
abstract existence: *some* most general unifier, with *some* listing of its support. That is not
enough for the search, which records the support the way layer 2's algorithm produces it; and the
two readings may differ by more than an order, a variable-variable equation having two unifiers, one
per orientation.

So the construction has to take layer 2's own answer, and this is that reading of
`exists_unifier_of_isubst_eq`: the same list of side conditions, at the substitution and the record
list `unify` computes.
-/

/-- **The unifier the rules ask for is one layer 2 computes**, as soon as the assignment identifies
the two values: the algorithm answers with a most general unifier, whose support and images lie
inside the two values' variables (§4.1's convention in both halves), whose records are listed
without repetition, and which the assignment absorbs. -/
theorem exists_unify_of_isubst_eq [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {τ : S.Srt} {u v : Val S α ι τ} (heq : Val.isubst lv u = Val.isubst lv v) :
    ∃ σ : Assoc S α, unify (eqnOf u v) [] = .success σ ∧
      Val.isubst (diag (Assoc.toSubst σ)) u = Val.isubst (diag (Assoc.toSubst σ)) v ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, p ∈ Val.vars u ∪ Val.vars v) ∧ (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        q ∈ Val.vars u ∪ Val.vars v) ∧
      compFo (Assoc.toSubst σ) lv = lv ∧
      ∀ i : ι, Mgu (Assoc.toSubst σ) [(⟨τ, u i, v i⟩ : Rule S α)] := by
  -- the assignment unifies the problem, read at the one index
  have hunif : ∀ i : ι, UnifiesAll (fun υ y => lv υ y i) (eqnOf u v) := by
    intro i e he
    rw [eqnOf, List.mem_singleton] at he
    subst he
    rw [show (fun (υ : S.Srt) (z : α υ) => lv υ z i) = fun υ z => lv υ z (default : ι) from
      funext fun υ => funext fun z => by rw [Subsingleton.elim i (default : ι)]]
    exact (isubst_eq_iff (default : ι)).mp heq
  -- so what the algorithm answers is not a failure
  cases hans : unify (eqnOf u v) [] with
  | fail =>
    exact absurd ⟨hunif (default : ι), solves_nil _⟩
      (unify_fail (eqnOf u v) [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨σ, rfl, ?_,
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => mem_vars_of_mem_eqnVars_single u v default (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq =>
        mem_vars_of_mem_eqnVars_single u v default (himgIn p (unify_dom_subset hans hp) q hq),
      compFo_of_mgu hmgu hunif, fun i => ?_⟩
    · exact (isubst_diag_eq_iff (default : ι)).mpr (hmgu.unifies _ (List.mem_cons_self ..))
    · rw [val_apply_eq u i (default : ι), val_apply_eq v i (default : ι)]
      exact hmgu

/-- **The same for a *system* of value equations**, which is what the two `Context` rules unify:
their premise runs over the decomposition's `lᵢ`, and with one index each pair is one first-order
equation, so §2.2's algorithm applies to the list unchanged — and the records it makes are the list
those rules keep. -/
theorem exists_unify_of_isubst_eqs [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (heq : ∀ e ∈ es, Val.isubst lv e.2.1 = Val.isubst lv e.2.2) :
    ∃ σ : Assoc S α,
      unify (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) []
        = .success σ ∧
      (∀ e ∈ es, Val.isubst (diag (Assoc.toSubst σ)) e.2.1
        = Val.isubst (diag (Assoc.toSubst σ)) e.2.2) ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ Val.vars e.2.1 ∪ Val.vars e.2.2) ∧
      (∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
        (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) →
          compFo (Assoc.toSubst σ) lv₂ = lv₂) ∧
      ∀ i : ι, Mgu (Assoc.toSubst σ) (es.map fun e => (⟨e.1, e.2.1 i, e.2.2 i⟩ : Rule S α)) := by
  classical
  set eqs : Eqns S α :=
    es.map (fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) with heqs
  have hmemvars : ∀ p : Sigma α,
      p ∈ eqnVars eqs ↔ ∃ e ∈ es, p ∈ Val.vars e.2.1 ∪ Val.vars e.2.2 := by
    rw [heqs]
    exact mem_eqnVars_map_iff es (default : ι)
  -- every assignment that identifies the pairs unifies the problem, read at the one index
  have hunif : ∀ lv₂ : ∀ τ : S.Srt, α τ → Val S α ι τ,
      (∀ e ∈ es, Val.isubst lv₂ e.2.1 = Val.isubst lv₂ e.2.2) → ∀ i : ι,
      UnifiesAll (fun υ y => lv₂ υ y i) eqs := by
    intro lv₂ heq₂ i e he
    rw [heqs] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [show (fun (υ : S.Srt) (z : α υ) => lv₂ υ z i) = fun υ z => lv₂ υ z (default : ι) from
      funext fun υ => funext fun z => by rw [Subsingleton.elim i (default : ι)]]
    exact (isubst_eq_iff (default : ι)).mp (heq₂ e' he')
  cases hans : unify eqs [] with
  | fail =>
    exact absurd ⟨hunif lv heq (default : ι), solves_nil _⟩
      (unify_fail eqs [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨σ, rfl, fun e he => ?_,
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => (hmemvars p).mp (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq => (hmemvars q).mp (himgIn p (unify_dom_subset hans hp) q hq),
      fun lv₂ heq₂ => compFo_of_mgu hmgu (hunif lv₂ heq₂), fun i => ?_⟩
    · refine (isubst_diag_eq_iff (default : ι)).mpr
        (hmgu.unifies (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α) ?_)
      rw [heqs]
      exact List.mem_map.mpr ⟨e, he, rfl⟩
    · rw [Subsingleton.elim i (default : ι), ← heqs]
      exact hmgu



/-- **And on a *matching* problem its answer fixes the system.** This is the premise `hμfix` that
only the two `Context` rules carry, read at the computed unifier: when the pairs have a common
matcher — each left side's instance being the right side — §2.2's algorithm records only variables
of the left sides (`unify_dom_notMem_of_match`), and those are the rule's, fresh for the system. -/
theorem toSubst_eq_var_of_match [Subsingleton ι] {V : Set (Sigma α)} {σ : Assoc S α}
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (hans : unify
        (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) []
      = .success σ)
    (hlhs : ∀ e ∈ es, ∀ p ∈ Val.vars e.2.1, p ∉ V)
    (hrhs : ∀ e ∈ es, ∀ p ∈ Val.vars e.2.2, p ∈ V)
    (hmatch : ∃ ν : Subst S α α, ∀ e ∈ es,
      (e.2.1 (default : ι)).subst ν = e.2.2 (default : ι)) :
    ∀ p ∈ V, Assoc.toSubst σ p.1 p.2 = Term.var p.2 := by
  classical
  obtain ⟨ν, hν⟩ := hmatch
  -- the matcher trimmed to the identity on the system, which the left sides do not see
  obtain ⟨ν', hν'fix, hν'out⟩ : ∃ ν' : Subst S α α,
      (∀ p : Sigma α, p ∈ V → ν' p.1 p.2 = Term.var p.2) ∧
      ∀ p : Sigma α, p ∉ V → ν' p.1 p.2 = ν p.1 p.2 := by
    refine ⟨fun τ z => if (⟨τ, z⟩ : Sigma α) ∈ V then Term.var z else ν τ z, fun p hp => ?_,
      fun p hp => ?_⟩
    · dsimp only
      split_ifs with hc
      · rfl
      · exact absurd hp hc
    · dsimp only
      split_ifs with hc
      · exact absurd hc hp
      · rfl
  have hν'rhs : ∀ e ∈ es, (e.2.2 (default : ι)).subst ν' = e.2.2 (default : ι) :=
    fun e he => Term.subst_eq_self_of_eq_var fun p hp => hν'fix p (hrhs e he p (by
      rw [vars_eq_varFinset e.2.2 (default : ι)]
      exact hp))
  have hν'lhs : ∀ e ∈ es, (e.2.1 (default : ι)).subst ν' = (e.2.1 (default : ι)).subst ν :=
    fun e he => Term.subst_congr fun p hp =>
      hν'out p (hlhs e he p (by rw [vars_eq_varFinset e.2.1 (default : ι)]; exact hp))
  -- so it is a unifier of the problem the algorithm answers, and fixes every right side
  have hunif : UnifiesAll ν'
      (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    change (e'.2.1 (default : ι)).subst ν' = (e'.2.2 (default : ι)).subst ν'
    rw [hν'lhs e' he', hν'rhs e' he', hν e' he']
  have hrhs' : ∀ e ∈ (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ :
      Rule S α)), ∀ p ∈ e.2.2.varFinset, p ∈ V := by
    intro e he p hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hrhs e' he' p (by rw [vars_eq_varFinset e'.2.2 (default : ι)]; exact hp)
  have hdom := unify_dom_notMem_of_match hν'fix _ [] σ hans hunif hrhs' (by simp)
  exact fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom fun hc => hdom p hc hp

end Problem

/-! ## Eager first-order substitution

Over a single index (`Subsingleton ι`), `XItem.substFo` stores `Val.isubst (diag μ) t` — a closure
that re-runs `Term.subst` on every access to `t ()` and stacks linearly with the number of
unifications along a derivation. Evaluating `(t default).subst μ` strictly once per item (and
skipping the pass outright when the unifier `σ` is empty) gives the same system propositionally. -/

section EagerSubst

variable [Inhabited ι]

omit [DecidableEq (Sigma α)] in
/-- Eager first-order substitution on a single item. -/
def xItemSubstFoEager (μ : Subst S α α) : XItem S α ι → XItem S α ι
  | .pub w => .pub w
  | .ded X t => let t' := (t default).subst μ; .ded X fun _ => t'
  | .eq u v =>
    let u' := (u default).subst μ
    let v' := (v default).subst μ
    .eq (fun _ => u') (fun _ => v')
  | .neq u v =>
    let u' := (u default).subst μ
    let v' := (v default).subst μ
    .neq (fun _ => u') (fun _ => v')
  | .know M t => let t' := (t default).subst μ; .know M fun _ => t'
  | .eqn Zs M N => .eqn Zs M N
  | .norm t => let t' := (t default).subst μ; .norm fun _ => t'
  | .solFo x t => let t' := (t default).subst μ; .solFo x fun _ => t'
  | .solSo X M => .solSo X M

omit [DecidableEq (Sigma α)] in
/-- Eager first-order substitution on a system. -/
def xSubstFoEager (μ : Subst S α α) (Γ : XSystem S α ι) : XSystem S α ι :=
  Γ.map (xItemSubstFoEager μ)

/-- Eager first-order substitution by an association list, short-circuiting the empty unifier. -/
def xSubstFoAssoc (σ : Assoc S α) (Γ : XSystem S α ι) : XSystem S α ι :=
  match σ with
  | [] => Γ
  | _ => xSubstFoEager (Assoc.toSubst σ) Γ

omit [DecidableEq (Sigma α)] in
theorem xItemSubstFoEager_eq [Subsingleton ι] (μ : Subst S α α) (it : XItem S α ι) :
    xItemSubstFoEager μ it = XItem.substFo μ it := by
  have hval : ∀ {τ : S.Srt} (t : Val S α ι τ),
      (fun _ : ι => (t default).subst μ) = Val.isubst (Procedure.diag μ) t := by
    intro τ t
    funext i
    simp only [Val.isubst, Procedure.diag, Subsingleton.elim i default]
  cases it <;> simp only [xItemSubstFoEager, XItem.substFo, hval]

omit [DecidableEq (Sigma α)] in
theorem xSubstFoEager_eq [Subsingleton ι] (μ : Subst S α α) (Γ : XSystem S α ι) :
    xSubstFoEager μ Γ = xSubstFo μ Γ := by
  unfold xSubstFoEager xSubstFo
  exact List.map_congr_left fun it _ => xItemSubstFoEager_eq μ it

theorem xSubstFoAssoc_eq [Subsingleton ι] (σ : Assoc S α) (Γ : XSystem S α ι) :
    xSubstFoAssoc σ Γ = xSubstFo (Assoc.toSubst σ) Γ := by
  cases σ with
  | nil =>
    have hid : ∀ it : XItem S α ι, XItem.substFo (Assoc.toSubst ([] : Assoc S α)) it = it := by
      intro it
      have hval : ∀ {τ : S.Srt} (t : Val S α ι τ),
          Val.isubst (Procedure.diag (Assoc.toSubst ([] : Assoc S α))) t = t := by
        intro τ t
        funext i
        exact Term.subst_eq_self_of_eq_var fun _ _ => rfl
      cases it <;> simp only [XItem.substFo, hval]
    simp only [xSubstFoAssoc, xSubstFo]
    rw [List.map_congr_left (fun it _ => hid it), List.map_id']
  | cons p rest =>
    exact xSubstFoEager_eq (Assoc.toSubst (p :: rest)) Γ

end EagerSubst

end Compute
