import Compute.Unify
import Procedure.Diagonal

/-!
# The unifier the construction records

§4.4's cases that unify read their unifier at `exists_mgu`, an abstract existence: *some* most
general unifier, with *some* listing of its support. Finding 140 says that is not enough for the
search, which records the support the way §2.2's algorithm produces it; and the two readings may
differ by more than an order, a variable-variable equation having two unifiers, one per orientation
— which for the two `Context` rules is the difference between meeting their premise `hμfix` and not
(findings 130 and 142).

So the construction has to name the algorithm, and this file is the bridge: `exists_unifier_of_…`'s
list of side conditions, read at the substitution and the record list `unify` computes. The fuel is
a bound rather than a parameter (`unify_mono`), which is what lets one supply serve every step of a
derivation.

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
abstract existence: *some* most general unifier, with *some* listing of its support. Finding 140
says that is not enough for the search, which records the support the way layer 2's algorithm
produces it; and the two readings may differ by more than an order, a variable-variable equation
having two unifiers, one per orientation.

So the construction has to take layer 2's own answer, and this is that reading of
`exists_unifier_of_isubst_eq`: the same list of side conditions, at the substitution and the record
list `unify` computes. The fuel is a bound rather than a parameter (`unify_mono`), which is what
lets one supply serve every step of a derivation.
-/

/-- **The unifier the rules ask for is one layer 2 computes**, as soon as the assignment identifies
the two values: at every large enough fuel the algorithm answers with a most general unifier, whose
support and images lie inside the two values' variables (§4.1's convention in both halves), whose
records are listed without repetition, and which the assignment absorbs. -/
theorem exists_unify_of_isubst_eq [Subsingleton ι] {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {τ : S.Srt} {u v : Val S α ι τ} (heq : Val.isubst lv u = Val.isubst lv v) :
    ∃ (N : Nat) (σ : Assoc S α), (∀ n, N ≤ n → unify n (eqnOf u v) [] = .success σ) ∧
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
  -- so some fuel answers, and what it answers is not a failure
  obtain ⟨N, hN⟩ := exists_unify (eqnVars (eqnOf u v)).card (eqnOf u v) [] le_rfl
  cases hans : unify N (eqnOf u v) [] with
  | outOfFuel => exact absurd hans hN
  | fail =>
    exact absurd ⟨hunif (default : ι), solves_nil _⟩
      (unify_fail N (eqnOf u v) [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨N, σ, fun n hn => unify_success_mono hn hans, ?_,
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
    ∃ (N : Nat) (σ : Assoc S α),
      (∀ n, N ≤ n → unify n
          (es.map fun e => (⟨e.1, e.2.1 (default : ι), e.2.2 (default : ι)⟩ : Rule S α)) []
        = .success σ) ∧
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
  obtain ⟨N, hN⟩ := exists_unify (eqnVars eqs).card eqs [] le_rfl
  cases hans : unify N eqs [] with
  | outOfFuel => exact absurd hans hN
  | fail =>
    exact absurd ⟨hunif lv heq (default : ι), solves_nil _⟩
      (unify_fail N eqs [] hans fun υ y => lv υ y (default : ι))
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨N, σ, fun n hn => unify_success_mono hn hans, fun e he => ?_,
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
theorem toSubst_eq_var_of_match [Subsingleton ι] {V : Set (Sigma α)} {σ : Assoc S α} {n : Nat}
    (es : List ((τ : S.Srt) × Val S α ι τ × Val S α ι τ))
    (hans : unify n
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
  have hdom := unify_dom_notMem_of_match hν'fix n _ [] σ hans hunif hrhs' (by simp)
  exact fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom fun hc => hdom p hc hp

end Problem

end Compute
