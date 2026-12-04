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
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} [DecidableEq (Sigma α)]

/-- The variables of the unification problem a pair of terms poses are the two terms' own. -/
theorem mem_vars_of_mem_eqnVars_single {τ : S.Srt} (u v : Term S α τ)
    {p : Sigma α} (hp : p ∈ eqnVars [(⟨τ, u, v⟩ : Rule S α)]) :
    p ∈ ↑u.varFinset ∪ ↑v.varFinset := by
  rw [eqnVars_cons, eqnVars_nil] at hp
  simpa using hp

section Problem

variable [DecidableEq S.Op]

/-- The unification problem an equation poses. -/
def eqnOf {τ : S.Srt} (u v : Term S α τ) : Eqns S α := [⟨τ, u, v⟩]

/-- **The unifier the rules ask for is one layer 2 computes**, as soon as the assignment identifies
the two terms: the algorithm answers with a most general unifier, whose support and images lie
inside the two terms' variables (§4.1's convention in both halves), whose records are listed
without repetition, and which the assignment absorbs. -/
theorem exists_unify_of_subst_eq {lv : Subst S α α}
    {τ : S.Srt} {u v : Term S α τ} (heq : u.subst lv = v.subst lv) :
    ∃ σ : Assoc S α, unify (eqnOf u v) [] = .success σ ∧
      u.subst (Assoc.toSubst σ) = v.subst (Assoc.toSubst σ) ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, p ∈ ↑u.varFinset ∪ ↑v.varFinset) ∧ (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset,
        q ∈ ↑u.varFinset ∪ ↑v.varFinset) ∧
      compFo (Assoc.toSubst σ) lv = lv ∧
      Mgu (Assoc.toSubst σ) [(⟨τ, u, v⟩ : Rule S α)] := by
  have hunif : UnifiesAll lv (eqnOf u v) := by
    intro e he
    rw [eqnOf, List.mem_singleton] at he
    subst he
    exact heq
  cases hans : unify (eqnOf u v) [] with
  | fail =>
    exact absurd ⟨hunif, solves_nil _⟩ (unify_fail (eqnOf u v) [] hans lv)
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    exact ⟨σ, rfl, hmgu.unifies _ (List.mem_cons_self ..),
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => mem_vars_of_mem_eqnVars_single u v (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq =>
        mem_vars_of_mem_eqnVars_single u v (himgIn p (unify_dom_subset hans hp) q hq),
      compFo_of_mgu hmgu hunif, hmgu⟩

/-- **The same for a *system* of term equations**, which is what the two `Context` rules unify:
their premise runs over the decomposition's `lᵢ`, and §2.2's algorithm applies to the list
unchanged — and the records it makes are the list those rules keep. -/
theorem exists_unify_of_subst_eqs {lv : Subst S α α}
    (es : List ((τ : S.Srt) × Term S α τ × Term S α τ))
    (heq : ∀ e ∈ es, e.2.1.subst lv = e.2.2.subst lv) :
    ∃ σ : Assoc S α,
      unify (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) [] = .success σ ∧
      (∀ e ∈ es, e.2.1.subst (Assoc.toSubst σ) = e.2.2.subst (Assoc.toSubst σ)) ∧
      (∀ p : Sigma α, p ∉ Assoc.dom σ → Assoc.toSubst σ p.1 p.2 = Term.var p.2) ∧
      (∀ p ∈ Assoc.dom σ, ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧
      (Assoc.dom σ).Nodup ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, q ∉ Assoc.dom σ) ∧
      (∀ p ∈ Assoc.dom σ, ∀ q ∈ (Assoc.toSubst σ p.1 p.2).varFinset, ∃ e ∈ es,
        q ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset) ∧
      (∀ lv₂ : Subst S α α,
        (∀ e ∈ es, e.2.1.subst lv₂ = e.2.2.subst lv₂) →
          compFo (Assoc.toSubst σ) lv₂ = lv₂) ∧
      Mgu (Assoc.toSubst σ) (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) := by
  classical
  set eqs : Eqns S α := es.map (fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) with heqs
  have hmemvars : ∀ p : Sigma α,
      p ∈ eqnVars eqs ↔ ∃ e ∈ es, p ∈ ↑e.2.1.varFinset ∪ ↑e.2.2.varFinset := by
    rw [heqs]
    exact mem_eqnVars_map_iff es
  have hunif : ∀ lv₂ : Subst S α α,
      (∀ e ∈ es, e.2.1.subst lv₂ = e.2.2.subst lv₂) → UnifiesAll lv₂ eqs := by
    intro lv₂ heq₂ e he
    rw [heqs] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact heq₂ e' he'
  cases hans : unify eqs [] with
  | fail =>
    exact absurd ⟨hunif lv heq, solves_nil _⟩ (unify_fail eqs [] hans lv)
  | success σ =>
    obtain ⟨hmgu, -, himgIn, -, -⟩ := unify_spec hans
    refine ⟨σ, rfl, fun e he => ?_,
      fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom hp,
      fun p hp => (hmemvars p).mp (unify_dom_subset hans hp),
      unify_dom_nodup hans, fun p hp q hq => unify_img_not_mem_dom hans hp hq,
      fun p hp q hq => (hmemvars q).mp (himgIn p (unify_dom_subset hans hp) q hq),
      fun lv₂ heq₂ => compFo_of_mgu hmgu (hunif lv₂ heq₂), hmgu⟩
    exact hmgu.unifies (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)
      (by rw [heqs]; exact List.mem_map.mpr ⟨e, he, rfl⟩)

/-- **And on a *matching* problem its answer fixes the system.** This is the premise `hμfix` that
only the two `Context` rules carry, read at the computed unifier: when the pairs have a common
matcher — each left side's instance being the right side — §2.2's algorithm records only variables
of the left sides (`unify_dom_notMem_of_match`), and those are the rule's, fresh for the system. -/
theorem toSubst_eq_var_of_match {V : Set (Sigma α)} {σ : Assoc S α}
    (es : List ((τ : S.Srt) × Term S α τ × Term S α τ))
    (hans : unify (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) [] = .success σ)
    (hlhs : ∀ e ∈ es, ∀ p ∈ e.2.1.varFinset, p ∉ V)
    (hrhs : ∀ e ∈ es, ∀ p ∈ e.2.2.varFinset, p ∈ V)
    (hmatch : ∃ ν : Subst S α α, ∀ e ∈ es, e.2.1.subst ν = e.2.2) :
    ∀ p ∈ V, Assoc.toSubst σ p.1 p.2 = Term.var p.2 := by
  classical
  obtain ⟨ν, hν⟩ := hmatch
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
  have hν'rhs : ∀ e ∈ es, e.2.2.subst ν' = e.2.2 :=
    fun e he => Term.subst_eq_self_of_eq_var fun p hp => hν'fix p (hrhs e he p hp)
  have hν'lhs : ∀ e ∈ es, e.2.1.subst ν' = e.2.1.subst ν :=
    fun e he => Term.subst_congr fun p hp => hν'out p (hlhs e he p hp)
  have hunif : UnifiesAll ν' (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    change e'.2.1.subst ν' = e'.2.2.subst ν'
    rw [hν'lhs e' he', hν'rhs e' he', hν e' he']
  have hrhs' : ∀ e ∈ (es.map fun e => (⟨e.1, e.2.1, e.2.2⟩ : Rule S α)),
      ∀ p ∈ e.2.2.varFinset, p ∈ V := by
    intro e he p hp
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact hrhs e' he' p hp
  have hdom := unify_dom_notMem_of_match hν'fix _ [] σ hans hunif hrhs' (by simp)
  exact fun p hp => Assoc.toSubst_eq_var_of_not_mem_dom fun hc => hdom p hc hp

end Problem

/-! ## Short-circuiting first-order substitution

With `XItem` carrying plain terms directly, `XItem.substFo` is already eager; `xSubstFoAssoc`
additionally skips the pass outright when the unifier `σ` is empty, giving the same system
propositionally. -/

section EagerSubst

omit [DecidableEq (Sigma α)] in
/-- Eager first-order substitution on a single item. -/
def xItemSubstFoEager (μ : Subst S α α) (it : XItem S α) : XItem S α :=
  XItem.substFo μ it

omit [DecidableEq (Sigma α)] in
/-- Eager first-order substitution on a system. -/
def xSubstFoEager (μ : Subst S α α) (Γ : XSystem S α) : XSystem S α :=
  Γ.map (xItemSubstFoEager μ)

/-- Eager first-order substitution by an association list, short-circuiting the empty unifier. -/
def xSubstFoAssoc (σ : Assoc S α) (Γ : XSystem S α) : XSystem S α :=
  match σ with
  | [] => Γ
  | _ => xSubstFoEager (Assoc.toSubst σ) Γ

omit [DecidableEq (Sigma α)] in
theorem xItemSubstFoEager_eq (μ : Subst S α α) (it : XItem S α) :
    xItemSubstFoEager μ it = XItem.substFo μ it := rfl

omit [DecidableEq (Sigma α)] in
theorem xSubstFoEager_eq (μ : Subst S α α) (Γ : XSystem S α) :
    xSubstFoEager μ Γ = xSubstFo μ Γ := rfl

theorem xSubstFoAssoc_eq (σ : Assoc S α) (Γ : XSystem S α) :
    xSubstFoAssoc σ Γ = xSubstFo (Assoc.toSubst σ) Γ := by
  cases σ with
  | nil =>
    have hid : ∀ it : XItem S α, XItem.substFo (Assoc.toSubst ([] : Assoc S α)) it = it := by
      intro it
      have hval : ∀ {τ : S.Srt} (t : Term S α τ),
          t.subst (Assoc.toSubst ([] : Assoc S α)) = t := fun t =>
        Term.subst_eq_self_of_eq_var fun _ _ => rfl
      cases it <;> simp only [XItem.substFo, hval]
    simp only [xSubstFoAssoc, xSubstFo]
    rw [List.map_congr_left (fun it _ => hid it), List.map_id']
  | cons p rest =>
    exact xSubstFoEager_eq (Assoc.toSubst (p :: rest)) Γ

end EagerSubst

end Compute
