import Specification.Positive

/-!
# The reductions of §3.5.2

`prop:reduc_unif`: an `E`-unification problem between public terms is solvable exactly when the
intruder constraint system it becomes is satisfiable. The system has an empty frame, one
deducibility constraint per variable — all of arity `0`, so their recipes are *closed* public terms
— and the equation itself.

The thesis reads the problem as one of `E`-unification over the public symbols, and says that
a solution may then be taken with closed public values "par renommage": the variables left in
the image of a unifier are replaced by public constants, of which the signature has infinitely
many of each sort. That is the only content of the proof, and it is what the second direction
below does.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- One deducibility constraint per variable. -/
def dedList (xs : List (Sigma α)) : CSystem S α Unit := xs.map fun q => Item.ded q.2

@[simp] theorem dedList_append (xs : List (Sigma α)) (q : Sigma α) :
    dedList (xs ++ [q]) = dedList xs ++ [Item.ded q.2] := by simp [dedList]

@[simp] theorem csPars_dedList (xs : List (Sigma α)) :
    csPars (dedList (S := S) xs) = ∅ := by
  induction xs using List.reverseRecOn with
  | nil => simp [dedList]
  | append_singleton xs q ih => simp [ih]

@[simp] theorem csBound_dedList (xs : List (Sigma α)) :
    csBound (dedList (S := S) xs) = {p | p ∈ xs} := by
  induction xs using List.reverseRecOn with
  | nil => ext p; simp [dedList, csBound]
  | append_singleton xs q ih =>
    ext p
    simp only [dedList_append, csBound_append, Set.mem_union, ih, csBound_ded,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_append, List.mem_singleton]

section Unif

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- Outside the variables it constrains, the first-order solution is the identity. -/
theorem fo_dedList_outside {xs : List (Sigma α)} {ν : S.Srt} {x : α ν}
    (h : (⟨ν, x⟩ : Sigma α) ∉ xs) : fo θ (dedList (S := S) xs) ν x = fun _ => .var x := by
  refine fo_id_outside ?_
  rw [csBound_dedList]
  exact h

/-- On them it is the recipe itself, the frame being empty. -/
theorem fo_dedList_mem {xs : List (Sigma α)} (hcl : ∀ q ∈ xs, (θ q.1 q.2).varFinset = ∅) :
    ∀ q ∈ xs, fo θ (dedList (S := S) xs) q.1 q.2 = fun _ => θ q.1 q.2 := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs q ih =>
    intro r hr
    have hclxs : ∀ q' ∈ xs, (θ q'.1 q'.2).varFinset = ∅ := fun q' hq' => hcl q' (by simp [hq'])
    rcases List.mem_append.mp hr with hr | hr
    · by_cases hrq : r = q
      · subst hrq
        rw [dedList_append, fo_append_ded, updSubst_self]
        exact funext fun _ => subst_eq_self_of_varFinset_empty (hcl r (by simp)) _
      · rw [dedList_append, fo_append_ded, updSubst_of_ne _ _ _ _ (by
          intro hc; exact hrq (by cases r; cases q; simpa using hc)), ih hclxs r hr]
    · obtain rfl : r = q := by simpa using hr
      rw [dedList_append, fo_append_ded, updSubst_self]
      exact funext fun _ => subst_eq_self_of_varFinset_empty (hcl r (by simp)) _

variable [Kinds S] {E : Rules S α}

/-- The system an `E`-unification problem becomes. -/
def unifSystem (xs : List (Sigma α)) {τ : S.Srt} (u v : Term S α τ) : CSystem S α Unit :=
  dedList xs ++ [Item.eq (fun _ => u) (fun _ => v)]

/-- Solving the deducibility constraints of an empty frame is giving each variable a closed
public term. -/
theorem Sol_dedList_iff {xs : List (Sigma α)} :
    Sol E (dedList (S := S) xs) θ ↔
      ∀ q ∈ xs, PubTerm (θ q.1 q.2) ∧ (θ q.1 q.2).varFinset = ∅ := by
  induction xs using List.reverseRecOn with
  | nil => simp [dedList]
  | append_singleton xs q ih =>
    rw [dedList_append, Sol_snoc, ih, ItemOk, Recipe, csPars_dedList]
    constructor
    · rintro ⟨h, hp, hv⟩ r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h r hr
      · obtain rfl : r = q := by simpa using hr
        exact ⟨hp, by simpa using hv⟩
    · intro h
      exact ⟨fun r hr => h r (by simp [hr]), (h q (by simp)).1,
        by simpa using (h q (by simp)).2⟩

/-- **`prop:reduc_unif`**: an `E`-unification problem between public terms is solvable by a public
substitution exactly when the system it becomes is satisfiable. -/
theorem satisfiable_unifSystem_iff (hinf : FreeConstsInfinite E) {τ : S.Srt}
    {u v : Term S α τ} {xs : List (Sigma α)}
    (hu : ∀ q ∈ u.varFinset, q ∈ xs) (hv : ∀ q ∈ v.varFinset, q ∈ xs) :
    Satisfiable E (unifSystem xs u v) ↔
      ∃ σ : Subst S α α, (∀ (ν : S.Srt) (x : α ν), PubTerm (σ ν x)) ∧
        Conv E (u.subst σ) (v.subst σ) := by
  constructor
  · rintro ⟨θ₀, hsol⟩
    rw [unifSystem, Sol_snoc] at hsol
    obtain ⟨hded, heq⟩ := hsol
    have hcl := Sol_dedList_iff.mp hded
    have hfo : ∀ (ν : S.Srt) (x : α ν), (⟨ν, x⟩ : Sigma α) ∈ xs →
        fo θ₀ (dedList xs) ν x = fun _ => θ₀ ν x :=
      fun ν x hx => fo_dedList_mem (fun q hq => (hcl q hq).2) ⟨ν, x⟩ hx
    refine ⟨fun ν x => fo θ₀ (dedList xs) ν x (), fun ν x => ?_, ?_⟩
    · by_cases hx : (⟨ν, x⟩ : Sigma α) ∈ xs
      · simp only [hfo ν x hx]
        exact (hcl ⟨ν, x⟩ hx).1
      · simp only [fo_dedList_outside (θ := θ₀) hx]
        exact pubTerm_var x
    · rw [ItemOk] at heq
      exact heq ()
  · rintro ⟨σ, hpub, hconv⟩
    classical
    obtain ⟨close, hclosePub, hcloseCl⟩ :
        ∃ close : Subst S α α, (∀ (ν : S.Srt) (x : α ν), PubTerm (close ν x)) ∧
          ∀ (ν : S.Srt) (x : α ν), (close ν x).varFinset = ∅ := by
      choose c hcpub hcar hcsort _ _ using fun ν : S.Srt => exists_fresh_freeConst hinf ∅ ν
      exact ⟨fun ν _ => constTerm (hcar ν) (hcsort ν),
        fun ν _ g hg => eq_of_occurs_constTerm (hcar ν) (hcsort ν) hg ▸ hcpub ν,
        fun ν _ => varFinset_constTerm _ _⟩
    obtain ⟨θ₀, hθdef⟩ : ∃ θ₀ : Subst S α α,
        ∀ (ν : S.Srt) (x : α ν), θ₀ ν x = (σ ν x).subst close := ⟨_, fun _ _ => rfl⟩
    have hθpub : ∀ (ν : S.Srt) (x : α ν), PubTerm (θ₀ ν x) := fun ν x => by
      rw [hθdef]
      exact (hpub ν x).subst hclosePub
    have hθcl : ∀ (ν : S.Srt) (x : α ν), (θ₀ ν x).varFinset = ∅ := fun ν x => by
      rw [hθdef, Term.varFinset_subst]
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      rw [Finset.mem_biUnion] at hz
      obtain ⟨w, -, hz⟩ := hz
      rw [hcloseCl] at hz
      exact Finset.notMem_empty z hz
    have hfo := fo_dedList_mem (θ := θ₀) (xs := xs) fun q _ => hθcl q.1 q.2
    refine ⟨θ₀, ?_⟩
    rw [unifSystem, Sol_snoc]
    refine ⟨Sol_dedList_iff.mpr fun q _ => ⟨hθpub q.1 q.2, hθcl q.1 q.2⟩, ?_⟩
    rw [ItemOk]
    intro i
    have hsub : ∀ w : Term S α τ, (∀ q ∈ w.varFinset, q ∈ xs) →
        w.subst (fun ν y => fo θ₀ (dedList xs) ν y i) = w.subst θ₀ := by
      intro w hw
      refine subst_congr_of_vars fun ν y hy => ?_
      have h1 : fo θ₀ (dedList xs) ν y = fun _ => θ₀ ν y := hfo ⟨ν, y⟩ (hw _ hy)
      simp only [h1]
    have hθeq : θ₀ = fun ν x => (σ ν x).subst close :=
      funext fun ν => funext fun x => hθdef ν x
    have hcl := conv_subst hconv close
    rw [Term.subst_subst, Term.subst_subst, ← hθeq] at hcl
    simp only [Val.isubst]
    rw [hsub u hu, hsub v hv]
    exact hcl

end Unif

end Specification
