import Specification.Semantics

/-!
# Process contexts and free variables (§3.2)

The security properties of §3.2 are stated on a protocol `P = C[Q]` presented as a context `C`
filled at the point `Q` where the property is to be observed. This file introduces those contexts,
the set `scope(C)` of variables the context binds at its hole, the free variables of a process, and
**`lem:vars_fill`**:

  `var(C[Q]) = var(C) ∪ (var(Q) - scope(C))`,

together with the criterion for `C[Q]` to be closed that the thesis deduces from it.

`Proc.freeVars` is the set-valued companion of the predicate `Proc.ClosedIn` of
`Specification.Processes`; `Proc.closedIn_iff` identifies the two, so that a closed process is
one with no free variable (`Proc.closed_iff`).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

section Vars

variable [DecidableEq (Sigma α)]

/-- The variables of a value, as a set. -/
def Val.vars {τ : S.Srt} (u : Val S α ι τ) : Set (Sigma α) := ⋃ i, ↑(u i).varFinset

theorem Val.vars_subset_iff {τ : S.Srt} (u : Val S α ι τ) (V : Set (Sigma α)) :
    u.vars ⊆ V ↔ ∀ i, ↑(u i).varFinset ⊆ V := Set.iUnion_subset_iff

/-- The free variables of a process: `input` and `new` bind their variable. -/
def Proc.freeVars : Proc S α ι → Set (Sigma α)
  | .nil => ∅
  | .par P Q => P.freeVars ∪ Q.freeVars
  | .repl P => P.freeVars
  | .input u x P => u.vars ∪ (P.freeVars \ {⟨_, x⟩})
  | .output u v P => u.vars ∪ v.vars ∪ P.freeVars
  | .ite u v P Q => u.vars ∪ v.vars ∪ P.freeVars ∪ Q.freeVars
  | .new x P => P.freeVars \ {⟨_, x⟩}
  | .wait P => P.freeVars

/-- Having no free variable outside `V` is having one's free variables inside `V`. -/
theorem Proc.closedIn_iff (P : Proc S α ι) (V : Set (Sigma α)) :
    P.ClosedIn V ↔ P.freeVars ⊆ V := by
  induction P generalizing V with
  | nil => simp [ClosedIn, freeVars]
  | par P Q ihP ihQ => simp [ClosedIn, freeVars, ihP, ihQ, Set.union_subset_iff]
  | repl P ih => simp [ClosedIn, freeVars, ih]
  | input u x P ih =>
    rw [ClosedIn, freeVars, Set.union_subset_iff, Val.vars_subset_iff, ih,
      Set.sdiff_subset_iff, Set.singleton_union]
  | output u v P ih =>
    simp [ClosedIn, freeVars, ih, Set.union_subset_iff, Val.vars_subset_iff, and_assoc]
  | ite u v P Q ihP ihQ =>
    simp [ClosedIn, freeVars, ihP, ihQ, Set.union_subset_iff, Val.vars_subset_iff, and_assoc]
  | new x P ih => rw [ClosedIn, freeVars, ih, Set.sdiff_subset_iff, Set.singleton_union]
  | wait P ih => simp [ClosedIn, freeVars, ih]

/-- A closed process is one without free variables (§3.1.1). -/
theorem Proc.closed_iff (P : Proc S α ι) : P.Closed ↔ P.freeVars = ∅ := by
  rw [Closed, closedIn_iff, Set.subset_empty_iff]

end Vars

/-! ## Contexts -/

/-- A process context: a process one of whose subprocesses is replaced by a hole (§3.2). -/
inductive Ctx (S : Signature) (α : S.Srt → Type) (ι : Type) : Type where
  | /-- The hole. -/
    hole
  | /-- Parallel composition, the hole on the left. -/
    parL (C : Ctx S α ι) (Q : Proc S α ι)
  | /-- Parallel composition, the hole on the right. -/
    parR (P : Proc S α ι) (C : Ctx S α ι)
  | /-- Replication. -/
    repl (C : Ctx S α ι)
  | /-- Reception. -/
    input {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ) (C : Ctx S α ι)
  | /-- Emission. -/
    output {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ) (C : Ctx S α ι)
  | /-- Equality test, the hole in the `then` branch. -/
    iteL {τ : S.Srt} (u v : Val S α ι τ) (C : Ctx S α ι) (Q : Proc S α ι)
  | /-- Equality test, the hole in the `else` branch. -/
    iteR {τ : S.Srt} (u v : Val S α ι τ) (P : Proc S α ι) (C : Ctx S α ι)
  | /-- Name creation. -/
    new {τ : S.Srt} (x : α τ) (C : Ctx S α ι)
  | /-- Waiting for the next phase. -/
    wait (C : Ctx S α ι)

namespace Ctx

/-- `C[P]`: the process obtained by filling the hole of `C` with `P`. -/
def fill : Ctx S α ι → Proc S α ι → Proc S α ι
  | .hole, P => P
  | .parL C Q, P => .par (C.fill P) Q
  | .parR Q C, P => .par Q (C.fill P)
  | .repl C, P => .repl (C.fill P)
  | .input u x C, P => .input u x (C.fill P)
  | .output u v C, P => .output u v (C.fill P)
  | .iteL u v C Q, P => .ite u v (C.fill P) Q
  | .iteR u v Q C, P => .ite u v Q (C.fill P)
  | .new x C, P => .new x (C.fill P)
  | .wait C, P => .wait (C.fill P)

/-- Reindexing the components of a context, like `Proc.map`. -/
def map (f : ι' → ι) : Ctx S α ι → Ctx S α ι'
  | .hole => .hole
  | .parL C Q => .parL (C.map f) (Q.map f)
  | .parR Q C => .parR (Q.map f) (C.map f)
  | .repl C => .repl (C.map f)
  | .input u x C => .input (u.map f) x (C.map f)
  | .output u v C => .output (u.map f) (v.map f) (C.map f)
  | .iteL u v C Q => .iteL (u.map f) (v.map f) (C.map f) (Q.map f)
  | .iteR u v Q C => .iteR (u.map f) (v.map f) (Q.map f) (C.map f)
  | .new x C => .new x (C.map f)
  | .wait C => .wait (C.map f)

@[simp] theorem map_id (C : Ctx S α ι) : C.map id = C := by
  induction C <;> simp_all [map]

@[simp] theorem map_map (f : ι' → ι) (g : ι'' → ι') (C : Ctx S α ι) :
    (C.map f).map g = C.map (f ∘ g) := by
  induction C <;> simp_all [map, Function.comp_def]

/-- Reindexing commutes with filling the hole. -/
theorem map_fill (f : ι' → ι) (C : Ctx S α ι) (P : Proc S α ι) :
    (C.map f).fill (P.map f) = (C.fill P).map f := by
  induction C <;> simp_all [map, fill]

/-- `scope(C)`: the variables the context binds at its hole (§3.2). -/
def scope : Ctx S α ι → Set (Sigma α)
  | .hole => ∅
  | .parL C _ => C.scope
  | .parR _ C => C.scope
  | .repl C => C.scope
  | .input _ x C => insert ⟨_, x⟩ C.scope
  | .output _ _ C => C.scope
  | .iteL _ _ C _ => C.scope
  | .iteR _ _ _ C => C.scope
  | .new x C => insert ⟨_, x⟩ C.scope
  | .wait C => C.scope

section Vars

variable [DecidableEq (Sigma α)]

/-- `var(C)`: the free variables of a context, the hole contributing none. -/
def freeVars : Ctx S α ι → Set (Sigma α)
  | .hole => ∅
  | .parL C Q => C.freeVars ∪ Q.freeVars
  | .parR Q C => Q.freeVars ∪ C.freeVars
  | .repl C => C.freeVars
  | .input u x C => u.vars ∪ (C.freeVars \ {⟨_, x⟩})
  | .output u v C => u.vars ∪ v.vars ∪ C.freeVars
  | .iteL u v C Q => u.vars ∪ v.vars ∪ C.freeVars ∪ Q.freeVars
  | .iteR u v Q C => u.vars ∪ v.vars ∪ Q.freeVars ∪ C.freeVars
  | .new x C => C.freeVars \ {⟨_, x⟩}
  | .wait C => C.freeVars

/-- **`lem:vars_fill`.** The free variables of `C[Q]`: those of the context, and those of `Q` that
the context does not bind at its hole. -/
theorem freeVars_fill (C : Ctx S α ι) (Q : Proc S α ι) :
    (C.fill Q).freeVars = C.freeVars ∪ (Q.freeVars \ C.scope) := by
  induction C with
  | hole => simp [fill, freeVars, scope]
  | parL C Q' ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | parR P C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | repl C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]
  | input u x C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | output u v C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | iteL u v C Q' ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | iteR u v P C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | new x C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]; ext z; simp; tauto
  | wait C ih => rw [fill, Proc.freeVars, ih, freeVars, scope]

/-- **`lem:vars_fill`**, the consequence the thesis records: `C[Q]` is closed exactly when the
context is closed and the context binds every free variable of `Q`. -/
theorem closed_fill_iff (C : Ctx S α ι) (Q : Proc S α ι) :
    (C.fill Q).Closed ↔ C.freeVars = ∅ ∧ Q.freeVars ⊆ C.scope := by
  rw [Proc.closed_iff, freeVars_fill, Set.union_empty_iff, Set.sdiff_eq_empty]

end Vars

end Ctx

end Specification
