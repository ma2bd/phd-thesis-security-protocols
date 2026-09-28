import Procedure.Correct
import Specification.ThreeSat

/-!
# Where a constraint stands decides what it asks (§4.1)

The rules of §4.3 that introduce a fresh constraint must give it an arity, and the thesis' table
of derived rules fixes that arity at `k₀`, the largest one, with the remark that `k₀` "subsume
intuitivement toutes les autres". It does not, and this file says why in the smallest possible
terms.

A constraint `X ⊩ t` of arity `k` is read in the *prefix* of the system that stands before it,
which is what the frame has published so far: its recipe may name the first `k` parameters and no
others. So moving a constraint later in the trace gives the attacker more to work with, and moving
it earlier gives it less — even though the *facts* it may use are the whole frame's
(`XItemOk` quantifies over all of `Γ`), because a recipe reaches a rule of `Φ` only by naming its
parameter. Arity is not bookkeeping: it is the constraint's content.

The witness is over the signature of Proposition 3.21 (`Specification.ThreeSat`): one binary
public symbol `#`, private constants `nᵖ`, no equations and no rewriting. Two systems carry *the
same three items in a different order* — the attacker is asked for `#(n¹, n²)`, once after both
names are published, once before the second one is. The first is satisfiable
(`satisfiable_sysLate`), the second is not (`not_satisfiable_sysEarly`).

What the second needs is worth having on its own: `not_occurs_of_xDed`, *a recipe produces no
symbol that is neither public nor carried by a fact its own variables can reach*. This is the
shape of argument §4.5 needs of `Fail` (Lemma 4.37), where a constraint must be shown to have no
solution at all.
-/

namespace Procedure

open Preliminaires Specification

/-! ## What a recipe cannot produce -/

section Names

variable {S : Signature} {α : S.Srt → Type} {ι : Type} [Kinds S]
  {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : XSystem S α ι}

/-- A `pub` item offers its value under its own parameter. -/
theorem xDed_pub {τ : S.Srt} {w : α τ} {t : Val S α ι τ} (hmem : XItem.pub w t ∈ Γ) :
    XDed (xFacts rc lv Γ) (.var w) (Val.isubst lv t) :=
  .fact (List.mem_map.mpr ⟨_, hmem, rfl⟩)

variable [DecidableEq (Sigma α)]

/-- **A non-public symbol that the reachable facts do not carry, no recipe produces.** The facts
in question are those whose own recipe the given recipe may mention: a recipe reaches a rule of
`Φ` by naming its parameter, so a fact whose recipe uses a variable outside `V` is beyond every
recipe over `V`, whatever else the system publishes. -/
theorem not_occurs_of_xDed {n : S.Op} (hn : ¬ Kinds.Pub n) {V : Set (Sigma α)}
    (hF : ∀ F ∈ xFacts rc lv Γ, ↑F.2.1.varFinset ⊆ V → ∀ j, ¬ Occurs n (F.2.2 j)) :
    ∀ {τ : S.Srt} {M : Term S α τ} {t : Val S α ι τ}, XDed (xFacts rc lv Γ) M t →
      ↑M.varFinset ⊆ V → ∀ j, ¬ Occurs n (t j) := by
  intro τ M t h
  induction h with
  | @fact υ M' t' hmem => exact fun hM => hF ⟨υ, M', t'⟩ hmem hM
  | @app υ f hf hpub Ms ts _ ih =>
    intro hM j hocc
    have hocc' : Occurs n (Term.app f hf fun i => ts i j) := hocc
    rcases hocc'.app_inv with rfl | ⟨i, hi⟩
    · exact hn hpub
    · refine ih i (fun p hp => hM ?_) j hi
      rw [Term.varFinset_app]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hp⟩

end Names

/-! ## Two orders of the same three items -/

section Position

open ThreeSat

/-- The name the frame publishes first. -/
def nm1 : Tm := constTerm (f := Op.nm 1) rfl rfl

/-- The name the frame publishes second. -/
def nm2 : Tm := constTerm (f := Op.nm 2) rfl rfl

/-- The value the attacker is asked for: `#(n¹, n²)`. -/
def target : Tm := hsh nm1 nm2

/-- The frame publishes `n¹`, then `n²`, and only then is the attacker asked for `#(n¹,n²)`. -/
def sysLate : XSystem sig vars Unit :=
  [.pub Var.w0 (val nm1), .pub Var.w1 (val nm2), .ded (Var.x 0) (val target)]

/-- The same three items, with the constraint moved one place earlier: the attacker is asked for
`#(n¹,n²)` while only `n¹` is out. -/
def sysEarly : XSystem sig vars Unit :=
  [.pub Var.w0 (val nm1), .ded (Var.x 0) (val target), .pub Var.w1 (val nm2)]

/-! ### Both are well formed values -/

theorem closed_nm1 : nm1.varFinset = ∅ := varFinset_constTerm _ _

theorem closed_nm2 : nm2.varFinset = ∅ := varFinset_constTerm _ _

theorem closed_target : target.varFinset = ∅ := by
  rw [target, varFinset_hsh, closed_nm1, closed_nm2, Finset.union_empty]

theorem isubst_val {lv : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ} {t : Tm}
    (ht : t.varFinset = ∅) : Val.isubst lv (val t) = val t :=
  Val.isubst_closed fun _ => ht

/-! ### `#` is public, so the attacker hashes what it has -/

theorem xDed_hsh {F : Set (XFact sig vars Unit)} {A B a b : Tm}
    (ha : XDed F A (val a)) (hb : XDed F B (val b)) : XDed F (hsh A B) (val (hsh a b)) :=
  XDed.app (f := Op.hash) rfl rfl (args A B) (fun i => val (args a b i)) fun i => by
    by_cases h0 : i.val = 0
    · simpa [args, h0] using ha
    · simpa [args, h0] using hb

/-! ### Late: satisfiable -/

/-- The assignment that plays `#(w₀,w₁)` for the constraint's variable. -/
def rcLate : Subst sig vars vars :=
  fun _ v => if v = Var.x 0 then hsh (.var Var.w0) (.var Var.w1) else .var v

/-- The identity assignment of values: every value of these systems is closed. -/
def lvId : ∀ τ : sig.Srt, vars τ → Val sig vars Unit τ := fun _ v => val (.var v)

@[simp] theorem rcLate_x0 : rcLate () (Var.x 0) = hsh (.var Var.w0) (.var Var.w1) := by
  simp [rcLate]

/-- **Asked at the end of the trace, the constraint is satisfiable**: both names are published, so
`#(w₀,w₁)` is a recipe of the right arity and it computes `#(n¹,n²)`. -/
theorem satisfiable_sysLate : XSatisfiable (∅ : Rules sig vars) ∅ ∅ sysLate := by
  refine (xSatisfiable_iff _ _ _ _).mpr ⟨rcLate, lvId, trivial, trivial, ⟨?_, ?_⟩, trivial⟩
  · refine ⟨by rw [rcLate_x0]; exact pubTerm_hsh (pubTerm_var _) (pubTerm_var _), ?_⟩
    rw [rcLate_x0, varFinset_hsh, Term.varFinset_var, Term.varFinset_var]
    intro p hp
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact List.mem_map.mpr ⟨.pub Var.w0 (val nm1), by simp, rfl⟩
    · exact List.mem_map.mpr ⟨.pub Var.w1 (val nm2), by simp, rfl⟩
  · rw [rcLate_x0, isubst_val closed_target, target]
    exact xDed_hsh
      (isubst_val (lv := lvId) closed_nm1 ▸ xDed_pub (by simp [sysLate]))
      (isubst_val (lv := lvId) closed_nm2 ▸ xDed_pub (by simp [sysLate]))

/-! ### Early: unsatisfiable -/

theorem not_pub_nm2 : ¬ Kinds.Pub (S := sig) (Op.nm 2) := fun hc => Op.noConfusion hc

theorem occurs_nm2_target : Occurs (Op.nm 2) target :=
  Occurs.arg (args nm1 nm2) ⟨1, Nat.one_lt_two⟩ (occurs_constTerm _ _)

/-- **Asked one item earlier, the same constraint has no solution.** The recipe may only name
`w₀`, and the only fact it reaches carries `n¹`; `n²` is not public, so no recipe over `w₀`
produces a value in which it occurs — while `#(n¹,n²)` is such a value. -/
theorem not_satisfiable_sysEarly : ¬ XSatisfiable (∅ : Rules sig vars) ∅ ∅ sysEarly := by
  rintro ⟨θ, rc, lv, ⟨-, ⟨hrec, hded⟩, -⟩, -⟩
  rw [isubst_val closed_target] at hded
  refine not_occurs_of_xDed not_pub_nm2 (V := {(⟨(), Var.w0⟩ : Sigma vars)}) ?_ hded ?_ ()
    occurs_nm2_target
  · intro F hF hV j hocc
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    have hit' : it = .pub Var.w0 (val nm1) ∨ it = .pub Var.w1 (val nm2) ∨
        it = .ded (Var.x 0) (val target) := by
      simpa [sysEarly, or_comm, or_assoc, or_left_comm] using hit
    rcases hit' with rfl | rfl | rfl
    · have hF' : F = ⟨(), .var Var.w0, Val.isubst lv (val nm1)⟩ :=
        (Option.some_inj.mp hfact.symm)
      subst hF'
      rw [isubst_val closed_nm1] at hocc
      have heq : (Op.nm 2 : sig.Op) = Op.nm 1 :=
        eq_of_occurs_constTerm (α := vars) (f := Op.nm 1) rfl rfl hocc
      exact absurd heq (by simp)
    · have hF' : F = ⟨(), .var Var.w1, Val.isubst lv (val nm2)⟩ :=
        (Option.some_inj.mp hfact.symm)
      subst hF'
      have hw : (⟨(), Var.w1⟩ : Sigma vars) ∈ ({⟨(), Var.w0⟩} : Set (Sigma vars)) := by
        refine hV ?_
        simp
      exact absurd (sigma_snd_inj hw) (by simp)
    · exact absurd hfact (by simp [XItem.fact])
  · refine hrec.2.trans ?_
    intro p hp
    have hp' : p = ⟨(), Var.w0⟩ := by
      obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
      have hit' : it = .pub Var.w0 (val nm1) := by simpa using hit
      subst hit'
      exact Option.some_inj.mp hpar.symm
    simpa using hp'

/-! ### The two systems are the same items -/

/-- **They differ only in the order of their items.** -/
theorem sysEarly_perm_sysLate : sysEarly.Perm sysLate :=
  List.Perm.cons _ (List.Perm.swap _ _ [])

/-- **So satisfiability is not a property of the set of items.** A system is a trace, and the
arity a rule gives a fresh constraint decides what that constraint asks: there is no "largest
arity that subsumes the others", because a constraint at the end of the trace is strictly weaker
than the same constraint earlier. -/
theorem satisfiable_not_perm_invariant :
    ∃ Γ Δ : XSystem sig vars Unit, Γ.Perm Δ ∧
      XSatisfiable (∅ : Rules sig vars) ∅ ∅ Δ ∧
        ¬ XSatisfiable (∅ : Rules sig vars) ∅ ∅ Γ :=
  ⟨sysEarly, sysLate, sysEarly_perm_sysLate, satisfiable_sysLate, not_satisfiable_sysEarly⟩

end Position

end Procedure
