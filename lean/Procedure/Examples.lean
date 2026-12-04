import Procedure.Correct
import Procedure.Fresh
import Specification.ThreeSat

/-!
# Where a constraint stands decides what it asks (§4.1)

The rules of §4.3 that introduce a fresh constraint must give it an arity, and the thesis' table
of derived rules fixes that arity at `k₀`, the largest one, with the remark that `k₀` "subsume
intuitivement toutes les autres". It does not, and this file says why in the smallest possible
terms.

A constraint `X ▷? t` of arity `k` is read in the *prefix* of the system that stands before it,
which is what the frame has published so far: its recipe may name the first `k` parameters and no
others. So moving a constraint later in the trace gives the attacker more to work with, and moving
it earlier gives it less — even though the *facts* it may use are the whole frame's
(`XItemOk` quantifies over all of `Γ`), because a recipe reaches a rule of `Φ` only by naming its
parameter. Arity is not bookkeeping: it is the constraint's content.

The witness is over the signature of `prop:3sat` (`Specification.ThreeSat`): one binary public
symbol `#`, private constants `nᵖ`, no equations and no rewriting. Two systems carry *the same three
items in a different order* — the attacker is asked for `#(n¹, n²)`, once after both names are
published, once before the second one is. The first is satisfiable (`satisfiable_sysLate`), the
second is not (`not_satisfiable_sysEarly`).

What the second needs is `not_occurs_of_xDed` — *a recipe produces no symbol that is neither public
nor carried by a fact its own variables can reach* — which is general enough to live beside the
other statements about deducibility, in `Extended.lean`; §4.5 will want it for `Fail`
(`lem:comp_fail`), where a constraint must be shown to have no solution at all.
-/

namespace Procedure

open Preliminaires Specification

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
def sysLate : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) nm1, XItem.pub (τ := ()) Var.w1,
   .know (.var Var.w1 : Tm) nm2, .ded (Var.x 0) target]

/-- The same three items, with the constraint moved one place earlier: the attacker is asked for
`#(n¹,n²)` while only `n¹` is out. -/
def sysEarly : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) nm1, .ded (Var.x 0) target,
   XItem.pub (τ := ()) Var.w1, .know (.var Var.w1 : Tm) nm2]

/-! ### Both are well formed values -/

theorem closed_nm1 : nm1.varFinset = ∅ := varFinset_constTerm _ _

theorem closed_nm2 : nm2.varFinset = ∅ := varFinset_constTerm _ _

theorem closed_target : target.varFinset = ∅ := by
  rw [target, varFinset_hsh, closed_nm1, closed_nm2, Finset.union_empty]

theorem subst_closed {lv : Subst sig vars vars} {t : Tm} (ht : t.varFinset = ∅) :
    t.subst lv = t :=
  Term.subst_eq_self_of_eq_var fun _ hp => by rw [ht] at hp; simp at hp

/-! ### `#` is public, so the attacker hashes what it has -/

theorem xDed_hsh {F : Set (XFact sig vars)} {A B a b : Tm}
    (ha : XDed F A a) (hb : XDed F B b) : XDed F (hsh A B) (hsh a b) :=
  XDed.app (S := sig) (f := Op.hash) rfl rfl (args A B) (args a b) fun i => by
    by_cases h0 : i.val = 0
    · simpa [args, h0] using ha
    · simpa [args, h0] using hb

/-! ### Late: satisfiable -/

/-- The assignment that plays `#(w₀,w₁)` for the constraint's variable. -/
def rcLate : Subst sig vars vars :=
  fun _ v => if v = Var.x 0 then hsh (.var Var.w0) (.var Var.w1) else .var v

@[simp] theorem rcLate_x0 : rcLate () (Var.x 0) = hsh (.var Var.w0) (.var Var.w1) := by
  simp [rcLate]

/-- **Asked at the end of the trace, the constraint is satisfiable**: both names are published, so
`#(w₀,w₁)` is a recipe of the right arity and it computes `#(n¹,n²)`. -/
@[simp] theorem xPars_sysLate :
    xPars sysLate = {(⟨(), Var.w0⟩ : Sigma vars), ⟨(), Var.w1⟩} := by
  ext p
  simp [xPars, sysLate, XItem.par]

theorem satisfiable_sysLate : XSatisfiable (∅ : Rules sig vars) ∅ ∅ sysLate := by
  refine (xSatisfiable_iff _ _ _ _).mpr
    ⟨rcLate, Term.idSubst, ?_, trivial, trivial, trivial, trivial, ⟨?_, ?_⟩, trivial⟩
  · intro p hp
    rw [xPars_sysLate] at hp
    rcases hp with rfl | rfl <;> simp [rcLate]
  · refine ⟨by rw [rcLate_x0]; exact pubTerm_hsh (pubTerm_var _) (pubTerm_var _), ?_⟩
    rw [rcLate_x0, varFinset_hsh, Term.varFinset_var, Term.varFinset_var]
    intro p hp
    simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact List.mem_map.mpr ⟨XItem.pub (τ := ()) Var.w0, by simp, rfl⟩
    · exact List.mem_map.mpr ⟨XItem.pub (τ := ()) Var.w1, by simp, rfl⟩
  · rw [rcLate_x0, Term.subst_id, target]
    exact xDed_hsh
      (by
        have h := xDed_know (rc := rcLate) (lv := Term.idSubst) (Γ := sysLate)
          (M := (.var Var.w0 : Tm)) (t := nm1) (by simp [sysLate])
        rw [Term.subst_var, rcLate, Term.subst_id] at h
        exact h)
      (by
        have h := xDed_know (rc := rcLate) (lv := Term.idSubst) (Γ := sysLate)
          (M := (.var Var.w1 : Tm)) (t := nm2) (by simp [sysLate])
        rw [Term.subst_var, rcLate, Term.subst_id] at h
        exact h)

/-! ### Early: unsatisfiable -/

theorem not_pub_nm2 : ¬ Kinds.Pub (S := sig) (Op.nm 2) := fun hc => Op.noConfusion hc

theorem occurs_nm2_target : Occurs (Op.nm 2) target :=
  Occurs.arg (args nm1 nm2) ⟨1, Nat.one_lt_two⟩ (occurs_constTerm _ _)

/-- **Asked one item earlier, the same constraint has no solution.** The recipe may only name
`w₀`, and the only fact it reaches carries `n¹`; `n²` is not public, so no recipe over `w₀`
produces a value in which it occurs — while `#(n¹,n²)` is such a value. -/
theorem not_satisfiable_sysEarly : ¬ XSatisfiable (∅ : Rules sig vars) ∅ ∅ sysEarly := by
  rintro ⟨θ, rc, lv, hrc, ⟨-, -, ⟨hrec, hded⟩, -⟩, -⟩
  rw [subst_closed closed_target] at hded
  refine not_occurs_of_xDed not_pub_nm2 (V := {(⟨(), Var.w0⟩ : Sigma vars)}) ?_ hded ?_
    occurs_nm2_target
  · intro F hF hV hocc
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    have hit' := hit
    simp only [sysEarly, List.mem_cons, List.not_mem_nil, or_false] at hit'
    rcases hit' with rfl | rfl | rfl | rfl | rfl
    · exact absurd hfact (by simp [XItem.fact])
    · have hF' : F = ⟨(), (.var Var.w0 : Tm).subst rc, nm1.subst lv⟩ :=
        Option.some_inj.mp hfact.symm
      subst hF'
      rw [subst_closed closed_nm1] at hocc
      have heq : (Op.nm 2 : sig.Op) = Op.nm 1 :=
        eq_of_occurs_constTerm (α := vars) (f := Op.nm 1) rfl rfl hocc
      exact absurd heq (by simp)
    · exact absurd hfact (by simp [XItem.fact])
    · exact absurd hfact (by simp [XItem.fact])
    · have hw1 : rc () Var.w1 = Term.var Var.w1 :=
        hrc ⟨(), Var.w1⟩ (List.mem_map.mpr ⟨XItem.pub (τ := ()) Var.w1, by simp [sysEarly], rfl⟩)
      have hF' : F = ⟨(), (.var Var.w1 : Tm).subst rc, nm2.subst lv⟩ :=
        Option.some_inj.mp hfact.symm
      subst hF'
      have hw : (⟨(), Var.w1⟩ : Sigma vars) ∈ ({⟨(), Var.w0⟩} : Set (Sigma vars)) := by
        refine hV ?_
        rw [Term.subst_var, hw1]
        simp
      exact absurd (sigma_snd_inj hw) (by simp)
  · refine hrec.2.trans ?_
    intro p hp
    have hp' : p = ⟨(), Var.w0⟩ := by
      obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
      simp only [List.nil_append, List.mem_append, List.mem_singleton] at hit
      rcases hit with rfl | rfl
      · exact Option.some_inj.mp hpar.symm
      · exact absurd hpar (by simp [XItem.par])
    simpa using hp'

/-! ### The two systems are the same items -/

/-- **They differ only in the order of their items.** -/
theorem sysEarly_perm_sysLate : sysEarly.Perm sysLate :=
  List.Perm.cons _ (List.Perm.cons _ (List.perm_append_singleton _ _).symm)

/-- **So satisfiability is not a property of the set of items.** A system is a trace, and the
arity a rule gives a fresh constraint decides what that constraint asks: there is no "largest
arity that subsumes the others", because a constraint at the end of the trace is strictly weaker
than the same constraint earlier. -/
theorem satisfiable_not_perm_invariant :
    ∃ Γ Δ : XSystem sig vars, Γ.Perm Δ ∧
      XSatisfiable (∅ : Rules sig vars) ∅ ∅ Δ ∧
        ¬ XSatisfiable (∅ : Rules sig vars) ∅ ∅ Γ :=
  ⟨sysEarly, sysLate, sysEarly_perm_sysLate, satisfiable_sysLate, not_satisfiable_sysEarly⟩

end Position

/-! ## A derivation, run by hand

The other half of the `R = ∅` study: the rules of `tab:proc_rules1`, applied. The frame publishes
`#(n,n)` and the attacker is asked for `#(#(n,n), #(n,n))`; three steps — `Imitate`, then
`Coalesce`, then `Project` — take the system to a resolved one whose records of `σ` read `X ↦
#(w₀,w₀)`, which is the recipe the attacker wanted. The soundness theorems then carry the solution
of the resolved system back to the initial one, which is `prop:correction` in miniature.
-/

section Derivation

open ThreeSat

/-- What the frame publishes: `#(n,n)`. -/
def pubVal : Tm := hsh nm1 nm1

theorem closed_pubVal : pubVal.varFinset = ∅ := by
  rw [pubVal, varFinset_hsh, closed_nm1, Finset.union_empty]

theorem closed_goalVal : (hsh pubVal pubVal).varFinset = ∅ := by
  rw [varFinset_hsh, closed_pubVal, Finset.union_empty]

/-- `#` applied to a tuple, read off the tuple's two components. -/
theorem app_eq_hsh (g : (i : Fin (sig.arity Op.hash)) → Tm) :
    Term.app Op.hash rfl g = hsh (g ⟨0, Nat.zero_lt_two⟩) (g ⟨1, Nat.one_lt_two⟩) :=
  congrArg _ (eq_args g)

/-- The two components of the value asked for. -/
def tsGoal : (i : Fin (sig.arity Op.hash)) → Term sig vars (sig.argSort Op.hash i) :=
  args pubVal pubVal

/-- The two components of the value published. -/
def tsPub : (i : Fin (sig.arity Op.hash)) → Term sig vars (sig.argSort Op.hash i) :=
  args nm1 nm1

/-- The fresh variables `Imitate` introduces, of the same arity as `X`. -/
def Ys : (i : Fin (sig.arity Op.hash)) → vars (sig.argSort Op.hash i) :=
  fun i => if i.val = 0 then Var.y 0 else Var.y 1

/-- The initial system: `w₀ ▷ #(n,n)`, then `X ▷? #(#(n,n),#(n,n))`. -/
def run0 : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal,
    .ded (Var.x 0) (hsh pubVal pubVal)]

/-- After `Imitate`: two constraints of the same arity for the two components, and the record
`X ↦ #(Y₀,Y₁)`. -/
def run1 : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal,
    .ded (Var.y 0) pubVal, .ded (Var.y 1) pubVal,
    .solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 1)))]

/-- After `Coalesce`: the two identical constraints become one, and `Y₁ ↦ Y₀` propagates into the
record of `X`. -/
def run2 : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal,
    .ded (Var.y 0) pubVal, .solSo (Var.y 1) (.var (Var.y 0) : Tm),
    .solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 0)))]

/-- After `Project`: no constraint is left, and `σ` gives the attacker's recipe. -/
def run3 : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal,
    .solSo (Var.y 0) (.var Var.w0 : Tm),
    .solSo (Var.y 1) (.var Var.w0 : Tm),
    .solSo (Var.x 0) (hsh (.var Var.w0) (.var Var.w0))]

/-! ### The systems, as the rules see them

Each rule matches a system split around the constraint it fires on. The splittings are
definitional; what needs a proof is that the system the rule *produces* is the next one.
-/

theorem run0_eq : run0 = [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal] ++
    XItem.ded (Var.x 0) (Term.app Op.hash rfl tsGoal) :: [] := rfl

theorem run1_res : xSubstSo (oneSubst (Var.x 0) (Term.app Op.hash rfl fun i => Term.var (Ys i)))
    (([XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal]
      ++ List.ofFn fun i => XItem.ded (Ys i) (tsGoal i)) ++
      [XItem.solSo (Var.x 0) (Term.app Op.hash rfl fun i => Term.var (Ys i))]) = run1 := by
  simp [xSubstSo, List.ofFn_succ, Ys, tsGoal, args, run1, XItem.substSo, app_eq_hsh,
    oneSubst_of_ne]

theorem run1_eq : run1 = [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal] ++
    XItem.ded (Var.y 0) pubVal :: ([] ++ XItem.ded (Var.y 1) pubVal ::
      [XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 1)))]) := rfl

theorem run2_res : xSubstSo (oneSubst (Var.y 1) (Term.var (Var.y 0) : Tm))
    ([XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal]
      ++ XItem.ded (Var.y 0) pubVal ::
      ([] ++ XItem.solSo (Var.y 1) (Term.var (Var.y 0) : Tm) ::
        [XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 1)))])) = run2 := by
  simp [xSubstSo, XItem.substSo, run2, oneSubst_of_ne]

theorem run2_eq : run2 = [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal] ++
    XItem.ded (Var.y 0) (Term.app Op.hash rfl tsPub) ::
      [XItem.solSo (Var.y 1) (.var (Var.y 0) : Tm),
        XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 0)))] := rfl

theorem run3_res : xSubstFo Term.idSubst (xSubstSo (oneSubst (Var.y 0) (Term.var Var.w0 : Tm))
    ([XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal]
      ++ XItem.solSo (Var.y 0) (Term.var Var.w0 : Tm) ::
      [XItem.solSo (Var.y 1) (.var (Var.y 0) : Tm),
        XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 0)))])) = run3 := by
  simp [xSubstFo, xSubstSo, XItem.substFo, XItem.substSo, run3, oneSubst_of_ne]

/-! ### The three steps -/

/-- **Imitate**: the value asked for is headed by the public `#`, so the attacker applies it to two
fresh recipes of the same arity. -/
theorem step_imitate : XStep run0 (some run1) := by
  rw [run0_eq, ← run1_res]
  refine XStep.imitate rfl rfl Ys tsGoal ?_ ?_
  · -- the fresh variables avoid every variable the system mentions, the values included
    intro i
    have hclosed : (Term.app Op.hash rfl tsGoal : Tm).varFinset = ∅ := closed_goalVal
    simp only [xVars, xValVars, Set.mem_union, Set.mem_iUnion, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [not_exists]
      intro it hit
      rcases List.mem_cons.mp hit with rfl | hit
      · simp [XItem.valVars]
      · rcases List.mem_cons.mp hit with rfl | hit
        · simp [XItem.valVars, closed_pubVal]
        · rcases List.mem_cons.mp hit with rfl | hit
          · simp [XItem.valVars, hclosed]
          · simp at hit
    · simp only [not_exists]
      intro it hit
      rcases List.mem_cons.mp hit with rfl | hit
      · simp [XItem.recipeVars]
      · rcases List.mem_cons.mp hit with rfl | hit
        · simp [XItem.recipeVars, Ys]
          split <;> simp
        · rcases List.mem_cons.mp hit with rfl | hit
          · simp [XItem.recipeVars]
          · simp at hit
    · simp only [Ys]
      split <;> simp
  · decide

/-- **Coalesce**: the two constraints ask for the same value, so the later one is resolved to the
earlier — the one of smaller arity. -/
theorem step_coalesce : XStep run1 (some run2) := by
  rw [run1_eq, ← run2_res]
  exact XStep.coalesce (by simp)

/-- **Project**: the remaining constraint is met by the frame's own rule, with the identity as
unifier. -/
theorem step_project : XStep run2 (some run3) := by
  have hres : xSubstFo Term.idSubst (xSubstSo (oneSubst (Var.y 0) (Term.var Var.w0 : Tm))
      ([XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal]
        ++ XItem.solSo (Var.y 0) (Term.var Var.w0 : Tm) ::
        [XItem.solSo (Var.y 1) (.var (Var.y 0) : Tm),
          XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 0)))]))
      ++ xRecordsFo [] Term.idSubst = run3 := by
    simpa [xRecordsFo] using run3_res
  rw [run2_eq, ← hres]
  refine XStep.project (M := (Term.var Var.w0 : Tm)) (t := pubVal) (μ := Term.idSubst) (xs := [])
    rfl tsPub ?_ (xRecipe_open (xRecipe_var_of_pub (by simp)))
    (by simp) ?_ rfl ?_ (by simp) (by simp) List.nodup_nil (by simp) (by simp) (by simp)
    (mgu_id (by simp [Rule.lhs, Rule.rhs, pubVal, tsPub, hsh]))
  · simp [XRule]
  · simp [closed_pubVal]
  · intro p hp
    simp

/-- What the items of `run3` are. -/
theorem mem_run3 {it : XItem sig vars} (hit : it ∈ run3) :
    it = XItem.pub (τ := ()) Var.w0 ∨ it = .know (.var Var.w0 : Tm) pubVal ∨
      it = XItem.solSo (Var.y 0) (.var Var.w0 : Tm) ∨
        it = XItem.solSo (Var.y 1) (.var Var.w0 : Tm) ∨
          it = XItem.solSo (Var.x 0) (hsh (.var Var.w0) (.var Var.w0)) := by
  simpa [run3] using hit

/-- And the derivation stops there: `run3` is pre-resolved, having no constraint left. -/
theorem preResolved_run3 : XPreResolved run3 where
  varRhs := fun _ hit => by rcases mem_run3 hit with rfl | rfl | rfl | rfl | rfl <;> trivial
  disj := by
    intro Γ₁ Γ₂ Γ₃ it it' hdec
    have hit : it ∈ run3 := by
      rw [hdec]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rcases mem_run3 hit with rfl | rfl | rfl | rfl | rfl <;>
      simp [XItem.covered, Set.disjoint_iff]

/-! ### The solution the derivation computes, and its way back -/

/-- The recipes the records of `σ` in `run3` dictate: `Y₀, Y₁ ↦ w₀` and `X ↦ #(w₀,w₀)`. -/
def rcRun : Subst sig vars vars := fun _ v =>
  if v = Var.y 0 then .var Var.w0
  else if v = Var.y 1 then .var Var.w0
  else if v = Var.x 0 then hsh (.var Var.w0) (.var Var.w0)
  else .var v

@[simp] theorem rcRun_y0 : rcRun () (Var.y 0) = .var Var.w0 := by simp [rcRun]

@[simp] theorem rcRun_y1 : rcRun () (Var.y 1) = .var Var.w0 := by simp [rcRun]

@[simp] theorem rcRun_x0 : rcRun () (Var.x 0) = hsh (.var Var.w0) (.var Var.w0) := by simp [rcRun]

@[simp] theorem rcRun_w0 : rcRun () Var.w0 = .var Var.w0 := by simp [rcRun]

/-- The resolved system is satisfied by the assignment its own records dictate — which is
`prop:syst_resolus`(1) on this example, with the construction's freshness not needed because the
values are closed. -/
theorem xSatBy_run3 : XSatBy (∅ : Rules sig vars) ∅ true rcRun Term.idSubst run3 :=
  ⟨trivial, trivial, by simp [XItemOk], by simp [XItemOk], by simp [XItemOk], trivial⟩

theorem compFo_idSubst :
    compFo Term.idSubst Term.idSubst = (Term.idSubst : Subst sig vars vars) := rfl

@[simp] theorem xPars_run2 : xPars run2 = {(⟨(), Var.w0⟩ : Sigma vars)} := by
  ext p
  simp [xPars, run2, XItem.par]

theorem rcOk_run2 : RcOk rcRun run2 := by
  intro p hp
  rw [xPars_run2] at hp
  cases hp
  rfl

/-- **The solution climbs back up the derivation.** Each rule's soundness theorem takes the solution
of the system it produced to a solution of the system it fired on, and the assignment does not
change: this is the shape of `prop:correction`'s proof, on three steps. -/
theorem xSatBy_run0 : XSatBy (∅ : Rules sig vars) ∅ true rcRun Term.idSubst run0 := by
  have h3 : XSatBy (∅ : Rules sig vars) ∅ true rcRun Term.idSubst
      (xSubstFo Term.idSubst (xSubstSo (oneSubst (Var.y 0) (Term.var Var.w0 : Tm))
        ([XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) pubVal]
          ++ XItem.solSo (Var.y 0) (Term.var Var.w0 : Tm) ::
          [XItem.solSo (Var.y 1) (.var (Var.y 0) : Tm),
            XItem.solSo (Var.x 0) (hsh (.var (Var.y 0)) (.var (Var.y 0)))]))) := by
    rw [run3_res]
    exact xSatBy_run3
  have h2 : XSatBy (∅ : Rules sig vars) ∅ true rcRun Term.idSubst run2 := by
    rw [run2_eq]
    have := project_sound (E := (∅ : Rules sig vars)) (R := ∅) (rc := rcRun) (lv := Term.idSubst)
      (M := (Term.var Var.w0 : Tm)) (t := pubVal) (v := pubVal) (μ := Term.idSubst)
      (by simp [XRule])
      (xRecipe_open (xRecipe_var_of_pub (by simp))) (by simp) rfl ?_ ?_ h3
    · rw [compFo_idSubst] at this
      exact this
    · intro p hp
      simp
    · exact rcOk_run2
  have h1 : XSatBy (∅ : Rules sig vars) ∅ true rcRun Term.idSubst run1 := by
    rw [run1_eq]
    exact coalesce_sound (by simp) (by rw [run2_res]; exact h2)
  rw [run0_eq]
  exact imitate_sound (Xs := Ys) rfl (by
      intro i
      simp only [Ys]
      split <;> simp) (by rw [run1_res]; exact h1)

/-- And the recipe the derivation computed is the one that works: `run0` is satisfiable, the
attacker hashing the published message with itself. -/
@[simp] theorem xPars_run0 : xPars run0 = {(⟨(), Var.w0⟩ : Sigma vars)} := by
  ext p
  simp [xPars, run0, XItem.par]

theorem satisfiable_run0 : XSatisfiable (∅ : Rules sig vars) ∅ ∅ run0 := by
  refine (xSatisfiable_iff _ _ _ _).mpr
    ⟨rcRun, Term.idSubst, ?_, trivial, trivial, ⟨?_, ?_⟩, trivial⟩
  · intro p hp
    rw [xPars_run0] at hp
    cases hp
    exact rcRun_w0
  · rw [rcRun_x0]
    refine ⟨pubTerm_hsh (pubTerm_var _) (pubTerm_var _), ?_⟩
    rw [varFinset_hsh, Term.varFinset_var]
    intro p hp
    simp only [Finset.coe_union, Finset.coe_singleton, Set.union_self,
      Set.mem_singleton_iff] at hp
    subst hp
    exact List.mem_map.mpr ⟨XItem.pub (τ := ()) Var.w0, by simp, rfl⟩
  · rw [rcRun_x0, Term.subst_id, pubVal]
    refine xDed_hsh ?_ ?_ <;>
      (have h := xDed_know (rc := rcRun) (lv := Term.idSubst) (Γ := run0)
          (M := (.var Var.w0 : Tm)) (t := pubVal) (by simp [run0])
       rw [Term.subst_var, rcRun_w0, Term.subst_id] at h
       exact h)

end Derivation

/-! ## `Fail`, and what it is supposed to mean

`Fail` is the one rule whose premise quantifies over everything — every environment rule, every
legal recipe, every well-formed finitely-supported unifier — so it is the one whose statement is
worth trying. Here the frame publishes `n¹` and the attacker is asked for the unpublished `n²`:
`Fail` fires (`step_fail`), and the system is indeed unsatisfiable (`not_satisfiable_failSys`), by
the argument of the first section. `lem:comp_fail`, which §4.4 owes, is exactly the bridge between
those two statements.
-/

section Fail

open ThreeSat

/-- The (empty) argument tuple of a nullary symbol. -/
def tsNil (f : Op) (h0 : sig.arity f = 0) :
    (i : Fin (sig.arity f)) → Term sig vars (sig.argSort f i) :=
  fun i => (Fin.cast h0 i).elim0

/-- A constant, written as the rules write a value: a head symbol applied to a tuple. -/
theorem const_eq {f : Op} (h0 : sig.arity f = 0) (hτ : sig.resSort f = ()) :
    (constTerm (f := f) h0 hτ : Tm) = Term.app f hτ (tsNil f h0) := by
  change (Term.app f hτ (fun i : Fin (sig.arity f) => (Fin.cast h0 i).elim0) : Tm) = _
  exact congrArg _ (funext fun i => (Fin.cast h0 i).elim0)

/-- The frame publishes `n¹`; the attacker is asked for `n²`, which it never receives. -/
def failSys : XSystem sig vars :=
  [XItem.pub (τ := ()) Var.w0, .know (.var Var.w0 : Tm) nm1, .ded (Var.x 0) nm2]

/-- Two different constants have different values. -/
theorem ne_nm : nm1 ≠ nm2 := by
  intro hc
  have hocc : Occurs (Op.nm 2) nm1 := hc ▸ occurs_constTerm _ _
  have heq : (Op.nm 2 : sig.Op) = Op.nm 1 :=
    eq_of_occurs_constTerm (α := vars) (f := Op.nm 1) rfl rfl hocc
  exact absurd heq (by simp)

/-- **`Fail` fires**: the value asked for is headed by a name, which is not public, and the frame's
one rule publishes a different name, which no first-order substitution can change. -/
theorem step_fail : XStep failSys none := by
  refine XStep.fail' (Γ₁ := [XItem.pub (τ := ()) Var.w0,
      XItem.know (.var Var.w0 : Tm) nm1]) (Γ₂ := []) (X := Var.x 0)
    (t := nm2) (f := Op.nm 2) rfl not_pub_nm2 (tsNil (Op.nm 2) rfl) (const_eq rfl rfl) ?_
  rintro M t hmem - - - μ xs - - - - - - - - hunif
  obtain ⟨-, rfl⟩ : M = (.var Var.w0 : Tm) ∧ t = nm1 := by
    simpa [XRule, failSys] using hmem
  rw [subst_closed closed_nm1, subst_closed closed_nm2] at hunif
  exact ne_nm hunif

/-- And the system really has no solution: the recipe may only name `w₀`, whose fact carries `n¹`
alone, while `n²` is not public. -/
theorem not_satisfiable_failSys : ¬ XSatisfiable (∅ : Rules sig vars) ∅ ∅ failSys := by
  rintro ⟨θ, rc, lv, hrc, ⟨-, -, ⟨hrec, hded⟩, -⟩, -⟩
  rw [subst_closed closed_nm2] at hded
  refine not_occurs_of_xDed not_pub_nm2 (V := {(⟨(), Var.w0⟩ : Sigma vars)}) ?_ hded ?_
    (occurs_constTerm _ _)
  · intro F hF hV hocc
    obtain ⟨it, hit, hfact⟩ := List.mem_map.mp hF
    have hit' := hit
    simp only [failSys, List.mem_cons, List.not_mem_nil, or_false] at hit'
    rcases hit' with rfl | rfl | rfl
    · exact absurd hfact (by simp [XItem.fact])
    · have hF' : F = ⟨(), (.var Var.w0 : Tm).subst rc, nm1.subst lv⟩ :=
        Option.some_inj.mp hfact.symm
      subst hF'
      rw [subst_closed closed_nm1] at hocc
      have heq : (Op.nm 2 : sig.Op) = Op.nm 1 :=
        eq_of_occurs_constTerm (α := vars) (f := Op.nm 1) rfl rfl hocc
      exact absurd heq (by simp)
    · exact absurd hfact (by simp [XItem.fact])
  · refine hrec.2.trans ?_
    intro p hp
    have hp' : p = ⟨(), Var.w0⟩ := by
      obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
      simp only [List.nil_append, List.mem_append, List.mem_singleton] at hit
      rcases hit with rfl | rfl
      · exact Option.some_inj.mp hpar.symm
      · exact absurd hpar (by simp [XItem.par])
    simpa using hp'

end Fail

end Procedure
