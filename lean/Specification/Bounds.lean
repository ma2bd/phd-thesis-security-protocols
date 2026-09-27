import Specification.Replay
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# §3.5: the resources a symbolic run consumes

Theorems 3.17 and 3.18 read "résoluble en temps polynomial non-déterministe avec oracle", and
the arguments behind them are three counting facts about the symbolic semantics of Table 3.9:
a run of a *finite* configuration — one with no replication — is short, the constraint systems
it builds are small, and, modulo renaming, a configuration has few successors. This file proves
the first of the three.

The measure is twice the number of instructions of the configuration, plus one while some
process is waiting. Every rule consumes an instruction, except (next), which consumes the
waiting flag instead, and (wait), which trades an instruction for that flag — hence the factor
two. The rule (repl) is the one that consumes nothing, and it is exactly what "finite" excludes.

A bound on the length of every run is what an NP argument needs of the search space: the
certificate is the run, and `symbSteps_le_measure` says its length is linear in the size of the
configuration. It also gives the strong termination §3.5 opens with ("toutes les sémantiques
considérées jusqu'à présent terminent fortement sur les configurations finies").
-/

/-! ## The dag of a term

The thesis measures a configuration by "le nombre de sous-termes distincts dans l'ensemble des
expressions de la configuration (codage des termes avec partage)": terms are shared, so the
size counts *distinct* subterms, the nodes of a dag. -/

namespace Preliminaires

variable {S : Signature} {α : S.Srt → Type}

/-- A finite union of finite sets is no larger than the sum of their sizes. -/
theorem ncard_biUnion_le {ι : Type*} {β : Type*} (F : Finset ι) (g : ι → Set β)
    (_hg : ∀ i, (g i).Finite) :
    (⋃ i ∈ (F : Set ι), g i).ncard ≤ ∑ i ∈ F, (g i).ncard := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)

namespace Term

/-- The subterms of a term, sort included: the nodes of its dag. -/
def subterms : ∀ {τ : S.Srt}, Term S α τ → Set ((υ : S.Srt) × Term S α υ)
  | τ, .var x => {⟨τ, .var x⟩}
  | τ, .app f hf ts => insert ⟨τ, .app f hf ts⟩ (⋃ i, (ts i).subterms)

@[simp] theorem subterms_var {τ : S.Srt} (x : α τ) :
    (Term.var x : Term S α τ).subterms = {⟨τ, Term.var x⟩} := rfl

@[simp] theorem subterms_app {τ : S.Srt} (f : S.Op) (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Term S α (S.argSort f i)) :
    (Term.app f hf ts).subterms = insert ⟨τ, Term.app f hf ts⟩ (⋃ i, (ts i).subterms) := rfl

theorem self_mem_subterms {τ : S.Srt} (t : Term S α τ) :
    (⟨τ, t⟩ : (υ : S.Srt) × Term S α υ) ∈ t.subterms := by
  cases t with
  | var x => rfl
  | app f hf ts => exact Set.mem_insert _ _

theorem subterms_finite {τ : S.Srt} (t : Term S α τ) : t.subterms.Finite := by
  induction t with
  | var x => exact Set.finite_singleton _
  | app f hf ts ih => exact (Set.finite_iUnion fun i => ih i).insert _

/-- Substituting maps the dag of a term into the dag of the term with every node substituted,
together with the dags of the values put at its variables. -/
theorem subterms_subst [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α α) :
    (t.subst σ).subterms ⊆
      (fun p : (υ : S.Srt) × Term S α υ => (⟨p.1, p.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)) ''
          t.subterms ∪ ⋃ p ∈ (t.varFinset : Set (Sigma α)), (σ p.1 p.2).subterms := by
  induction t with
  | var x =>
    intro q hq
    refine Or.inr ?_
    rw [Set.mem_iUnion₂]
    exact ⟨⟨_, x⟩, by simp, hq⟩
  | app f hf ts ih =>
    intro q hq
    rw [Term.subst_app, subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · exact Or.inl ⟨⟨_, Term.app f hf ts⟩, self_mem_subterms _, rfl⟩
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      rcases ih i hi with hc | hc
      · obtain ⟨p, hp, rfl⟩ := hc
        exact Or.inl ⟨p, Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, hp⟩), rfl⟩
      · rw [Set.mem_iUnion₂] at hc
        obtain ⟨p, hp, hq⟩ := hc
        refine Or.inr (Set.mem_biUnion ?_ hq)
        simp only [Finset.mem_coe, Term.varFinset_app, Finset.mem_biUnion, Finset.mem_univ,
          true_and]
        exact ⟨i, by simpa using hp⟩

/-- **The dag of a substituted term** is no larger than the dag of the term plus the dags of
the values substituted into it: with sharing, substitution does not multiply. -/
theorem ncard_subterms_subst [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ)
    (σ : Subst S α α) :
    (t.subst σ).subterms.ncard ≤
      t.subterms.ncard + ∑ p ∈ t.varFinset, (σ p.1 p.2).subterms.ncard := by
  classical
  have hfin₁ : ((fun p : (υ : S.Srt) × Term S α υ =>
      (⟨p.1, p.2.subst σ⟩ : (υ : S.Srt) × Term S α υ)) '' t.subterms).Finite :=
    (subterms_finite t).image _
  have hfin₂ : (⋃ p ∈ (t.varFinset : Set (Sigma α)), (σ p.1 p.2).subterms).Finite :=
    t.varFinset.finite_toSet.biUnion fun p _ => subterms_finite _
  refine le_trans (Set.ncard_le_ncard (subterms_subst t σ) (hfin₁.union hfin₂)) ?_
  refine le_trans (Set.ncard_union_le _ _) (Nat.add_le_add ?_ ?_)
  · exact Set.ncard_image_le (subterms_finite t)
  · exact ncard_biUnion_le _ _ fun p => subterms_finite _

end Term

end Preliminaires


namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Finite processes and their instructions -/

/-- A *finite* process (§3.5): one with no replication. -/
def Proc.NoRepl : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.NoRepl ∧ Q.NoRepl
  | .repl _ => False
  | .input _ _ P => P.NoRepl
  | .output _ _ P => P.NoRepl
  | .ite _ _ P Q => P.NoRepl ∧ Q.NoRepl
  | .new _ P => P.NoRepl
  | .wait P => P.NoRepl

/-- The number of instructions of a process: its constructors, the thesis' "nombre total
d'instructions (codage des squelettes de processus sans partage)". -/
def Proc.instr : Proc S α ι → ℕ
  | .nil => 1
  | .par P Q => 1 + P.instr + Q.instr
  | .repl P => 1 + P.instr
  | .input _ _ P => 1 + P.instr
  | .output _ _ P => 1 + P.instr
  | .ite _ _ P Q => 1 + P.instr + Q.instr
  | .new _ P => 1 + P.instr
  | .wait P => 1 + P.instr

@[simp] theorem Proc.instr_nil : (Proc.nil : Proc S α ι).instr = 1 := rfl

@[simp] theorem Proc.instr_par (P Q : Proc S α ι) :
    (P.par Q).instr = 1 + P.instr + Q.instr := rfl

@[simp] theorem Proc.instr_input {τ υ : S.Srt} (u : Val S α ι τ) (x : α υ) (P : Proc S α ι) :
    (Proc.input u x P).instr = 1 + P.instr := rfl

@[simp] theorem Proc.instr_output {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ)
    (P : Proc S α ι) : (Proc.output u v P).instr = 1 + P.instr := rfl

@[simp] theorem Proc.instr_ite {τ : S.Srt} (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).instr = 1 + P.instr + Q.instr := rfl

@[simp] theorem Proc.instr_new {τ : S.Srt} (x : α τ) (P : Proc S α ι) :
    (Proc.new x P).instr = 1 + P.instr := rfl

@[simp] theorem Proc.instr_wait (P : Proc S α ι) : P.wait.instr = 1 + P.instr := rfl

theorem Proc.instr_pos (P : Proc S α ι) : 0 < P.instr := by
  cases P <;> simp [Proc.instr]

section Subst

variable [DecidableEq (Sigma α)]

/-- Substitution changes the values of a process, not its skeleton. -/
@[simp] theorem Proc.instr_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) : (P.substVar x t).instr = P.instr := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => simp [Proc.substVar, ihP, ihQ]
  | repl P ih => simp [Proc.substVar, Proc.instr, ih]
  | input u y P ih =>
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) <;>
      simp [Proc.substVar, h, ih]
  | output u v P ih => simp [Proc.substVar, ih]
  | ite u v P Q ihP ihQ => simp [Proc.substVar, ihP, ihQ]
  | new y P ih =>
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) <;>
      simp [Proc.substVar, h, ih]
  | wait P ih => simp [Proc.substVar, ih]

@[simp] theorem Proc.noRepl_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) : (P.substVar x t).NoRepl ↔ P.NoRepl := by
  induction P with
  | nil => exact Iff.rfl
  | par P Q ihP ihQ => simp [Proc.substVar, Proc.NoRepl, ihP, ihQ]
  | repl P ih => exact Iff.rfl
  | input u y P ih =>
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) <;>
      simp [Proc.substVar, Proc.NoRepl, h, ih]
  | output u v P ih => simpa [Proc.substVar, Proc.NoRepl] using ih
  | ite u v P Q ihP ihQ => simp [Proc.substVar, Proc.NoRepl, ihP, ihQ]
  | new y P ih =>
    by_cases h : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α) <;>
      simp [Proc.substVar, Proc.NoRepl, h, ih]
  | wait P ih => simpa [Proc.substVar, Proc.NoRepl] using ih

end Subst

/-! ## The measure of a configuration -/

/-- A finite configuration: no process replicates. -/
structure PreConfig.NoRepl (K : PreConfig S α ι) : Prop where
  /-- The running processes are finite. -/
  running : ∀ P ∈ K.running, P.NoRepl
  /-- So are the waiting ones. -/
  waiting : ∀ P ∈ K.waiting, P.NoRepl

/-- The instructions of a configuration. -/
def PreConfig.instr (K : PreConfig S α ι) : ℕ :=
  (K.running.map Proc.instr).sum + (K.waiting.map Proc.instr).sum

/-- The measure a symbolic step decreases: twice the instructions, plus one while a process
waits — (wait) trades an instruction for the flag, and (next) spends the flag. -/
def SymbConfig.measure (J : SymbConfig S α ι) : ℕ :=
  2 * J.config.instr + min 1 (Multiset.card J.config.waiting)

@[simp] theorem PreConfig.instr_mk (N : ι → Finset S.Op) (Pe Pa : Multiset (Proc S α ι)) :
    PreConfig.instr (⟨N, Pe, Pa⟩ : PreConfig S α ι)
      = (Pe.map Proc.instr).sum + (Pa.map Proc.instr).sum := rfl

@[simp] theorem SymbConfig.measure_mk (K : PreConfig S α ι) (Γ : CSystem S α ι) :
    SymbConfig.measure (⟨K, Γ⟩ : SymbConfig S α ι)
      = 2 * K.instr + min 1 (Multiset.card K.waiting) := rfl

section Steps

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- A step keeps a configuration finite. -/
theorem SymbTransition.noRepl {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hnr : J.config.NoRepl) : J'.config.NoRepl := by
  have hrun := hnr.running
  have hwait := hnr.waiting
  cases h with
  | @nil N Pe Pa Γ => exact ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), hwait⟩
  | @par N Pe Pa P Q Γ =>
    have hPQ : (Proc.par P Q).NoRepl := hrun (Proc.par P Q) (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P Γ => exact absurd (hrun (Proc.repl P) (Multiset.mem_cons_self _ _)) id
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hP : (Proc.input u x P).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    have hQ : (Proc.output v t Q).NoRepl :=
      hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.noRepl_substVar x t P).mpr hP
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hQ
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q Γ =>
    have hPQ : (Proc.ite u v P Q).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q Γ =>
    have hPQ : (Proc.ite u v P Q).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    have hP : (Proc.new x P).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.noRepl_substVar x _ P).mpr hP
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P Γ =>
    have hP : (Proc.wait P).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · exact hwait R hR
  | @next N Pe Pa Γ hPa => exact ⟨hwait, fun R hR => absurd hR (by simp)⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hP : (Proc.input u x P).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.noRepl_substVar x _ P).mpr hP
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hQ : (Proc.output u t Q).NoRepl := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hQ
    · exact hrun R (Multiset.mem_cons_of_mem hR)

/-- **Every step of a finite configuration consumes something**: the measure drops. Only
(repl) does not, which is what finiteness excludes. -/
theorem SymbTransition.measure_lt {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hnr : J.config.NoRepl) : J'.measure < J.measure := by
  cases h with
  | @nil N Pe Pa Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_nil]
    omega
  | @par N Pe Pa P Q Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_par]
    omega
  | @repl N Pe Pa P Γ =>
    exact absurd (hnr.running (Proc.repl P) (Multiset.mem_cons_self _ _)) id
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_input, Proc.instr_output, Proc.instr_substVar]
    omega
  | @test_true N Pe Pa τ u v P Q Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_ite]
    omega
  | @test_false N Pe Pa τ u v P Q Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_ite]
    omega
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_new, Proc.instr_substVar]
    omega
  | @wait N Pe Pa P Γ =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_wait, Multiset.card_cons]
    omega
  | @next N Pe Pa Γ hPa =>
    have hcard : 1 ≤ Multiset.card Pa := Multiset.card_pos.mpr hPa
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_zero, Multiset.sum_zero,
      Multiset.card_zero]
    omega
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_input, Proc.instr_substVar]
    omega
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    simp only [SymbConfig.measure_mk, PreConfig.instr_mk, Multiset.map_cons, Multiset.sum_cons,
      Proc.instr_output]
    omega

/-- **A run of a finite configuration is short**: its length is at most the measure, hence
linear in the number of instructions. This is also the strong termination of `→s` on finite
configurations. -/
theorem symbSteps_le_measure : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    J.config.NoRepl → SymbSteps n J J' → n ≤ J.measure
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, J, J', hnr, ⟨J₁, hstep, hrest⟩ => by
    have h1 : J₁.measure < J.measure := hstep.measure_lt hnr
    have h2 : n ≤ J₁.measure := symbSteps_le_measure (hstep.noRepl hnr) hrest
    omega

end Steps

/-! ## The dag of a configuration -/

section Dag

/-- The nodes of the dag of a value. -/
def Val.subterms {τ : S.Srt} (u : Val S α ι τ) : Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ i, (u i).subterms

theorem Val.subterms_finite [Finite ι] {τ : S.Srt} (u : Val S α ι τ) : u.subterms.Finite :=
  Set.finite_iUnion fun _ => Term.subterms_finite _

/-- The nodes of the dag of the values of a process. -/
def Proc.subterms : Proc S α ι → Set ((υ : S.Srt) × Term S α υ)
  | .nil => ∅
  | .par P Q => P.subterms ∪ Q.subterms
  | .repl P => P.subterms
  | .input u _ P => Val.subterms u ∪ P.subterms
  | .output u v P => Val.subterms u ∪ Val.subterms v ∪ P.subterms
  | .ite u v P Q => Val.subterms u ∪ Val.subterms v ∪ P.subterms ∪ Q.subterms
  | .new _ P => P.subterms
  | .wait P => P.subterms

theorem Proc.subterms_finite [Finite ι] (P : Proc S α ι) : P.subterms.Finite := by
  induction P with
  | nil => exact Set.finite_empty
  | par P Q ihP ihQ => exact ihP.union ihQ
  | repl P ih => exact ih
  | input u x P ih => exact (Val.subterms_finite u).union ih
  | output u v P ih => exact ((Val.subterms_finite u).union (Val.subterms_finite v)).union ih
  | ite u v P Q ihP ihQ =>
    exact (((Val.subterms_finite u).union (Val.subterms_finite v)).union ihP).union ihQ
  | new x P ih => exact ih
  | wait P ih => exact ih

/-- The nodes of the dag of an item. -/
def Item.subterms : Item S α ι → Set ((υ : S.Srt) × Term S α υ)
  | .pub _ t => Val.subterms t
  | .ded _ => ∅
  | .eq u v => Val.subterms u ∪ Val.subterms v
  | .neq u v => Val.subterms u ∪ Val.subterms v

theorem Item.subterms_finite [Finite ι] (it : Item S α ι) : it.subterms.Finite := by
  cases it with
  | pub w t => exact Val.subterms_finite t
  | ded x => exact Set.finite_empty
  | eq u v => exact (Val.subterms_finite u).union (Val.subterms_finite v)
  | neq u v => exact (Val.subterms_finite u).union (Val.subterms_finite v)

/-- The nodes of the dag of a system. -/
def csSubterms (Γ : CSystem S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ it ∈ {it : Item S α ι | it ∈ Γ}, Item.subterms it

theorem csSubterms_finite [Finite ι] (Γ : CSystem S α ι) : (csSubterms Γ).Finite :=
  Γ.finite_toSet.biUnion fun it _ => Item.subterms_finite it

@[simp] theorem csSubterms_append (Γ Δ : CSystem S α ι) :
    csSubterms (Γ ++ Δ) = csSubterms Γ ∪ csSubterms Δ := by
  ext q
  simp only [csSubterms, Set.mem_iUnion₂, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨it, hit | hit, hq⟩
    · exact Or.inl ⟨it, hit, hq⟩
    · exact Or.inr ⟨it, hit, hq⟩
  · rintro (⟨it, hit, hq⟩ | ⟨it, hit, hq⟩)
    · exact ⟨it, Or.inl hit, hq⟩
    · exact ⟨it, Or.inr hit, hq⟩

/-- The nodes of the dag of a configuration: its processes and its system. -/
def PreConfig.subterms (K : PreConfig S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  (⋃ P ∈ {P : Proc S α ι | P ∈ K.running}, Proc.subterms P) ∪
    ⋃ P ∈ {P : Proc S α ι | P ∈ K.waiting}, Proc.subterms P

theorem PreConfig.subterms_finite [Finite ι] (K : PreConfig S α ι) : K.subterms.Finite :=
  (K.running.finite_toSet.biUnion fun P _ => Proc.subterms_finite P).union
    (K.waiting.finite_toSet.biUnion fun P _ => Proc.subterms_finite P)

/-- The dag of a symbolic configuration. -/
def SymbConfig.subterms (J : SymbConfig S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  J.config.subterms ∪ csSubterms J.sys

theorem SymbConfig.subterms_finite [Finite ι] (J : SymbConfig S α ι) : J.subterms.Finite :=
  J.config.subterms_finite.union (csSubterms_finite J.sys)

/-- The size of a configuration: its instructions, and the nodes of its dag. This is the
thesis' measure — process skeletons without sharing, terms with sharing. -/
noncomputable def SymbConfig.size (J : SymbConfig S α ι) : ℕ :=
  J.config.instr + J.subterms.ncard

end Dag

end Specification
