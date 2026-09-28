import Specification.Replay
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice

/-!
# §3.5: the resources a symbolic run consumes

Theorems 3.17 and 3.18 read "résoluble en temps polynomial non-déterministe avec oracle", and
the arguments behind them are three counting facts about the symbolic semantics of Table 3.9:
a run of a *finite* configuration — one with no replication — is short, the constraint systems
it builds are small, and, modulo renaming, a configuration has few successors. This file proves
the first two; the third — that a configuration has boundedly many successors up to renaming —
is not proved anywhere here.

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

/-- The dag of a node of a dag is part of it. -/
theorem subterms_subset {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ t.subterms) : q.2.subterms ⊆ t.subterms := by
  induction t with
  | var x =>
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact subset_rfl
  | app f hf ts ih =>
    rcases hq with rfl | hq
    · exact subset_rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      intro r hr
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi hr⟩)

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

/-- **A node's instance is a node of the instance**: this is the thesis' `st(t)σ ⊆ st(tσ)`. -/
theorem mem_subterms_subst (σ : Subst S α α) :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ}, q ∈ t.subterms →
      (⟨q.1, q.2.subst σ⟩ : (υ : S.Srt) × Term S α υ) ∈ (t.subst σ).subterms
  | _, .var x, q, hq => by
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact self_mem_subterms _
  | _, .app f hf ts, q, hq => by
    rcases hq with rfl | hq
    · rw [Term.subst_app]
      exact self_mem_subterms _
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      rw [Term.subst_app, subterms_app]
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, mem_subterms_subst σ hi⟩)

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

/-! ### Size and the dag -/

/-- A subterm is no larger than the term. -/
theorem size_le_of_mem_subterms :
    ∀ {τ : S.Srt} {t : Term S α τ} {q : (υ : S.Srt) × Term S α υ},
      q ∈ t.subterms → q.2.size ≤ t.size
  | _, .var x, q, hq => by
    rw [Term.subterms_var, Set.mem_singleton_iff] at hq
    rw [hq]
  | _, .app f hf ts, q, hq => by
    rw [Term.subterms_app, Set.mem_insert_iff] at hq
    rcases hq with rfl | hq
    · exact le_rfl
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      have h1 : q.2.size ≤ (ts i).size := Term.size_le_of_mem_subterms hi
      have h2 : (ts i).size ≤ ∑ j, (ts j).size :=
        Finset.single_le_sum (f := fun j => (ts j).size) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      rw [Term.size_app]
      omega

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

/-- Substituting does not change which variables a process binds, as a multiset. -/
@[simp] theorem Proc.boundVarsMs_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) : (P.substVar x t).boundVarsMs = P.boundVarsMs := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.substVar, boundVarsMs, boundVarsMs, ihP, ihQ]
  | repl P ih => rw [Proc.substVar, boundVarsMs, boundVarsMs, ih]
  | output u v P ih => rw [Proc.substVar, boundVarsMs, boundVarsMs, ih]
  | ite u v P Q ihP ihQ => rw [Proc.substVar, boundVarsMs, boundVarsMs, ihP, ihQ]
  | wait P ih => rw [Proc.substVar, boundVarsMs, boundVarsMs, ih]
  | input u y P ih =>
    rw [Proc.substVar]
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
      rfl
    · rw [ite_eq_right hy, boundVarsMs, boundVarsMs, ih]
  | new y P ih =>
    rw [Proc.substVar]
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy]
    · rw [ite_eq_right hy, boundVarsMs, boundVarsMs, ih]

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

/-- **No step of a finite configuration duplicates a binder**: the binders of the result are a
sub-multiset of those of the source. Only (repl) would duplicate them. -/
theorem SymbTransition.boundVarsMs_le {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hnr : J.config.NoRepl) : J'.config.boundVarsMs ≤ J.config.boundVarsMs := by
  cases h
  case repl N Pe Pa P Γ =>
    exact absurd (hnr.running (Proc.repl P) (Multiset.mem_cons_self _ _)) id
  all_goals
    refine Multiset.le_iff_count.mpr fun a => ?_
    simp only [PreConfig.boundVarsMs, Multiset.cons_bind, Proc.boundVarsMs,
      Proc.boundVarsMs_substVar, Multiset.zero_bind, Multiset.count_add, Multiset.count_cons,
      Multiset.count_zero]
    first
      | (split_ifs <;> omega)
      | omega

/-- Hence a finite configuration whose binders are distinct keeps them so. -/
theorem SymbTransition.nodup {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hnr : J.config.NoRepl) (hnd : J.config.boundVarsMs.Nodup) :
    J'.config.boundVarsMs.Nodup :=
  Multiset.nodup_of_le (h.boundVarsMs_le hnr) hnd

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

/-! ## The dag of a configuration

A configuration is read through the *values* it contains: the dag of one component is the dag
of the `i`-th term of each of them, and the dag of the configuration is the union over the
components. The component has to be kept, because the accumulated substitution acts on each
one separately. -/

section Dag

/-- The values a process contains. -/
def Proc.vals : Proc S α ι → Set ((υ : S.Srt) × Val S α ι υ)
  | .nil => ∅
  | .par P Q => P.vals ∪ Q.vals
  | .repl P => P.vals
  | .input u _ P => insert ⟨_, u⟩ P.vals
  | .output u v P => insert ⟨_, u⟩ (insert ⟨_, v⟩ P.vals)
  | .ite u v P Q => insert ⟨_, u⟩ (insert ⟨_, v⟩ (P.vals ∪ Q.vals))
  | .new _ P => P.vals
  | .wait P => P.vals

theorem Proc.vals_finite (P : Proc S α ι) : P.vals.Finite := by
  induction P with
  | nil => exact Set.finite_empty
  | par P Q ihP ihQ => exact ihP.union ihQ
  | repl P ih => exact ih
  | input u x P ih => exact ih.insert _
  | output u v P ih => exact (ih.insert _).insert _
  | ite u v P Q ihP ihQ => exact ((ihP.union ihQ).insert _).insert _
  | new x P ih => exact ih
  | wait P ih => exact ih

/-- The values an item contains. -/
def Item.vals : Item S α ι → Set ((υ : S.Srt) × Val S α ι υ)
  | .pub _ t => {⟨_, t⟩}
  | .ded _ => ∅
  | .eq u v => {⟨_, u⟩, ⟨_, v⟩}
  | .neq u v => {⟨_, u⟩, ⟨_, v⟩}

theorem Item.vals_finite (it : Item S α ι) : it.vals.Finite := by
  cases it with
  | pub w t => exact Set.finite_singleton _
  | ded x => exact Set.finite_empty
  | eq u v => exact (Set.finite_singleton _).insert _
  | neq u v => exact (Set.finite_singleton _).insert _

/-- The values a system contains. -/
def csVals (Γ : CSystem S α ι) : Set ((υ : S.Srt) × Val S α ι υ) :=
  ⋃ it ∈ {it : Item S α ι | it ∈ Γ}, Item.vals it

theorem csVals_finite (Γ : CSystem S α ι) : (csVals Γ).Finite :=
  Γ.finite_toSet.biUnion fun it _ => Item.vals_finite it

@[simp] theorem csVals_append (Γ Δ : CSystem S α ι) :
    csVals (Γ ++ Δ) = csVals Γ ∪ csVals Δ := by
  ext q
  simp only [csVals, Set.mem_iUnion₂, Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
  constructor
  · rintro ⟨it, hit | hit, hq⟩
    · exact Or.inl ⟨it, hit, hq⟩
    · exact Or.inr ⟨it, hit, hq⟩
  · rintro (⟨it, hit, hq⟩ | ⟨it, hit, hq⟩)
    · exact ⟨it, Or.inl hit, hq⟩
    · exact ⟨it, Or.inr hit, hq⟩

@[simp] theorem csVals_nil : csVals ([] : CSystem S α ι) = ∅ := by
  simp [csVals]

@[simp] theorem csVals_singleton (it : Item S α ι) : csVals [it] = it.vals := by
  ext q
  simp [csVals]

@[simp] theorem csVals_cons (it : Item S α ι) (Γ : CSystem S α ι) :
    csVals (it :: Γ) = Item.vals it ∪ csVals Γ := by
  have : it :: Γ = [it] ++ Γ := rfl
  rw [this, csVals_append, csVals_singleton]

/-- The dag of a constraint system: the nodes of every component of every value it carries.
This is the thesis' measure of an S-equivalence or satisfiability problem, "le nombre de
sous-termes distincts dans les systèmes de contraintes en entrée". -/
def csSubterms (Γ : CSystem S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ i : ι, ⋃ u ∈ csVals Γ, (u.2 i).subterms

/-- Its size. -/
noncomputable def csSize (Γ : CSystem S α ι) : ℕ := (csSubterms Γ).ncard

theorem mem_csSubterms {Γ : CSystem S α ι} {u : (υ : S.Srt) × Val S α ι υ} (hu : u ∈ csVals Γ)
    (i : ι) {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ (u.2 i).subterms) : q ∈ csSubterms Γ :=
  Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion hu hq⟩

/-- The values a configuration contains. -/
def PreConfig.vals (K : PreConfig S α ι) : Set ((υ : S.Srt) × Val S α ι υ) :=
  (⋃ P ∈ {P : Proc S α ι | P ∈ K.running}, Proc.vals P) ∪
    ⋃ P ∈ {P : Proc S α ι | P ∈ K.waiting}, Proc.vals P

theorem PreConfig.vals_finite (K : PreConfig S α ι) : K.vals.Finite :=
  (K.running.finite_toSet.biUnion fun P _ => Proc.vals_finite P).union
    (K.waiting.finite_toSet.biUnion fun P _ => Proc.vals_finite P)

/-- The values a symbolic configuration contains: those of its processes and of its system. -/
def SymbConfig.vals (J : SymbConfig S α ι) : Set ((υ : S.Srt) × Val S α ι υ) :=
  J.config.vals ∪ csVals J.sys

theorem SymbConfig.vals_finite (J : SymbConfig S α ι) : J.vals.Finite :=
  J.config.vals_finite.union (csVals_finite J.sys)

/-- The dag of one component of a configuration. -/
def SymbConfig.subtermsAt (J : SymbConfig S α ι) (i : ι) :
    Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ u ∈ J.vals, (u.2 i).subterms

/-- The dag of a configuration: the nodes of every component of every value. -/
def SymbConfig.subterms (J : SymbConfig S α ι) : Set ((υ : S.Srt) × Term S α υ) :=
  ⋃ i, J.subtermsAt i

theorem SymbConfig.subtermsAt_finite (J : SymbConfig S α ι) (i : ι) :
    (J.subtermsAt i).Finite :=
  J.vals_finite.biUnion fun _ _ => Term.subterms_finite _

theorem SymbConfig.subterms_finite [Finite ι] (J : SymbConfig S α ι) : J.subterms.Finite :=
  Set.finite_iUnion fun i => J.subtermsAt_finite i

theorem SymbConfig.subtermsAt_subset_subterms (J : SymbConfig S α ι) (i : ι) :
    J.subtermsAt i ⊆ J.subterms := fun _ hq => Set.mem_iUnion.mpr ⟨i, hq⟩

/-- The size of a configuration: its instructions, and the nodes of its dag. This is the
thesis' measure — process skeletons without sharing, terms with sharing. -/
noncomputable def SymbConfig.size (J : SymbConfig S α ι) : ℕ :=
  J.config.instr + J.subterms.ncard

/-- A constant has itself for only node. -/
theorem subterms_constTerm {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) :
    (constTerm h0 hτ : Term S α τ).subterms = {⟨τ, constTerm h0 hτ⟩} := by
  rw [constTerm, Term.subterms_app]
  refine Set.Subset.antisymm (fun q hq => ?_) (fun q hq => ?_)
  · rcases hq with rfl | hq
    · rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, -⟩ := hq
      exact (Fin.cast h0 i).elim0
  · obtain rfl : q = ⟨τ, constTerm h0 hτ⟩ := hq
    exact Set.mem_insert _ _

end Dag

/-! ## Reading a configuration's values -/

section Vals

variable [DecidableEq (Sigma α)]

theorem Term.varFinset_subset_of_mem_subterms {τ : S.Srt} {t : Term S α τ}
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ t.subterms) : q.2.varFinset ⊆ t.varFinset := by
  induction t with
  | var x =>
    obtain rfl : q = ⟨_, Term.var x⟩ := hq
    exact subset_rfl
  | app f hf ts ih =>
    rcases hq with rfl | hq
    · exact subset_rfl
    · rw [Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      refine (ih i hi).trans ?_
      rw [Term.varFinset_app]
      exact Finset.subset_biUnion_of_mem (fun j => (ts j).varFinset) (Finset.mem_univ i)

theorem Term.var_mem_subterms {τ υ : S.Srt} {t : Term S α τ} {y : α υ}
    (hy : (⟨υ, y⟩ : Sigma α) ∈ t.varFinset) :
    (⟨υ, Term.var y⟩ : (ν : S.Srt) × Term S α ν) ∈ t.subterms := by
  induction t with
  | var x =>
    rw [Term.varFinset_var, Finset.mem_singleton] at hy
    obtain ⟨rfl, hq⟩ := Sigma.ext_iff.mp hy
    obtain rfl := eq_of_heq hq
    exact rfl
  | app f hf ts ih =>
    rw [Term.varFinset_app, Finset.mem_biUnion] at hy
    obtain ⟨i, -, hi⟩ := hy
    exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i, ih i hi⟩)

/-- The variables of a value of a process are free or bound in it. -/
theorem Proc.vars_of_mem_vals {P : Proc S α ι} {u : (υ : S.Srt) × Val S α ι υ}
    (hu : u ∈ P.vals) : Val.vars u.2 ⊆ P.freeVars ∪ P.boundVars := by
  induction P with
  | nil => exact absurd hu (by simp [Proc.vals])
  | par P Q ihP ihQ =>
    rcases hu with hu | hu
    · intro p hp
      rcases ihP hu hp with hc | hc
      · exact Or.inl (Or.inl hc)
      · exact Or.inr (Or.inl hc)
    · intro p hp
      rcases ihQ hu hp with hc | hc
      · exact Or.inl (Or.inr hc)
      · exact Or.inr (Or.inr hc)
  | repl P ih => exact ih hu
  | input v x P ih =>
    intro p hp
    rcases hu with rfl | hu
    · exact Or.inl (Or.inl hp)
    · rcases ih hu hp with hc | hc
      · by_cases hpx : p = ⟨_, x⟩
        · exact Or.inr (hpx ▸ Set.mem_insert _ _)
        · exact Or.inl (Or.inr ⟨hc, hpx⟩)
      · exact Or.inr (Set.mem_insert_of_mem _ hc)
  | output v w P ih =>
    intro p hp
    rcases hu with rfl | hu
    · exact Or.inl (Or.inl (Or.inl hp))
    · rcases hu with rfl | hu
      · exact Or.inl (Or.inl (Or.inr hp))
      · rcases ih hu hp with hc | hc
        · exact Or.inl (Or.inr hc)
        · exact Or.inr hc
  | ite v w P Q ihP ihQ =>
    intro p hp
    rcases hu with rfl | hu
    · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
    · rcases hu with rfl | hu
      · exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
      · rcases hu with hu | hu
        · rcases ihP hu hp with hc | hc
          · exact Or.inl (Or.inl (Or.inr hc))
          · exact Or.inr (Or.inl hc)
        · rcases ihQ hu hp with hc | hc
          · exact Or.inl (Or.inr hc)
          · exact Or.inr (Or.inr hc)
  | new x P ih =>
    intro p hp
    rcases ih hu hp with hc | hc
    · by_cases hpx : p = ⟨_, x⟩
      · exact Or.inr (hpx ▸ Set.mem_insert _ _)
      · exact Or.inl ⟨hc, hpx⟩
    · exact Or.inr (Set.mem_insert_of_mem _ hc)
  | wait P ih => exact ih hu

/-- A variable of one component of a value is a variable of the value. -/
theorem Val.mem_vars_of_mem_varFinset {τ : S.Srt} {u : Val S α ι τ} {i : ι} {p : Sigma α}
    (hp : p ∈ (u i).varFinset) : p ∈ Val.vars u :=
  Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hp⟩

/-- Substituting a variable a process does not rebind substitutes each of its values. -/
theorem Proc.mem_vals_substVar {υ₀ : S.Srt} {x : α υ₀} {v : Val S α ι υ₀} {P : Proc S α ι}
    (hxP : (⟨υ₀, x⟩ : Sigma α) ∉ P.boundVars) {w : (υ : S.Srt) × Val S α ι υ}
    (hw : w ∈ (P.substVar x v).vals) : ∃ r ∈ P.vals, w = ⟨r.1, r.2.substVar x v⟩ := by
  induction P with
  | nil => exact absurd hw (by simp [Proc.substVar, Proc.vals])
  | par P Q ihP ihQ =>
    rw [Proc.substVar, Proc.vals] at hw
    rcases hw with hw | hw
    · obtain ⟨r, hr, rfl⟩ :=
        ihP (fun hc => hxP (by rw [Proc.boundVars]; exact Or.inl hc)) hw
      exact ⟨r, by rw [Proc.vals]; exact Or.inl hr, rfl⟩
    · obtain ⟨r, hr, rfl⟩ :=
        ihQ (fun hc => hxP (by rw [Proc.boundVars]; exact Or.inr hc)) hw
      exact ⟨r, by rw [Proc.vals]; exact Or.inr hr, rfl⟩
  | repl P ih =>
    rw [Proc.substVar, Proc.vals] at hw
    obtain ⟨r, hr, rfl⟩ := ih (fun hc => hxP (by rw [Proc.boundVars]; exact hc)) hw
    exact ⟨r, by rw [Proc.vals]; exact hr, rfl⟩
  | input a y P ih =>
    have hy : (⟨_, y⟩ : Sigma α) ≠ (⟨υ₀, x⟩ : Sigma α) := fun hc =>
      hxP (by rw [Proc.boundVars, ← hc]; exact Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hy, Proc.vals] at hw
    rcases hw with rfl | hw
    · exact ⟨⟨_, a⟩, by rw [Proc.vals]; exact Set.mem_insert _ _, rfl⟩
    · obtain ⟨r, hr, rfl⟩ :=
        ih (fun hc => hxP (by rw [Proc.boundVars]; exact Set.mem_insert_of_mem _ hc)) hw
      exact ⟨r, by rw [Proc.vals]; exact Set.mem_insert_of_mem _ hr, rfl⟩
  | output a b P ih =>
    rw [Proc.substVar, Proc.vals] at hw
    rcases hw with rfl | hw
    · exact ⟨⟨_, a⟩, by rw [Proc.vals]; exact Set.mem_insert _ _, rfl⟩
    · rcases hw with rfl | hw
      · exact ⟨⟨_, b⟩, by rw [Proc.vals]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩
      · obtain ⟨r, hr, rfl⟩ := ih (fun hc => hxP (by rw [Proc.boundVars]; exact hc)) hw
        exact ⟨r, by
          rw [Proc.vals]
          exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hr), rfl⟩
  | ite a b P Q ihP ihQ =>
    rw [Proc.substVar, Proc.vals] at hw
    rcases hw with rfl | hw
    · exact ⟨⟨_, a⟩, by rw [Proc.vals]; exact Set.mem_insert _ _, rfl⟩
    · rcases hw with rfl | hw
      · exact ⟨⟨_, b⟩, by rw [Proc.vals]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _), rfl⟩
      · rcases hw with hw | hw
        · obtain ⟨r, hr, rfl⟩ :=
            ihP (fun hc => hxP (by rw [Proc.boundVars]; exact Or.inl hc)) hw
          exact ⟨r, by
            rw [Proc.vals]
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hr)), rfl⟩
        · obtain ⟨r, hr, rfl⟩ :=
            ihQ (fun hc => hxP (by rw [Proc.boundVars]; exact Or.inr hc)) hw
          exact ⟨r, by
            rw [Proc.vals]
            exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hr)), rfl⟩
  | new y P ih =>
    have hy : (⟨_, y⟩ : Sigma α) ≠ (⟨υ₀, x⟩ : Sigma α) := fun hc =>
      hxP (by rw [Proc.boundVars, ← hc]; exact Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hy, Proc.vals] at hw
    obtain ⟨r, hr, rfl⟩ :=
      ih (fun hc => hxP (by rw [Proc.boundVars]; exact Set.mem_insert_of_mem _ hc)) hw
    exact ⟨r, by rw [Proc.vals]; exact hr, rfl⟩
  | wait P ih =>
    rw [Proc.substVar, Proc.vals] at hw
    obtain ⟨r, hr, rfl⟩ := ih (fun hc => hxP (by rw [Proc.boundVars]; exact hc)) hw
    exact ⟨r, by rw [Proc.vals]; exact hr, rfl⟩

end Vals

/-! ## Instances of a dag under one substitution

The size of a reachable configuration is bounded by reading every term in it as an *instance*
of a term of the initial configuration under a single substitution — the one the run has
accumulated. Counting is then easy: each initial node has at most one instance per component. -/

section Instances

/-- The component of a value-valued substitution at one index. -/
def atIdx (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (i : ι) : Subst S α α := fun τ x => σ τ x i

/-- The nodes one gets by instantiating a set of nodes at one component. -/
def instancesAt (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (i : ι)
    (D : Set ((υ : S.Srt) × Term S α υ)) : Set ((υ : S.Srt) × Term S α υ) :=
  {q | ∃ p ∈ D, q = ⟨p.1, p.2.subst (atIdx σ i)⟩}

/-- The nodes one gets by instantiating a set of nodes, at any component. -/
def instances (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (D : Set ((υ : S.Srt) × Term S α υ)) :
    Set ((υ : S.Srt) × Term S α υ) := ⋃ i, instancesAt σ i D

theorem mem_instancesAt {σ : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {D : Set ((υ : S.Srt) × Term S α υ)} {p : (υ : S.Srt) × Term S α υ} (hp : p ∈ D) (i : ι) :
    (⟨p.1, p.2.subst (atIdx σ i)⟩ : (υ : S.Srt) × Term S α υ) ∈ instancesAt σ i D :=
  ⟨p, hp, rfl⟩

theorem instancesAt_mono {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D D' : Set ((υ : S.Srt) × Term S α υ)} (h : D ⊆ D') :
    instancesAt σ i D ⊆ instancesAt σ i D' := by
  rintro q ⟨p, hp, rfl⟩
  exact ⟨p, h hp, rfl⟩

/-- **Counting**: a dag has at most one instance of each node per component. -/
theorem ncard_instances_le [Fintype ι] (σ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : D.Finite) :
    (instances σ D).ncard ≤ Fintype.card ι * D.ncard := by
  classical
  have hEq : instances σ D = ⋃ i ∈ (Finset.univ : Finset ι), instancesAt σ i D := by
    refine Set.Subset.antisymm ?_ ?_
    · intro q hq
      rw [instances, Set.mem_iUnion] at hq
      obtain ⟨i, hi⟩ := hq
      exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hi
    · intro q hq
      rw [Set.mem_iUnion₂] at hq
      obtain ⟨i, -, hi⟩ := hq
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have himg : ∀ i : ι, instancesAt σ i D
      = (fun p : (υ : S.Srt) × Term S α υ =>
          (⟨p.1, p.2.subst (atIdx σ i)⟩ : (υ : S.Srt) × Term S α υ)) '' D := by
    intro i
    refine Set.Subset.antisymm ?_ ?_
    · rintro q ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro q ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hstep : ∀ i : ι, (instancesAt σ i D).ncard ≤ D.ncard := by
    intro i
    rw [himg i]
    exact Set.ncard_image_le hD
  have h1 : (⋃ i ∈ (Finset.univ : Finset ι), instancesAt σ i D).ncard
      ≤ ∑ i : ι, (instancesAt σ i D).ncard :=
    Preliminaires.ncard_biUnion_le _ _ fun i => by
      rw [himg i]
      exact hD.image _
  have h2 : ∑ i : ι, (instancesAt σ i D).ncard ≤ ∑ _i : ι, D.ncard :=
    Finset.sum_le_sum fun i _ => hstep i
  rw [hEq]
  refine le_trans h1 (le_trans h2 ?_)
  simp [Finset.sum_const]

theorem instancesAt_finite {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} (i : ι)
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : D.Finite) : (instancesAt σ i D).Finite := by
  refine Set.Finite.subset (hD.image fun p : (υ : S.Srt) × Term S α υ =>
    (⟨p.1, p.2.subst (atIdx σ i)⟩ : (υ : S.Srt) × Term S α υ)) ?_
  rintro q ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

/-- Instances of a subterm-closed dag are closed under subterms, as soon as the values the
substitution assigns are instances too. -/
theorem subterms_subset_instancesAt {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : ∀ p ∈ D, p.2.subterms ⊆ D)
    (himg : ∀ (τ : S.Srt) (x : α τ), ((σ τ x) i).subterms ⊆ instancesAt σ i D) :
    ∀ q ∈ instancesAt σ i D, q.2.subterms ⊆ instancesAt σ i D := by
  classical
  rintro q ⟨p, hp, rfl⟩ r hr
  rcases Term.subterms_subst p.2 (atIdx σ i) hr with hc | hc
  · obtain ⟨p', hp', rfl⟩ := hc
    exact mem_instancesAt (hD p hp hp') i
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨y, -, hy⟩ := hc
    exact himg y.1 y.2 hy

theorem instances_finite [Finite ι] {σ : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : D.Finite) : (instances σ D).Finite :=
  Set.finite_iUnion fun i => instancesAt_finite i hD

variable [DecidableEq (Sigma α)]

/-- A node that does not mention a variable is still an instance after that variable is
assigned, provided it was unassigned before. -/
theorem mem_instancesAt_updSubst {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)} {υ₀ : S.Srt} {x : α υ₀} {v : Val S α ι υ₀}
    (hσx : σ υ₀ x = fun _ => Term.var x) {q : (υ : S.Srt) × Term S α υ}
    (hq : q ∈ instancesAt σ i D) (hx : (⟨υ₀, x⟩ : Sigma α) ∉ q.2.varFinset) :
    q ∈ instancesAt (updSubst σ x v) i D := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨p, hp, ?_⟩
  have hxp : (⟨υ₀, x⟩ : Sigma α) ∉ p.2.varFinset := by
    intro hc
    refine hx ?_
    rw [Term.varFinset_subst]
    refine Finset.mem_biUnion.mpr ⟨⟨υ₀, x⟩, hc, ?_⟩
    rw [atIdx, hσx]
    simp
  refine congrArg (fun t => (⟨p.1, t⟩ : (υ : S.Srt) × Term S α υ)) ?_
  refine subst_congr_of_vars fun υ y hy => ?_
  rw [atIdx, atIdx, updSubst_of_ne _ _ _ _ fun hc => hxp (hc ▸ hy)]

/-- **Substituting into an instance keeps it an instance**, of the same node, under the
substitution extended at the variable being consumed. -/
theorem mem_instancesAt_subst {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)} {υ₀ : S.Srt} {x : α υ₀} {v : Val S α ι υ₀}
    (hσx : σ υ₀ x = fun _ => Term.var x)
    (havoid : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ≠ ⟨υ₀, x⟩ →
      (⟨υ₀, x⟩ : Sigma α) ∉ ((σ τ y) i).varFinset)
    {q : (υ : S.Srt) × Term S α υ} (hq : q ∈ instancesAt σ i D) :
    (⟨q.1, q.2.subst (Term.substVar x (v i))⟩ : (υ : S.Srt) × Term S α υ)
      ∈ instancesAt (updSubst σ x v) i D := by
  obtain ⟨p, hp, rfl⟩ := hq
  refine ⟨p, hp, ?_⟩
  refine congrArg (fun t => (⟨p.1, t⟩ : (υ : S.Srt) × Term S α υ)) ?_
  rw [Term.subst_subst]
  refine subst_congr_of_vars fun υ y hy => ?_
  by_cases hyx : (⟨υ, y⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hq'⟩ := Sigma.ext_iff.mp hyx
    obtain rfl := eq_of_heq hq'
    rw [atIdx, hσx, atIdx, updSubst_self]
    simp
  · rw [atIdx, atIdx, updSubst_of_ne _ _ _ _ hyx]
    refine Eq.trans (subst_congr_of_vars
      (σ' := fun (υ' : S.Srt) (y' : α υ') => (Term.var y' : Term S α υ'))
      fun υ' y' hy' => Term.substVar_of_ne _ _ _ fun hc => havoid υ y hyx (hc ▸ hy')) ?_
    exact Term.subst_id _

end Instances

/-! ## The values of a configuration, rule by rule -/

theorem mem_vals_mk {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {Γ : CSystem S α ι} {u : (υ : S.Srt) × Val S α ι υ} :
    u ∈ (⟨⟨N, Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals ↔
      ((∃ P ∈ Pe, u ∈ Proc.vals P) ∨ (∃ P ∈ Pa, u ∈ Proc.vals P)) ∨ u ∈ csVals Γ := by
  simp only [SymbConfig.vals, PreConfig.vals, Set.mem_union, Set.mem_iUnion₂,
    Set.mem_ofPred_eq, exists_prop]


/-! ## The invariant a run maintains -/

section Invariant

variable [DecidableEq (Sigma α)]

/-- What a run maintains. Every node of every component of the configuration is an instance of
a node of `D` under the substitution `σ` the run has accumulated; so is every node of a value
`σ` assigns; `σ` touches only variables of `B`, has not yet touched the ones the configuration
still binds, and does not mention them. -/
structure Insts (B : Set (Sigma α)) (D : Set ((υ : S.Srt) × Term S α υ))
    (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (J : SymbConfig S α ι) : Prop where
  /-- The dag instantiated is finite. -/
  finite : D.Finite
  /-- And closed under subterms. -/
  closed : ∀ p ∈ D, p.2.subterms ⊆ D
  /-- Every node of the configuration is an instance. -/
  nodes : ∀ i : ι, J.subtermsAt i ⊆ instancesAt σ i D
  /-- The substitution only touches variables of `B`. -/
  support : ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ∉ B → σ τ x = fun _ => Term.var x
  /-- It has not touched the variables the configuration still binds. -/
  unassigned : ∀ p ∈ J.config.boundVars, σ p.1 p.2 = fun _ => Term.var p.2
  /-- And no value it assigns *elsewhere* mentions them. -/
  avoids : ∀ p ∈ J.config.boundVars, ∀ (τ : S.Srt) (x : α τ), (⟨τ, x⟩ : Sigma α) ≠ p →
      ∀ i : ι, p ∉ ((σ τ x) i).varFinset

/-- A configuration whose values and binders are among those of another inherits the
invariant. -/
theorem Insts.mono {B : Set (Sigma α)} {D : Set ((υ : S.Srt) × Term S α υ)}
    {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {J J' : SymbConfig S α ι} (hI : Insts B D σ J)
    (hvals : J'.vals ⊆ J.vals) (hbound : J'.config.boundVars ⊆ J.config.boundVars) :
    Insts B D σ J' := by
  refine ⟨hI.finite, hI.closed, fun i q hq => ?_, hI.support,
    fun p hp => hI.unassigned p (hbound hp),
    fun p hp τ x hne i => hI.avoids p (hbound hp) τ x hne i⟩
  rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hq
  obtain ⟨u, hu, hq⟩ := hq
  exact hI.nodes i (Set.mem_biUnion (hvals hu) hq)

theorem Insts.ofNodes {B : Set (Sigma α)}
    {D : Set ((υ : S.Srt) × Term S α υ)} {σ : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {J J' : SymbConfig S α ι} (hI : Insts B D σ J)
    (hnodes : ∀ i : ι, J'.subtermsAt i ⊆ instancesAt σ i D)
    (hbound : J'.config.boundVars ⊆ J.config.boundVars) : Insts B D σ J' where
  finite := hI.finite
  closed := hI.closed
  nodes := hnodes
  support := hI.support
  unassigned := fun p hp => hI.unassigned p (hbound hp)
  avoids := fun p hp τ x hne i => hI.avoids p (hbound hp) τ x hne i

/-- Adding nodes of their own to the dag instantiated. -/
theorem Insts.union {B : Set (Sigma α)} {D : Set ((υ : S.Srt) × Term S α υ)}
    {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {J : SymbConfig S α ι} (hI : Insts B D σ J)
    {A : Set ((υ : S.Srt) × Term S α υ)} (hA : A.Finite)
    (hAclosed : ∀ p ∈ A, p.2.subterms ⊆ D ∪ A) : Insts B (D ∪ A) σ J where
  finite := hI.finite.union hA
  closed := by
    rintro p (hp | hp)
    · exact (hI.closed p hp).trans Set.subset_union_left
    · exact hAclosed p hp
  nodes := fun i => (hI.nodes i).trans (instancesAt_mono Set.subset_union_left)
  support := hI.support
  unassigned := hI.unassigned
  avoids := hI.avoids

/-- **Substituting a value into an instance**: the nodes of the result are instances under the
substitution extended at the variable consumed. -/
theorem subterms_substVar_subset {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)}
    {υ₀ : S.Srt} {x : α υ₀} (hσx : σ υ₀ x = fun _ => Term.var x)
    (havoid : ∀ (τ : S.Srt) (y : α τ), (⟨τ, y⟩ : Sigma α) ≠ ⟨υ₀, x⟩ →
      (⟨υ₀, x⟩ : Sigma α) ∉ ((σ τ y) i).varFinset)
    {τ : S.Srt} {u : Val S α ι τ} (hu : (u i).subterms ⊆ instancesAt σ i D)
    {v : Val S α ι υ₀} (hv : (v i).subterms ⊆ instancesAt σ i D)
    (hvx : (⟨υ₀, x⟩ : Sigma α) ∉ (v i).varFinset) :
    ((u.substVar x v) i).subterms ⊆ instancesAt (updSubst σ x v) i D := by
  intro r hr
  have h1 : (u.substVar x v) i = (u i).subst (Term.substVar x (v i)) := rfl
  rw [h1] at hr
  rcases Term.subterms_subst (u i) (Term.substVar x (v i)) hr with hc | hc
  · obtain ⟨p, hp, rfl⟩ := hc
    exact mem_instancesAt_subst hσx havoid (hu hp)
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨y, hy, hr'⟩ := hc
    by_cases hyx : y = (⟨υ₀, x⟩ : Sigma α)
    · subst hyx
      rw [Term.substVar_self] at hr'
      exact mem_instancesAt_updSubst hσx (hv hr')
        fun hc2 => hvx (Term.varFinset_subset_of_mem_subterms hr' hc2)
    · rw [Term.substVar_of_ne _ _ _ hyx] at hr'
      obtain rfl : r = ⟨y.1, Term.var y.2⟩ := hr'
      refine mem_instancesAt_updSubst hσx (hu (Term.var_mem_subterms hy)) ?_
      simp only [Term.varFinset_var, Finset.mem_singleton]
      exact fun hc2 => hyx hc2.symm

/-- Nodes that do not mention the variable being assigned stay instances. -/
theorem subset_instancesAt_updSubst {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)} {υ₀ : S.Srt} {x : α υ₀} {v : Val S α ι υ₀}
    (hσx : σ υ₀ x = fun _ => Term.var x) {τ : S.Srt} {t : Term S α τ}
    (ht : t.subterms ⊆ instancesAt σ i D) (hx : (⟨υ₀, x⟩ : Sigma α) ∉ t.varFinset) :
    t.subterms ⊆ instancesAt (updSubst σ x v) i D := fun _ hq =>
  mem_instancesAt_updSubst hσx (ht hq) fun hc =>
    hx (Term.varFinset_subset_of_mem_subterms hq hc)

/-- The substitution a run starts with: the identity. -/
def idVals : ∀ τ : S.Srt, α τ → Val S α ι τ := fun _ x => fun _ => Term.var x

/-- **A configuration satisfies the invariant to begin with**: its own dag, instantiated by the
identity, and its own binders for `B`. -/
theorem insts_idVals [Finite ι] (J : SymbConfig S α ι) :
    Insts J.config.boundVars J.subterms (idVals (S := S) (α := α) (ι := ι)) J where
  finite := J.subterms_finite
  closed := by
    intro p hp r hr
    rw [SymbConfig.subterms, Set.mem_iUnion] at hp
    obtain ⟨i, hi⟩ := hp
    rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hi
    obtain ⟨u, hu, hp⟩ := hi
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_biUnion hu (Term.subterms_subset hp hr)⟩
  nodes := by
    intro i q hq
    refine ⟨q, J.subtermsAt_subset_subterms i hq, ?_⟩
    have h1 : atIdx (idVals (S := S) (α := α) (ι := ι)) i = Term.idSubst := rfl
    rw [h1, Term.subst_id]
  support := fun _ _ _ => rfl
  unassigned := fun _ _ => rfl
  avoids := by
    intro p _ τ x hne i
    simp only [idVals, Term.varFinset_var, Finset.mem_singleton]
    exact fun hc => hne hc.symm

/-- The dag of a configuration satisfying the invariant is made of instances. -/
theorem Insts.subterms_subset {B : Set (Sigma α)} {D : Set ((υ : S.Srt) × Term S α υ)}
    {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {J : SymbConfig S α ι} (hI : Insts B D σ J) :
    J.subterms ⊆ instances σ D := by
  intro q hq
  rw [SymbConfig.subterms, Set.mem_iUnion] at hq
  obtain ⟨i, hi⟩ := hq
  exact Set.mem_iUnion.mpr ⟨i, hI.nodes i hi⟩

/-- **Hence it has at most one node per component and per node of the dag instantiated**. -/
theorem Insts.ncard_subterms_le [Fintype ι] {B : Set (Sigma α)}
    {D : Set ((υ : S.Srt) × Term S α υ)} {σ : ∀ τ : S.Srt, α τ → Val S α ι τ}
    {J : SymbConfig S α ι} (hI : Insts B D σ J) :
    J.subterms.ncard ≤ Fintype.card ι * D.ncard :=
  le_trans (Set.ncard_le_ncard hI.subterms_subset (instances_finite hI.finite))
    (ncard_instances_le σ hI.finite)

end Invariant

/-! ## Distinct binders -/

/-- With distinct binders, a variable the acting process binds is bound by no other. -/
theorem nodup_boundVars {N : ι → Finset S.Op} {P : Proc S α ι}
    {Pe Pa : Multiset (Proc S α ι)}
    (hnd : (⟨N, P ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVarsMs.Nodup) {p : Sigma α}
    (hp : p ∈ P.boundVars) :
    (∀ R ∈ Pe, p ∉ R.boundVars) ∧ ∀ R ∈ Pa, p ∉ R.boundVars := by
  rw [PreConfig.boundVarsMs] at hnd
  simp only [Multiset.cons_bind] at hnd
  rw [Multiset.nodup_add] at hnd
  obtain ⟨hAB, -, hABC⟩ := hnd
  rw [Multiset.nodup_add] at hAB
  obtain ⟨-, -, hAB'⟩ := hAB
  have hpA : p ∈ P.boundVarsMs := Proc.mem_boundVarsMs.mpr hp
  refine ⟨fun R hR hc => Multiset.disjoint_left.mp hAB' hpA
      (Multiset.mem_bind.mpr ⟨R, hR, Proc.mem_boundVarsMs.mpr hc⟩), fun R hR hc => ?_⟩
  exact Multiset.disjoint_left.mp hABC (Multiset.mem_add.mpr (Or.inl hpA))
    (Multiset.mem_bind.mpr ⟨R, hR, Proc.mem_boundVarsMs.mpr hc⟩)

/-- The acting process' own binders are distinct. -/
theorem nodup_acting {N : ι → Finset S.Op} {P : Proc S α ι} {Pe Pa : Multiset (Proc S α ι)}
    (hnd : (⟨N, P ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVarsMs.Nodup) : P.boundVarsMs.Nodup := by
  rw [PreConfig.boundVarsMs] at hnd
  simp only [Multiset.cons_bind] at hnd
  exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hnd).1).1

/-- A variable no process of a configuration binds is not one of its binders. -/
theorem not_mem_boundVars_mk {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {p : Sigma α} (hPe : ∀ R ∈ Pe, p ∉ R.boundVars) (hPa : ∀ R ∈ Pa, p ∉ R.boundVars) :
    p ∉ (⟨N, Pe, Pa⟩ : PreConfig S α ι).boundVars := by
  rw [← PreConfig.mem_boundVarsMs]
  intro hc
  rw [PreConfig.boundVarsMs] at hc
  rcases Multiset.mem_add.mp hc with hc | hc
  · obtain ⟨R, hR, hp⟩ := Multiset.mem_bind.mp hc
    exact hPe R hR (Proc.mem_boundVarsMs.mp hp)
  · obtain ⟨R, hR, hp⟩ := Multiset.mem_bind.mp hc
    exact hPa R hR (Proc.mem_boundVarsMs.mp hp)

section Nodup

variable [DecidableEq (Sigma α)]

/-- The variables of a value of an item are among those the item mentions. -/
theorem Item.vars_of_mem_vals {it : Item S α ι} {u : (υ : S.Srt) × Val S α ι υ}
    (hu : u ∈ it.vals) : Val.vars u.2 ⊆ Item.varSet it := by
  cases it with
  | pub w t =>
    obtain rfl : u = ⟨_, t⟩ := hu
    exact subset_rfl
  | ded x => exact absurd hu (by simp [Item.vals])
  | eq v w =>
    rcases hu with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  | neq v w =>
    rcases hu with rfl | rfl
    · exact Set.subset_union_left
    · exact Set.subset_union_right

/-- In a well-formed configuration with distinct binders, a variable the acting process binds
occurs in no value of the other processes, nor of the system. -/
theorem not_mem_vars_of_binder [Kinds S] {N : ι → Finset S.Op} {P : Proc S α ι}
    {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
    (hwf : (⟨⟨N, P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF)
    (hnd : (⟨N, P ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVarsMs.Nodup)
    {υ₀ : S.Srt} {x : α υ₀} (hx : (⟨υ₀, x⟩ : Sigma α) ∈ P.boundVars)
    {r : (υ' : S.Srt) × Val S α ι υ'}
    (hr : (∃ R ∈ Pe, r ∈ Proc.vals R) ∨ (∃ R ∈ Pa, r ∈ Proc.vals R) ∨ r ∈ csVals Γ) :
    (⟨υ₀, x⟩ : Sigma α) ∉ Val.vars r.2 := by
  have hxΓ : (⟨υ₀, x⟩ : Sigma α) ∉ csDed Γ := fun hc =>
    hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) hx)
      (csDed_subset_csBound _ hc)
  obtain ⟨hPe, hPa⟩ := nodup_boundVars hnd hx
  rcases hr with ⟨R, hR, hrR⟩ | ⟨R, hR, hrR⟩ | hrΓ
  · intro hc
    rcases Proc.vars_of_mem_vals hrR hc with hfv | hbv
    · exact hxΓ (hwf.running R (Multiset.mem_cons_of_mem hR) hfv)
    · exact hPe R hR hbv
  · intro hc
    rcases Proc.vars_of_mem_vals hrR hc with hfv | hbv
    · exact hxΓ (hwf.waiting R hR hfv)
    · exact hPa R hR hbv
  · rw [csVals, Set.mem_iUnion₂] at hrΓ
    obtain ⟨it, hit, hrit⟩ := hrΓ
    intro hc
    exact hxΓ (hwf.sys.varSet_subset it hit (Item.vars_of_mem_vals hrit hc))

end Nodup

section Step

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- **The invariant is maintained**: a step instantiates the same dag, under the substitution
extended at the variable it consumes, with at most two new nodes for the variables and names it
introduces. -/
theorem SymbTransition.insts {B : Set (Sigma α)} {D : Set ((υ : S.Srt) × Term S α υ)}
    {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {J J' : SymbConfig S α ι}
    (hstep : SymbTransition J J') (hwf : J.WF) (hnd : J.config.boundVarsMs.Nodup)
    (hJB : J.config.boundVars ⊆ B)
    (hfresh : ∀ p ∈ csBound J'.sys, p ∉ csBound J.sys → p ∉ B) (hI : Insts B D σ J) :
    ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (D' : Set ((υ : S.Srt) × Term S α υ)),
      D ⊆ D' ∧ D'.ncard ≤ D.ncard + 2 ∧ Insts B D' σ' J' := by
  have hbound := hstep.boundVars_subset
  cases hstep with
  | @nil N Pe Pa Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun u hu => ?_) hbound⟩
    rw [mem_vals_mk] at hu ⊢
    rcases hu with (⟨R, hR, hu⟩ | ⟨R, hR, hu⟩) | hu
    · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hu⟩)
    · exact Or.inl (Or.inr ⟨R, hR, hu⟩)
    · exact Or.inr hu
  | @par N Pe Pa P Q Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun u hu => ?_) hbound⟩
    rw [mem_vals_mk] at hu ⊢
    rcases hu with (⟨R, hR, hu⟩ | ⟨R, hR, hu⟩) | hu
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl (Or.inl ⟨Proc.par R Q, Multiset.mem_cons_self _ _, Or.inl hu⟩)
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact Or.inl (Or.inl ⟨Proc.par P R, Multiset.mem_cons_self _ _, Or.inr hu⟩)
        · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hu⟩)
    · exact Or.inl (Or.inr ⟨R, hR, hu⟩)
    · exact Or.inr hu
  | @repl N Pe Pa P Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun u hu => ?_) hbound⟩
    rw [mem_vals_mk] at hu ⊢
    rcases hu with (⟨R, hR, hu⟩ | ⟨R, hR, hu⟩) | hu
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl (Or.inl ⟨Proc.repl R, Multiset.mem_cons_self _ _, hu⟩)
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact Or.inl (Or.inl ⟨Proc.repl P, Multiset.mem_cons_self _ _, hu⟩)
        · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hu⟩)
    · exact Or.inl (Or.inr ⟨R, hR, hu⟩)
    · exact Or.inr hu
  | @test_true N Pe Pa τ u v P Q Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun r hr => ?_) hbound⟩
    rw [mem_vals_mk] at hr ⊢
    rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl (Or.inl ⟨Proc.ite u v R Q, Multiset.mem_cons_self _ _,
          Or.inr (Or.inr (Or.inl hr))⟩)
      · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)
    · exact Or.inl (Or.inr ⟨R, hR, hr⟩)
    · rw [csVals_append, csVals_singleton] at hr
      rcases hr with hr | hr
      · exact Or.inr hr
      · refine Or.inl (Or.inl ⟨Proc.ite u v P Q, Multiset.mem_cons_self _ _, ?_⟩)
        rcases hr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  | @test_false N Pe Pa τ u v P Q Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun r hr => ?_) hbound⟩
    rw [mem_vals_mk] at hr ⊢
    rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl (Or.inl ⟨Proc.ite u v P R, Multiset.mem_cons_self _ _,
          Or.inr (Or.inr (Or.inr hr))⟩)
      · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)
    · exact Or.inl (Or.inr ⟨R, hR, hr⟩)
    · rw [csVals_append, csVals_singleton] at hr
      rcases hr with hr | hr
      · exact Or.inr hr
      · refine Or.inl (Or.inl ⟨Proc.ite u v P Q, Multiset.mem_cons_self _ _, ?_⟩)
        rcases hr with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
  | @wait N Pe Pa P Γ =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun u hu => ?_) hbound⟩
    rw [mem_vals_mk] at hu ⊢
    rcases hu with (⟨R, hR, hu⟩ | ⟨R, hR, hu⟩) | hu
    · exact Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hu⟩)
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl (Or.inl ⟨Proc.wait R, Multiset.mem_cons_self _ _, hu⟩)
      · exact Or.inl (Or.inr ⟨R, hR, hu⟩)
    · exact Or.inr hu
  | @next N Pe Pa Γ hPa =>
    refine ⟨σ, D, subset_rfl, by omega, hI.mono (fun u hu => ?_) hbound⟩
    rw [mem_vals_mk] at hu ⊢
    rcases hu with (⟨R, hR, hu⟩ | ⟨R, hR, hu⟩) | hu
    · exact Or.inl (Or.inr ⟨R, hR, hu⟩)
    · exact absurd hR (by simp)
    · exact Or.inr hu
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hxP0 : (⟨υ, x⟩ : Sigma α) ∈ (Proc.input u x P).boundVars := by
      rw [Proc.boundVars]; exact Set.mem_insert _ _
    have hxb : (⟨υ, x⟩ : Sigma α) ∈
        (⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars :=
      PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) hxP0
    have hσx : σ υ x = fun _ => Term.var x := hI.unassigned _ hxb
    have havoid : ∀ (τ' : S.Srt) (w : α τ'), (⟨τ', w⟩ : Sigma α) ≠ ⟨υ, x⟩ → ∀ i : ι,
        (⟨υ, x⟩ : Sigma α) ∉ ((σ τ' w) i).varFinset :=
      fun τ' w hne i => hI.avoids _ hxb τ' w hne i
    have hxP : (⟨υ, x⟩ : Sigma α) ∉ P.boundVars := by
      have h1 := nodup_acting hnd
      rw [Proc.boundVarsMs, Multiset.nodup_cons] at h1
      simpa using h1.1
    obtain ⟨hPe, hPa⟩ := nodup_boundVars hnd hxP0
    have hvalJ : ∀ (r : (υ' : S.Srt) × Val S α ι υ') (i : ι),
        r ∈ (⟨⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩, Γ⟩ :
          SymbConfig S α ι).vals → (r.2 i).subterms ⊆ instancesAt σ i D :=
      fun r i hr q hq => hI.nodes i (Set.mem_biUnion hr hq)
    have hother : ∀ r : (υ' : S.Srt) × Val S α ι υ',
        ((∃ R ∈ Proc.output v t Q ::ₘ Pe, r ∈ Proc.vals R) ∨
          (∃ R ∈ Pa, r ∈ Proc.vals R) ∨ r ∈ csVals Γ) →
        (⟨υ, x⟩ : Sigma α) ∉ Val.vars r.2 :=
      fun r hr => not_mem_vars_of_binder hwf hnd hxP0 hr
    have htvals : (⟨υ, t⟩ : (υ' : S.Srt) × Val S α ι υ') ∈ Proc.vals (Proc.output v t Q) := by
      rw [Proc.vals]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    have htJ : (⟨υ, t⟩ : (υ' : S.Srt) × Val S α ι υ') ∈
        (⟨⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals :=
      mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.output v t Q,
        Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), htvals⟩))
    have hxt : (⟨υ, x⟩ : Sigma α) ∉ Val.vars t :=
      hother _ (Or.inl ⟨Proc.output v t Q, Multiset.mem_cons_self _ _, htvals⟩)
    have hxu : (⟨υ, x⟩ : Sigma α) ∉ Val.vars u := by
      intro hc
      refine hwf.bound _ hxb (csDed_subset_csBound _
        (hwf.running _ (Multiset.mem_cons_self _ _) ?_))
      rw [Proc.freeVars]
      exact Or.inl hc
    have hfvt : Val.vars t ⊆ (Proc.output v t Q).freeVars := by
      rw [Proc.freeVars]
      exact Set.subset_union_right.trans Set.subset_union_left
    have hxQ : (⟨υ, x⟩ : Sigma α) ∉ Q.boundVars := by
      have h1 := hPe _ (Multiset.mem_cons_self (Proc.output v t Q) Pe)
      rwa [Proc.boundVars] at h1
    have hxJ' : (⟨υ, x⟩ : Sigma α) ∉
        (⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars := by
      refine not_mem_boundVars_mk (fun R hR => ?_) hPa
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · rw [Proc.boundVars_substVar]; exact hxP
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact hxQ
        · exact hPe R (Multiset.mem_cons_of_mem hR)
    refine ⟨updSubst σ x t, D, subset_rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hI.finite
    · exact hI.closed
    · -- every node of the new configuration is an instance under the extended substitution
      intro i q hq
      rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hq
      obtain ⟨r, hr, hq⟩ := hq
      have hkeep : ∀ r' ∈ (⟨⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩, Γ⟩ :
          SymbConfig S α ι).vals, (⟨υ, x⟩ : Sigma α) ∉ Val.vars r'.2 →
          q ∈ (r'.2 i).subterms → q ∈ instancesAt (updSubst σ x t) i D :=
        fun r' hr' hx' hq' => subset_instancesAt_updSubst hσx (hvalJ r' i hr')
          (fun hc => hx' (Val.mem_vars_of_mem_varFinset hc)) hq'
      rw [mem_vals_mk] at hr
      rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · obtain ⟨r₀, hr₀, rfl⟩ := Proc.mem_vals_substVar hxP hr
          have hr₀J : r₀ ∈ (⟨⟨N, Proc.input u x P ::ₘ Proc.output v t Q ::ₘ Pe, Pa⟩, Γ⟩ :
              SymbConfig S α ι).vals :=
            mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.input u x P, Multiset.mem_cons_self _ _, by
              rw [Proc.vals]; exact Set.mem_insert_of_mem _ hr₀⟩))
          exact subterms_substVar_subset hσx (fun τ' w hne => havoid τ' w hne i) (hvalJ r₀ i hr₀J)
            (hvalJ _ i htJ) (fun hc => hxt (Val.mem_vars_of_mem_varFinset hc)) hq
        · rcases Multiset.mem_cons.mp hR with rfl | hR
          · have hrQ : r ∈ Proc.vals (Proc.output v t R) := by
              rw [Proc.vals]
              exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hr)
            exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.output v t R,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hrQ⟩)))
              (hother r (Or.inl ⟨Proc.output v t R, Multiset.mem_cons_self _ _, hrQ⟩)) hq
          · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inl ⟨R,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR), hr⟩)))
              (hother r (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)) hq
      · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inr ⟨R, hR, hr⟩)))
          (hother r (Or.inr (Or.inl ⟨R, hR, hr⟩))) hq
      · rw [csVals_append, csVals_singleton] at hr
        rcases hr with hr | hr
        · exact hkeep r (mem_vals_mk.mpr (Or.inr hr)) (hother r (Or.inr (Or.inr hr))) hq
        · rw [Item.vals] at hr
          rcases hr with rfl | rfl
          · exact hkeep _ (mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.input u x P,
              Multiset.mem_cons_self _ _, by rw [Proc.vals]; exact Set.mem_insert _ _⟩)))
              hxu hq
          · have hrv : (⟨τ, v⟩ : (υ' : S.Srt) × Val S α ι υ') ∈
                Proc.vals (Proc.output v t Q) := by
              rw [Proc.vals]; exact Set.mem_insert _ _
            exact hkeep _ (mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.output v t Q,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), hrv⟩)))
              (hother _ (Or.inl ⟨Proc.output v t Q, Multiset.mem_cons_self _ _, hrv⟩)) hq
    · -- the substitution still touches only variables of `B`
      intro τ' w hw
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨υ, x⟩
      · refine absurd ?_ hw
        rw [hwx]
        exact hJB hxb
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.support τ' w hw
    · -- it has not touched the variables the new configuration still binds
      intro q hq
      have hqx : (⟨q.1, q.2⟩ : Sigma α) ≠ ⟨υ, x⟩ := fun hc => hxJ' (hc ▸ hq)
      rw [updSubst_of_ne _ _ _ _ hqx]
      exact hI.unassigned q (hbound hq)
    · -- and no value it assigns elsewhere mentions them
      intro q hq τ' w hne i
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨υ, x⟩
      · obtain ⟨rfl, hq'⟩ := Sigma.ext_iff.mp hwx
        obtain rfl := eq_of_heq hq'
        rw [updSubst_self]
        intro hc
        exact hwf.bound q (hbound hq) (csDed_subset_csBound _
          (hwf.running _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
            (hfvt (Val.mem_vars_of_mem_varFinset hc))))
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.avoids q (hbound hq) τ' w hne i
  | @new N Pe Pa τ x P Γ n hn hτ hfr =>
    have hxP0 : (⟨τ, x⟩ : Sigma α) ∈ (Proc.new x P).boundVars := by
      rw [Proc.boundVars]; exact Set.mem_insert _ _
    have hxb : (⟨τ, x⟩ : Sigma α) ∈
        (⟨N, Proc.new x P ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars :=
      PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) hxP0
    have hσx : σ τ x = fun _ => Term.var x := hI.unassigned _ hxb
    have havoid : ∀ (τ' : S.Srt) (w : α τ'), (⟨τ', w⟩ : Sigma α) ≠ ⟨τ, x⟩ → ∀ i : ι,
        (⟨τ, x⟩ : Sigma α) ∉ ((σ τ' w) i).varFinset :=
      fun τ' w hne i => hI.avoids _ hxb τ' w hne i
    have hxP : (⟨τ, x⟩ : Sigma α) ∉ P.boundVars := by
      have h1 := nodup_acting hnd
      rw [Proc.boundVarsMs, Multiset.nodup_cons] at h1
      simpa using h1.1
    obtain ⟨hPe, hPa⟩ := nodup_boundVars hnd hxP0
    -- the one new node is the name itself
    have hname : ∀ q ∈ ({⟨τ, nameTerm (α := α) hn hτ⟩} : Set ((υ : S.Srt) × Term S α υ)),
        q.2.subterms ⊆ D ∪ {⟨τ, nameTerm (α := α) hn hτ⟩} := by
      rintro q rfl r hr
      rw [nameTerm, subterms_constTerm] at hr
      obtain rfl : r = ⟨τ, constTerm (Kinds.nm_arity n hn) hτ⟩ := hr
      exact Or.inr rfl
    have hIu := hI.union (Set.finite_singleton
      (⟨τ, nameTerm (α := α) hn hτ⟩ : (υ : S.Srt) × Term S α υ)) hname
    have hnameInst : ∀ i : ι, (nameTerm (α := α) hn hτ : Term S α τ).subterms ⊆
        instancesAt σ i (D ∪ {⟨τ, nameTerm (α := α) hn hτ⟩}) := by
      intro i r hr
      rw [nameTerm, subterms_constTerm] at hr
      obtain rfl : r = ⟨τ, constTerm (Kinds.nm_arity n hn) hτ⟩ := hr
      refine ⟨⟨τ, nameTerm (α := α) hn hτ⟩, Or.inr rfl, ?_⟩
      simp only [nameTerm, constTerm_subst]
    have hxname : (⟨τ, x⟩ : Sigma α) ∉ (nameTerm (α := α) hn hτ : Term S α τ).varFinset := by
      simp [varFinset_nameTerm]
    have hvalJ : ∀ (r : (υ' : S.Srt) × Val S α ι υ') (i : ι),
        r ∈ (⟨⟨N, Proc.new x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals →
        (r.2 i).subterms ⊆ instancesAt σ i (D ∪ {⟨τ, nameTerm (α := α) hn hτ⟩}) :=
      fun r i hr q hq => hIu.nodes i (Set.mem_biUnion hr hq)
    have hother : ∀ r : (υ' : S.Srt) × Val S α ι υ',
        ((∃ R ∈ Pe, r ∈ Proc.vals R) ∨ (∃ R ∈ Pa, r ∈ Proc.vals R) ∨ r ∈ csVals Γ) →
        (⟨τ, x⟩ : Sigma α) ∉ Val.vars r.2 :=
      fun r hr => not_mem_vars_of_binder hwf hnd hxP0 hr
    have hxJ' : (⟨τ, x⟩ : Sigma α) ∉ (⟨fun i => insert n (N i),
        P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars := by
      refine not_mem_boundVars_mk (fun R hR => ?_) hPa
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · rw [Proc.boundVars_substVar]; exact hxP
      · exact hPe R hR
    refine ⟨updSubst σ x (fun _ => nameTerm hn hτ), D ∪ {⟨τ, nameTerm (α := α) hn hτ⟩},
      Set.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans (Set.ncard_union_le _ _) ?_
      simp
    · exact hIu.finite
    · exact hIu.closed
    · -- every node of the new configuration is an instance
      intro i q hq
      rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hq
      obtain ⟨r, hr, hq⟩ := hq
      have hkeep : ∀ r' ∈ (⟨⟨N, Proc.new x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals,
          (⟨τ, x⟩ : Sigma α) ∉ Val.vars r'.2 → q ∈ (r'.2 i).subterms →
          q ∈ instancesAt (updSubst σ x (fun _ => nameTerm hn hτ)) i
            (D ∪ {⟨τ, nameTerm (α := α) hn hτ⟩}) :=
        fun r' hr' hx' hq' => subset_instancesAt_updSubst hσx (hvalJ r' i hr')
          (fun hc => hx' (Val.mem_vars_of_mem_varFinset hc)) hq'
      rw [mem_vals_mk] at hr
      rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · obtain ⟨r₀, hr₀, rfl⟩ := Proc.mem_vals_substVar hxP hr
          have hr₀J : r₀ ∈ (⟨⟨N, Proc.new x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals :=
            mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.new x P, Multiset.mem_cons_self _ _, by
              rw [Proc.vals]; exact hr₀⟩))
          exact subterms_substVar_subset hσx (fun τ' w hne => havoid τ' w hne i) (hvalJ r₀ i hr₀J)
            (hnameInst i) hxname hq
        · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)))
            (hother r (Or.inl ⟨R, hR, hr⟩)) hq
      · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inr ⟨R, hR, hr⟩)))
          (hother r (Or.inr (Or.inl ⟨R, hR, hr⟩))) hq
      · exact hkeep r (mem_vals_mk.mpr (Or.inr hr)) (hother r (Or.inr (Or.inr hr))) hq
    · -- the substitution still touches only variables of `B`
      intro τ' w hw
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨τ, x⟩
      · refine absurd ?_ hw
        rw [hwx]
        exact hJB hxb
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.support τ' w hw
    · -- it has not touched the variables the new configuration still binds
      intro q hq
      have hqx : (⟨q.1, q.2⟩ : Sigma α) ≠ ⟨τ, x⟩ := fun hc => hxJ' (hc ▸ hq)
      rw [updSubst_of_ne _ _ _ _ hqx]
      exact hI.unassigned q (hbound hq)
    · -- and no value it assigns elsewhere mentions them
      intro q hq τ' w hne i
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨τ, x⟩
      · obtain ⟨rfl, hq'⟩ := Sigma.ext_iff.mp hwx
        obtain rfl := eq_of_heq hq'
        rw [updSubst_self]
        simp [varFinset_nameTerm]
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.avoids q (hbound hq) τ' w hne i
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hxP0 : (⟨υ, x⟩ : Sigma α) ∈ (Proc.input u x P).boundVars := by
      rw [Proc.boundVars]; exact Set.mem_insert _ _
    have hxb : (⟨υ, x⟩ : Sigma α) ∈
        (⟨N, Proc.input u x P ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars :=
      PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) hxP0
    have hσx : σ υ x = fun _ => Term.var x := hI.unassigned _ hxb
    have havoid : ∀ (τ' : S.Srt) (w : α τ'), (⟨τ', w⟩ : Sigma α) ≠ ⟨υ, x⟩ → ∀ i : ι,
        (⟨υ, x⟩ : Sigma α) ∉ ((σ τ' w) i).varFinset :=
      fun τ' w hne i => hI.avoids _ hxb τ' w hne i
    have hxP : (⟨υ, x⟩ : Sigma α) ∉ P.boundVars := by
      have h1 := nodup_acting hnd
      rw [Proc.boundVarsMs, Multiset.nodup_cons] at h1
      simpa using h1.1
    obtain ⟨hPe, hPa⟩ := nodup_boundVars hnd hxP0
    -- the attacker's message and channel are two new nodes, and they are fresh
    have hyB : (⟨υ, y⟩ : Sigma α) ∉ B := by
      refine hfresh _ ?_ hy
      rw [csBound_append]
      exact Or.inr (List.mem_map.mpr ⟨Item.ded y, by simp, rfl⟩)
    have hzB : (⟨τ, z⟩ : Sigma α) ∉ B := by
      refine hfresh _ ?_ hz
      rw [csBound_append]
      exact Or.inr (List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩)
    have hσy : σ υ y = fun _ => Term.var y := hI.support υ y hyB
    have hσz : σ τ z = fun _ => Term.var z := hI.support τ z hzB
    have hatom : ∀ q ∈ ({⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩} : Set ((ν : S.Srt) × Term S α ν)),
        q.2.subterms ⊆ D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩} := by
      rintro q (rfl | rfl) r hr
      · obtain rfl : r = ⟨υ, Term.var y⟩ := hr
        exact Or.inr (Set.mem_insert _ _)
      · obtain rfl : r = ⟨τ, Term.var z⟩ := hr
        exact Or.inr (Set.mem_insert_of_mem _ rfl)
    have hIu := hI.union ((Set.finite_singleton
      (⟨τ, Term.var z⟩ : (ν : S.Srt) × Term S α ν)).insert _) hatom
    have hyInst : ∀ i : ι, (Term.var y : Term S α υ).subterms ⊆
        instancesAt σ i (D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩}) := by
      intro i r hr
      obtain rfl : r = ⟨υ, Term.var y⟩ := hr
      refine ⟨⟨υ, Term.var y⟩, Or.inr (Set.mem_insert _ _), ?_⟩
      simp only [atIdx, Term.subst_var, hσy]
    have hzInst : ∀ i : ι, (Term.var z : Term S α τ).subterms ⊆
        instancesAt σ i (D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩}) := by
      intro i r hr
      obtain rfl : r = ⟨τ, Term.var z⟩ := hr
      refine ⟨⟨τ, Term.var z⟩, Or.inr (Set.mem_insert_of_mem _ rfl), ?_⟩
      simp only [atIdx, Term.subst_var, hσz]
    have hxy : (⟨υ, x⟩ : Sigma α) ∉ (Term.var y : Term S α υ).varFinset := by
      rw [Term.varFinset_var, Finset.mem_singleton]
      exact fun hc => hyb (by rw [← hc]; exact hxb)
    have hxz : (⟨υ, x⟩ : Sigma α) ∉ (Term.var z : Term S α τ).varFinset := by
      rw [Term.varFinset_var, Finset.mem_singleton]
      exact fun hc => hzb (by rw [← hc]; exact hxb)
    have hxu : (⟨υ, x⟩ : Sigma α) ∉ Val.vars u := by
      intro hc
      refine hwf.bound _ hxb (csDed_subset_csBound _
        (hwf.running _ (Multiset.mem_cons_self _ _) ?_))
      rw [Proc.freeVars]
      exact Or.inl hc
    have hvalJ : ∀ (r : (υ' : S.Srt) × Val S α ι υ') (i : ι),
        r ∈ (⟨⟨N, Proc.input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals →
        (r.2 i).subterms ⊆ instancesAt σ i (D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩}) :=
      fun r i hr q hq => hIu.nodes i (Set.mem_biUnion hr hq)
    have hother : ∀ r : (υ' : S.Srt) × Val S α ι υ',
        ((∃ R ∈ Pe, r ∈ Proc.vals R) ∨ (∃ R ∈ Pa, r ∈ Proc.vals R) ∨ r ∈ csVals Γ) →
        (⟨υ, x⟩ : Sigma α) ∉ Val.vars r.2 :=
      fun r hr => not_mem_vars_of_binder hwf hnd hxP0 hr
    have hxJ' : (⟨υ, x⟩ : Sigma α) ∉ (⟨N,
        P.substVar x (fun _ => Term.var y) ::ₘ Pe, Pa⟩ : PreConfig S α ι).boundVars := by
      refine not_mem_boundVars_mk (fun R hR => ?_) hPa
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · rw [Proc.boundVars_substVar]; exact hxP
      · exact hPe R hR
    refine ⟨updSubst σ x (fun _ => Term.var y), D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩},
      Set.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_trans (Set.ncard_union_le _ _) ?_
      have h2 : ({⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩} :
          Set ((ν : S.Srt) × Term S α ν)).ncard ≤ 2 :=
        le_trans (Set.ncard_insert_le _ _) (by simp)
      omega
    · exact hIu.finite
    · exact hIu.closed
    · -- every node of the new configuration is an instance
      intro i q hq
      rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hq
      obtain ⟨r, hr, hq⟩ := hq
      have hkeep : ∀ r' ∈ (⟨⟨N, Proc.input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals,
          (⟨υ, x⟩ : Sigma α) ∉ Val.vars r'.2 → q ∈ (r'.2 i).subterms →
          q ∈ instancesAt (updSubst σ x (fun _ => Term.var y)) i
            (D ∪ {⟨υ, Term.var y⟩, ⟨τ, Term.var z⟩}) :=
        fun r' hr' hx' hq' => subset_instancesAt_updSubst hσx (hvalJ r' i hr')
          (fun hc => hx' (Val.mem_vars_of_mem_varFinset hc)) hq'
      rw [mem_vals_mk] at hr
      rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · obtain ⟨r₀, hr₀, rfl⟩ := Proc.mem_vals_substVar hxP hr
          have hr₀J : r₀ ∈ (⟨⟨N, Proc.input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals :=
            mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.input u x P, Multiset.mem_cons_self _ _, by
              rw [Proc.vals]; exact Set.mem_insert_of_mem _ hr₀⟩))
          exact subterms_substVar_subset hσx (fun τ' w hne => havoid τ' w hne i) (hvalJ r₀ i hr₀J)
            (hyInst i) hxy hq
        · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inl ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)))
            (hother r (Or.inl ⟨R, hR, hr⟩)) hq
      · exact hkeep r (mem_vals_mk.mpr (Or.inl (Or.inr ⟨R, hR, hr⟩)))
          (hother r (Or.inr (Or.inl ⟨R, hR, hr⟩))) hq
      · rw [csVals_append, csVals_cons, csVals_cons, csVals_singleton] at hr
        rcases hr with hr | hr
        · exact hkeep r (mem_vals_mk.mpr (Or.inr hr)) (hother r (Or.inr (Or.inr hr))) hq
        · rcases hr with hr | hr
          · exact absurd hr (by simp [Item.vals])
          · rcases hr with hr | hr
            · exact absurd hr (by simp [Item.vals])
            · rw [Item.vals] at hr
              rcases hr with rfl | rfl
              · exact subset_instancesAt_updSubst hσx (hzInst i) hxz hq
              · exact hkeep _ (mem_vals_mk.mpr (Or.inl (Or.inl ⟨Proc.input u x P,
                  Multiset.mem_cons_self _ _, by rw [Proc.vals]; exact Set.mem_insert _ _⟩)))
                  hxu hq
    · -- the substitution still touches only variables of `B`
      intro τ' w hw
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨υ, x⟩
      · refine absurd ?_ hw
        rw [hwx]
        exact hJB hxb
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.support τ' w hw
    · -- it has not touched the variables the new configuration still binds
      intro q hq
      have hqx : (⟨q.1, q.2⟩ : Sigma α) ≠ ⟨υ, x⟩ := fun hc => hxJ' (hc ▸ hq)
      rw [updSubst_of_ne _ _ _ _ hqx]
      exact hI.unassigned q (hbound hq)
    · -- and no value it assigns elsewhere mentions them
      intro q hq τ' w hne i
      by_cases hwx : (⟨τ', w⟩ : Sigma α) = ⟨υ, x⟩
      · obtain ⟨rfl, hq'⟩ := Sigma.ext_iff.mp hwx
        obtain rfl := eq_of_heq hq'
        rw [updSubst_self, Term.varFinset_var, Finset.mem_singleton]
        exact fun hc => hyb (by rw [← hc]; exact hbound hq)
      · rw [updSubst_of_ne _ _ _ _ hwx]
        exact hI.avoids q (hbound hq) τ' w hne i
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hzB : (⟨τ, z⟩ : Sigma α) ∉ B := by
      refine hfresh _ ?_ hz
      rw [csBound_append]
      exact Or.inr (List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩)
    have hσz : σ τ z = fun _ => Term.var z := hI.support τ z hzB
    have hatom : ∀ q ∈ ({⟨τ, Term.var z⟩} : Set ((υ' : S.Srt) × Term S α υ')),
        (q.2).subterms ⊆ D ∪ {⟨τ, Term.var z⟩} := by
      rintro q rfl r hr
      obtain rfl : r = ⟨τ, Term.var z⟩ := hr
      exact Or.inr rfl
    refine ⟨σ, D ∪ {⟨τ, Term.var z⟩}, Set.subset_union_left, ?_, ?_⟩
    · refine le_trans (Set.ncard_union_le _ _) ?_
      simp
    · have hI' := hI.union (Set.finite_singleton
        (⟨τ, Term.var z⟩ : (υ' : S.Srt) × Term S α υ')) hatom
      refine hI'.ofNodes (fun i q hq => ?_) hbound
      rw [SymbConfig.subtermsAt, Set.mem_iUnion₂] at hq
      obtain ⟨r, hr, hq⟩ := hq
      rw [mem_vals_mk] at hr
      have hold : r ∈ (⟨⟨N, Proc.output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).vals →
          q ∈ instancesAt σ i (D ∪ {⟨τ, Term.var z⟩}) :=
        fun hr' => hI'.nodes i (Set.mem_biUnion hr' hq)
      rcases hr with (⟨R, hR, hr⟩ | ⟨R, hR, hr⟩) | hr
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact hold (mem_vals_mk.mpr (Or.inl (Or.inl
            ⟨Proc.output u t R, Multiset.mem_cons_self _ _, Or.inr (Or.inr hr)⟩)))
        · exact hold (mem_vals_mk.mpr (Or.inl (Or.inl
            ⟨R, Multiset.mem_cons_of_mem hR, hr⟩)))
      · exact hold (mem_vals_mk.mpr (Or.inl (Or.inr ⟨R, hR, hr⟩)))
      · rw [csVals_append, csVals_cons, csVals_cons, csVals_singleton] at hr
        rcases hr with hr | hr
        · exact hold (mem_vals_mk.mpr (Or.inr hr))
        · rcases hr with hr | hr
          · exact absurd hr (by simp [Item.vals])
          · rcases hr with hr | hr
            · rcases hr with rfl | rfl
              · obtain rfl : q = ⟨τ, Term.var z⟩ := hq
                refine ⟨⟨τ, Term.var z⟩, Or.inr rfl, ?_⟩
                simp only [atIdx, Term.subst_var, hσz]
              · exact hold (mem_vals_mk.mpr (Or.inl (Or.inl
                  ⟨Proc.output u t Q, Multiset.mem_cons_self _ _, Or.inl rfl⟩)))
            · obtain rfl : r = ⟨υ, t⟩ := hr
              exact hold (mem_vals_mk.mpr (Or.inl (Or.inl
                ⟨Proc.output u t Q, Multiset.mem_cons_self _ _, Or.inr (Or.inl rfl)⟩)))

/-- **The invariant along a whole run**: the dag instantiated grows by at most two nodes per
step. The hypothesis on the run is that the variables it introduces avoid the binders of its
first configuration, which Lemma 3.16 always allows (`exists_fresh_steps`). -/
theorem SymbSteps.insts : ∀ {n : Nat} {J J' : SymbConfig S α ι} {B : Set (Sigma α)}
    {D : Set ((υ : S.Srt) × Term S α υ)} {σ : ∀ τ : S.Srt, α τ → Val S α ι τ},
    SymbSteps n J J' → J.WF → J.config.NoRepl → J.config.boundVarsMs.Nodup →
      J.config.boundVars ⊆ B → AvoidsNew B J J' → Insts B D σ J →
      ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (D' : Set ((υ : S.Srt) × Term S α υ)),
        D ⊆ D' ∧ D'.ncard ≤ D.ncard + 2 * n ∧ Insts B D' σ' J'
  | 0, _, _, _, D, σ, hsteps, _, _, _, _, _, hI =>
    ⟨σ, D, subset_rfl, by omega, hsteps ▸ hI⟩
  | n + 1, J, J', B, D, σ, ⟨J₁, hstep, hrest⟩, hwf, hnr, hnd, hJB, havoid, hI => by
    have hfresh : ∀ p ∈ csBound J₁.sys, p ∉ csBound J.sys → p ∉ B :=
      fun p hp hp' => havoid p (hrest.csBound_subset hp) hp'
    obtain ⟨σ₁, D₁, hsub₁, hcard₁, hI₁⟩ := hstep.insts hwf hnd hJB hfresh hI
    obtain ⟨σ', D', hsub', hcard', hI'⟩ := SymbSteps.insts hrest (hstep.wf hwf)
      (hstep.noRepl hnr) (hstep.nodup hnr hnd) (hstep.boundVars_subset.trans hJB)
      (havoid.mono hstep.csBound_subset) hI₁
    exact ⟨σ', D', hsub₁.trans hsub', by omega, hI'⟩

/-- **Theorem 3.17's size bound**: the dag of a configuration reachable in `n` steps has at most
`card ι * (nodes + 2n)` nodes. -/
theorem symbSteps_ncard_subterms_le [Fintype ι] {n : Nat} {J J' : SymbConfig S α ι}
    (hsteps : SymbSteps n J J') (hwf : J.WF) (hnr : J.config.NoRepl)
    (hnd : J.config.boundVarsMs.Nodup) (havoid : AvoidsNew J.config.boundVars J J') :
    J'.subterms.ncard ≤ Fintype.card ι * (J.subterms.ncard + 2 * n) := by
  obtain ⟨σ', D', -, hcard, hI'⟩ :=
    hsteps.insts hwf hnr hnd subset_rfl havoid (insts_idVals J)
  exact le_trans hI'.ncard_subterms_le (Nat.mul_le_mul_left _ hcard)

/-- A run never increases the measure. -/
theorem symbSteps_measure_le : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    J.config.NoRepl → SymbSteps n J J' → J'.measure ≤ J.measure
  | 0, _, _, _, h => by rw [h]
  | n + 1, J, J', hnr, ⟨J₁, hstep, hrest⟩ => by
    have h1 : J₁.measure < J.measure := hstep.measure_lt hnr
    have h2 : J'.measure ≤ J₁.measure := symbSteps_measure_le (hstep.noRepl hnr) hrest
    omega

/-- Nor the instruction count. -/
theorem symbSteps_instr_le {n : Nat} {J J' : SymbConfig S α ι} (hnr : J.config.NoRepl)
    (hsteps : SymbSteps n J J') : J'.config.instr ≤ J.config.instr := by
  have h := symbSteps_measure_le hnr hsteps
  rw [SymbConfig.measure, SymbConfig.measure] at h
  have h1 : min 1 (Multiset.card J.config.waiting) ≤ 1 := min_le_left _ _
  have h2 : 0 ≤ min 1 (Multiset.card J'.config.waiting) := Nat.zero_le _
  omega

/-- **The size of a reachable configuration is linear in that of its source**, the constant
being the number of components: the run adds at most two nodes per step, and each node of the
source has at most one instance per component. -/
theorem symbSteps_size_le [Fintype ι] {n : Nat} {J J' : SymbConfig S α ι}
    (hsteps : SymbSteps n J J') (hwf : J.WF) (hnr : J.config.NoRepl)
    (hnd : J.config.boundVarsMs.Nodup) (havoid : AvoidsNew J.config.boundVars J J') :
    J'.size ≤ J.config.instr + Fintype.card ι * (J.subterms.ncard + 2 * n) := by
  have h1 := symbSteps_ncard_subterms_le hsteps hwf hnr hnd havoid
  have h2 := symbSteps_instr_le hnr hsteps
  rw [SymbConfig.size]
  omega

/-- **And so is the size of any reachable configuration**, the length of the run being itself
bounded by the measure: a bound in the source alone. -/
theorem symbSteps_size_le_measure [Fintype ι] {n : Nat} {J J' : SymbConfig S α ι}
    (hsteps : SymbSteps n J J') (hwf : J.WF) (hnr : J.config.NoRepl)
    (hnd : J.config.boundVarsMs.Nodup) (havoid : AvoidsNew J.config.boundVars J J') :
    J'.size ≤ J.config.instr + Fintype.card ι * (J.subterms.ncard + 2 * J.measure) := by
  have h1 := symbSteps_size_le hsteps hwf hnr hnd havoid
  have h2 : n ≤ J.measure := symbSteps_le_measure hnr hsteps
  have h3 : Fintype.card ι * (J.subterms.ncard + 2 * n)
      ≤ Fintype.card ι * (J.subterms.ncard + 2 * J.measure) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end Step

end Specification
