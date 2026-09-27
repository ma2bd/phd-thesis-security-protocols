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
  J.vals_finite.biUnion fun u _ => Term.subterms_finite _

theorem SymbConfig.subterms_finite [Finite ι] (J : SymbConfig S α ι) : J.subterms.Finite :=
  Set.finite_iUnion fun i => J.subtermsAt_finite i

theorem SymbConfig.subtermsAt_subset_subterms (J : SymbConfig S α ι) (i : ι) :
    J.subtermsAt i ⊆ J.subterms := fun q hq => Set.mem_iUnion.mpr ⟨i, hq⟩

/-- The size of a configuration: its instructions, and the nodes of its dag. This is the
thesis' measure — process skeletons without sharing, terms with sharing. -/
noncomputable def SymbConfig.size (J : SymbConfig S α ι) : ℕ :=
  J.config.instr + J.subterms.ncard

end Dag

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
  simp [Finset.sum_const, mul_comm]

theorem instancesAt_finite {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} (i : ι)
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : D.Finite) : (instancesAt σ i D).Finite := by
  refine Set.Finite.subset (hD.image fun p : (υ : S.Srt) × Term S α υ =>
    (⟨p.1, p.2.subst (atIdx σ i)⟩ : (υ : S.Srt) × Term S α υ)) ?_
  rintro q ⟨p, hp, rfl⟩
  exact ⟨p, hp, rfl⟩

variable [DecidableEq (Sigma α)]

/-- Instances of a subterm-closed dag are closed under subterms, as soon as the values the
substitution assigns are instances too. -/
theorem subterms_subset_instancesAt {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {i : ι}
    {D : Set ((υ : S.Srt) × Term S α υ)} (hD : ∀ p ∈ D, p.2.subterms ⊆ D)
    (himg : ∀ (τ : S.Srt) (x : α τ), ((σ τ x) i).subterms ⊆ instancesAt σ i D) :
    ∀ q ∈ instancesAt σ i D, q.2.subterms ⊆ instancesAt σ i D := by
  rintro q ⟨p, hp, rfl⟩ r hr
  rcases Term.subterms_subst p.2 (atIdx σ i) hr with hc | hc
  · obtain ⟨p', hp', rfl⟩ := hc
    exact mem_instancesAt (hD p hp hp') i
  · rw [Set.mem_iUnion₂] at hc
    obtain ⟨y, -, hy⟩ := hc
    exact himg y.1 y.2 hy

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
    (havoid : ∀ (τ : S.Srt) (y : α τ), (⟨υ₀, x⟩ : Sigma α) ∉ ((σ τ y) i).varFinset)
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
      fun υ' y' hy' => Term.substVar_of_ne _ _ _ fun hc => havoid υ y (hc ▸ hy')) ?_
    exact Term.subst_id _

end Instances

end Specification
