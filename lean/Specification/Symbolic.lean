import Specification.Constraints

/-!
# The symbolic semantics (§3.4.2)

The open semantics of §3.3 still branches infinitely: the rule (recv) lets the attacker send
*any* deducible message. §3.4 replaces that message by a fresh variable and records, in an
intruder constraint system, what the run demands of it. A symbolic configuration `𝒥 = ℰ; 𝒫e; 𝒫a; Φ;
𝒞` is a configuration together with such a system (`SymbConfig`), the transitions of `tab:sem_symb`
are `SymbTransition`, and `tab:div_symb`'s single divergence rule (div-Σ) is `SymbDiverges`: the two
projections of the system are not S-equivalent.

Two points are worth noting.

* The symbolic transitions do not mention the equational theory `E` at all. A test is not
  performed, it is *recorded* — which is why `SymbTransition` takes no `Rules S α`. Only
  divergence, and the notion of solution behind it, use `E`.
* The rule (send) appends its `ded` item *before* the published message, so that the recipe
  for the emission channel may use only the messages published so far: this is the thesis'
  condition `ar(Z) = |Φ|`, with `|Φ|` the frame before the message is added. Arities are
  positions in the list here, so the order of the appended items *is* the arity condition.

`Inst` is the thesis' `ℐ ≼ 𝒥`: the extended configuration `ℐ` is what `𝒥` becomes once a
solution `θ` is chosen — the processes instantiated by the associated first-order solution
`λ`, and the attacker's knowledge the instantiated frame. Since `Sol` on a double system is
`Sol` on both projections with one common `λ` (`Sol_iff_forall_proj`), the single condition
`Sol E 𝒥.sys θ` is the thesis' condition (ii).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Symbolic configurations -/

/-- A symbolic double configuration `𝒥 = ℰ; 𝒫e; 𝒫a; Φ; 𝒞`. -/
structure SymbConfig (S : Signature) (α : S.Srt → Type) (ι : Type) where
  /-- The names, the running processes and the waiting ones. -/
  config : PreConfig S α ι
  /-- The intruder constraint system the run has built. -/
  sys : CSystem S α ι

/-- `𝒥(𝒦) = 𝒦; ∅; ∅`: a configuration seen as a symbolic one. -/
abbrev SymbConfig.of (K : PreConfig S α ι) : SymbConfig S α ι := ⟨K, []⟩

/-- The variables the processes of a configuration bind. -/
def PreConfig.boundVars (K : PreConfig S α ι) : Set (Sigma α) :=
  (⋃ P ∈ K.running, P.boundVars) ∪ ⋃ P ∈ K.waiting, P.boundVars

/-- The bound variables of a process, as a multiset: the same variables as `Proc.boundVars`,
in a form a fresh one can be chosen outside. -/
def Proc.boundVarsMs : Proc S α ι → Multiset (Sigma α)
  | .nil => 0
  | .par P Q => P.boundVarsMs + Q.boundVarsMs
  | .repl P => P.boundVarsMs
  | .input _ x P => ⟨_, x⟩ ::ₘ P.boundVarsMs
  | .output _ _ P => P.boundVarsMs
  | .ite _ _ P Q => P.boundVarsMs + Q.boundVarsMs
  | .new x P => ⟨_, x⟩ ::ₘ P.boundVarsMs
  | .wait P => P.boundVarsMs

@[simp] theorem Proc.mem_boundVarsMs {P : Proc S α ι} {p : Sigma α} :
    p ∈ P.boundVarsMs ↔ p ∈ P.boundVars := by
  induction P with
  | nil => simp [boundVarsMs, boundVars]
  | par P Q ihP ihQ => simp [boundVarsMs, boundVars, ihP, ihQ]
  | repl P ih => simpa [boundVarsMs, boundVars] using ih
  | input u x P ih => simp [boundVarsMs, boundVars, ih]
  | output u v P ih => simpa [boundVarsMs, boundVars] using ih
  | ite u v P Q ihP ihQ => simp [boundVarsMs, boundVars, ihP, ihQ]
  | new x P ih => simp [boundVarsMs, boundVars, ih]
  | wait P ih => simpa [boundVarsMs, boundVars] using ih

/-- The same for a configuration. -/
def PreConfig.boundVarsMs (K : PreConfig S α ι) : Multiset (Sigma α) :=
  K.running.bind Proc.boundVarsMs + K.waiting.bind Proc.boundVarsMs

@[simp] theorem PreConfig.mem_boundVarsMs {K : PreConfig S α ι} {p : Sigma α} :
    p ∈ K.boundVarsMs ↔ p ∈ K.boundVars := by
  simp only [boundVarsMs, Multiset.mem_add, Multiset.mem_bind, Proc.mem_boundVarsMs,
    boundVars, Set.mem_union, Set.mem_iUnion, exists_prop]

theorem PreConfig.mem_boundVars_running {K : PreConfig S α ι} {P : Proc S α ι}
    (hP : P ∈ K.running) {p : Sigma α} (hp : p ∈ P.boundVars) : p ∈ K.boundVars :=
  Or.inl (Set.mem_biUnion hP hp)

/-- A variable of a given sort that neither the system nor the configuration's binders use,
avoiding a finite set besides. -/
theorem exists_fresh_config [∀ τ : S.Srt, Infinite (α τ)] (τ : S.Srt) (Γ : CSystem S α ι)
    (K : PreConfig S α ι) (F : Finset (Sigma α)) :
    ∃ x : α τ, (⟨τ, x⟩ : Sigma α) ∉ csBound Γ ∧ (⟨τ, x⟩ : Sigma α) ∉ K.boundVars ∧
      (⟨τ, x⟩ : Sigma α) ∉ F := by
  classical
  obtain ⟨x, hx⟩ :=
    Preliminaires.exists_fresh_var (csBoundFinset Γ ∪ K.boundVarsMs.toFinset ∪ F) τ
  simp only [Finset.mem_union, mem_csBoundFinset, Multiset.mem_toFinset,
    PreConfig.mem_boundVarsMs, not_or] at hx
  exact ⟨x, hx.1.1, hx.1.2, hx.2⟩

/-- The conditions §3.4.2 puts on a symbolic configuration: the system is regular, every free
variable of a process is one the system asks a recipe for, and no process binds a variable the
system binds.

The last condition is not in the thesis, which works up to renaming of bound variables. It is
needed here for two reasons: the first-order solution must not reach inside a binder, and the
variable the rule (recv) substitutes for the received message must not be captured. The rules
(recv) and (send) therefore take their fresh variables outside the configuration's binders as
well, which is what keeps the condition true along a run. -/
structure SymbConfig.WF [DecidableEq (Sigma α)] (J : SymbConfig S α ι) : Prop where
  /-- The constraint system satisfies the regularity conditions. -/
  sys : SysWF J.sys
  /-- A running process mentions only variables bound by a `ded`. -/
  running : ∀ P ∈ J.config.running, P.freeVars ⊆ csDed J.sys
  /-- So does a waiting one. -/
  waiting : ∀ P ∈ J.config.waiting, P.freeVars ⊆ csDed J.sys
  /-- No process binds a variable of the system. -/
  bound : ∀ p ∈ J.config.boundVars, p ∉ csBound J.sys

/-! ## `tab:sem_symb`: the symbolic transitions -/

section Transitions

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The symbolic semantics `→s` of `tab:sem_symb`. The rules (nil), (par), (repl), (new), (wait) and
(next) are those of the open semantics; (comm), (test-1) and (test-2) record the equality or
disequality they would have checked; (recv) replaces the attacker's message by a fresh variable, and
(send) publishes the emitted message. -/
inductive SymbTransition : SymbConfig S α ι → SymbConfig S α ι → Prop
  | /-- (nil): a process terminates. -/
    nil {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .nil ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, Pa⟩, Γ⟩
  | /-- (par): parallel composition. -/
    par {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .par P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (repl): replication. -/
    repl {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .repl P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (comm): a communication, recording that the two channels agree. -/
    comm {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .input u x P ::ₘ .output v t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (test-1): the branch where the test succeeds. -/
    test_true {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .ite u v P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (test-2): the branch where it fails. -/
    test_false {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .ite u v P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.neq u v]⟩
  | /-- (new): creation of a fresh name. -/
    new {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt} {x : α τ}
      {P : Proc S α ι} {Γ : CSystem S α ι} {n : S.Op} (hn : Kinds.Nm n)
      (hτ : S.resSort n = τ) (hfresh : ∀ i, n ∉ N i) :
      SymbTransition ⟨⟨N, .new x P ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (wait): the process waits for the next phase. -/
    wait {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransition ⟨⟨N, .wait P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, P ::ₘ Pa⟩, Γ⟩
  | /-- (next): the waiting processes start. -/
    next {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
      (h : Pa ≠ 0) : SymbTransition ⟨⟨N, Pe, Pa⟩, Γ⟩ ⟨⟨N, Pa, 0⟩, Γ⟩
  | /-- (recv): the attacker sends a message, represented by a fresh variable `y`; the
    channel it uses is a fresh variable `z` constrained to agree with `u`. -/
    recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u : Val S α ι τ} {x y : α υ} {z : α τ} {P : Proc S α ι} {Γ : CSystem S α ι}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ) (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
      (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩)
      (hyb : (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
      (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩) :
      SymbTransition ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Pe, Pa⟩,
          Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩
  | /-- (send): the attacker receives a message, which is published under a fresh parameter
    `w`; the channel is again a fresh variable `z`, whose recipe may use only the messages
    published *before* this one. -/
    send {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u : Val S α ι τ} {t : Val S α ι υ} {z : α τ} {w : α υ} {Q : Proc S α ι}
      {Γ : CSystem S α ι}
      (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hw : (⟨υ, w⟩ : Sigma α) ∉ csBound Γ)
      (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩)
      (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
      (hwb : (⟨υ, w⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩) :
      SymbTransition ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩

/-- `→s*`. -/
abbrev SymbTransitions : SymbConfig S α ι → SymbConfig S α ι → Prop :=
  Relation.ReflTransGen (SymbTransition (S := S) (α := α) (ι := ι))

end Transitions

/-! ## `tab:div_symb`: the divergent symbolic configurations -/

section Diverges

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- The rule (div-Σ): a symbolic configuration diverges when the two projections of its
constraint system are not S-equivalent. -/
def SymbDiverges (E : Rules S α) (J : SymbConfig S α Bool) : Prop :=
  ¬ SEquiv E (csFst J.sys) (csSnd J.sys)

/-- A symbolic configuration is *coherent* when its two projections have the same solutions. -/
abbrev SymbCoherent (E : Rules S α) (J : SymbConfig S α Bool) : Prop := Coherent E J.sys

variable [DecidableEq S.Op]

/-- `⇑s = →s* ↑s`. -/
def SymbDivergesStar (E : Rules S α) (J : SymbConfig S α Bool) : Prop :=
  ∃ J', SymbTransitions J J' ∧ SymbDiverges E J'

theorem SymbDivergesStar.of_transitions {J J' : SymbConfig S α Bool}
    (h : SymbTransitions J J') (hdiv : SymbDivergesStar E J') : SymbDivergesStar E J := by
  obtain ⟨J'', hsteps, hd⟩ := hdiv
  exact ⟨J'', h.trans hsteps, hd⟩

end Diverges

/-! ## Instantiating a symbolic configuration -/

theorem not_mem_csBound_recv {τ υ : S.Srt} {y : α υ} {z : α τ} {A B : Val S α ι τ}
    {p : Sigma α} (h1 : p ≠ ⟨υ, y⟩) (h2 : p ≠ ⟨τ, z⟩) :
    p ∉ csBound [Item.ded y, Item.ded z, Item.eq A B] := by
  simp only [csBound, List.map_cons, List.map_nil, Item.bound, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_ofPred_eq, not_or]
  exact ⟨fun hc => h1 (by simpa using hc), fun hc => h2 (by simpa using hc), by simp⟩

theorem not_mem_csBound_send {τ υ : S.Srt} {z : α τ} {w : α υ} {A B : Val S α ι τ}
    {t : Val S α ι υ} {p : Sigma α} (h1 : p ≠ ⟨τ, z⟩) (h2 : p ≠ ⟨υ, w⟩) :
    p ∉ csBound [Item.ded z, Item.eq A B, Item.pub w t] := by
  simp only [csBound, List.map_cons, List.map_nil, Item.bound, List.mem_cons,
    List.not_mem_nil, or_false, Set.mem_ofPred_eq, not_or]
  exact ⟨fun hc => h1 (by simpa using hc), by simp, fun hc => h2 (by simpa using hc)⟩

section Inst

/-- `Pλ`: the process with its values instantiated. -/
def Proc.inst (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P : Proc S α ι) : Proc S α ι :=
  P.vmap fun _ => Val.isubst ρ

@[simp] theorem Proc.inst_nil (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    (Proc.nil : Proc S α ι).inst ρ = .nil := rfl

@[simp] theorem Proc.inst_par (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P Q : Proc S α ι) :
    (P.par Q).inst ρ = (P.inst ρ).par (Q.inst ρ) := rfl

@[simp] theorem Proc.inst_repl (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P : Proc S α ι) :
    P.repl.inst ρ = (P.inst ρ).repl := rfl

@[simp] theorem Proc.inst_input (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ υ : S.Srt}
    (u : Val S α ι τ) (x : α υ) (P : Proc S α ι) :
    (Proc.input u x P).inst ρ = .input (Val.isubst ρ u) x (P.inst ρ) := rfl

@[simp] theorem Proc.inst_output (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ υ : S.Srt}
    (u : Val S α ι τ) (v : Val S α ι υ) (P : Proc S α ι) :
    (Proc.output u v P).inst ρ = .output (Val.isubst ρ u) (Val.isubst ρ v) (P.inst ρ) := rfl

@[simp] theorem Proc.inst_ite (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt}
    (u v : Val S α ι τ) (P Q : Proc S α ι) :
    (Proc.ite u v P Q).inst ρ =
      .ite (Val.isubst ρ u) (Val.isubst ρ v) (P.inst ρ) (Q.inst ρ) := rfl

@[simp] theorem Proc.inst_new (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (x : α τ)
    (P : Proc S α ι) : (Proc.new x P).inst ρ = .new x (P.inst ρ) := rfl

@[simp] theorem Proc.inst_wait (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P : Proc S α ι) :
    P.wait.inst ρ = (P.inst ρ).wait := rfl

/-! ### Substituting and the variables of a process -/

section SubstVars

variable [DecidableEq (Sigma α)]

/-- Substituting a value whose variables are allowed keeps the free variables allowed. -/
theorem Val.vars_substVar_subset {V : Set (Sigma α)} {υ₀ : S.Srt} {x : α υ₀}
    {t : Val S α ι υ₀} {τ : S.Srt} {u : Val S α ι τ}
    (hu : Val.vars u ⊆ insert (⟨υ₀, x⟩ : Sigma α) V) (ht : Val.vars t ⊆ V) :
    Val.vars (u.substVar x t) ⊆ V := by
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  simp only [Val.substVar, Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hi
  obtain ⟨⟨ν, w⟩, hw, hpw⟩ := hi
  by_cases hwx : (⟨ν, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.ext_iff.mp hwx
    obtain rfl := eq_of_heq hw'
    rw [Term.substVar_self] at hpw
    exact ht (Set.mem_iUnion.mpr ⟨i, by simpa using hpw⟩)
  · rw [Term.substVar_of_ne _ _ _ hwx] at hpw
    obtain rfl : p = (⟨ν, w⟩ : Sigma α) := by simpa using hpw
    rcases hu (Set.mem_iUnion.mpr ⟨i, by simpa using hw⟩) with h | h
    · exact absurd h hwx
    · exact h

/-- The same for a process. -/
theorem Proc.freeVars_substVar_subset {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} :
    ∀ {V : Set (Sigma α)} {P : Proc S α ι}, P.freeVars ⊆ insert (⟨υ₀, x⟩ : Sigma α) V →
      Val.vars t ⊆ V → (P.substVar x t).freeVars ⊆ V := by
  intro V P
  induction P generalizing V with
  | nil => intro _ _; exact fun p hp => absurd hp (by simp [Proc.substVar, Proc.freeVars])
  | par P Q ihP ihQ =>
    intro hP ht
    rw [Proc.freeVars, Set.union_subset_iff] at hP
    exact Set.union_subset (ihP hP.1 ht) (ihQ hP.2 ht)
  | repl P ih => intro hP ht; exact ih hP ht
  | input u y P ih =>
    intro hP ht
    rw [Proc.freeVars, Set.union_subset_iff] at hP
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy, Proc.freeVars]
      refine Set.union_subset (Val.vars_substVar_subset hP.1 ht) ?_
      intro p hp
      rcases hP.2 hp with h | h
      · exact absurd (h ▸ hy) (by simpa using fun hc => hp.2 hc.symm)
      · exact h
    · rw [Proc.substVar, ite_eq_right hy, Proc.freeVars]
      refine Set.union_subset (Val.vars_substVar_subset hP.1 ht) ?_
      intro p hp
      have hPsub : P.freeVars ⊆ insert (⟨υ₀, x⟩ : Sigma α) (insert (⟨_, y⟩ : Sigma α) V) := by
        intro q hq
        by_cases hqy : q = (⟨_, y⟩ : Sigma α)
        · exact Set.mem_insert_of_mem _ (hqy ▸ Set.mem_insert _ _)
        · rcases hP.2 ⟨hq, hqy⟩ with h | h
          · exact h ▸ Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)
      have htsub : Val.vars t ⊆ insert (⟨_, y⟩ : Sigma α) V :=
        ht.trans (Set.subset_insert _ _)
      rcases ih hPsub htsub hp.1 with h | h
      · exact absurd h hp.2
      · exact h
  | output u v P ih =>
    intro hP ht
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff] at hP
    exact Set.union_subset (Set.union_subset (Val.vars_substVar_subset hP.1.1 ht)
      (Val.vars_substVar_subset hP.1.2 ht)) (ih hP.2 ht)
  | ite u v P Q ihP ihQ =>
    intro hP ht
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff, Set.union_subset_iff] at hP
    exact Set.union_subset (Set.union_subset (Set.union_subset
      (Val.vars_substVar_subset hP.1.1.1 ht) (Val.vars_substVar_subset hP.1.1.2 ht))
      (ihP hP.1.2 ht)) (ihQ hP.2 ht)
  | new y P ih =>
    intro hP ht
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy, Proc.freeVars]
      intro p hp
      rcases hP hp with h | h
      · exact absurd (h ▸ hy) (by simpa using fun hc => hp.2 hc.symm)
      · exact h
    · rw [Proc.substVar, ite_eq_right hy, Proc.freeVars]
      intro p hp
      have hPsub : P.freeVars ⊆ insert (⟨υ₀, x⟩ : Sigma α) (insert (⟨_, y⟩ : Sigma α) V) := by
        intro q hq
        by_cases hqy : q = (⟨_, y⟩ : Sigma α)
        · exact Set.mem_insert_of_mem _ (hqy ▸ Set.mem_insert _ _)
        · rcases hP ⟨hq, hqy⟩ with h | h
          · exact h ▸ Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h)
      have htsub : Val.vars t ⊆ insert (⟨_, y⟩ : Sigma α) V :=
        ht.trans (Set.subset_insert _ _)
      rcases ih hPsub htsub hp.1 with h | h
      · exact absurd h hp.2
      · exact h
  | wait P ih => intro hP ht; exact ih hP ht

end SubstVars

/-! ### Inverting an instantiation -/

theorem Proc.eq_nil_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    (h : P.inst ρ = .nil) : P = .nil := Proc.eq_nil_of_vmap h

theorem Proc.exists_par_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P P' Q' : Proc S α ι}
    (h : P.inst ρ = .par P' Q') :
    ∃ P₀ Q₀, P = .par P₀ Q₀ ∧ P₀.inst ρ = P' ∧ Q₀.inst ρ = Q' := Proc.exists_par_of_vmap h

theorem Proc.exists_repl_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P P' : Proc S α ι}
    (h : P.inst ρ = .repl P') : ∃ P₀, P = .repl P₀ ∧ P₀.inst ρ = P' :=
  Proc.exists_repl_of_vmap h

theorem Proc.exists_input_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    {τ υ : S.Srt} {u' : Val S α ι τ} {x : α υ} {P' : Proc S α ι}
    (h : P.inst ρ = .input u' x P') :
    ∃ (u : Val S α ι τ) (P₀ : Proc S α ι),
      P = .input u x P₀ ∧ Val.isubst ρ u = u' ∧ P₀.inst ρ = P' :=
  Proc.exists_input_of_vmap h

theorem Proc.exists_output_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    {τ υ : S.Srt} {u' : Val S α ι τ} {v' : Val S α ι υ} {P' : Proc S α ι}
    (h : P.inst ρ = .output u' v' P') :
    ∃ (u : Val S α ι τ) (v : Val S α ι υ) (P₀ : Proc S α ι),
      P = .output u v P₀ ∧ Val.isubst ρ u = u' ∧ Val.isubst ρ v = v' ∧ P₀.inst ρ = P' :=
  Proc.exists_output_of_vmap h

theorem Proc.exists_ite_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    {τ : S.Srt} {u' v' : Val S α ι τ} {P' Q' : Proc S α ι}
    (h : P.inst ρ = .ite u' v' P' Q') :
    ∃ (u v : Val S α ι τ) (P₀ Q₀ : Proc S α ι), P = .ite u v P₀ Q₀ ∧
      Val.isubst ρ u = u' ∧ Val.isubst ρ v = v' ∧ P₀.inst ρ = P' ∧ Q₀.inst ρ = Q' :=
  Proc.exists_ite_of_vmap h

theorem Proc.exists_new_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    {τ : S.Srt} {x : α τ} {P' : Proc S α ι} (h : P.inst ρ = .new x P') :
    ∃ P₀ : Proc S α ι, P = .new x P₀ ∧ P₀.inst ρ = P' := Proc.exists_new_of_vmap h

theorem Proc.exists_wait_of_inst {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {P P' : Proc S α ι}
    (h : P.inst ρ = .wait P') : ∃ P₀, P = .wait P₀ ∧ P₀.inst ρ = P' :=
  Proc.exists_wait_of_vmap h

/-- `𝒦λ`, process by process. -/
def PreConfig.inst (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (K : PreConfig S α ι) :
    PreConfig S α ι where
  names := K.names
  running := K.running.map (Proc.inst ρ)
  waiting := K.waiting.map (Proc.inst ρ)

/-- `𝒮 = {t₁λ, …, tₙλ}`: what the attacker knows once the frame is instantiated. -/
def frameKnows (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Γ : CSystem S α ι) :
    Set (Know S α ι) :=
  {k | ∃ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), Item.pub w t ∈ Γ ∧ k = ⟨τ, Val.isubst ρ t⟩}

@[simp] theorem Val.isubst_const (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {f : S.Op}
    (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) :
    Val.isubst ρ (fun _ => (constTerm h0 hτ : Term S α τ)) = fun _ => constTerm h0 hτ :=
  funext fun _ => constTerm_subst h0 hτ _

@[simp] theorem Val.isubst_dsubstVars {τ : S.Srt} (u : Val S α ι τ) :
    Val.isubst (dsubstVars S α ι) u = u :=
  funext fun i => Term.subst_id (u i)

@[simp] theorem Proc.inst_dsubstVars (P : Proc S α ι) : P.inst (dsubstVars S α ι) = P := by
  induction P <;> simp_all [Proc.inst, Proc.vmap]

@[simp] theorem PreConfig.inst_dsubstVars (K : PreConfig S α ι) :
    K.inst (dsubstVars S α ι) = K := by
  cases K; simp [PreConfig.inst, Multiset.map_id']

@[simp] theorem frameKnows_append_pub (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : CSystem S α ι) {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    frameKnows ρ (Γ ++ [Item.pub w t]) = insert ⟨τ, Val.isubst ρ t⟩ (frameKnows ρ Γ) := by
  ext k
  simp only [frameKnows, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨ν, w', t', hmem | hmem, rfl⟩
    · exact Or.inr ⟨ν, w', t', hmem, rfl⟩
    · obtain ⟨rfl, hw', ht'⟩ := by simpa [Item.pub.injEq] using hmem
      obtain rfl := eq_of_heq ht'
      exact Or.inl rfl
  · rintro (rfl | ⟨ν, w', t', hmem, rfl⟩)
    · exact ⟨τ, w, t, Or.inr rfl, rfl⟩
    · exact ⟨ν, w', t', Or.inl hmem, rfl⟩

@[simp] theorem frameKnows_append_ded (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : CSystem S α ι) {τ : S.Srt} (x : α τ) :
    frameKnows ρ (Γ ++ [Item.ded x]) = frameKnows ρ Γ := by
  ext k; simp only [frameKnows, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ν, w', t', hmem | hmem, rfl⟩
    · exact ⟨ν, w', t', hmem, rfl⟩
    · simp at hmem
  · rintro ⟨ν, w', t', hmem, rfl⟩
    exact ⟨ν, w', t', Or.inl hmem, rfl⟩

@[simp] theorem frameKnows_append_eq (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : CSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ) :
    frameKnows ρ (Γ ++ [Item.eq u v]) = frameKnows ρ Γ := by
  ext k; simp only [frameKnows, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ν, w', t', hmem | hmem, rfl⟩
    · exact ⟨ν, w', t', hmem, rfl⟩
    · simp at hmem
  · rintro ⟨ν, w', t', hmem, rfl⟩
    exact ⟨ν, w', t', Or.inl hmem, rfl⟩

@[simp] theorem frameKnows_append_neq (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Γ : CSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ) :
    frameKnows ρ (Γ ++ [Item.neq u v]) = frameKnows ρ Γ := by
  ext k; simp only [frameKnows, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨ν, w', t', hmem | hmem, rfl⟩
    · exact ⟨ν, w', t', hmem, rfl⟩
    · simp at hmem
  · rintro ⟨ν, w', t', hmem, rfl⟩
    exact ⟨ν, w', t', Or.inl hmem, rfl⟩

@[simp] theorem PreConfig.inst_mk (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (N : ι → Finset S.Op) (Pe Pa : Multiset (Proc S α ι)) :
    PreConfig.inst ρ ⟨N, Pe, Pa⟩ =
      ⟨N, Pe.map (Proc.inst ρ), Pa.map (Proc.inst ρ)⟩ := rfl

@[simp] theorem frameKnows_nil (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    frameKnows ρ ([] : CSystem S α ι) = ∅ := by
  ext k; simp [frameKnows]

variable [DecidableEq (Sigma α)]

/-! ### The systems (recv) and (send) build are regular -/

theorem sysWF_append_recv {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ} {y : α υ}
    {z : α τ} (hwf : SysWF Γ) (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩)
    (hu : Val.vars u ⊆ csDed Γ) :
    SysWF (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) := by
  have h1 : SysWF (Γ ++ [Item.ded y]) :=
    hwf.snoc (by rintro p hp; rw [Item.bound, Option.some.injEq] at hp; exact hp ▸ hy)
      (by simp [Item.varSet])
  have h2 : SysWF ((Γ ++ [Item.ded y]) ++ [Item.ded z]) := by
    refine h1.snoc (fun p hp => ?_) (by simp [Item.varSet])
    rw [Item.bound, Option.some.injEq] at hp
    subst hp
    simp only [csBound_append, Set.mem_union, not_or]
    exact ⟨hz, by simpa using fun (hc : (⟨τ, z⟩ : Sigma α) = ⟨υ, y⟩) => hyz hc.symm⟩
  have h3 : SysWF (((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++
      [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) := by
    refine h2.snoc (by simp [Item.bound]) ?_
    rintro p (hp | hp)
    · obtain ⟨-, rfl⟩ : Nonempty ι ∧ p = (⟨τ, z⟩ : Sigma α) := by
        simpa [Val.vars, eq_comm] using hp
      exact List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩
    · simp only [csDed_append, Set.mem_union]
      exact Or.inl (Or.inl (hu hp))
  simpa using h3

theorem sysWF_append_send {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ}
    {t : Val S α ι υ} {z : α τ} {w : α υ} (hwf : SysWF Γ)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hw : (⟨υ, w⟩ : Sigma α) ∉ csBound Γ)
    (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩) (hu : Val.vars u ⊆ csDed Γ)
    (ht : Val.vars t ⊆ csDed Γ) :
    SysWF (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t]) := by
  have h1 : SysWF (Γ ++ [Item.ded z]) :=
    hwf.snoc (by rintro p hp; rw [Item.bound, Option.some.injEq] at hp; exact hp ▸ hz)
      (by simp [Item.varSet])
  have h2 : SysWF ((Γ ++ [Item.ded z]) ++
      [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) := by
    refine h1.snoc (by simp [Item.bound]) ?_
    rintro p (hp | hp)
    · obtain ⟨-, rfl⟩ : Nonempty ι ∧ p = (⟨τ, z⟩ : Sigma α) := by
        simpa [Val.vars, eq_comm] using hp
      exact List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩
    · simp only [csDed_append, Set.mem_union]
      exact Or.inl (hu hp)
  have h3 : SysWF (((Γ ++ [Item.ded z]) ++
      [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) ++ [Item.pub w t]) := by
    refine h2.snoc (fun p hp => ?_) ?_
    · rw [Item.bound, Option.some.injEq] at hp
      subst hp
      simp only [csBound_append, Set.mem_union, not_or]
      exact ⟨⟨hw, by simpa using fun (hc : (⟨υ, w⟩ : Sigma α) = ⟨τ, z⟩) => hzw hc.symm⟩,
        by simp⟩
    · intro p hp
      simp only [csDed_append, Set.mem_union]
      exact Or.inl (Or.inl (ht hp))
  simpa using h3

/-! ### The first-order solution is a history

`λ` names closed messages and leaves every other variable alone — the invariant `Hist` of
§3.3. That is what makes instantiation commute with the substitution the rule (recv)
performs. -/

/-- Outside the variables it binds, the first-order solution is the identity. -/
theorem fo_id_outside {θ : Subst S α α} {Γ : CSystem S α ι} {τ : S.Srt} {x : α τ}
    (h : (⟨τ, x⟩ : Sigma α) ∉ csBound Γ) : fo (ι := ι) θ Γ τ x = fun _ => .var x := by
  have h0 := fo_append_of_not_mem (θ := θ) (Γ := ([] : CSystem S α ι)) (Δ := Γ) h
  rw [List.nil_append] at h0
  exact h0

/-- A value all of whose variables name closed values is closed. -/
theorem Val.isubst_closed_of {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {t : Val S α ι τ} (h : ∀ p ∈ Val.vars t, (ρ p.1 p.2).Closed) :
    (Val.isubst ρ t).Closed := by
  intro i
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  simp only [Val.isubst, Term.varFinset_subst, Finset.mem_biUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have := h w (Set.mem_iUnion.mpr ⟨i, by simpa using hw⟩) i
  rw [this] at hz
  simp at hz

theorem dsubst_closed_of {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt} {M : Term S α τ}
    (h : ∀ p ∈ (↑M.varFinset : Set (Sigma α)), (ρ p.1 p.2).Closed) :
    (dsubst ρ M).Closed := by
  intro i
  refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
  simp only [dsubst, Term.varFinset_subst, Finset.mem_biUnion] at hz
  obtain ⟨w, hw, hz⟩ := hz
  have := h w (by simpa using hw) i
  rw [this] at hz
  simp at hz

/-! ### Instantiation commutes with the substitution (recv) performs -/

/-- Instantiation reads a value only at its variables. -/
theorem Val.isubst_congr {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {τ : S.Srt}
    {u : Val S α ι τ} (h : ∀ p ∈ Val.vars u, ρ p.1 p.2 = ρ' p.1 p.2) :
    Val.isubst ρ u = Val.isubst ρ' u :=
  funext fun i => subst_congr_of_vars fun ν w hw =>
    congrFun (h ⟨ν, w⟩ (Set.mem_iUnion.mpr ⟨i, by simpa using hw⟩)) i

/-- And a process only at the variables it mentions, bound ones included: instantiation does
not stop at a binder. -/
theorem Proc.inst_congr {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {P : Proc S α ι}
    (h : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2) : P.inst ρ = P.inst ρ' := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ =>
    have hP : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp); exacts [h p (Or.inl (Or.inl hp)), h p (Or.inr (Or.inl hp))]
    have hQ : ∀ p ∈ Q.freeVars ∪ Q.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp); exacts [h p (Or.inl (Or.inr hp)), h p (Or.inr (Or.inr hp))]
    simp only [Proc.inst_par, ihP hP, ihQ hQ]
  | repl P ih => simp only [Proc.inst_repl, ih h]
  | input u x P ih =>
    have hu : ∀ p ∈ Val.vars u, ρ p.1 p.2 = ρ' p.1 p.2 := fun p hp => h p (Or.inl (Or.inl hp))
    have hP : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp)
      · by_cases hx : p = (⟨_, x⟩ : Sigma α)
        · exact h p (Or.inr (hx ▸ Set.mem_insert _ _))
        · exact h p (Or.inl (Or.inr ⟨hp, hx⟩))
      · exact h p (Or.inr (Set.mem_insert_of_mem _ hp))
    simp only [Proc.inst_input, Val.isubst_congr hu, ih hP]
  | output u v P ih =>
    have hu : ∀ p ∈ Val.vars u, ρ p.1 p.2 = ρ' p.1 p.2 :=
      fun p hp => h p (Or.inl (Or.inl (Or.inl hp)))
    have hv : ∀ p ∈ Val.vars v, ρ p.1 p.2 = ρ' p.1 p.2 :=
      fun p hp => h p (Or.inl (Or.inl (Or.inr hp)))
    have hP : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp); exacts [h p (Or.inl (Or.inr hp)), h p (Or.inr hp)]
    simp only [Proc.inst_output, Val.isubst_congr hu, Val.isubst_congr hv, ih hP]
  | ite u v P Q ihP ihQ =>
    have hu : ∀ p ∈ Val.vars u, ρ p.1 p.2 = ρ' p.1 p.2 :=
      fun p hp => h p (Or.inl (Or.inl (Or.inl (Or.inl hp))))
    have hv : ∀ p ∈ Val.vars v, ρ p.1 p.2 = ρ' p.1 p.2 :=
      fun p hp => h p (Or.inl (Or.inl (Or.inl (Or.inr hp))))
    have hP : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp)
      exacts [h p (Or.inl (Or.inl (Or.inr hp))), h p (Or.inr (Or.inl hp))]
    have hQ : ∀ p ∈ Q.freeVars ∪ Q.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp); exacts [h p (Or.inl (Or.inr hp)), h p (Or.inr (Or.inr hp))]
    simp only [Proc.inst_ite, Val.isubst_congr hu, Val.isubst_congr hv, ihP hP, ihQ hQ]
  | new x P ih =>
    have hP : ∀ p ∈ P.freeVars ∪ P.boundVars, ρ p.1 p.2 = ρ' p.1 p.2 := by
      rintro p (hp | hp)
      · by_cases hx : p = (⟨_, x⟩ : Sigma α)
        · exact h p (Or.inr (hx ▸ Set.mem_insert _ _))
        · exact h p (Or.inl ⟨hp, hx⟩)
      · exact h p (Or.inr (Set.mem_insert_of_mem _ hp))
    simp only [Proc.inst_new, ih hP]
  | wait P ih => simp only [Proc.inst_wait, ih h]

/-- Instantiating after substituting a variable is substituting its value after
instantiating. -/
theorem Val.isubst_substVar {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hρ : Hist ρ Dv) {υ₀ : S.Srt} {x : α υ₀} (hx : (⟨υ₀, x⟩ : Sigma α) ∉ Dv)
    (t : Val S α ι υ₀) {τ : S.Srt} (u : Val S α ι τ) :
    Val.isubst ρ (u.substVar x t) = (Val.isubst ρ u).substVar x (Val.isubst ρ t) := by
  funext i
  simp only [Val.isubst, Val.substVar, Term.subst_subst]
  refine congrArg (fun σ => Term.subst σ (u i)) (funext fun ν => funext fun w => ?_)
  by_cases hw : (⟨ν, w⟩ : Sigma α) = ⟨υ₀, x⟩
  · obtain ⟨rfl, hw'⟩ := Sigma.ext_iff.mp hw
    obtain rfl := eq_of_heq hw'
    rw [Term.substVar_self, hρ.id_outside _ _ hx]
    simp
  · rw [Term.substVar_of_ne _ _ _ hw]
    by_cases hmem : (⟨ν, w⟩ : Sigma α) ∈ Dv
    · rw [Term.subst_var, subst_eq_self_of_varFinset_empty (hρ.closed ν w hmem i)]
    · have h0 : ρ ν w i = Term.var w := congrFun (hρ.id_outside _ _ hmem) i
      simp [h0, Term.substVar_of_ne _ _ _ hw]

/-- The same for a process. -/
theorem Proc.inst_substVar {ρ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hρ : Hist ρ Dv) {υ₀ : S.Srt} {x : α υ₀} (hx : (⟨υ₀, x⟩ : Sigma α) ∉ Dv)
    (t : Val S α ι υ₀) (P : Proc S α ι) :
    (P.substVar x t).inst ρ = (P.inst ρ).substVar x (Val.isubst ρ t) := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => exact congrArg₂ _ ihP ihQ
  | repl P ih => exact congrArg _ ih
  | input u z P ih =>
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [Proc.substVar, Proc.inst, Proc.vmap, ite_eq_left hz,
        Val.isubst_substVar hρ hx]
    · simp only [Proc.substVar, Proc.inst, Proc.vmap, ite_eq_right hz,
        Val.isubst_substVar hρ hx]
      exact congrArg _ ih
  | output u v P ih =>
    simp only [Proc.substVar, Proc.inst, Proc.vmap, Val.isubst_substVar hρ hx]
    exact congrArg _ ih
  | ite u v P Q ihP ihQ =>
    simp only [Proc.substVar, Proc.inst, Proc.vmap, Val.isubst_substVar hρ hx]
    exact congrArg₂ _ ihP ihQ
  | new z P ih =>
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp only [Proc.substVar, Proc.inst, Proc.vmap, ite_eq_left hz]
    · simp only [Proc.substVar, Proc.inst, Proc.vmap, ite_eq_right hz]
      exact congrArg _ ih
  | wait P ih => exact congrArg _ ih

/-- What the attacker knows depends on the solution only through the frame's variables. -/
theorem frameKnows_congr {ρ ρ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Γ : CSystem S α ι}
    (hwf : SysWF Γ) (h : ∀ p ∈ csDed Γ, ρ p.1 p.2 = ρ' p.1 p.2) :
    frameKnows ρ Γ = frameKnows ρ' Γ := by
  ext k
  constructor <;> rintro ⟨ν, w, t, hmem, rfl⟩ <;>
    refine ⟨ν, w, t, hmem, ?_⟩
  · exact congrArg _ (Val.isubst_congr fun p hp =>
      h p (hwf.varSet_subset _ hmem (by simpa [Item.varSet] using hp)))
  · exact congrArg _ (Val.isubst_congr fun p hp =>
      (h p (hwf.varSet_subset _ hmem (by simpa [Item.varSet] using hp))).symm)

variable [Kinds S] {E : Rules S α}

/-- The messages `λ` names are closed. -/
theorem fo_closed {θ : Subst S α α} {Γ : CSystem S α ι} (hwf : SysWF Γ) (hsol : Sol E Γ θ) :
    ∀ p ∈ csBound Γ, (fo θ Γ p.1 p.2).Closed := by
  induction Γ using List.reverseRecOn with
  | nil => simp
  | append_singleton Γ it ih =>
    obtain ⟨hwf', hb, hv⟩ := hwf.snoc_inv
    obtain ⟨hsol', hit⟩ := Sol_snoc.mp hsol
    have hold : ∀ p ∈ csBound Γ, (fo θ (Γ ++ [it]) p.1 p.2).Closed := by
      intro p hp
      have hne : p ∉ csBound [it] := fun hc => by
        obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hc
        rw [List.mem_singleton.mp hit'] at hbd
        exact hb _ hbd hp
      rw [fo_append_of_not_mem (θ := θ) (Γ := Γ) hne]
      exact ih hwf' hsol' p hp
    have hvals : ∀ (ν : S.Srt) (t : Val S α ι ν), Val.vars t ⊆ csDed Γ →
        (Val.isubst (fo θ Γ) t).Closed := fun ν t ht =>
      Val.isubst_closed_of fun p hp => ih hwf' hsol' p (csDed_subset_csBound Γ (ht hp))
    intro p hp
    rcases (by simpa using hp : p ∈ csBound Γ ∨ p ∈ csBound [it]) with h | h
    · exact hold p h
    · cases it with
      | pub w t =>
        obtain rfl : p = ⟨_, w⟩ := by simpa using h
        rw [fo_append_pub, updSubst_self]
        exact hvals _ t hv
      | ded x =>
        obtain rfl : p = ⟨_, x⟩ := by simpa using h
        rw [fo_append_ded, updSubst_self]
        exact dsubst_closed_of fun q hq =>
          ih hwf' hsol' q (csPars_subset_csBound Γ (hit.2 hq))
      | eq u v => simp at h
      | neq u v => simp at h

/-- The first-order solution is a history in the sense of §3.3. -/
theorem hist_fo {θ : Subst S α α} {Γ : CSystem S α ι} (hwf : SysWF Γ) (hsol : Sol E Γ θ) :
    Hist (fo θ Γ) (csBoundFinset Γ) where
  id_outside _ x hx := fo_id_outside (by simpa using hx)
  closed τ x hx := fo_closed hwf hsol ⟨τ, x⟩ (by simpa using hx)

/-- `ℐ ≼ 𝒥`: the extended configuration `ℐ` is `𝒥` read through a solution `θ` and the
first-order solution `λ` that goes with it. -/
def Inst (E : Rules S α) (I : ExtConfig S α ι) (J : SymbConfig S α ι) : Prop :=
  ∃ θ : Subst S α α, Sol E J.sys θ ∧ I.config = J.config.inst (fo θ J.sys) ∧
    I.knows = frameKnows (fo θ J.sys) J.sys

/-- `ℐ(𝒦) ≼ 𝒥(𝒦)`, which is where `th:cc_sem_symb` starts. -/
theorem inst_of (K : PreConfig S α ι) : Inst E (.of K) (.of K) :=
  ⟨Term.idSubst, Sol_nil, by simp, by simp⟩

end Inst

/-! ### The conditions of §3.4.2 are an invariant -/

@[simp] theorem PreConfig.mem_boundVars_iff {K : PreConfig S α ι} {p : Sigma α} :
    p ∈ K.boundVars ↔
      (∃ P ∈ K.running, p ∈ P.boundVars) ∨ ∃ P ∈ K.waiting, p ∈ P.boundVars := by
  simp [PreConfig.boundVars]

section WFStep

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- A step binds no new variable. -/
theorem SymbTransition.boundVars_subset {J J' : SymbConfig S α ι} (h : SymbTransition J J') :
    J'.config.boundVars ⊆ J.config.boundVars := by
  intro p hp
  rw [PreConfig.mem_boundVars_iff] at hp ⊢
  cases h with
  | nil => exact hp.imp (fun ⟨R, hR, h⟩ => ⟨R, Multiset.mem_cons_of_mem hR, h⟩) id
  | par =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact ⟨_, Multiset.mem_cons_self _ _, Or.inl h⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact ⟨_, Multiset.mem_cons_self _ _, Or.inr h⟩
      · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | repl =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact ⟨_, Multiset.mem_cons_self _ _, h⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact ⟨_, Multiset.mem_cons_self _ _, h⟩
      · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | comm =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      rw [Proc.boundVars_substVar] at h
      exact Set.mem_insert_of_mem _ h
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), h⟩
      · exact ⟨R, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR), h⟩
  | test_true =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact ⟨_, Multiset.mem_cons_self _ _, Or.inl h⟩
    · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | test_false =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact ⟨_, Multiset.mem_cons_self _ _, Or.inr h⟩
    · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | new hn hτ hfresh =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      rw [Proc.boundVars_substVar] at h
      exact Set.mem_insert_of_mem _ h
    · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | wait =>
    rcases hp with ⟨R, hR, h⟩ | ⟨R, hR, h⟩
    · exact Or.inl ⟨R, Multiset.mem_cons_of_mem hR, h⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inl ⟨_, Multiset.mem_cons_self _ _, h⟩
      · exact Or.inr ⟨R, hR, h⟩
  | next hPa =>
    rcases hp with ⟨R, hR, h⟩ | ⟨R, hR, h⟩
    · exact Or.inr ⟨R, hR, h⟩
    · exact absurd hR (by simp)
  | recv hy hz hyz hyb hzb =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · refine ⟨_, Multiset.mem_cons_self _ _, ?_⟩
      rw [Proc.boundVars_substVar] at h
      exact Set.mem_insert_of_mem _ h
    · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩
  | send hz hw hzw hzb hwb =>
    refine hp.imp (fun ⟨R, hR, h⟩ => ?_) id
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact ⟨_, Multiset.mem_cons_self _ _, h⟩
    · exact ⟨R, Multiset.mem_cons_of_mem hR, h⟩

/-- A variable the system does not bind is not one the new items bind either, when they are
fresh for the configuration. -/
theorem SymbTransition.wf {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hwf : J.WF) : J'.WF := by
  have hsub := h.boundVars_subset
  cases h with
  | @nil N Pe Pa Γ =>
    exact ⟨hwf.sys, fun P hP => hwf.running P (Multiset.mem_cons_of_mem hP),
      hwf.waiting, fun p hp => hwf.bound p (hsub hp)⟩
  | @par N Pe Pa P Q Γ =>
    refine ⟨hwf.sys, fun R hR => ?_, hwf.waiting, fun p hp => hwf.bound p (hsub hp)⟩
    have hPQ := hwf.running _ (Multiset.mem_cons_self _ _)
    rw [Proc.freeVars, Set.union_subset_iff] at hPQ
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ.2
      · exact hwf.running _ (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P Γ =>
    refine ⟨hwf.sys, fun R hR => ?_, hwf.waiting, fun p hp => hwf.bound p (hsub hp)⟩
    have hPQ := hwf.running _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ
      · exact hwf.running _ (Multiset.mem_cons_of_mem hR)
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hin := hwf.running _ (Multiset.mem_cons_self _ _)
    have hout := hwf.running _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rw [Proc.freeVars, Set.union_subset_iff] at hin
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff] at hout
    refine ⟨hwf.sys.snoc (by simp [Item.bound]) ?_, fun R hR => ?_, fun R hR => ?_,
      fun p hp => ?_⟩
    · exact Set.union_subset hin.1 hout.1.1
    · have hP : P.freeVars ⊆ insert (⟨υ, x⟩ : Sigma α) (csDed Γ) := fun q hq => by
        by_cases hqx : q = (⟨υ, x⟩ : Sigma α)
        · exact hqx ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hin.2 ⟨hq, hqx⟩)
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact (Proc.freeVars_substVar_subset hP hout.1.2).trans (by simp)
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact hout.2.trans (by simp)
        · exact (hwf.running _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))).trans
            (by simp)
    · exact (hwf.waiting R hR).trans (by simp)
    · simpa using hwf.bound p (hsub hp)
  | @test_true N Pe Pa τ u v P Q Γ =>
    have hite := hwf.running _ (Multiset.mem_cons_self _ _)
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff, Set.union_subset_iff] at hite
    refine ⟨hwf.sys.snoc (by simp [Item.bound]) (Set.union_subset hite.1.1.1 hite.1.1.2),
      fun R hR => ?_, fun R hR => (hwf.waiting R hR).trans (by simp),
      fun p hp => by simpa using hwf.bound p (hsub hp)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hite.1.2.trans (by simp)
    · exact (hwf.running _ (Multiset.mem_cons_of_mem hR)).trans (by simp)
  | @test_false N Pe Pa τ u v P Q Γ =>
    have hite := hwf.running _ (Multiset.mem_cons_self _ _)
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff, Set.union_subset_iff] at hite
    refine ⟨hwf.sys.snoc (by simp [Item.bound]) (Set.union_subset hite.1.1.1 hite.1.1.2),
      fun R hR => ?_, fun R hR => (hwf.waiting R hR).trans (by simp),
      fun p hp => by simpa using hwf.bound p (hsub hp)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hite.2.trans (by simp)
    · exact (hwf.running _ (Multiset.mem_cons_of_mem hR)).trans (by simp)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    have hnew := hwf.running _ (Multiset.mem_cons_self _ _)
    refine ⟨hwf.sys, fun R hR => ?_, hwf.waiting, fun p hp => hwf.bound p (hsub hp)⟩
    have hP : P.freeVars ⊆ insert (⟨τ, x⟩ : Sigma α) (csDed Γ) := fun q hq => by
      by_cases hqx : q = (⟨τ, x⟩ : Sigma α)
      · exact hqx ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hnew ⟨hq, hqx⟩)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · refine Proc.freeVars_substVar_subset hP ?_
      intro q hq
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
      simp [nameTerm] at hi
    · exact hwf.running _ (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P Γ =>
    refine ⟨hwf.sys, fun R hR => hwf.running _ (Multiset.mem_cons_of_mem hR), fun R hR => ?_,
      fun p hp => hwf.bound p (hsub hp)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hwf.running (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwf.waiting R hR
  | @next N Pe Pa Γ hPa =>
    exact ⟨hwf.sys, hwf.waiting, by simp, fun p hp => hwf.bound p (hsub hp)⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hin := hwf.running _ (Multiset.mem_cons_self _ _)
    rw [Proc.freeVars, Set.union_subset_iff] at hin
    have hwfS := sysWF_append_recv hwf.sys hy hz hyz hin.1
    have hded : csDed Γ ⊆ csDed (Γ ++ [Item.ded y, Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u]) := csDed_mono
    have hyded : (⟨υ, y⟩ : Sigma α) ∈ csDed (Γ ++ [Item.ded y, Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u]) :=
      List.mem_map.mpr ⟨Item.ded y, by simp, rfl⟩
    refine ⟨hwfS, fun R hR => ?_, fun R hR => (hwf.waiting R hR).trans hded, fun p hp => ?_⟩
    · have hP : P.freeVars ⊆ insert (⟨υ, x⟩ : Sigma α)
          (csDed (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) := fun q hq => by
        by_cases hqx : q = (⟨υ, x⟩ : Sigma α)
        · exact hqx ▸ Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hded (hin.2 ⟨hq, hqx⟩))
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · refine Proc.freeVars_substVar_subset hP fun q hq => ?_
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hq
        obtain rfl : q = (⟨υ, y⟩ : Sigma α) := by simpa [eq_comm] using hi
        exact hyded
      · exact (hwf.running _ (Multiset.mem_cons_of_mem hR)).trans hded
    · simp only [csBound_append, Set.mem_union, not_or]
      exact ⟨hwf.bound p (hsub hp), not_mem_csBound_recv
        (fun hc => hyb (hc ▸ hsub hp)) (fun hc => hzb (hc ▸ hsub hp))⟩
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hout := hwf.running _ (Multiset.mem_cons_self _ _)
    rw [Proc.freeVars, Set.union_subset_iff, Set.union_subset_iff] at hout
    have hwfS := sysWF_append_send hwf.sys hz hw hzw hout.1.1 hout.1.2
    have hded : csDed Γ ⊆ csDed (Γ ++ [Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u, Item.pub w t]) := csDed_mono
    refine ⟨hwfS, fun R hR => ?_, fun R hR => (hwf.waiting R hR).trans hded, fun p hp => ?_⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.trans hded
      · exact (hwf.running _ (Multiset.mem_cons_of_mem hR)).trans hded
    · simp only [csBound_append, Set.mem_union, not_or]
      exact ⟨hwf.bound p (hsub hp), not_mem_csBound_send
        (fun hc => hzb (hc ▸ hsub hp)) (fun hc => hwb (hc ▸ hsub hp))⟩

end WFStep

end Specification
