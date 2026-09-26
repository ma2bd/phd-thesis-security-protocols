import Specification.Constraints

/-!
# The symbolic semantics (§3.4.2)

The open semantics of §3.3 still branches infinitely: the rule (recv) lets the attacker send
*any* deducible message. §3.4 replaces that message by a fresh variable and records, in an
intruder constraint system, what the run demands of it. A symbolic configuration
`𝒥 = ℰ; 𝒫e; 𝒫a; Φ; 𝒞` is a configuration together with such a system (`SymbConfig`), the
transitions of Table 3.9 are `SymbTransition`, and Table 3.10's single divergence rule
(div-Σ) is `SymbDiverges`: the two projections of the system are not S-equivalent.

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

/-- The conditions §3.4.2 puts on a symbolic configuration: the system is regular, and every
free variable of a process is one the system asks a recipe for. -/
structure SymbConfig.WF [DecidableEq (Sigma α)] (J : SymbConfig S α ι) : Prop where
  /-- The constraint system satisfies the regularity conditions. -/
  sys : SysWF J.sys
  /-- A running process mentions only variables bound by a `ded`. -/
  running : ∀ P ∈ J.config.running, P.freeVars ⊆ csDed J.sys
  /-- So does a waiting one. -/
  waiting : ∀ P ∈ J.config.waiting, P.freeVars ⊆ csDed J.sys

/-! ## Table 3.9: the symbolic transitions -/

section Transitions

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The symbolic semantics `→s` of Table 3.9. The rules (nil), (par), (repl), (new), (wait)
and (next) are those of the open semantics; (comm), (test-1) and (test-2) record the equality
or disequality they would have checked; (recv) replaces the attacker's message by a fresh
variable, and (send) publishes the emitted message. -/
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
      (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩) :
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
      (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩) :
      SymbTransition ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩

/-- `→s*`. -/
abbrev SymbTransitions : SymbConfig S α ι → SymbConfig S α ι → Prop :=
  Relation.ReflTransGen (SymbTransition (S := S) (α := α) (ι := ι))

end Transitions

/-! ## Table 3.10: the divergent symbolic configurations -/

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

section Inst

/-- `Pλ`: the process with its values instantiated. -/
def Proc.inst (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) (P : Proc S α ι) : Proc S α ι :=
  P.vmap fun _ => Val.isubst ρ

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

@[simp] theorem Val.isubst_dsubstVars {τ : S.Srt} (u : Val S α ι τ) :
    Val.isubst (dsubstVars S α ι) u = u :=
  funext fun i => Term.subst_id (u i)

@[simp] theorem Proc.inst_dsubstVars (P : Proc S α ι) : P.inst (dsubstVars S α ι) = P := by
  induction P <;> simp_all [Proc.inst, Proc.vmap]

@[simp] theorem PreConfig.inst_dsubstVars (K : PreConfig S α ι) :
    K.inst (dsubstVars S α ι) = K := by
  cases K; simp [PreConfig.inst, Multiset.map_id']

@[simp] theorem frameKnows_nil (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    frameKnows ρ ([] : CSystem S α ι) = ∅ := by
  ext k; simp [frameKnows]

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-- `ℐ ≼ 𝒥`: the extended configuration `ℐ` is `𝒥` read through a solution `θ` and the
first-order solution `λ` that goes with it. -/
def Inst (E : Rules S α) (I : ExtConfig S α ι) (J : SymbConfig S α ι) : Prop :=
  ∃ θ : Subst S α α, Sol E J.sys θ ∧ I.config = J.config.inst (fo θ J.sys) ∧
    I.knows = frameKnows (fo θ J.sys) J.sys

/-- `ℐ(𝒦) ≼ 𝒥(𝒦)`, which is where Theorem 3.15 starts. -/
theorem inst_of (K : PreConfig S α ι) : Inst E (.of K) (.of K) :=
  ⟨Term.idSubst, Sol_nil, by simp, by simp⟩

end Inst

end Specification
