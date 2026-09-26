import Specification.SymbSound

/-!
# Positive configurations and the rule (test-2) (§3.5.1)

A process is *positive* when every test has `0` in its else branch. For such processes the
thesis shows that the rule (test-2) — the only rule that records a *disequality* — is never
needed to exhibit a divergence, so that the constraint systems one has to decide are all
positive. This file sets up the two notions the statement needs: positivity, and the
transition relation `→spos` that omits (test-2).

**The thesis' proof does not work.** It exhibits a simulation `≼` under which a
(test-2) step may be deferred: `𝒥₂` keeps the test `if u = v then P else 0` pending while
`𝒥₁` runs ahead with the disequality. Two things go wrong. Its first step, "`𝒥₁ ↑s` implies
`𝒥₂ ↑s`", is false — a disequality between *double* terms can separate the two projections of
a system when the frame alone cannot, as `Γ = [ded x]` with the constraint
`x ≠ᴱ? diff[c₀,c₁]` already shows. And the simulation is not preserved by (next), which
discards every running process: the pending test is lost, while the disequality stays in
`𝒥₁`'s system for ever, so `𝒥₂` can never produce the matching constraint.

What is true, and what the write-up now proves, is that the choice can be made *once the
divergence is known*: fix the solution `θ` that separates the two projections of the final
system, and then replace each (test-2) step either by nothing — the test simply stays pending
— or by (test-1) on the same test. Which of the two is right is decided by `θ`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Positive processes -/

/-- A positive process: every test has `0` in its else branch. -/
def Proc.Positive : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.Positive ∧ Q.Positive
  | .repl P => P.Positive
  | .input _ _ P => P.Positive
  | .output _ _ P => P.Positive
  | .ite _ _ P Q => P.Positive ∧ Q = .nil
  | .new _ P => P.Positive
  | .wait P => P.Positive

/-- A positive configuration: all its processes are. -/
structure SymbConfig.Positive (J : SymbConfig S α ι) : Prop where
  /-- The running processes are positive. -/
  running : ∀ P ∈ J.config.running, P.Positive
  /-- So are the waiting ones. -/
  waiting : ∀ P ∈ J.config.waiting, P.Positive

section Subst

variable [DecidableEq (Sigma α)]

@[simp] theorem Proc.positive_substVar {υ₀ : S.Srt} (x : α υ₀) (t : Val S α ι υ₀)
    (P : Proc S α ι) : (P.substVar x t).Positive ↔ P.Positive := by
  induction P with
  | nil => simp [Proc.substVar, Proc.Positive]
  | par P Q ihP ihQ => simp [Proc.substVar, Proc.Positive, ihP, ihQ]
  | repl P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | output u v P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | wait P ih => simpa [Proc.substVar, Proc.Positive] using ih
  | input u y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp [Proc.substVar, Proc.Positive, ite_eq_left hy]
    · simpa [Proc.substVar, Proc.Positive, ite_eq_right hy] using ih
  | new y P ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · simp [Proc.substVar, Proc.Positive, ite_eq_left hy]
    · simpa [Proc.substVar, Proc.Positive, ite_eq_right hy] using ih
  | ite u v P Q ihP ihQ =>
    by_cases hQ : Q = Proc.nil
    · subst hQ
      simp [Proc.substVar, Proc.Positive, ihP]
    · constructor
      · rintro ⟨-, h⟩
        exact absurd (by cases Q <;> simp_all [Proc.substVar]) hQ
      · rintro ⟨-, h⟩
        exact absurd h hQ

end Subst

/-! ## Rewriting the constraints a run of (test-2) steps leaves

The corrected proof replaces each disequality either by the corresponding equality or by
nothing, according to a predicate `p` that the divergence witness fixes. On systems this is
`csFlip`; on `Sol` it adds, for each flipped item, the equality in place of the disequality,
and drops the condition altogether for the others. -/

section Flip

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

open Classical in
/-- What one item becomes. -/
noncomputable def flipItem (p : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop) :
    Item S α ι → List (Item S α ι)
  | .neq u v => if p _ u v then [Item.eq u v] else []
  | it => [it]

/-- What the system becomes. -/
noncomputable def csFlip (p : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (Γ : CSystem S α ι) : CSystem S α ι := Γ.flatMap (flipItem p)

variable {p : ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}

@[simp] theorem csFlip_nil : csFlip p ([] : CSystem S α ι) = [] := rfl

@[simp] theorem csFlip_append (Γ : CSystem S α ι) (it : Item S α ι) :
    csFlip p (Γ ++ [it]) = csFlip p Γ ++ flipItem p it := by
  simp [csFlip, List.flatMap_append]

@[simp] theorem flipItem_pub {τ : S.Srt} (w : α τ) (t : Val S α ι τ) :
    flipItem p (Item.pub w t) = [Item.pub w t] := rfl

@[simp] theorem flipItem_ded {τ : S.Srt} (x : α τ) :
    flipItem p (Item.ded x : Item S α ι) = [Item.ded x] := rfl

@[simp] theorem flipItem_eq {τ : S.Srt} (u v : Val S α ι τ) :
    flipItem p (Item.eq u v) = [Item.eq u v] := rfl

theorem flipItem_neq_pos {τ : S.Srt} {u v : Val S α ι τ} (h : p τ u v) :
    flipItem p (Item.neq u v) = [Item.eq u v] := by
  simp only [flipItem, if_pos h]

theorem flipItem_neq_neg {τ : S.Srt} {u v : Val S α ι τ} (h : ¬ p τ u v) :
    flipItem p (Item.neq u v) = [] := by
  simp only [flipItem, if_neg h]

@[simp] theorem csPars_csFlip (Γ : CSystem S α ι) : csPars (csFlip p Γ) = csPars Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csFlip_append, csPars_append, ih]
    | ded x => simp [csFlip_append, csPars_append, ih]
    | eq u v => simp [csFlip_append, csPars_append, ih]
    | neq u v =>
      by_cases hp : p _ u v
      · simp [csFlip_append, flipItem_neq_pos hp, csPars_append, ih]
      · simp [csFlip_append, flipItem_neq_neg hp, ih]

@[simp] theorem csDed_csFlip (Γ : CSystem S α ι) : csDed (csFlip p Γ) = csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csFlip_append, csDed_append, ih]
    | ded x => simp [csFlip_append, csDed_append, ih]
    | eq u v => simp [csFlip_append, csDed_append, ih]
    | neq u v =>
      by_cases hp : p _ u v
      · simp [csFlip_append, flipItem_neq_pos hp, csDed_append, ih]
      · simp [csFlip_append, flipItem_neq_neg hp, ih]

@[simp] theorem csBound_csFlip (Γ : CSystem S α ι) : csBound (csFlip p Γ) = csBound Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => simp [csFlip_append, csBound_append, ih]
    | ded x => simp [csFlip_append, csBound_append, ih]
    | eq u v => simp [csFlip_append, csBound_append, ih]
    | neq u v =>
      by_cases hp : p _ u v
      · simp [csFlip_append, flipItem_neq_pos hp, csBound_append, ih]
      · simp [csFlip_append, flipItem_neq_neg hp, ih]

@[simp] theorem fo_csFlip (Γ : CSystem S α ι) : fo θ (csFlip p Γ) = fo θ Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    cases it with
    | pub w t => rw [csFlip_append, flipItem_pub, fo_append_pub, fo_append_pub, ih]
    | ded x => rw [csFlip_append, flipItem_ded, fo_append_ded, fo_append_ded, ih]
    | eq u v => rw [csFlip_append, flipItem_eq, fo_append_eq, fo_append_eq, ih]
    | neq u v =>
      rw [csFlip_append, fo_append_neq]
      by_cases hp : p _ u v
      · rw [flipItem_neq_pos hp, fo_append_eq, ih]
      · rw [flipItem_neq_neg hp]
        simpa using ih

/-- Dropping every disequality keeps the solutions: this is the system the run that omits
all the (test-2) steps builds. -/
theorem Sol.csFlipFalse {Γ : CSystem S α ι} (h : Sol E Γ θ) :
    Sol E (csFlip (fun _ _ _ => False) Γ) θ := by
  induction Γ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton Γ it ih =>
    obtain ⟨hΓ, hit⟩ := Sol_snoc.mp h
    cases it with
    | pub w t =>
      rw [csFlip_append, flipItem_pub, Sol_snoc]
      exact ⟨ih hΓ, trivial⟩
    | ded x =>
      rw [csFlip_append, flipItem_ded, Sol_snoc]
      refine ⟨ih hΓ, ?_⟩
      rw [ItemOk] at hit ⊢
      rwa [Recipe, csPars_csFlip, ← Recipe]
    | eq u v =>
      rw [csFlip_append, flipItem_eq, Sol_snoc]
      refine ⟨ih hΓ, ?_⟩
      rw [ItemOk] at hit ⊢
      rwa [fo_csFlip]
    | neq u v =>
      rw [csFlip_append, flipItem_neq_neg (by simp)]
      simpa using ih hΓ

end Flip

/-! ## The symbolic semantics without (test-2) -/

section Transitions

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The transitions of Table 3.9 with the rule (test-2) left out. -/
inductive SymbTransitionPos : SymbConfig S α ι → SymbConfig S α ι → Prop
  | /-- (nil). -/
    nil {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .nil ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, Pa⟩, Γ⟩
  | /-- (par). -/
    par {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .par P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (repl). -/
    repl {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .repl P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (comm). -/
    comm {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .input u x P ::ₘ .output v t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (test-1). -/
    test_true {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .ite u v P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (new). -/
    new {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt} {x : α τ}
      {P : Proc S α ι} {Γ : CSystem S α ι} {n : S.Op} (hn : Kinds.Nm n)
      (hτ : S.resSort n = τ) (hfresh : ∀ i, n ∉ N i) :
      SymbTransitionPos ⟨⟨N, .new x P ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (wait). -/
    wait {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .wait P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, P ::ₘ Pa⟩, Γ⟩
  | /-- (next). -/
    next {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
      (h : Pa ≠ 0) : SymbTransitionPos ⟨⟨N, Pe, Pa⟩, Γ⟩ ⟨⟨N, Pa, 0⟩, Γ⟩
  | /-- (recv). -/
    recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u : Val S α ι τ} {x y : α υ} {z : α τ} {P : Proc S α ι} {Γ : CSystem S α ι}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ) (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
      (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩)
      (hyb : (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
      (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩) :
      SymbTransitionPos ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Pe, Pa⟩,
          Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩
  | /-- (send). -/
    send {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u : Val S α ι τ} {t : Val S α ι υ} {z : α τ} {w : α υ} {Q : Proc S α ι}
      {Γ : CSystem S α ι}
      (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hw : (⟨υ, w⟩ : Sigma α) ∉ csBound Γ)
      (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩)
      (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
      (hwb : (⟨υ, w⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩) :
      SymbTransitionPos ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩

/-- `→spos*`. -/
abbrev SymbTransitionsPos : SymbConfig S α ι → SymbConfig S α ι → Prop :=
  Relation.ReflTransGen (SymbTransitionPos (S := S) (α := α) (ι := ι))

/-- A (test-2)-free step is a step. -/
theorem SymbTransitionPos.toSymbTransition {J J' : SymbConfig S α ι}
    (h : SymbTransitionPos J J') : SymbTransition J J' := by
  cases h with
  | nil => exact .nil
  | par => exact .par
  | repl => exact .repl
  | comm => exact .comm
  | test_true => exact .test_true
  | new hn hτ hfresh => exact .new hn hτ hfresh
  | wait => exact .wait
  | next h => exact .next h
  | recv hy hz hyz hyb hzb => exact .recv hy hz hyz hyb hzb
  | send hz hw hzw hzb hwb => exact .send hz hw hzw hzb hwb

/-- `⇑spos`: a (test-2)-free run to a divergent configuration. -/
def SymbDivergesStarPos (E : Rules S α) (J : SymbConfig S α Bool) : Prop :=
  ∃ J', SymbTransitionsPos J J' ∧ SymbDiverges E J'

end Transitions

end Specification
