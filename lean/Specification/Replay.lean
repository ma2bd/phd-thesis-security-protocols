import Specification.Positive
import Specification.SymbRename

/-!
# The statement (*) of `th:dec_sem_symb`(2): a divergence without (test-2)

`th:dec_sem_symb`(2) rests on the claim

> (*) every positive symbolic configuration that diverges does so by a reduction that does not
> use the rule (test-2),

the point being that the constraint systems such a reduction builds are positive. The thesis'
argument for (*) is wrong (see `Specification/Positive.lean`); the write-up now argues it by
fixing the divergence witness first and then rewriting the run, each (test-2) step becoming
either nothing — the test stays pending — or (test-1) on the same test. This file carries that
argument out.

Three things are needed. The relation `→spos` of the statement, which is `tab:sem_symb` without
(test-2). The *refreshing* of a run (`exists_fresh_steps`): the rewritten run keeps processes that
the original discarded, so its configurations bind more variables than the original's, and the
variables the original run chose need not be available any more; by `lem:renom_sem_symb` the run may
be renamed so that it only introduces variables outside any finite set fixed in advance, and the set
to avoid is the set of variables the initial configuration binds — bound variables only ever
disappear along a run (`SymbTransition.boundVars_subset`), so that set covers every process the
rewritten run can be carrying. And the replay itself (`replay`), an induction along the refreshed
run: the two runs keep the same processes up to *junk* — the `0`s the original's (test-2) steps
leave on one side, the tests that stay pending and the branches (test-1) starts on the other — and
the same system up to the rewriting `csFlip p`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## `tab:sem_symb` without (test-2) -/

section Pos

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The symbolic semantics `→spos`: the rules of `tab:sem_symb` other than (test-2). -/
inductive SymbTransitionPos : SymbConfig S α ι → SymbConfig S α ι → Prop
  | /-- (nil): a process terminates. -/
    nil {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .nil ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, Pa⟩, Γ⟩
  | /-- (par): parallel composition. -/
    par {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .par P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Q ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (repl): replication. -/
    repl {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .repl P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ .repl P ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (comm): a communication, recording that the two channels agree. -/
    comm {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u v : Val S α ι τ} {x : α υ} {t : Val S α ι υ} {P Q : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .input u x P ::ₘ .output v t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, P.substVar x t ::ₘ Q ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (test-1): the branch where the test succeeds. -/
    test_true {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt}
      {u v : Val S α ι τ} {P Q : Proc S α ι} {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .ite u v P Q ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, P ::ₘ Pe, Pa⟩, Γ ++ [.eq u v]⟩
  | /-- (new): creation of a fresh name. -/
    new {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ : S.Srt} {x : α τ}
      {P : Proc S α ι} {Γ : CSystem S α ι} {n : S.Op} (hn : Kinds.Nm n)
      (hτ : S.resSort n = τ) (hfresh : ∀ i, n ∉ N i) :
      SymbTransitionPos ⟨⟨N, .new x P ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨fun i => insert n (N i), P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Pe, Pa⟩, Γ⟩
  | /-- (wait): the process waits for the next phase. -/
    wait {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {P : Proc S α ι}
      {Γ : CSystem S α ι} :
      SymbTransitionPos ⟨⟨N, .wait P ::ₘ Pe, Pa⟩, Γ⟩ ⟨⟨N, Pe, P ::ₘ Pa⟩, Γ⟩
  | /-- (next): the waiting processes start. -/
    next {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
      (h : Pa ≠ 0) : SymbTransitionPos ⟨⟨N, Pe, Pa⟩, Γ⟩ ⟨⟨N, Pa, 0⟩, Γ⟩
  | /-- (recv): the attacker sends a message, represented by a fresh variable `y`; the
    channel it uses is a fresh variable `z` constrained to agree with `u`. -/
    recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {τ υ : S.Srt}
      {u : Val S α ι τ} {x y : α υ} {z : α τ} {P : Proc S α ι} {Γ : CSystem S α ι}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ) (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
      (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩)
      (hyb : (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
      (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩) :
      SymbTransitionPos ⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩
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
      SymbTransitionPos ⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩
        ⟨⟨N, Q ::ₘ Pe, Pa⟩, Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩

/-- `→spos*`. -/
abbrev SymbTransitionsPos : SymbConfig S α ι → SymbConfig S α ι → Prop :=
  Relation.ReflTransGen (SymbTransitionPos (S := S) (α := α) (ι := ι))

/-- Every `→spos` step is a `→s` step. -/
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

/-- **The systems a reduction without (test-2) builds are positive**: every rule of `→spos` appends
only publications, deducibility constraints and equalities. This is the step `th:dec_sem_symb`(2)
needs to call an oracle for positive systems. -/
theorem SymbTransitionPos.positiveSys {J J' : SymbConfig S α ι} (h : SymbTransitionPos J J')
    (hΓ : PositiveSys J.sys) : PositiveSys J'.sys := by
  cases h with
  | nil => exact hΓ
  | par => exact hΓ
  | repl => exact hΓ
  | comm => exact hΓ.append (by intro it hit; simp only [List.mem_singleton] at hit; simp [hit])
  | test_true =>
    exact hΓ.append (by intro it hit; simp only [List.mem_singleton] at hit; simp [hit])
  | new hn hτ hfresh => exact hΓ
  | wait => exact hΓ
  | next h => exact hΓ
  | recv hy hz hyz hyb hzb =>
    refine hΓ.append ?_
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> simp
  | send hz hw hzw hzb hwb =>
    refine hΓ.append ?_
    intro it hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl <;> simp

theorem SymbTransitionsPos.positiveSys {J J' : SymbConfig S α ι}
    (h : SymbTransitionsPos J J') (hΓ : PositiveSys J.sys) : PositiveSys J'.sys := by
  induction h with
  | refl => exact hΓ
  | tail hstep hlast ih => exact hlast.positiveSys ih

/-- `⇑spos`: a divergence reached without (test-2). -/
def SymbDivergesStarPos (E : Rules S α) (J : SymbConfig S α Bool) : Prop :=
  ∃ J', SymbTransitionsPos J J' ∧ SymbDiverges E J'

end Pos

/-! ## Runs of a given length -/

section Steps

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- `→s` iterated `n` times: the induction of the replay is on the length of the run. -/
def SymbSteps : Nat → SymbConfig S α ι → SymbConfig S α ι → Prop
  | 0, J, J' => J = J'
  | n + 1, J, J' => ∃ J₁, SymbTransition J J₁ ∧ SymbSteps n J₁ J'

theorem SymbSteps.toTransitions : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    SymbSteps n J J' → SymbTransitions J J'
  | 0, _, _, h => h ▸ .refl
  | _ + 1, _, _, ⟨_, hstep, hrest⟩ => .head hstep hrest.toTransitions

theorem symbSteps_snoc : ∀ {n : Nat} {J J₁ J₂ : SymbConfig S α ι},
    SymbSteps n J J₁ → SymbTransition J₁ J₂ → SymbSteps (n + 1) J J₂
  | 0, _, _, _, h, hstep => ⟨_, h ▸ hstep, rfl⟩
  | _ + 1, _, _, _, ⟨K, hK, hrest⟩, hstep => ⟨K, hK, symbSteps_snoc hrest hstep⟩

theorem exists_symbSteps {J J' : SymbConfig S α ι} (h : SymbTransitions J J') :
    ∃ n, SymbSteps n J J' := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, symbSteps_snoc hn hstep⟩

theorem SymbSteps.vren (r : VRen α) : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    SymbSteps n J J' → SymbSteps n (J.vren r) (J'.vren r)
  | 0, _, _, h => by
    rw [h]
    rfl
  | _ + 1, _, _, ⟨J₁, hstep, hrest⟩ => ⟨J₁.vren r, hstep.vren r, hrest.vren r⟩

/-- The system only grows along a step, so the variables it binds only grow. -/
theorem SymbTransition.csBound_subset {J J' : SymbConfig S α ι} (h : SymbTransition J J') :
    csBound J.sys ⊆ csBound J'.sys := by
  cases h <;> simp only [csBound_append, Set.subset_union_left, subset_refl]

theorem SymbSteps.csBound_subset : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    SymbSteps n J J' → csBound J.sys ⊆ csBound J'.sys
  | 0, _, _, h => by
    rw [h]
  | _ + 1, _, _, ⟨_, hstep, hrest⟩ => hstep.csBound_subset.trans hrest.csBound_subset

theorem SymbSteps.boundVars_subset : ∀ {n : Nat} {J J' : SymbConfig S α ι},
    SymbSteps n J J' → J'.config.boundVars ⊆ J.config.boundVars
  | 0, _, _, h => by
    rw [h]
  | _ + 1, _, _, ⟨_, hstep, hrest⟩ => hrest.boundVars_subset.trans hstep.boundVars_subset

end Steps

/-- A run introduces no variable of `F`: every variable its system binds and the initial one
does not lies outside `F`. -/
def AvoidsNew (F : Set (Sigma α)) (J J' : SymbConfig S α ι) : Prop :=
  ∀ p ∈ csBound J'.sys, p ∉ csBound J.sys → p ∉ F

theorem AvoidsNew.mono {F : Set (Sigma α)} {J J₁ J' : SymbConfig S α ι}
    (h : AvoidsNew F J J') (hsub : csBound J.sys ⊆ csBound J₁.sys) : AvoidsNew F J₁ J' :=
  fun p hp hp₁ => h p hp fun hc => hp₁ (hsub hc)

/-! ## The variables a configuration mentions -/

section Mentions

variable [DecidableEq (Sigma α)]

theorem Val.vren_eq_self {r : VRen α} {τ : S.Srt} {u : Val S α ι τ}
    (h : ∀ p ∈ u.vars, r p.1 p.2 = p.2) : Val.vren r u = u := by
  have hc := Val.vren_congr (r' := r) (r := VRen.id) h
  rwa [Val.vren_id] at hc

theorem Proc.vren_eq_self {r : VRen α} {P : Proc S α ι}
    (hf : ∀ p ∈ P.freeVars, r p.1 p.2 = p.2) (hb : ∀ p ∈ P.boundVars, r p.1 p.2 = p.2) :
    P.vren r = P := by
  have hc := Proc.vren_congr (r' := r) (r := VRen.id) hf hb
  rwa [Proc.vren_id] at hc

theorem Item.vren_eq_self {r : VRen α} {it : Item S α ι}
    (hv : ∀ p ∈ Item.varSet it, r p.1 p.2 = p.2)
    (hb : ∀ p, Item.bound it = some p → r p.1 p.2 = p.2) : Item.vren r it = it := by
  have hc := Item.vren_congr (r' := r) (r := VRen.id) hv hb
  rwa [Item.vren_id] at hc

theorem csVren_eq_self {r : VRen α} {Γ : CSystem S α ι}
    (hv : ∀ it ∈ Γ, ∀ p ∈ Item.varSet it, r p.1 p.2 = p.2)
    (hb : ∀ it ∈ Γ, ∀ p, Item.bound it = some p → r p.1 p.2 = p.2) : csVren r Γ = Γ := by
  have hc := csVren_congr (r' := r) (r := VRen.id) fun it hit => by
    rw [Item.vren_id]
    exact Item.vren_eq_self (hv it hit) (hb it hit)
  rwa [csVren_id] at hc

/-- The variables a configuration mentions: those its system binds or its items and processes
contain, free or bound. A renaming that moves none of them leaves the configuration alone. -/
def SymbConfig.Mentions (J : SymbConfig S α ι) (p : Sigma α) : Prop :=
  p ∈ csBound J.sys ∨ (∃ it ∈ J.sys, p ∈ Item.varSet it) ∨
    (∃ P ∈ J.config.running, p ∈ P.freeVars ∨ p ∈ P.boundVars) ∨
    (∃ P ∈ J.config.waiting, p ∈ P.freeVars ∨ p ∈ P.boundVars)

/-- A variable the system does not bind and no process binds is one the configuration does not
mention at all: by well-formedness, the free variables and the values are among those the
system binds. -/
theorem SymbConfig.not_mentions {J : SymbConfig S α ι} (hwf : J.WF) {p : Sigma α}
    (h1 : p ∉ csBound J.sys) (h2 : p ∉ J.config.boundVars) : ¬ J.Mentions p := by
  rintro (h | ⟨it, hit, hp⟩ | ⟨P, hP, hp | hp⟩ | ⟨P, hP, hp | hp⟩)
  · exact h1 h
  · exact h1 (csDed_subset_csBound _ (hwf.sys.varSet_subset it hit hp))
  · exact h1 (csDed_subset_csBound _ (hwf.running P hP hp))
  · exact h2 (Or.inl (Set.mem_biUnion hP hp))
  · exact h1 (csDed_subset_csBound _ (hwf.waiting P hP hp))
  · exact h2 (Or.inr (Set.mem_biUnion hP hp))

end Mentions

/-! ## The variables a rule chooses are immaterial up to renaming

The third counting fact behind `th:dec_sem_symb` and `th:dec_access` is that a symbolic
configuration has few successors *modulo `≅nam`*: (recv), (send) and (new) each choose a fresh
symbol, and that is the only unbounded choice a rule makes. For the two rules that choose
*variables* it is proved here — two steps of the same rule on the same process give configurations
that differ by a renaming. The (new) rule chooses a *name*, and the name half of `≅nam` for symbolic
configurations is not developed here (`lem:renom_sem2` has it for the ordinary semantics only), so
the counting statement itself is out of reach. -/

section Choices

variable [DecidableEq (Sigma α)]

/-- The renaming that takes the variables one (recv) step chooses to those another chooses,
when the four are distinct. -/
theorem recv_vren_eq {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
    {τ υ : S.Srt} {u : Val S α ι τ} {x : α υ} {P : Proc S α ι} {y y' : α υ} {z z' : α τ}
    (hwf : (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF)
    (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ)
    (hyb : (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hy'B : (⟨υ, y'⟩ : Sigma α) ∉ csBound Γ)
    (hy'K : (⟨υ, y'⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hz'B : (⟨τ, z'⟩ : Sigma α) ∉ csBound Γ)
    (hz'K : (⟨τ, z'⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩) (hy'z : (⟨υ, y'⟩ : Sigma α) ≠ ⟨τ, z⟩)
    (hz'y' : (⟨τ, z'⟩ : Sigma α) ≠ ⟨υ, y'⟩) :
    (⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Pe, Pa⟩,
        Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩ : SymbConfig S α ι).vren
        ((VRen.swapVar y y').comp (VRen.swapVar z z'))
      = ⟨⟨N, P.substVar x (fun _ => .var y') ::ₘ Pe, Pa⟩,
        Γ ++ [.ded y', .ded z', .eq (fun _ => .var z') u]⟩ := by
  set ρ : VRen α := (VRen.swapVar y y').comp (VRen.swapVar z z') with hρdef
  have hρy : ρ υ y = y' := by
    rw [hρdef, VRen.comp_apply, VRen.swapVar_left,
      VRen.swapVar_of_ne z z' y' (fun hc => hy'z hc) fun hc => hz'y' hc.symm]
  have hρz : ρ τ z = z' := by
    rw [hρdef, VRen.comp_apply,
      VRen.swapVar_of_ne y y' z (fun hc => hyz hc.symm) fun hc => hy'z hc.symm,
      VRen.swapVar_left]
  have hρfix : ∀ (σ : S.Srt) (w : α σ), (⟨σ, w⟩ : Sigma α) ≠ ⟨υ, y⟩ →
      (⟨σ, w⟩ : Sigma α) ≠ ⟨υ, y'⟩ → (⟨σ, w⟩ : Sigma α) ≠ ⟨τ, z⟩ →
      (⟨σ, w⟩ : Sigma α) ≠ ⟨τ, z'⟩ → ρ σ w = w := by
    intro σ w h1 h2 h3 h4
    rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne y y' w h1 h2,
      VRen.swapVar_of_ne z z' w h3 h4]
  have hJ : (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF := hwf
  have hmy : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨υ, y⟩ := SymbConfig.not_mentions hJ hy hyb
  have hmz : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨τ, z⟩ := SymbConfig.not_mentions hJ hz hzb
  have hmy' : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨υ, y'⟩ := SymbConfig.not_mentions hJ hy'B hy'K
  have hmz' : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨τ, z'⟩ := SymbConfig.not_mentions hJ hz'B hz'K
  have hfix : ∀ p : Sigma α,
      SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι) p →
      ρ p.1 p.2 = p.2 := by
    rintro ⟨σ, w⟩ hm
    exact hρfix σ w (fun hc => hmy (hc ▸ hm)) (fun hc => hmy' (hc ▸ hm))
      (fun hc => hmz (hc ▸ hm)) fun hc => hmz' (hc ▸ hm)
  have hΓ : csVren ρ Γ = Γ :=
    csVren_eq_self (fun it hit p hp => hfix p (Or.inr (Or.inl ⟨it, hit, hp⟩)))
      fun it hit p hp => hfix p (Or.inl (List.mem_map.mpr ⟨it, hit, hp⟩))
  have hin : ∀ Q ∈ (Proc.input u x P ::ₘ Pe), Q.vren ρ = Q := by
    intro Q hQ
    exact Proc.vren_eq_self
      (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨Q, hQ, Or.inl hp⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨Q, hQ, Or.inr hp⟩)))
  have hPa : ∀ Q ∈ Pa, Q.vren ρ = Q := fun Q hQ =>
    Proc.vren_eq_self (fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨Q, hQ, Or.inl hp⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨Q, hQ, Or.inr hp⟩)))
  have hPeM : Pe.map (Proc.vren ρ) = Pe := by
    rw [Multiset.map_congr rfl fun Q hQ => hin Q (Multiset.mem_cons_of_mem hQ)]
    exact Multiset.map_id Pe
  have hPaM : Pa.map (Proc.vren ρ) = Pa := by
    rw [Multiset.map_congr rfl hPa]
    exact Multiset.map_id Pa
  have hu : Val.vren ρ u = u := Val.vren_eq_self fun p hp =>
    hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _, Or.inl (Or.inl hp)⟩)))
  have hx : ρ _ x = x :=
    hfix ⟨_, x⟩ (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inr (Set.mem_insert _ _)⟩)))
  have hP : P.vren ρ = P :=
    Proc.vren_eq_self
      (fun p hp => by
        by_cases hpx : p = ⟨_, x⟩
        · rw [hpx]
          exact hx
        · exact hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
            Or.inl (Or.inr ⟨hp, hpx⟩)⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
        Or.inr (Set.mem_insert_of_mem _ hp)⟩)))
  have hsys : csVren ρ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u])
      = Γ ++ [Item.ded y', Item.ded z', Item.eq (fun _ => Term.var z') u] := by
    rw [csVren_append, hΓ]
    simp only [csVren, List.map_cons, List.map_nil, Item.vren, Val.vren_const,
      Term.vren_var, hρy, hρz, hu]
  simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons,
    Proc.vren_substVar, hP, hx, hPeM, hPaM, Val.vren_const, Term.vren_var, hρy]
  exact congrArg (SymbConfig.mk _) hsys

/-- The same for (send): the renaming that takes the variable and the parameter one step chooses
to those another chooses. -/
theorem send_vren_eq {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)} {Γ : CSystem S α ι}
    {τ υ : S.Srt} {u : Val S α ι τ} {t : Val S α ι υ} {Q : Proc S α ι} {z z' : α τ}
    {w w' : α υ}
    (hwf : (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hw : (⟨υ, w⟩ : Sigma α) ∉ csBound Γ)
    (hwb : (⟨υ, w⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hz'B : (⟨τ, z'⟩ : Sigma α) ∉ csBound Γ)
    (hz'K : (⟨τ, z'⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hw'B : (⟨υ, w'⟩ : Sigma α) ∉ csBound Γ)
    (hw'K : (⟨υ, w'⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩) (hz'w : (⟨τ, z'⟩ : Sigma α) ≠ ⟨υ, w⟩)
    (hw'z' : (⟨υ, w'⟩ : Sigma α) ≠ ⟨τ, z'⟩) :
    (⟨⟨N, Q ::ₘ Pe, Pa⟩,
        Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩ : SymbConfig S α ι).vren
        ((VRen.swapVar z z').comp (VRen.swapVar w w'))
      = ⟨⟨N, Q ::ₘ Pe, Pa⟩,
        Γ ++ [.ded z', .eq (fun _ => .var z') u, .pub w' t]⟩ := by
  set ρ : VRen α := (VRen.swapVar z z').comp (VRen.swapVar w w') with hρdef
  have hρz : ρ τ z = z' := by
    rw [hρdef, VRen.comp_apply, VRen.swapVar_left,
      VRen.swapVar_of_ne w w' z' (fun hc => hz'w hc) fun hc => hw'z' hc.symm]
  have hρw : ρ υ w = w' := by
    rw [hρdef, VRen.comp_apply,
      VRen.swapVar_of_ne z z' w (fun hc => hzw hc.symm) fun hc => hz'w hc.symm,
      VRen.swapVar_left]
  have hρfix : ∀ (σ : S.Srt) (v : α σ), (⟨σ, v⟩ : Sigma α) ≠ ⟨τ, z⟩ →
      (⟨σ, v⟩ : Sigma α) ≠ ⟨τ, z'⟩ → (⟨σ, v⟩ : Sigma α) ≠ ⟨υ, w⟩ →
      (⟨σ, v⟩ : Sigma α) ≠ ⟨υ, w'⟩ → ρ σ v = v := by
    intro σ v h1 h2 h3 h4
    rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne z z' v h1 h2,
      VRen.swapVar_of_ne w w' v h3 h4]
  have hJ : (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF := hwf
  have hmz : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨τ, z⟩ := SymbConfig.not_mentions hJ hz hzb
  have hmw : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨υ, w⟩ := SymbConfig.not_mentions hJ hw hwb
  have hmz' : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨τ, z'⟩ := SymbConfig.not_mentions hJ hz'B hz'K
  have hmw' : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
      ⟨υ, w'⟩ := SymbConfig.not_mentions hJ hw'B hw'K
  have hfix : ∀ p : Sigma α,
      SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι) p →
      ρ p.1 p.2 = p.2 := by
    rintro ⟨σ, v⟩ hm
    exact hρfix σ v (fun hc => hmz (hc ▸ hm)) (fun hc => hmz' (hc ▸ hm))
      (fun hc => hmw (hc ▸ hm)) fun hc => hmw' (hc ▸ hm)
  have hΓ : csVren ρ Γ = Γ :=
    csVren_eq_self (fun it hit p hp => hfix p (Or.inr (Or.inl ⟨it, hit, hp⟩)))
      fun it hit p hp => hfix p (Or.inl (List.mem_map.mpr ⟨it, hit, hp⟩))
  have hout : ∀ R ∈ (Proc.output u t Q ::ₘ Pe), R.vren ρ = R := by
    intro R hR
    exact Proc.vren_eq_self
      (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨R, hR, Or.inl hp⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨R, hR, Or.inr hp⟩)))
  have hPaR : ∀ R ∈ Pa, R.vren ρ = R := fun R hR =>
    Proc.vren_eq_self (fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨R, hR, Or.inl hp⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨R, hR, Or.inr hp⟩)))
  have hPeM : Pe.map (Proc.vren ρ) = Pe := by
    rw [Multiset.map_congr rfl fun R hR => hout R (Multiset.mem_cons_of_mem hR)]
    exact Multiset.map_id Pe
  have hPaM : Pa.map (Proc.vren ρ) = Pa := by
    rw [Multiset.map_congr rfl hPaR]
    exact Multiset.map_id Pa
  have hu : Val.vren ρ u = u := Val.vren_eq_self fun p hp =>
    hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (Or.inl (Or.inl hp))⟩)))
  have ht : Val.vren ρ t = t := Val.vren_eq_self fun p hp =>
    hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
      Or.inl (Or.inl (Or.inr hp))⟩)))
  have hQ : Q.vren ρ = Q :=
    Proc.vren_eq_self
      (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
        Or.inl (Or.inr hp)⟩))))
      fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
        Or.inr hp⟩)))
  have hsys : csVren ρ (Γ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t])
      = Γ ++ [Item.ded z', Item.eq (fun _ => Term.var z') u, Item.pub w' t] := by
    rw [csVren_append, hΓ]
    simp only [csVren, List.map_cons, List.map_nil, Item.vren, Val.vren_const,
      Term.vren_var, hρz, hρw, hu, ht]
  simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, hQ, hPeM, hPaM]
  exact congrArg (SymbConfig.mk _) hsys

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **The variables (recv) chooses are immaterial**: two (recv) steps from the same configuration
on the same input process reach configurations that differ by a renaming. The two choices need not
be disjoint: the renaming is built by routing through a third choice that avoids both. -/
theorem exists_vren_recv {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ} {x : α υ} {P : Proc S α ι}
    {y y₂ : α υ} {z z₂ : α τ}
    (hwf : (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF)
    (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ)
    (hyb : (⟨υ, y⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩)
    (hy₂ : (⟨υ, y₂⟩ : Sigma α) ∉ csBound Γ)
    (hy₂b : (⟨υ, y₂⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hz₂ : (⟨τ, z₂⟩ : Sigma α) ∉ csBound Γ)
    (hz₂b : (⟨τ, z₂⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .input u x P ::ₘ Pe, Pa⟩)
    (hy₂z₂ : (⟨υ, y₂⟩ : Sigma α) ≠ ⟨τ, z₂⟩) :
    ∃ r : VRen α,
      (⟨⟨N, P.substVar x (fun _ => .var y₂) ::ₘ Pe, Pa⟩,
          Γ ++ [.ded y₂, .ded z₂, .eq (fun _ => .var z₂) u]⟩ : SymbConfig S α ι)
        = (⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Pe, Pa⟩,
          Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩ : SymbConfig S α ι).vren r := by
  classical
  obtain ⟨y₃, hy₃B, hy₃K, hy₃F⟩ := exists_fresh_config (α := α) υ Γ
    ⟨N, .input u x P ::ₘ Pe, Pa⟩ {⟨υ, y⟩, ⟨τ, z⟩, ⟨υ, y₂⟩, ⟨τ, z₂⟩}
  obtain ⟨z₃, hz₃B, hz₃K, hz₃F⟩ := exists_fresh_config (α := α) τ Γ
    ⟨N, .input u x P ::ₘ Pe, Pa⟩ {⟨υ, y⟩, ⟨τ, z⟩, ⟨υ, y₂⟩, ⟨τ, z₂⟩, ⟨υ, y₃⟩}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy₃F hz₃F
  obtain ⟨-, hy₃z, -, hy₃z₂⟩ := hy₃F
  obtain ⟨-, -, -, -, hz₃y₃⟩ := hz₃F
  have h1 := recv_vren_eq hwf hy hyb hz hzb hy₃B hy₃K hz₃B hz₃K hyz hy₃z hz₃y₃
  have h2 := recv_vren_eq hwf hy₂ hy₂b hz₂ hz₂b hy₃B hy₃K hz₃B hz₃K hy₂z₂ hy₃z₂ hz₃y₃
  refine ⟨((VRen.swapVar y y₃).comp (VRen.swapVar z z₃)).comp
    (VRen.symm ((VRen.swapVar y₂ y₃).comp (VRen.swapVar z₂ z₃))), ?_⟩
  rw [SymbConfig.vren_comp, h1, ← h2, SymbConfig.vren_symm_vren]

/-- **The same for (send)**, whose choices are a variable for the channel and a parameter for the
message. -/
theorem exists_vren_send {N : ι → Finset S.Op} {Pe Pa : Multiset (Proc S α ι)}
    {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ} {t : Val S α ι υ} {Q : Proc S α ι}
    {z z₂ : α τ} {w w₂ : α υ}
    (hwf : (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hzb : (⟨τ, z⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hw : (⟨υ, w⟩ : Sigma α) ∉ csBound Γ)
    (hwb : (⟨υ, w⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩)
    (hz₂ : (⟨τ, z₂⟩ : Sigma α) ∉ csBound Γ)
    (hz₂b : (⟨τ, z₂⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hw₂ : (⟨υ, w₂⟩ : Sigma α) ∉ csBound Γ)
    (hw₂b : (⟨υ, w₂⟩ : Sigma α) ∉ PreConfig.boundVars ⟨N, .output u t Q ::ₘ Pe, Pa⟩)
    (hz₂w₂ : (⟨τ, z₂⟩ : Sigma α) ≠ ⟨υ, w₂⟩) :
    ∃ r : VRen α,
      (⟨⟨N, Q ::ₘ Pe, Pa⟩,
          Γ ++ [.ded z₂, .eq (fun _ => .var z₂) u, .pub w₂ t]⟩ : SymbConfig S α ι)
        = (⟨⟨N, Q ::ₘ Pe, Pa⟩,
          Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩ : SymbConfig S α ι).vren r := by
  classical
  obtain ⟨z₃, hz₃B, hz₃K, hz₃F⟩ := exists_fresh_config (α := α) τ Γ
    ⟨N, .output u t Q ::ₘ Pe, Pa⟩ {⟨τ, z⟩, ⟨υ, w⟩, ⟨τ, z₂⟩, ⟨υ, w₂⟩}
  obtain ⟨w₃, hw₃B, hw₃K, hw₃F⟩ := exists_fresh_config (α := α) υ Γ
    ⟨N, .output u t Q ::ₘ Pe, Pa⟩ {⟨τ, z⟩, ⟨υ, w⟩, ⟨τ, z₂⟩, ⟨υ, w₂⟩, ⟨τ, z₃⟩}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz₃F hw₃F
  obtain ⟨-, hz₃w, -, hz₃w₂⟩ := hz₃F
  obtain ⟨-, -, -, -, hw₃z₃⟩ := hw₃F
  have h1 := send_vren_eq hwf hz hzb hw hwb hz₃B hz₃K hw₃B hw₃K hzw hz₃w hw₃z₃
  have h2 := send_vren_eq hwf hz₂ hz₂b hw₂ hw₂b hz₃B hz₃K hw₃B hw₃K hz₂w₂ hz₃w₂ hw₃z₃
  refine ⟨((VRen.swapVar z z₃).comp (VRen.swapVar w w₃)).comp
    (VRen.symm ((VRen.swapVar z₂ z₃).comp (VRen.swapVar w₂ w₃))), ?_⟩
  rw [SymbConfig.vren_comp, h1, ← h2, SymbConfig.vren_symm_vren]

end Choices

/-! ## Refreshing a run -/

section Refresh

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]

/-- **Refreshing a run.** By `lem:renom_sem_symb` a run may be renamed so that the variables it
introduces all lie outside a finite set fixed in advance; the run keeps its length, and its final
configuration is the original one renamed. -/
theorem exists_fresh_steps (F : Finset (Sigma α)) :
    ∀ {n : Nat} {J J'' : SymbConfig S α ι}, J.WF → SymbSteps n J J'' →
      ∃ (r : VRen α) (J₂ : SymbConfig S α ι),
        SymbSteps n J J₂ ∧ J₂ = J''.vren r ∧ AvoidsNew (↑F) J J₂ := by
  intro n
  induction n with
  | zero =>
    intro J J'' _ h
    refine ⟨VRen.id, J, rfl, ?_, fun p hp hp' => absurd hp hp'⟩
    rw [← h, SymbConfig.vren_id]
  | succ n ih =>
    rintro J J'' hwf ⟨J₁, hstep, hrest⟩
    have easy : ∀ {K : SymbConfig S α ι}, SymbTransition J K → csBound K.sys ⊆ csBound J.sys →
        SymbSteps n K J'' →
        ∃ (r : VRen α) (J₂ : SymbConfig S α ι),
          SymbSteps (n + 1) J J₂ ∧ J₂ = J''.vren r ∧ AvoidsNew (↑F) J J₂ := by
      intro K hstepK hsub hrestK
      obtain ⟨r, J₂, hsteps, heq, havoid⟩ := ih (hstepK.wf hwf) hrestK
      exact ⟨r, J₂, ⟨K, hstepK, hsteps⟩, heq,
        fun p hp hp' => havoid p hp fun hc => hp' (hsub hc)⟩
    cases hstep with
    | @nil N Pe Pa Γ => exact easy .nil subset_rfl hrest
    | @par N Pe Pa P Q Γ => exact easy .par subset_rfl hrest
    | @repl N Pe Pa P Γ => exact easy .repl subset_rfl hrest
    | @comm N Pe Pa τ υ u v x t P Q Γ => exact easy .comm (by simp) hrest
    | @test_true N Pe Pa τ u v P Q Γ => exact easy .test_true (by simp) hrest
    | @test_false N Pe Pa τ u v P Q Γ => exact easy .test_false (by simp) hrest
    | @new N Pe Pa τ x P Γ n' hn hτ hfresh => exact easy (.new hn hτ hfresh) subset_rfl hrest
    | @wait N Pe Pa P Γ => exact easy .wait subset_rfl hrest
    | @next N Pe Pa Γ hPa => exact easy (.next hPa) subset_rfl hrest
    | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
      classical
      obtain ⟨y', hy'B, hy'K, hy'F⟩ := exists_fresh_config (α := α) υ Γ
        ⟨N, .input u x P ::ₘ Pe, Pa⟩ (insert ⟨υ, y⟩ (insert ⟨τ, z⟩ F))
      obtain ⟨z', hz'B, hz'K, hz'F⟩ := exists_fresh_config (α := α) τ Γ
        ⟨N, .input u x P ::ₘ Pe, Pa⟩ (insert ⟨υ, y⟩ (insert ⟨τ, z⟩ (insert ⟨υ, y'⟩ F)))
      simp only [Finset.mem_insert, not_or] at hy'F hz'F
      obtain ⟨hy'y, hy'z, hy'F⟩ := hy'F
      obtain ⟨hz'y, hz'z, hz'y', hz'F⟩ := hz'F
      -- the renaming that exchanges the two chosen variables with the two fresh ones
      set ρ : VRen α := (VRen.swapVar y y').comp (VRen.swapVar z z') with hρdef
      have hρy : ρ υ y = y' := by
        rw [hρdef, VRen.comp_apply, VRen.swapVar_left,
          VRen.swapVar_of_ne z z' y' (fun hc => hy'z hc) fun hc => hz'y' hc.symm]
      have hρz : ρ τ z = z' := by
        rw [hρdef, VRen.comp_apply,
          VRen.swapVar_of_ne y y' z (fun hc => hyz hc.symm) fun hc => hy'z hc.symm,
          VRen.swapVar_left]
      have hρfix : ∀ (σ : S.Srt) (w : α σ), (⟨σ, w⟩ : Sigma α) ≠ ⟨υ, y⟩ →
          (⟨σ, w⟩ : Sigma α) ≠ ⟨υ, y'⟩ → (⟨σ, w⟩ : Sigma α) ≠ ⟨τ, z⟩ →
          (⟨σ, w⟩ : Sigma α) ≠ ⟨τ, z'⟩ → ρ σ w = w := by
        intro σ w h1 h2 h3 h4
        rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne y y' w h1 h2,
          VRen.swapVar_of_ne z z' w h3 h4]
      -- the four variables are not mentioned by the configuration
      have hJ : (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF := hwf
      have hmy : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨υ, y⟩ := SymbConfig.not_mentions hJ hy hyb
      have hmz : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨τ, z⟩ := SymbConfig.not_mentions hJ hz hzb
      have hmy' : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨υ, y'⟩ := SymbConfig.not_mentions hJ hy'B hy'K
      have hmz' : ¬ SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨τ, z'⟩ := SymbConfig.not_mentions hJ hz'B hz'K
      have hfix : ∀ p : Sigma α,
          SymbConfig.Mentions (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι) p →
          ρ p.1 p.2 = p.2 := by
        rintro ⟨σ, w⟩ hm
        exact hρfix σ w (fun hc => hmy (hc ▸ hm)) (fun hc => hmy' (hc ▸ hm))
          (fun hc => hmz (hc ▸ hm)) fun hc => hmz' (hc ▸ hm)
      -- hence the renaming leaves everything the step does not introduce alone
      have hΓ : csVren ρ Γ = Γ :=
        csVren_eq_self (fun it hit p hp => hfix p (Or.inr (Or.inl ⟨it, hit, hp⟩)))
          fun it hit p hp => hfix p (Or.inl (List.mem_map.mpr ⟨it, hit, hp⟩))
      have hin : ∀ Q ∈ (Proc.input u x P ::ₘ Pe), Q.vren ρ = Q := by
        intro Q hQ
        exact Proc.vren_eq_self
          (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨Q, hQ, Or.inl hp⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨Q, hQ, Or.inr hp⟩)))
      have hPa : ∀ Q ∈ Pa, Q.vren ρ = Q := fun Q hQ =>
        Proc.vren_eq_self (fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨Q, hQ, Or.inl hp⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨Q, hQ, Or.inr hp⟩)))
      have hPeM : Pe.map (Proc.vren ρ) = Pe := by
        rw [Multiset.map_congr rfl fun Q hQ => hin Q (Multiset.mem_cons_of_mem hQ)]
        exact Multiset.map_id Pe
      have hPaM : Pa.map (Proc.vren ρ) = Pa := by
        rw [Multiset.map_congr rfl hPa]
        exact Multiset.map_id Pa
      have hu : Val.vren ρ u = u := Val.vren_eq_self fun p hp =>
        hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _, Or.inl (Or.inl hp)⟩)))
      have hx : ρ _ x = x :=
        hfix ⟨_, x⟩ (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
          Or.inr (Set.mem_insert _ _)⟩)))
      have hP : P.vren ρ = P :=
        Proc.vren_eq_self
          (fun p hp => by
            by_cases hpx : p = ⟨_, x⟩
            · rw [hpx]
              exact hx
            · exact hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
                Or.inl (Or.inr ⟨hp, hpx⟩)⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
            Or.inr (Set.mem_insert_of_mem _ hp)⟩)))
      -- the step the refreshed run makes
      have hstep' : SymbTransition (⟨⟨N, .input u x P ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨⟨N, P.substVar x (fun _ => .var y') ::ₘ Pe, Pa⟩,
            Γ ++ [.ded y', .ded z', .eq (fun _ => .var z') u]⟩ :=
        SymbTransition.recv hy'B hz'B (fun hc => hz'y' (by simpa using hc.symm)) hy'K hz'K
      have hsys : csVren ρ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u])
          = Γ ++ [Item.ded y', Item.ded z', Item.eq (fun _ => Term.var z') u] := by
        rw [csVren_append, hΓ]
        simp only [csVren, List.map_cons, List.map_nil, Item.vren, Val.vren_const,
          Term.vren_var, hρy, hρz, hu]
      have hJ₁ : (⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Pe, Pa⟩,
            Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩ : SymbConfig S α ι).vren ρ
          = ⟨⟨N, P.substVar x (fun _ => .var y') ::ₘ Pe, Pa⟩,
            Γ ++ [.ded y', .ded z', .eq (fun _ => .var z') u]⟩ := by
        simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons,
          Proc.vren_substVar, hP, hx, hPeM, hPaM, Val.vren_const, Term.vren_var, hρy]
        exact congrArg (SymbConfig.mk _) hsys
      obtain ⟨r₂, J₂, hsteps₂, heq₂, havoid₂⟩ := ih (hstep'.wf hwf) (hJ₁ ▸ hrest.vren ρ)
      refine ⟨ρ.comp r₂, J₂, ⟨_, hstep', hsteps₂⟩, by rw [SymbConfig.vren_comp]; exact heq₂, ?_⟩
      intro p hp hp'
      by_cases hmem : p ∈ csBound (Γ ++ [Item.ded y', Item.ded z',
        Item.eq (fun _ => Term.var z') u] : CSystem S α ι)
      · simp only [csBound_append, Set.mem_union] at hmem
        rcases hmem with hc | hc
        · exact absurd hc hp'
        · simp only [csBound, List.map_cons, List.map_nil, Item.bound, List.mem_cons,
            List.not_mem_nil, or_false, Set.mem_ofPred_eq, Option.some.injEq] at hc
          rcases hc with rfl | rfl | hc
          · exact fun hpF => hy'F (by simpa using hpF)
          · exact fun hpF => hz'F (by simpa using hpF)
          · exact absurd hc (by simp)
      · exact havoid₂ p hp hmem
    | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
      classical
      obtain ⟨z', hz'B, hz'K, hz'F⟩ := exists_fresh_config (α := α) τ Γ
        ⟨N, .output u t Q ::ₘ Pe, Pa⟩ (insert ⟨τ, z⟩ (insert ⟨υ, w⟩ F))
      obtain ⟨w', hw'B, hw'K, hw'F⟩ := exists_fresh_config (α := α) υ Γ
        ⟨N, .output u t Q ::ₘ Pe, Pa⟩ (insert ⟨τ, z⟩ (insert ⟨υ, w⟩ (insert ⟨τ, z'⟩ F)))
      simp only [Finset.mem_insert, not_or] at hz'F hw'F
      obtain ⟨hz'z, hz'w, hz'F⟩ := hz'F
      obtain ⟨hw'z, hw'w, hw'z', hw'F⟩ := hw'F
      set ρ : VRen α := (VRen.swapVar z z').comp (VRen.swapVar w w') with hρdef
      have hρz : ρ τ z = z' := by
        rw [hρdef, VRen.comp_apply, VRen.swapVar_left,
          VRen.swapVar_of_ne w w' z' (fun hc => hz'w hc) fun hc => hw'z' hc.symm]
      have hρw : ρ υ w = w' := by
        rw [hρdef, VRen.comp_apply,
          VRen.swapVar_of_ne z z' w (fun hc => hzw hc.symm) fun hc => hz'w hc.symm,
          VRen.swapVar_left]
      have hρfix : ∀ (σ : S.Srt) (v : α σ), (⟨σ, v⟩ : Sigma α) ≠ ⟨τ, z⟩ →
          (⟨σ, v⟩ : Sigma α) ≠ ⟨τ, z'⟩ → (⟨σ, v⟩ : Sigma α) ≠ ⟨υ, w⟩ →
          (⟨σ, v⟩ : Sigma α) ≠ ⟨υ, w'⟩ → ρ σ v = v := by
        intro σ v h1 h2 h3 h4
        rw [hρdef, VRen.comp_apply, VRen.swapVar_of_ne z z' v h1 h2,
          VRen.swapVar_of_ne w w' v h3 h4]
      have hJ : (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι).WF := hwf
      have hmz : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨τ, z⟩ := SymbConfig.not_mentions hJ hz hzb
      have hmw : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨υ, w⟩ := SymbConfig.not_mentions hJ hw hwb
      have hmz' : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨τ, z'⟩ := SymbConfig.not_mentions hJ hz'B hz'K
      have hmw' : ¬ SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨υ, w'⟩ := SymbConfig.not_mentions hJ hw'B hw'K
      have hfix : ∀ p : Sigma α,
          SymbConfig.Mentions (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι) p →
          ρ p.1 p.2 = p.2 := by
        rintro ⟨σ, v⟩ hm
        exact hρfix σ v (fun hc => hmz (hc ▸ hm)) (fun hc => hmz' (hc ▸ hm))
          (fun hc => hmw (hc ▸ hm)) fun hc => hmw' (hc ▸ hm)
      have hΓ : csVren ρ Γ = Γ :=
        csVren_eq_self (fun it hit p hp => hfix p (Or.inr (Or.inl ⟨it, hit, hp⟩)))
          fun it hit p hp => hfix p (Or.inl (List.mem_map.mpr ⟨it, hit, hp⟩))
      have hout : ∀ R ∈ (Proc.output u t Q ::ₘ Pe), R.vren ρ = R := by
        intro R hR
        exact Proc.vren_eq_self
          (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨R, hR, Or.inl hp⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨R, hR, Or.inr hp⟩)))
      have hPaR : ∀ R ∈ Pa, R.vren ρ = R := fun R hR =>
        Proc.vren_eq_self (fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨R, hR, Or.inl hp⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inr ⟨R, hR, Or.inr hp⟩)))
      have hPeM : Pe.map (Proc.vren ρ) = Pe := by
        rw [Multiset.map_congr rfl fun R hR => hout R (Multiset.mem_cons_of_mem hR)]
        exact Multiset.map_id Pe
      have hPaM : Pa.map (Proc.vren ρ) = Pa := by
        rw [Multiset.map_congr rfl hPaR]
        exact Multiset.map_id Pa
      have hu : Val.vren ρ u = u := Val.vren_eq_self fun p hp =>
        hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
          Or.inl (Or.inl (Or.inl hp))⟩)))
      have ht : Val.vren ρ t = t := Val.vren_eq_self fun p hp =>
        hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
          Or.inl (Or.inl (Or.inr hp))⟩)))
      have hQ : Q.vren ρ = Q :=
        Proc.vren_eq_self
          (fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
            Or.inl (Or.inr hp)⟩))))
          fun p hp => hfix p (Or.inr (Or.inr (Or.inl ⟨_, Multiset.mem_cons_self _ _,
            Or.inr hp⟩)))
      have hstep' : SymbTransition (⟨⟨N, .output u t Q ::ₘ Pe, Pa⟩, Γ⟩ : SymbConfig S α ι)
          ⟨⟨N, Q ::ₘ Pe, Pa⟩,
            Γ ++ [.ded z', .eq (fun _ => .var z') u, .pub w' t]⟩ :=
        SymbTransition.send hz'B hw'B (fun hc => hw'z' (by simpa using hc.symm)) hz'K hw'K
      have hsys : csVren ρ (Γ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t])
          = Γ ++ [Item.ded z', Item.eq (fun _ => Term.var z') u, Item.pub w' t] := by
        rw [csVren_append, hΓ]
        simp only [csVren, List.map_cons, List.map_nil, Item.vren, Val.vren_const,
          Term.vren_var, hρz, hρw, hu, ht]
      have hJ₁ : (⟨⟨N, Q ::ₘ Pe, Pa⟩,
            Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩ : SymbConfig S α ι).vren ρ
          = ⟨⟨N, Q ::ₘ Pe, Pa⟩,
            Γ ++ [.ded z', .eq (fun _ => .var z') u, .pub w' t]⟩ := by
        simp only [SymbConfig.vren_mk, PreConfig.vren_mk, Multiset.map_cons, hQ, hPeM, hPaM]
        exact congrArg (SymbConfig.mk _) hsys
      obtain ⟨r₂, J₂, hsteps₂, heq₂, havoid₂⟩ := ih (hstep'.wf hwf) (hJ₁ ▸ hrest.vren ρ)
      refine ⟨ρ.comp r₂, J₂, ⟨_, hstep', hsteps₂⟩, by rw [SymbConfig.vren_comp]; exact heq₂, ?_⟩
      intro p hp hp'
      by_cases hmem : p ∈ csBound (Γ ++ [Item.ded z', Item.eq (fun _ => Term.var z') u,
        Item.pub w' t] : CSystem S α ι)
      · simp only [csBound_append, Set.mem_union] at hmem
        rcases hmem with hc | hc
        · exact absurd hc hp'
        · simp only [csBound, List.map_cons, List.map_nil, Item.bound, List.mem_cons,
            List.not_mem_nil, or_false, Set.mem_ofPred_eq, Option.some.injEq] at hc
          rcases hc with rfl | hc | rfl
          · exact fun hpF => hz'F (by simpa using hpF)
          · exact absurd hc (by simp)
          · exact fun hpF => hw'F (by simpa using hpF)
      · exact havoid₂ p hp hmem

end Refresh

/-! ## Positivity along a run -/

section Positive

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- A step keeps a configuration positive. -/
theorem SymbTransition.positive {J J' : SymbConfig S α ι} (h : SymbTransition J J')
    (hpos : J.Positive) : J'.Positive := by
  have hrun := hpos.running
  have hwait := hpos.waiting
  cases h with
  | @nil N Pe Pa Γ =>
    exact ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), hwait⟩
  | @par N Pe Pa P Q Γ =>
    have hPQ : (Proc.par P Q).Positive := hrun (Proc.par P Q) (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P Γ =>
    have hP : (Proc.repl P).Positive := hrun (Proc.repl P) (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hP : (Proc.input u x P).Positive := hrun _ (Multiset.mem_cons_self _ _)
    have hQ : (Proc.output v t Q).Positive :=
      hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.positive_substVar x t P).mpr hP
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hQ
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q Γ =>
    have hPQ : (Proc.ite u v P Q).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q Γ =>
    have hPQ : (Proc.ite u v P Q).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rw [hPQ.2]
      exact trivial
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    have hP : (Proc.new x P).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.positive_substVar x _ P).mpr hP
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P Γ =>
    have hP : (Proc.wait P).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · exact hwait R hR
  | @next N Pe Pa Γ hPa => exact ⟨hwait, fun R hR => absurd hR (by simp)⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hP : (Proc.input u x P).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact (Proc.positive_substVar x _ P).mpr hP
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hQ : (Proc.output u t Q).Positive := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hQ
    · exact hrun R (Multiset.mem_cons_of_mem hR)

end Positive

/-! ## What the rewriting does to the systems a run appends -/

section Flip

variable {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}

theorem csFlip_recv (Γ : CSystem S α ι) {τ υ : S.Srt} (y : α υ) (z : α τ)
    (u : Val S α ι τ) :
    csFlip p (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u])
      = csFlip p Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u] := by
  have h3 : Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => Term.var z) u]
      = ((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++ [Item.eq (fun _ => Term.var z) u] := by simp
  rw [h3, csFlip_append, csFlip_append, csFlip_append, flipItem_ded, flipItem_ded,
    flipItem_eq]
  simp

theorem csFlip_send (Γ : CSystem S α ι) {τ υ : S.Srt} (z : α τ) (w : α υ)
    (u : Val S α ι τ) (t : Val S α ι υ) :
    csFlip p (Γ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t])
      = csFlip p Γ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t] := by
  have h3 : Γ ++ [Item.ded z, Item.eq (fun _ => Term.var z) u, Item.pub w t]
      = ((Γ ++ [Item.ded z]) ++ [Item.eq (fun _ => Term.var z) u]) ++ [Item.pub w t] := by simp
  rw [h3, csFlip_append, csFlip_append, csFlip_append, flipItem_ded, flipItem_eq,
    flipItem_pub]
  simp

end Flip

/-! ## The replay -/

section TheReplay

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

theorem SymbTransitionsPos.boundVars_subset {J J' : SymbConfig S α ι}
    (h : SymbTransitionsPos J J') : J'.config.boundVars ⊆ J.config.boundVars := by
  induction h with
  | refl => exact subset_rfl
  | tail _ hstep ih => exact hstep.toSymbTransition.boundVars_subset.trans ih

/-- The invariant of the replay: the two runs keep the same names, the same processes up to
junk — the `0`s the original's (test-2) steps leave, the tests the replay keeps pending and the
branches it starts — the same waiting processes, and systems related by the rewriting. -/
structure Replays (p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop)
    (J K : SymbConfig S α ι) : Prop where
  /-- The names are the same. -/
  names : K.config.names = J.config.names
  /-- The running processes agree up to junk. -/
  running : RunSim J.config.running K.config.running
  /-- The waiting processes agree. -/
  waiting : K.config.waiting = J.config.waiting
  /-- The system is the original one rewritten. -/
  sys : K.sys = csFlip p J.sys

/-- **The replay.** Along a run whose fresh variables avoid `F`, a configuration that replays
it — keeping the tests that (test-2) consumed — can follow it without (test-2), each (test-2)
step becoming either nothing or (test-1) on the same test, as the choice `p` decides. -/
theorem replay {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    (F : Finset (Sigma α)) :
    ∀ {n : Nat} {J J'' K : SymbConfig S α ι}, SymbSteps n J J'' → J.Positive →
      J.config.boundVars ⊆ (↑F : Set (Sigma α)) → K.config.boundVars ⊆ (↑F : Set (Sigma α)) →
      AvoidsNew (↑F) J J'' → Replays p J K →
      ∃ K', SymbTransitionsPos K K' ∧ Replays p J'' K' := by
  intro n
  induction n with
  | zero =>
    intro J J'' K h _ _ _ _ hR
    exact ⟨K, .refl, h ▸ hR⟩
  | succ n ih =>
    rintro J J'' K ⟨J₁, hstep, hrest⟩ hpos hJF hKF havoid hR
    have cont : ∀ K₁ : SymbConfig S α ι, SymbTransitionsPos K K₁ → Replays p J₁ K₁ →
        ∃ K', SymbTransitionsPos K K' ∧ Replays p J'' K' := by
      intro K₁ hK₁ hR₁
      obtain ⟨K', hsteps, hR'⟩ := ih hrest (hstep.positive hpos)
        (hstep.boundVars_subset.trans hJF) (hK₁.boundVars_subset.trans hKF)
        (havoid.mono hstep.csBound_subset) hR₁
      exact ⟨K', hK₁.trans hsteps, hR'⟩
    have hnew : ∀ q : Sigma α, q ∈ csBound J₁.sys → q ∉ csBound J.sys →
        q ∉ (↑F : Set (Sigma α)) := fun q hq hq' => havoid q (hrest.csBound_subset hq) hq'
    obtain ⟨⟨KN, Ke, Ka⟩, KΓ⟩ := K
    obtain ⟨hnames, hrun, hwait, hsys⟩ := hR
    simp only at hnames hrun hwait hsys
    subst hnames
    subst hwait
    subst hsys
    have hposrun := hpos.running
    cases hstep with
    | @nil N Pe Pa Γ =>
      rcases hrun.nil_inv with hsim | ⟨Krest, rfl, hsim⟩
      · exact cont _ .refl ⟨rfl, hsim, rfl, rfl⟩
      · exact cont ⟨⟨N, Krest, Pa⟩, csFlip p Γ⟩ (.single .nil) ⟨rfl, hsim, rfl, rfl⟩
    | @par N Pe Pa P Q Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      exact cont ⟨⟨N, P ::ₘ Q ::ₘ Krest, Pa⟩, csFlip p Γ⟩ (.single .par)
        ⟨rfl, (hsim.cons Q).cons P, rfl, rfl⟩
    | @repl N Pe Pa P Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      exact cont ⟨⟨N, P ::ₘ P.repl ::ₘ Krest, Pa⟩, csFlip p Γ⟩ (.single .repl)
        ⟨rfl, (hsim.cons P.repl).cons P, rfl, rfl⟩
    | @comm N Pe Pa τ υ u v x t P Q Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      obtain ⟨Krest', rfl, hsim'⟩ := hsim.cons_inv (by simp)
      refine cont ⟨⟨N, P.substVar x t ::ₘ Q ::ₘ Krest', Pa⟩, csFlip p Γ ++ [Item.eq u v]⟩
        (.single .comm) ⟨rfl, (hsim'.cons Q).cons (P.substVar x t), rfl, ?_⟩
      rw [csFlip_append, flipItem_eq]
    | @test_true N Pe Pa τ u v P Q Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      refine cont ⟨⟨N, P ::ₘ Krest, Pa⟩, csFlip p Γ ++ [Item.eq u v]⟩ (.single .test_true)
        ⟨rfl, hsim.cons P, rfl, ?_⟩
      rw [csFlip_append, flipItem_eq]
    | @test_false N Pe Pa τ u v P Q Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      have hQ : Q = Proc.nil := (hposrun (Proc.ite u v P Q) (Multiset.mem_cons_self _ _)).2
      subst hQ
      by_cases hpuv : p Γ τ u v
      · refine cont ⟨⟨N, P ::ₘ Krest, Pa⟩, csFlip p Γ ++ [Item.eq u v]⟩ (.single .test_true)
          ⟨rfl, hsim.junk_left.junk_right P, rfl, ?_⟩
        rw [csFlip_append, flipItem_neq_pos hpuv]
      · refine cont ⟨⟨N, Proc.ite u v P .nil ::ₘ Krest, Pa⟩, csFlip p Γ⟩ .refl
          ⟨rfl, hsim.junk_left.junk_right _, rfl, ?_⟩
        rw [csFlip_append, flipItem_neq_neg hpuv]
        simp
    | @new N Pe Pa τ x P Γ n' hn hτ hfresh =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      exact cont ⟨⟨fun i => insert n' (N i),
          P.substVar x (fun _ => nameTerm hn hτ) ::ₘ Krest, Pa⟩, csFlip p Γ⟩
        (.single (.new hn hτ hfresh)) ⟨rfl, hsim.cons _, rfl, rfl⟩
    | @wait N Pe Pa P Γ =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      exact cont ⟨⟨N, Krest, P ::ₘ Pa⟩, csFlip p Γ⟩ (.single .wait) ⟨rfl, hsim, rfl, rfl⟩
    | @next N Pe Pa Γ hPa =>
      exact cont ⟨⟨N, Pa, 0⟩, csFlip p Γ⟩ (.single (.next hPa)) ⟨rfl, .refl Pa, rfl, rfl⟩
    | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      have hyF : (⟨υ, y⟩ : Sigma α) ∉ (↑F : Set (Sigma α)) :=
        hnew _ (List.mem_map.mpr ⟨Item.ded y, by simp, rfl⟩) hy
      have hzF : (⟨τ, z⟩ : Sigma α) ∉ (↑F : Set (Sigma α)) :=
        hnew _ (List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩) hz
      refine cont ⟨⟨N, P.substVar x (fun _ => .var y) ::ₘ Krest, Pa⟩,
          csFlip p Γ ++ [.ded y, .ded z, .eq (fun _ => .var z) u]⟩
        (.single (.recv (by rwa [csBound_csFlip]) (by rwa [csBound_csFlip]) hyz
          (fun hc => hyF (hKF hc)) fun hc => hzF (hKF hc)))
        ⟨rfl, hsim.cons _, rfl, ?_⟩
      rw [csFlip_recv]
    | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
      obtain ⟨Krest, rfl, hsim⟩ := hrun.cons_inv (by simp)
      have hzF : (⟨τ, z⟩ : Sigma α) ∉ (↑F : Set (Sigma α)) :=
        hnew _ (List.mem_map.mpr ⟨Item.ded z, by simp, rfl⟩) hz
      have hwF : (⟨υ, w⟩ : Sigma α) ∉ (↑F : Set (Sigma α)) :=
        hnew _ (List.mem_map.mpr ⟨Item.pub w t, by simp, rfl⟩) hw
      refine cont ⟨⟨N, Q ::ₘ Krest, Pa⟩,
          csFlip p Γ ++ [.ded z, .eq (fun _ => .var z) u, .pub w t]⟩
        (.single (.send (by rwa [csBound_csFlip]) (by rwa [csBound_csFlip]) hzw
          (fun hc => hzF (hKF hc)) fun hc => hwF (hKF hc)))
        ⟨rfl, hsim.cons Q, rfl, ?_⟩
      rw [csFlip_send]

end TheReplay

/-! ## The statement (*) -/

section Star

/-- A system with no disequality is unchanged by the rewriting. -/
theorem csFlipFrom_eq_self
    {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop} :
    ∀ {Γ : CSystem S α ι}, (∀ it ∈ Γ, ∀ (τ : S.Srt) (u v : Val S α ι τ), it ≠ Item.neq u v) →
      ∀ pre : CSystem S α ι, csFlipFrom p pre Γ = Γ
  | [], _, _ => rfl
  | it :: rest, h, pre => by
    have hit : flipItem (p pre) it = [it] := by
      cases it with
      | pub w t => rfl
      | ded x => rfl
      | eq u v => rfl
      | neq u v => exact absurd rfl (h _ (List.mem_cons_self ..) _ u v)
    rw [csFlipFrom, hit, csFlipFrom_eq_self (fun it' hit' => h it' (List.mem_cons_of_mem _ hit'))]
    rfl

theorem csFlip_eq_self {p : CSystem S α ι → ∀ τ : S.Srt, Val S α ι τ → Val S α ι τ → Prop}
    {Γ : CSystem S α ι}
    (h : ∀ it ∈ Γ, ∀ (τ : S.Srt) (u v : Val S α ι τ), it ≠ Item.neq u v) :
    csFlip p Γ = Γ := csFlipFrom_eq_self h []

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
variable {E : Rules S α}

/-- **The statement (*) of `th:dec_sem_symb`(2)**: a positive symbolic configuration whose system
has no disequality and which diverges, diverges by a reduction that does not use (test-2). -/
theorem symbDivergesStarPos_of_symbDivergesStar {J : SymbConfig S α Bool} (hwf : J.WF)
    (hpos : J.Positive)
    (hnoneq : PositiveSys J.sys) (h : SymbDivergesStar E J) : SymbDivergesStarPos E J := by
  classical
  obtain ⟨J'', hsteps, hdiv⟩ := h
  obtain ⟨n, hn⟩ := exists_symbSteps hsteps
  obtain ⟨r, J₂, hn₂, rfl, havoid⟩ :=
    exists_fresh_steps (J.config.boundVarsMs.toFinset) hwf hn
  have hdiv₂ : SymbDiverges E (J''.vren r) := (symbDiverges_vren r).mpr hdiv
  obtain ⟨p, hp⟩ := exists_csFlip_not_sEquiv (E := E) hdiv₂
  have hJF : J.config.boundVars ⊆ (↑J.config.boundVarsMs.toFinset : Set (Sigma α)) := by
    intro q hq
    simpa using hq
  obtain ⟨K', hK', hR'⟩ := replay (p := p) (J.config.boundVarsMs.toFinset) hn₂ hpos hJF hJF
    havoid ⟨rfl, .refl _, rfl, (csFlip_eq_self hnoneq).symm⟩
  refine ⟨K', hK', ?_⟩
  rw [SymbDiverges, hR'.sys]
  exact hp

/-- The same for a configuration with no constraints yet, which is the shape `𝒥(𝒦)` the
semantics starts from. -/
theorem symbDivergesStarPos_of_symbDivergesStar_nil {J : SymbConfig S α Bool} (hwf : J.WF)
    (hpos : J.Positive) (hnil : J.sys = []) (h : SymbDivergesStar E J) :
    SymbDivergesStarPos E J :=
  symbDivergesStarPos_of_symbDivergesStar hwf hpos
    (fun it hit => absurd (hnil ▸ hit) (by simp)) h

end Star

end Specification
