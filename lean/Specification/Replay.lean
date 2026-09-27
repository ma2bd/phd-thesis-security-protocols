import Specification.Positive
import Specification.SymbRename

/-!
# The statement (*) of Theorem 3.17(2): a divergence without (test-2)

Theorem 3.17(2) rests on the claim

> (*) every positive symbolic configuration that diverges does so by a reduction that does not
> use the rule (test-2),

the point being that the constraint systems such a reduction builds are positive. The thesis'
argument for (*) is wrong (see `Specification/Positive.lean`); the write-up now argues it by
fixing the divergence witness first and then rewriting the run, each (test-2) step becoming
either nothing — the test stays pending — or (test-1) on the same test. This file carries that
argument out.

Three things are needed. The relation `→spos` of the statement, which is Table 3.9 without
(test-2). The *refreshing* of a run (`exists_fresh_steps`): the rewritten run keeps processes
that the original discarded, so its configurations bind more variables than the original's, and
the variables the original run chose need not be available any more; by Lemma 3.16 the run may
be renamed so that it only introduces variables outside any finite set fixed in advance, and
the set to avoid is the set of variables the initial configuration binds — bound variables only
ever disappear along a run (`SymbTransition.boundVars_subset`), so that set covers every process
the rewritten run can be carrying. And the replay itself (`replay`), an induction along the
refreshed run: the two runs keep the same processes up to *junk* — the `0`s the original's
(test-2) steps leave on one side, the tests that stay pending and the branches (test-1) starts
on the other — and the same system up to the rewriting `csFlip p`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Table 3.9 without (test-2) -/

section Pos

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The symbolic semantics `→spos`: the rules of Table 3.9 other than (test-2). -/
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

/-! ## Refreshing a run -/

section Refresh

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]

/-- **Refreshing a run.** By Lemma 3.16 a run may be renamed so that the variables it
introduces all lie outside a finite set fixed in advance; the run keeps its length, and its
final configuration is the original one renamed. -/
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

end Specification
