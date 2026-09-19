import Specification.OpenShape

/-!
# The off-line dictionary attack: Lemma 3.11 and Proposition 3.6

`Specification.OpenShape` proves that a divergence of `P* = C[Q | \pwait. new x. c̄⟨diff[t,x]⟩]`
has to cross a phase change. This file describes what happens *after* that phase change, which is
what makes Lemma 3.11's shape exact.

Since `C[Q]` has no `\pwait`, the only processes a phase change can promote are the copies — one
per replication of `C` — of `new x. c̄⟨diff[t,x]⟩`. The configuration that follows therefore has
no reception, no test and no `\pwait`, and each of its channels is the public constant `c`, which
the attacker can build for itself. `Proc.OnlyEmits` is that condition, and it has three
consequences:

* the only divergence left is (div-static) (`exists_static_of_onlyEmits`): (div-recv) needs a
  reception, (div-comm) a reception and an emission, (div-test) a test, and (div-send)'s channel
  is deducible, so it *is* (div-static) on the same two values;
* the only transitions left are the internal ones and (send) — (recv) needs a reception, and
  (next) needs something waiting;
* hence the attacker of Lemma 3.9 reduces, in this phase, to a chain of receptions followed by a
  test: `InputShape`.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Processes that can only emit -/

section Emits

variable [Kinds S]

/-- A process that can only *emit*, on channels the attacker can build for itself: no reception,
no test, no `\pwait`. -/
def Proc.OnlyEmits : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.OnlyEmits ∧ Q.OnlyEmits
  | .repl P => P.OnlyEmits
  | .input _ _ _ => False
  | .output u _ P => Deducible ∅ u ∧ P.OnlyEmits
  | .ite _ _ _ _ => False
  | .new _ P => P.OnlyEmits
  | .wait _ => False

/-- An extended configuration that can only emit, with nothing waiting: what `ℐ(𝒦(P*))` becomes
right after its phase change. -/
structure ExtConfig.OnlyEmits (I : ExtConfig S α ι) : Prop where
  /-- Every running process can only emit. -/
  running : ∀ P ∈ I.config.running, P.OnlyEmits
  /-- Nothing is waiting, so the phase can no longer change. -/
  waiting : I.config.waiting = 0

/-- The channels of an emitting process are closed, so a substitution leaves them alone. -/
theorem Proc.OnlyEmits.substVar [DecidableEq (Sigma α)] {υ : S.Srt} {x : α υ}
    {t : Val S α ι υ} {P : Proc S α ι} (hP : P.OnlyEmits) : (P.substVar x t).OnlyEmits := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP hP.1, ihQ hP.2⟩
  | repl _ ih => exact ih hP
  | input => exact hP.elim
  | output u _ _ ih =>
    refine ⟨?_, ih hP.2⟩
    rw [Val.substVar_eq_self (hP.1.closed (by simp)) x t]
    exact hP.1
  | ite => exact hP.elim
  | new y _ ih =>
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy]; exact hP
    · rw [Proc.substVar, ite_eq_right hy]; exact ih hP
  | wait => exact hP.elim

section Transitions

variable [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- **Emitting is preserved.** The rules (comm), (test-1), (test-2) and (wait) need a reception,
a test or a `\pwait`, and (next) needs something waiting, so the only rules left are the ones
that keep the processes emitting. -/
theorem Transition.onlyEmits {K K' : PreConfig S α ι} (hK : ∀ P ∈ K.running, P.OnlyEmits)
    (hw : K.waiting = 0) (h : Transition E K K') :
    (∀ P ∈ K'.running, P.OnlyEmits) ∧ K'.waiting = 0 := by
  cases h with
  | nil => exact ⟨fun P hP => hK P (Multiset.mem_cons_of_mem hP), hw⟩
  | par =>
    refine ⟨fun P hP => ?_, hw⟩
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h.1
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact h.2
      · exact hK P (Multiset.mem_cons_of_mem hP)
  | repl =>
    refine ⟨fun P hP => ?_, hw⟩
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact h
      · exact hK P (Multiset.mem_cons_of_mem hP)
  | comm => exact (hK _ (Multiset.mem_cons_self _ _)).elim
  | test_true => exact (hK _ (Multiset.mem_cons_self _ _)).elim
  | test_false => exact (hK _ (Multiset.mem_cons_self _ _)).elim
  | new =>
    refine ⟨fun P hP => ?_, hw⟩
    have h := hK _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact Proc.OnlyEmits.substVar h
    · exact hK P (Multiset.mem_cons_of_mem hP)
  | wait => exact (hK _ (Multiset.mem_cons_self _ _)).elim
  | next hne => exact absurd hw hne

theorem OpenTransition.onlyEmits {I I' : ExtConfig S α ι} (hI : I.OnlyEmits)
    (h : OpenTransition E I I') : I'.OnlyEmits := by
  cases h with
  | step hstep =>
    obtain ⟨h₁, h₂⟩ := hstep.onlyEmits hI.running hI.waiting
    exact ⟨h₁, h₂⟩
  | recv => exact (hI.running _ (Multiset.mem_cons_self _ _)).elim
  | send =>
    refine ⟨fun P hP => ?_, hI.waiting⟩
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact h.2
    · exact hI.running P (Multiset.mem_cons_of_mem hP)

end Transitions

section Diverges

variable {E : Rules S α}

/-- **An emitting configuration diverges only through (div-static).** (div-recv) needs a
reception and the two rules of Table 3.3 a reception or a test; (div-send) is left, and its
channel is deducible, so the two values it exhibits are both deducible. -/
theorem exists_static_of_onlyEmits {I : ExtConfig S α ι} (hI : I.OnlyEmits)
    (h : OpenDiverges E I) :
    ∃ (τ : S.Srt) (u v : Val S α ι τ), Deducible I.knows u ∧ Deducible I.knows v ∧
      Val.Div E u v := by
  cases h with
  | inner hd =>
    cases hd with
    | comm => exact (hI.running _ (Multiset.mem_cons_self _ _)).elim
    | test => exact (hI.running _ (Multiset.mem_cons_self _ _)).elim
  | recv => exact (hI.running _ (Multiset.mem_cons_self _ _)).elim
  | @send N Pe Pa D τ υ u v t P hv hdiv =>
    exact ⟨τ, u, v, (hI.running _ (Multiset.mem_cons_self _ _)).1.mono (Set.empty_subset _),
      hv, hdiv⟩
  | static hu hv hdiv => exact ⟨_, _, _, hu, hv, hdiv⟩

end Diverges

end Emits

/-! ## The attacker after the phase change

`Attacks` of `Specification.OpenSound` is repeated here with the shape `InputShape` in place of
`AttackerShape`, and Lemma 3.9 with it — but only in the two cases that an emitting configuration
leaves open, the rule (send) and the divergence (div-static). The proofs of those two cases are
the ones of `locSound_diverges` and `locSound_step`; the point of repeating them is that the other
cases, which build the other shapes, cannot occur here. -/

section Inputs

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- The shape of the attacker after the phase change: receptions, then a test. This is the
`\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0` of Lemma 3.11, without the `\pwait`. -/
inductive InputShape : Proc S α ι → Prop
  | /-- The test, from the rule (div-static). -/
    test {τ : S.Srt} (u v : Val S α ι τ) : InputShape (.ite u v .nil .nil)
  | /-- A reception prefix, from the rule (send). -/
    inp {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) {P : Proc S α ι} :
      InputShape P → InputShape (.input u y P)

/-- `Attacks` with the shape `InputShape`. -/
def AttacksIn (E : Rules S α) (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (I : ExtConfig S α ι) : Prop :=
  ∃ P : Proc S α Unit, P.freeVars ⊆ (↑Dv : Set (Sigma α)) ∧ (∀ z ∈ P.boundVars, z ∉ Dv) ∧
    P.Public ∧ InputShape P ∧
    DivergesStar E ((⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι).comp I.config)

/-- **Lemma 3.9(1) after the phase change**: the divergence is (div-static), so the attacker is
the test between two terms naming the two deducible values. -/
theorem locSoundIn_diverges {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I : ExtConfig S α ι} (hN : Names σ Dv I.knows) (hOE : I.OnlyEmits)
    (h : OpenDiverges E I) : AttacksIn E σ Dv I := by
  obtain ⟨K, D⟩ := I
  obtain ⟨τ, u, v, hu, hv, hdiv⟩ := exists_static_of_onlyEmits hOE h
  obtain ⟨M, hM, hMvar, rfl⟩ := hN.exists_term hu
  obtain ⟨M', hM', hM'var, rfl⟩ := hN.exists_term hv
  refine ⟨.ite (fun _ => M) (fun _ => M') .nil .nil, ?_, ?_, ?_, .test _ _, ?_⟩
  · intro z hz
    simp only [Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Set.mem_empty_iff_false, or_false] at hz
    rcases hz with h | h
    · exact hMvar (by simpa using h)
    · exact hM'var (by simpa using h)
  · simp [Proc.boundVars]
  · exact ⟨fun _ => hM, fun _ => hM', trivial, trivial⟩
  · refine ⟨_, .refl, ?_⟩
    rw [show (⟨fun _ => ∅, {(Proc.ite (fun _ : Unit => M) (fun _ : Unit => M') Proc.nil
            Proc.nil).dinst σ}, 0⟩ : PreConfig S α ι).comp K
        = ⟨fun i => (∅ : Finset S.Op) ∪ K.names i,
            Proc.ite (dsubst σ M) (dsubst σ M') Proc.nil Proc.nil ::ₘ K.running,
            K.waiting⟩ from by
      cases K
      simp only [PreConfig.comp, Proc.dinst_ite, Proc.dinst_nil, Multiset.singleton_add,
        zero_add]]
    exact .test hdiv

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **Lemma 3.9(2) after the phase change**: the rule (recv) needs a reception and (next)
something waiting, so the attacker either does nothing or gains one reception prefix. -/
theorem locSoundIn_step {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I I' : ExtConfig S α ι} (hN : Names σ Dv I.knows) (hcl : I.config.AllClosed)
    (hOE : I.OnlyEmits) (hstep : OpenTransition E I I') :
    ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv' : Finset (Sigma α)),
      Names σ' Dv' I'.knows ∧ (AttacksIn E σ' Dv' I' → AttacksIn E σ Dv I) := by
  cases hstep with
  | @step K K' D hstep =>
    refine ⟨σ, Dv, hN, ?_⟩
    rintro ⟨P, hfv, hbv, hpub, hshape, hdiv⟩
    rcases hstep.comp_left_or_next (⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι)
        (fun _ => rfl) with hc | ⟨-, hne⟩
    · exact ⟨P, hfv, hbv, hpub, hshape, hdiv.of_transitions (.single hc)⟩
    · exact absurd hOE.waiting hne
  | recv => exact (hOE.running _ (Multiset.mem_cons_self _ _)).elim
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    obtain ⟨Mv, hMv, hMvvar, rfl⟩ := hN.exists_term hv
    obtain ⟨y, hy⟩ := exists_fresh_var Dv υ
    have htcl : t.Closed :=
      Val.closed_of_subset_empty (hcl.1 _ (Multiset.mem_cons_self _ _)).2.1
    have hext : Specification.extend σ y t υ y = t := hN.hist.extend_self hy t
    refine ⟨Specification.extend σ y t, insert ⟨υ, y⟩ Dv, ⟨hN.hist.extend hy htcl, ?_, ?_⟩, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rw [hext]
        exact Set.mem_insert _ _
      · rw [hN.hist.extend_of_mem hz']
        exact Set.mem_insert_of_mem _ (hN.mem z hz')
    · intro k hk
      rcases hk with rfl | hk'
      · exact .known ⟨⟨υ, y⟩, by simp, by rw [hext]⟩
      · refine (hN.deducible k hk').mono fun j hj => ?_
        obtain ⟨z, hz, rfl⟩ := hj
        exact ⟨z, by simpa using Finset.mem_insert_of_mem (by simpa using hz),
          by rw [hN.hist.extend_of_mem (by simpa using hz)]⟩
    · rintro ⟨P', hfv, hbv, hpub, hshape, hdiv⟩
      have hyP' : (⟨υ, y⟩ : Sigma α) ∉ P'.boundVars := fun hc =>
        hbv _ hc (Finset.mem_insert_self _ _)
      refine ⟨.input (fun _ => Mv) y P', ?_, ?_, ⟨fun _ => hMv, hpub⟩, .inp _ _ hshape,
        DivergesStar.of_transitions (.single ?_) hdiv⟩
      · intro z hz
        simp only [Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
          Set.mem_sdiff, Set.mem_singleton_iff] at hz
        rcases hz with h | ⟨h, hne⟩
        · exact hMvvar (by simpa using h)
        · rcases Finset.mem_insert.mp (by simpa using hfv h) with h' | h'
          · exact absurd h' hne
          · exact h'
      · intro z hz
        simp only [Proc.boundVars, Set.mem_insert_iff] at hz
        rcases hz with rfl | hz'
        · exact hy
        · exact fun hc => hbv z hz' (Finset.mem_insert_of_mem hc)
      · rw [show (⟨fun _ => ∅, {(Proc.input (fun _ : Unit => Mv) y P').dinst σ}, 0⟩ :
              PreConfig S α ι).comp ⟨N, Proc.output u t Q ::ₘ Pe, Pa⟩
            = ⟨fun i => (∅ : Finset S.Op) ∪ N i,
                Proc.input (dsubst σ Mv) y (P'.dinst σ) ::ₘ Proc.output u t Q ::ₘ Pe, Pa⟩
              from by
          simp only [PreConfig.comp, Proc.dinst_input, Multiset.singleton_add, zero_add]]
        rw [show (⟨fun _ => ∅, {P'.dinst (Specification.extend σ y t)}, 0⟩ :
              PreConfig S α ι).comp ⟨N, Q ::ₘ Pe, Pa⟩
            = ⟨fun i => (∅ : Finset S.Op) ∪ N i,
                (P'.dinst σ).substVar y t ::ₘ Q ::ₘ Pe, Pa⟩ from by
          simp only [PreConfig.comp, Multiset.singleton_add, zero_add,
            Proc.substVar_dinst σ t hyP']]
        exact .comm huv.symm

/-- **The attacker after the phase change is a chain of receptions followed by a test.** -/
theorem attacksIn_of_openTransitions {I I' : ExtConfig S α ι}
    (hsteps : OpenTransitions E I I') :
    ∀ (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α)), Names σ Dv I.knows →
      I.config.AllClosed → I.OnlyEmits → OpenDiverges E I' → AttacksIn E σ Dv I := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => intro σ Dv hN _ hOE hdiv; exact locSoundIn_diverges hN hOE hdiv
  | head hstep hrest ih =>
    intro σ Dv hN hcl hOE hdiv
    obtain ⟨σ', Dv', hN', hpull⟩ := locSoundIn_step hN hcl hOE hstep
    exact hpull (ih σ' Dv' hN' (hstep.allClosed hN.closed hcl) (hstep.onlyEmits hOE) hdiv)

end Inputs

end Specification
