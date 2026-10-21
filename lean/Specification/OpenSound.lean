import Specification.Contexts
import Specification.Open

/-!
# Local soundness of the open semantics (`lem:corr_loc`), and half of `th:cc_sem_ouv`

**`lem:corr_loc`** turns the open semantics back into the ordinary one: whatever the attacker does
in `→o`, an actual public process alongside the configuration can do. The process is built with
variables naming the messages received so far, and `Proc.dinst` instantiates them; when the run is
unwound back to the start the history is empty and the process is the *simple public* one
`th:cc_sem_ouv` asks for.

`Attacks E σ Dv I` is the conclusion of `lem:corr_loc`(1). `lem:corr_loc`(2) is stated as the
implication `Attacks σ' Dv' I' → Attacks σ Dv I`, which is what the induction of `th:cc_sem_ouv`
uses; the thesis states it as "for every `P'` there is a `P` with `𝒦 | Pσ →* 𝒦' | P'σ'`", from which
the implication follows since a divergence of `𝒦' | P'σ'` is reached from `𝒦 | Pσ`.

**Two points the thesis leaves out.**

* The hypothesis `𝒮 ⊆ ℱpub[im(σ)]` is not enough: the conclusion `expr(Pσ) ⊆ ℱpub[𝒳¹ ∪ 𝒮]`
  needs the *other* inclusion as well, since `P` is built out of variables that `σ` sends into
  `𝒮`. `Names` carries both.
* The case analysis on the rule assigns `P = \pwait. P'` to the rule (wait) and `P = P'` to
  everything else. It is the other way round: for (wait) the attacker is untouched, while for (next)
  — which drops the *running* processes, the attacker's included — the attacker has to be put behind
  a `wait` so that the phase change hands it back. This is the same gap as in the proof of
  `th:equiv_incl` (`NoDiv.transition`).
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section Names

variable [DecidableEq (Sigma α)]

/-- The value a fresh variable takes: itself. -/
theorem Hist.dsubst_fresh {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    (hσ : Hist σ Dv) {υ : S.Srt} {y : α υ} (hy : (⟨υ, y⟩ : Sigma α) ∉ Dv) :
    dsubst σ (Term.var y) = fun _ => Term.var y := hσ.id_outside υ y hy

variable [Kinds S]

/-- The invariant carried along the run: the history names exactly what the attacker knows. -/
structure Names (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (D : Set (Know S α ι)) : Prop where
  /-- It is a history: closed messages, and nothing outside its domain. -/
  hist : Hist σ Dv
  /-- Every named message is known. -/
  mem : ∀ x ∈ Dv, (⟨x.1, σ x.1 x.2⟩ : Know S α ι) ∈ D
  /-- Everything known is deducible from the named messages. -/
  deducible : ∀ k ∈ D, Deducible (img σ (↑Dv : Set (Sigma α))) k.2

/-- What the attacker knows, it can name by a public term over the history. -/
theorem Names.exists_term {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {D : Set (Know S α ι)} (hN : Names σ Dv D) {τ : S.Srt} {u : Val S α ι τ}
    (hu : Deducible D u) :
    ∃ M : Term S α τ, PubTerm M ∧ ↑M.varFinset ⊆ (↑Dv : Set (Sigma α)) ∧ u = dsubst σ M :=
  exists_dsubst_of_deducible (hu.bind hN.deducible)

/-- And conversely, a public term over the history is something the attacker can write. -/
theorem Names.deducible_dsubst {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {D : Set (Know S α ι)} (hN : Names σ Dv D) {τ : S.Srt} {M : Term S α τ} (hM : PubTerm M)
    (hvar : ↑M.varFinset ⊆ (↑Dv : Set (Sigma α))) :
    Deducible (diagVars S α ι ∪ D) (dsubst σ M) :=
  (Specification.deducible_dsubst hM hvar).bind fun k hk => by
    obtain ⟨x, hx, rfl⟩ := hk
    exact .known (Or.inr (hN.mem x (by simpa using hx)))

/-! ## What the attacker knows is closed -/

theorem Deducible.closed {D : Set (Know S α ι)} (hD : ∀ k ∈ D, (Sigma.snd k).Closed)
    {τ : S.Srt} {u : Val S α ι τ} (h : Deducible D u) : u.Closed := by
  induction h with
  | known hk => exact hD _ hk
  | @app τ' f hf hpub us _ ih =>
    intro j
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    simp only [Term.varFinset_app, Finset.mem_biUnion] at hz
    obtain ⟨i, -, hz⟩ := hz
    rw [ih i j] at hz
    simp at hz

theorem Names.closed {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {D : Set (Know S α ι)} (hN : Names σ Dv D) : ∀ k ∈ D, (Sigma.snd k).Closed := by
  intro k hk
  refine (hN.deducible k hk).closed ?_
  intro k' hk'
  obtain ⟨x, hx, rfl⟩ := hk'
  exact hN.hist.closed x.1 x.2 (by simpa using hx)

end Names

section LocSound

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- The shape of the attacker `lem:corr_loc` builds: a chain of emission, reception and `wait`
prefixes, ending in one of three base processes — the empty process `0`, the test `if u = v then 0
else 0`, or the broadcast `new y. ū⟨y⟩` of a fresh name. This is the process `C_L[…]` of
`lem:att_dict`, whose context `C_L` is built from `u(x)` and `ū⟨v⟩` instructions only.
-/
inductive AttackerShape : Proc S α ι → Prop
  | /-- The empty process, from the rule (inner). -/
    nil : AttackerShape .nil
  | /-- A test, from the rule (div-static). -/
    test {τ : S.Srt} (u v : Val S α ι τ) : AttackerShape (.ite u v .nil .nil)
  | /-- The broadcast of a fresh name, from the rule (div-recv). -/
    newSend {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) :
      AttackerShape (.new y (.output u (fun _ => .var y) .nil))
  | /-- An emission prefix, from the rule (recv). -/
    out {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ) {P : Proc S α ι} :
      AttackerShape P → AttackerShape (.output u v P)
  | /-- A reception prefix, from the rules (send) and (div-send). -/
    inp {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) {P : Proc S α ι} :
      AttackerShape P → AttackerShape (.input u y P)
  | /-- A `wait` prefix, from the rule (next). -/
    wait {P : Proc S α ι} : AttackerShape P → AttackerShape P.wait

/-- Prepending transitions to a run. -/
theorem exists_run_of_transitions {K K' : PreConfig S α ι} {Φ : PreConfig S α ι → Prop}
    (hsteps : Transitions E K K') (h : ∃ M, Transitions E K' M ∧ Φ M) :
    ∃ M, Transitions E K M ∧ Φ M := by
  obtain ⟨M, hrun, hΦ⟩ := h
  exact ⟨M, hsteps.trans hrun, hΦ⟩

/-- Everything `lem:corr_loc` asks of the attacker apart from its shape: its free variables are
among the ones the history names, it binds none of them, it is public, and it drives the
configuration along a run to something satisfying `Φ`. What the run ends in is a parameter because
`lem:corr_loc`'s construction does not care: `th:cc_sem_ouv` asks for a divergence,
`prop:equiv_att_dict` for a barb. -/
def AttacksTo (E : Rules S α) (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (I : ExtConfig S α ι) (Φ : PreConfig S α ι → Prop) (P : Proc S α Unit) : Prop :=
  P.freeVars ⊆ (↑Dv : Set (Sigma α)) ∧ (∀ z ∈ P.boundVars, z ∉ Dv) ∧ P.Public ∧
    ∃ M, Transitions E ((⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι).comp I.config) M ∧ Φ M

/-- The case `lem:corr_loc` uses: the run ends in a divergence. -/
abbrev AttacksData (E : Rules S α) (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (I : ExtConfig S α ι) (P : Proc S α Unit) : Prop :=
  AttacksTo E σ Dv I (Diverges E) P

/-- How `lem:corr_loc`(2) changes the attacker: not at all, or by one prefix. The `\pwait` case is
the rule (next), and records that the configuration has just changed phase — which is what lets
`lem:att_dict` know that its attacker carries a single `\pwait`.

Which prefix it is, and the prefix itself, do not depend on what the run is asked to end in: that is
why the endpoint `Φ` is quantified *inside*. `prop:equiv_att_dict` needs it that way, since it takes
the constant it signals on fresh for the prefixes the construction writes down. -/
def Prefixes (E : Rules S α) (σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (Dv Dv' : Finset (Sigma α)) (I I' : ExtConfig S α ι) : Prop :=
  (∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' Φ P' →
      AttacksTo E σ Dv I Φ P')
    ∨ (∃ (τ υ : S.Srt) (u : Val S α Unit τ) (v : Val S α Unit υ),
        ∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' Φ P' →
          AttacksTo E σ Dv I Φ (.output u v P'))
    ∨ (∃ (τ υ : S.Srt) (u : Val S α Unit τ) (y : α υ),
        ∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' Φ P' →
          (⟨υ, y⟩ : Sigma α) ∉ P'.boundVars ∧ AttacksTo E σ Dv I Φ (.input u y P'))
    ∨ (I.config.waiting ≠ 0 ∧ I'.config = ⟨I.config.names, I.config.waiting, 0⟩ ∧
        ∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' Φ P' →
          AttacksTo E σ Dv I Φ (.wait P'))

/-- The attacker of `lem:corr_loc`: a simple process whose free variables name what the attacker
knows, built only out of that knowledge, of the shape of `lem:att_dict`, and which makes the
configuration diverge. -/
def Attacks (E : Rules S α) (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (I : ExtConfig S α ι) : Prop :=
  ∃ P : Proc S α Unit, AttacksData E σ Dv I P ∧ AttackerShape P

/-! ## The open semantics keeps the two invariants -/

theorem OpenTransition.simpleNames {I I' : ExtConfig S α ι} (h : OpenTransition E I I')
    (hI : I.config.SimpleNames) : I'.config.SimpleNames := by
  cases h with
  | step hstep => exact hstep.simpleNames hI
  | recv => exact hI
  | send => exact hI

theorem OpenTransition.allClosed {I I' : ExtConfig S α ι}
    (hD : ∀ k ∈ I.knows, (Sigma.snd k).Closed) (hcl : I.config.AllClosed)
    (h : OpenTransition E I I') : I'.config.AllClosed := by
  cases h with
  | step hstep => exact hstep.allClosed hcl
  | @recv N Pe Pa D τ υ u v x t P₀ ht hv huv =>
    obtain ⟨hrun, hwait⟩ := hcl
    refine ⟨fun R hR => ?_, hwait⟩
    have hin := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.ClosedIn.substVar (ht.closed hD) hin.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    obtain ⟨hrun, hwait⟩ := hcl
    refine ⟨fun R hR => ?_, hwait⟩
    have hout := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hout.2.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)

/-! ## The attacker at a phase change

The rule (next) drops the attacker's running processes along with the protocol's, so the attacker of
the next phase has to be handed back by the phase change: `\pwait. P` alongside `𝒦` reaches `P`
alongside the promoted configuration, in two steps. This is the one case of `lem:corr_loc`(2) that
changes the attacker's shape in a way `lem:att_dict` cares about, so it is proved on its own. -/

theorem attacksTo_wait {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {K : PreConfig S α ι} {D : Set (Know S α ι)} {Φ : PreConfig S α ι → Prop}
    {P : Proc S α Unit} (h : AttacksTo E σ Dv ⟨⟨K.names, K.waiting, 0⟩, D⟩ Φ P) :
    AttacksTo E σ Dv ⟨K, D⟩ Φ (.wait P) := by
  obtain ⟨hfv, hbv, hpub, hdiv⟩ := h
  refine ⟨hfv, hbv, hpub, exists_run_of_transitions ?_ hdiv⟩
  have h1 : Transition E ((⟨fun _ => ∅, {(Proc.wait P).dinst σ}, 0⟩ :
        PreConfig S α ι).comp K)
      ⟨fun i => (∅ : Finset S.Op) ∪ K.names i, K.running,
        P.dinst σ ::ₘ ((0 : Multiset (Proc S α ι)) + K.waiting)⟩ := by
    rw [show (⟨fun _ => ∅, {(Proc.wait P).dinst σ}, 0⟩ : PreConfig S α ι).comp K
        = ⟨fun i => (∅ : Finset S.Op) ∪ K.names i,
            Proc.wait (P.dinst σ) ::ₘ K.running,
            (0 : Multiset (Proc S α ι)) + K.waiting⟩ from by
      simp only [PreConfig.comp, Proc.dinst_wait, Multiset.singleton_add]]
    exact .wait
  have h2 : Transition E ⟨fun i => (∅ : Finset S.Op) ∪ K.names i, K.running,
        P.dinst σ ::ₘ ((0 : Multiset (Proc S α ι)) + K.waiting)⟩
      ((⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι).comp
        ⟨K.names, K.waiting, 0⟩) := by
    rw [show (⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι).comp
          ⟨K.names, K.waiting, 0⟩
        = ⟨fun i => (∅ : Finset S.Op) ∪ K.names i,
            P.dinst σ ::ₘ ((0 : Multiset (Proc S α ι)) + K.waiting), 0⟩ from by
      simp only [PreConfig.comp, Multiset.singleton_add, add_zero, zero_add]]
    exact .next (by simp)
  exact .head h1 (.single h2)

variable [∀ τ : S.Srt, Infinite (α τ)]

/-! ## `lem:corr_loc`(1): an open divergence is realised by a public attacker -/

theorem locSound_diverges {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I : ExtConfig S α ι} (hN : Names σ Dv I.knows) (hsimple : I.config.SimpleNames)
    (h : OpenDiverges E I) : Attacks E σ Dv I := by
  cases h with
  | @inner K D hd =>
    refine ⟨.nil, ⟨?_, ?_, ?_, ⟨_, .refl, hd.comp_left _⟩⟩, .nil⟩
    · simp [Proc.freeVars]
    · simp [Proc.boundVars]
    · trivial
  | @recv N Pe Pa D τ υ u v x P₀ hv hdiv =>
    obtain ⟨M, hM, hMvar, rfl⟩ := hN.exists_term hv
    obtain ⟨y, hy⟩ := exists_fresh_var Dv υ
    have hyv : dsubst σ (Term.var y) = fun _ => Term.var y := hN.hist.dsubst_fresh hy
    refine ⟨.new y (.output (fun _ => M) (fun _ => .var y) .nil),
      ⟨?_, ?_, ?_, ?_⟩, .newSend _ _⟩
    · intro z hz
      simp only [Proc.freeVars, Val.vars, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion,
        Set.mem_empty_iff_false, or_false, Finset.mem_coe, Term.varFinset_var,
        Finset.mem_singleton] at hz
      rcases hz.1 with ⟨-, hz'⟩ | ⟨-, hz'⟩
      · exact hMvar (by simpa using hz')
      · exact absurd hz' hz.2
    · intro z hz
      simp only [Proc.boundVars, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hz
      exact hz ▸ hy
    · exact ⟨fun _ => hM, fun _ => pubTerm_var y, trivial⟩
    · -- one (new) step, and then the two channels disagree
      obtain ⟨n, hn, hnτ, hnfresh⟩ :=
        exists_fresh_name_simpleNames (N := fun i => (∅ : Finset S.Op) ∪ N i)
          (fun i j => by simpa using hsimple i j) υ
      refine ⟨⟨fun i => insert n ((∅ : Finset S.Op) ∪ N i),
        Proc.input u x P₀ ::ₘ Proc.output (dsubst σ M) (fun _ => nameTerm hn hnτ) Proc.nil
          ::ₘ Pe, Pa⟩, .single ?_, .comm hdiv⟩
      have hstart : (⟨fun _ => ∅, {(Proc.new y (Proc.output (fun _ : Unit => M)
            (fun _ : Unit => Term.var y) Proc.nil)).dinst σ}, 0⟩ : PreConfig S α ι).comp
            ⟨N, Proc.input u x P₀ ::ₘ Pe, Pa⟩
          = ⟨fun i => (∅ : Finset S.Op) ∪ N i,
              Proc.new y (Proc.output (dsubst σ M) (fun _ => Term.var y) Proc.nil)
                ::ₘ Proc.input u x P₀ ::ₘ Pe, Pa⟩ := by
        simp only [PreConfig.comp, Proc.dinst_new, Proc.dinst_output, Proc.dinst_nil, hyv,
          Multiset.singleton_add, zero_add]
      rw [hstart]
      have := Transition.new (E := E) (N := fun i => (∅ : Finset S.Op) ∪ N i)
        (Pe := Proc.input u x P₀ ::ₘ Pe) (Pa := Pa) (x := y)
        (P := Proc.output (dsubst σ M) (fun _ => Term.var y) Proc.nil) hn hnτ hnfresh
      have hsub : (Proc.output (dsubst σ M) (fun _ => Term.var y) Proc.nil).substVar y
            (fun _ => nameTerm hn hnτ)
          = Proc.output (dsubst σ M) (fun _ => nameTerm hn hnτ) Proc.nil := by
        have h1 : (dsubst σ M).substVar y (fun _ : ι => nameTerm hn hnτ) = dsubst σ M :=
          Val.substVar_eq_self (dsubst_closed hN.hist hMvar) _ _
        have h2 : Val.substVar (fun _ => Term.var y : Val S α ι υ) y
            (fun _ : ι => nameTerm hn hnτ) = fun _ => nameTerm hn hnτ := by
          funext i
          simp [Val.substVar]
        simp only [Proc.substVar, h1, h2]
      rw [hsub] at this
      rw [show (Proc.output (dsubst σ M) (fun _ => nameTerm hn hnτ) Proc.nil
            ::ₘ Proc.input u x P₀ ::ₘ Pe)
          = Proc.input u x P₀ ::ₘ Proc.output (dsubst σ M) (fun _ => nameTerm hn hnτ) Proc.nil
            ::ₘ Pe from Multiset.cons_swap _ _ _] at this
      exact this
  | @send N Pe Pa D τ υ u v t Q hv hdiv =>
    obtain ⟨M, hM, hMvar, rfl⟩ := hN.exists_term hv
    obtain ⟨y, hy⟩ := exists_fresh_var Dv υ
    refine ⟨.input (fun _ => M) y .nil, ⟨?_, ?_, ?_, ?_⟩, .inp _ _ .nil⟩
    · intro z hz
      simp only [Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
        Set.mem_sdiff, Set.mem_empty_iff_false, false_and, or_false] at hz
      exact hMvar (by simpa using hz)
    · intro z hz
      simp only [Proc.boundVars, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hz
      exact hz ▸ hy
    · exact ⟨fun _ => hM, trivial⟩
    · refine ⟨_, .refl, ?_⟩
      rw [show (⟨fun _ => ∅, {(Proc.input (fun _ : Unit => M) y Proc.nil).dinst σ}, 0⟩ :
            PreConfig S α ι).comp ⟨N, Proc.output u t Q ::ₘ Pe, Pa⟩
          = ⟨fun i => (∅ : Finset S.Op) ∪ N i,
              Proc.input (dsubst σ M) y Proc.nil ::ₘ Proc.output u t Q ::ₘ Pe, Pa⟩ from by
        simp only [PreConfig.comp, Proc.dinst_input, Proc.dinst_nil, Multiset.singleton_add,
          zero_add]]
      exact .comm hdiv.symm
  | @static K D τ u v hu hv hdiv =>
    obtain ⟨M, hM, hMvar, rfl⟩ := hN.exists_term hu
    obtain ⟨M', hM', hM'var, rfl⟩ := hN.exists_term hv
    refine ⟨.ite (fun _ => M) (fun _ => M') .nil .nil, ⟨?_, ?_, ?_, ?_⟩, .test _ _⟩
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

/-! ## `lem:corr_loc`(2): one open step is realised by a public attacker

The thesis states this as "for every `P'` there is a `P` with `𝒦 | Pσ →* 𝒦' | P'σ'`"; the
implication between the two `Attacks` is what that gives, and what the induction of `th:cc_sem_ouv`
uses. -/

theorem locSound_step {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I I' : ExtConfig S α ι} (hN : Names σ Dv I.knows)
    (hcl : I.config.AllClosed) (hstep : OpenTransition E I I') :
    ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv' : Finset (Sigma α)),
      Names σ' Dv' I'.knows ∧ Dv ⊆ Dv' ∧
        (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) ∧ Prefixes E σ σ' Dv Dv' I I' := by
  cases hstep with
  | @step K K' D hstep =>
    refine ⟨σ, Dv, hN, Finset.Subset.refl _, fun _ _ => rfl, ?_⟩
    by_cases hnext : K' = ⟨K.names, K.waiting, 0⟩ ∧ K.waiting ≠ 0
    · obtain ⟨hK', hPa⟩ := hnext
      refine .inr (.inr (.inr ⟨hPa, hK', fun Φ P hP => ?_⟩))
      obtain ⟨hfv, hbv, hpub, hdiv⟩ := hP
      rw [hK'] at hdiv
      exact attacksTo_wait ⟨hfv, hbv, hpub, hdiv⟩
    · refine .inl fun Φ P hP => ?_
      obtain ⟨hfv, hbv, hpub, hdiv⟩ := hP
      rcases hstep.comp_left_or_next (⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι)
          (fun _ => rfl) with hc | hcon
      · exact ⟨hfv, hbv, hpub, exists_run_of_transitions (.single hc) hdiv⟩
      · exact absurd hcon hnext
  | @recv N Pe Pa D τ υ u v x t P₀ ht hv huv =>
    obtain ⟨Mv, hMv, hMvvar, rfl⟩ := hN.exists_term hv
    obtain ⟨Mt, hMt, hMtvar, rfl⟩ := hN.exists_term ht
    refine ⟨σ, Dv, hN, Finset.Subset.refl _, fun _ _ => rfl,
      .inr (.inl ⟨_, _, fun _ => Mv, fun _ => Mt, fun Φ P' hP' => ?_⟩)⟩
    obtain ⟨hfv, hbv, hpub, hdiv⟩ := hP'
    refine ⟨?_, hbv, ⟨fun _ => hMv, fun _ => hMt, hpub⟩,
      exists_run_of_transitions (.single ?_) hdiv⟩
    · intro z hz
      simp only [Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion, Finset.mem_coe] at hz
      rcases hz with (h | h) | h
      · exact hMvvar (by simpa using h)
      · exact hMtvar (by simpa using h)
      · exact hfv h
    · rw [show (⟨fun _ => ∅, {(Proc.output (fun _ : Unit => Mv) (fun _ : Unit => Mt)
              P').dinst σ}, 0⟩ : PreConfig S α ι).comp ⟨N, Proc.input u x P₀ ::ₘ Pe, Pa⟩
          = ⟨fun i => (∅ : Finset S.Op) ∪ N i, Proc.input u x P₀
              ::ₘ Proc.output (dsubst σ Mv) (dsubst σ Mt) (P'.dinst σ) ::ₘ Pe, Pa⟩ from by
        simp only [PreConfig.comp, Proc.dinst_output, Multiset.singleton_add, zero_add]
        rw [show (Proc.output (dsubst σ Mv) (dsubst σ Mt) (P'.dinst σ))
              ::ₘ Proc.input u x P₀ ::ₘ Pe
            = Proc.input u x P₀ ::ₘ Proc.output (dsubst σ Mv) (dsubst σ Mt) (P'.dinst σ)
              ::ₘ Pe from Multiset.cons_swap _ _ _]]
      rw [show (⟨fun _ => ∅, {P'.dinst σ}, 0⟩ : PreConfig S α ι).comp
            ⟨N, P₀.substVar x (dsubst σ Mt) ::ₘ Pe, Pa⟩
          = ⟨fun i => (∅ : Finset S.Op) ∪ N i, P₀.substVar x (dsubst σ Mt)
              ::ₘ P'.dinst σ ::ₘ Pe, Pa⟩ from by
        simp only [PreConfig.comp, Multiset.singleton_add, zero_add]
        rw [show (P'.dinst σ) ::ₘ P₀.substVar x (dsubst σ Mt) ::ₘ Pe
            = P₀.substVar x (dsubst σ Mt) ::ₘ (P'.dinst σ) ::ₘ Pe
            from Multiset.cons_swap _ _ _]]
      exact .comm huv
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    obtain ⟨Mv, hMv, hMvvar, rfl⟩ := hN.exists_term hv
    obtain ⟨y, hy⟩ := exists_fresh_var Dv υ
    have htcl : t.Closed :=
      Val.closed_of_subset_empty (hcl.1 _ (Multiset.mem_cons_self _ _)).2.1
    have hext : Specification.extend σ y t υ y = t := hN.hist.extend_self hy t
    refine ⟨Specification.extend σ y t, insert ⟨υ, y⟩ Dv, ⟨hN.hist.extend hy htcl, ?_, ?_⟩,
      Finset.subset_insert _ _, fun z hz => hN.hist.extend_of_mem hz, ?_⟩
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
    · refine .inr (.inr (.inl ⟨_, _, fun _ => Mv, y, fun Φ P' hP' => ?_⟩))
      obtain ⟨hfv, hbv, hpub, hdiv⟩ := hP'
      have hyP' : (⟨υ, y⟩ : Sigma α) ∉ P'.boundVars := fun hc =>
        hbv _ hc (Finset.mem_insert_self _ _)
      refine ⟨hyP', ?_, ?_, ⟨fun _ => hMv, hpub⟩,
        exists_run_of_transitions (.single ?_) hdiv⟩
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

/-! ## `th:cc_sem_ouv`, the implication (ii) ⇒ (i) -/

theorem attacks_of_openTransitions {I I' : ExtConfig S α ι}
    (hsteps : OpenTransitions E I I') :
    ∀ (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α)), Names σ Dv I.knows →
      I.config.SimpleNames → I.config.AllClosed → OpenDiverges E I' → Attacks E σ Dv I := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => intro σ Dv hN hsimple _ hdiv; exact locSound_diverges hN hsimple hdiv
  | head hstep hrest ih =>
    intro σ Dv hN hsimple hcl hdiv
    obtain ⟨σ', Dv', hN', -, -, hpull⟩ := locSound_step hN hcl hstep
    obtain ⟨P', hdata', hshape'⟩ := ih σ' Dv' hN' (hstep.simpleNames hsimple)
      (hstep.allClosed hN.closed hcl) hdiv
    rcases hpull with hid | ⟨τ₁, υ₁, u, v, hout⟩ | ⟨τ₂, υ₂, u, y, hinp⟩ | ⟨-, -, hwait⟩
    · exact ⟨P', hid _ P' hdata', hshape'⟩
    · exact ⟨.output u v P', hout _ P' hdata', .out u v hshape'⟩
    · exact ⟨.input u y P', (hinp _ P' hdata').2, .inp u y hshape'⟩
    · exact ⟨.wait P', hwait _ P' hdata', .wait hshape'⟩

/-- **`th:cc_sem_ouv`, (ii) ⇒ (i).** If the extended configuration `ℐ(𝒦)` reaches a divergent one,
then some *simple public closed* process alongside `𝒦` makes it diverge, and that process has the
shape of `lem:att_dict`. -/
theorem exists_attacker_of_openDivergesStar {K : PreConfig S α ι} (hsimple : K.SimpleNames)
    (hcl : K.AllClosed) (h : OpenDivergesStar E (ExtConfig.of K)) :
    ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧ AttackerShape P ∧
      DivergesStar E ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α ι).comp K) := by
  obtain ⟨I', hsteps, hdiv⟩ := h
  obtain ⟨P, ⟨hfv, -, hpub, hd⟩, hshape⟩ :=
    attacks_of_openTransitions hsteps (dsubstVars S α ι) ∅
      ⟨hist_dsubstVars, by simp, by simp⟩ hsimple hcl hdiv
  refine ⟨P, ?_, hpub, hshape, ?_⟩
  · rw [Proc.closed_iff]
    simpa using hfv
  · rwa [Proc.dinst_dsubstVars] at hd

end LocSound

end Specification
