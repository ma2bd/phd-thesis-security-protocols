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

/-- The names of a value stay inside a larger set. -/
theorem Val.NamesIn.mono {N N' : ι → Finset S.Op} (hsub : ∀ i, N i ⊆ N' i) {τ : S.Srt}
    {u : Val S α ι τ} (h : Val.NamesIn N u) : Val.NamesIn N' u :=
  fun i n hn hocc => hsub i (h i n hn hocc)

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

/-- **Definition 3.1's second half for the open semantics**: the names stay restricted, the
message the attacker sends being built out of what it knows. -/
theorem OpenTransition.namesIn {I I' : ExtConfig S α ι}
    (hkn : ∀ k ∈ I.knows, Val.NamesIn I.config.names (Sigma.snd k))
    (hnm : I.config.AllNamesIn) (h : OpenTransition E I I') :
    I'.config.AllNamesIn ∧ ∀ k ∈ I'.knows, Val.NamesIn I'.config.names (Sigma.snd k) := by
  cases h with
  | step hstep =>
    exact ⟨hstep.allNamesIn hnm, fun k hk => (hkn k hk).mono hstep.names_subset⟩
  | @recv N Pe Pa D τ υ u v z t P₀ ht hv huv =>
    refine ⟨⟨fun P hP => ?_, hnm.2⟩, hkn⟩
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact Proc.NamesIn.substVar (ht.namesIn hkn) (hnm.1 _ (Multiset.mem_cons_self _ _)).2
    · exact hnm.1 P (Multiset.mem_cons_of_mem hP)
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    refine ⟨⟨fun P hP => ?_, hnm.2⟩, fun k hk => ?_⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact (hnm.1 _ (Multiset.mem_cons_self _ _)).2.2
      · exact hnm.1 P (Multiset.mem_cons_of_mem hP)
    · rcases hk with rfl | hk'
      · exact (hnm.1 _ (Multiset.mem_cons_self _ _)).2.1
      · exact hkn k hk'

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

/-- The shape of the attacker after the phase change: receptions, then a test. This is the
`\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0` of Lemma 3.11, without the `\pwait`. -/
inductive InputShape : Proc S α ι → Prop
  | /-- The test, from the rule (div-static). -/
    test {τ : S.Srt} (u v : Val S α ι τ) : InputShape (.ite u v .nil .nil)
  | /-- A reception prefix, from the rule (send). -/
    inp {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) {P : Proc S α ι} :
      InputShape P → InputShape (.input u y P)

/-- The same with at least one reception, which is Lemma 3.11's `n ≥ 1`. -/
inductive InputShape1 : Proc S α ι → Prop
  | inp {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) {P : Proc S α ι} :
      InputShape P → InputShape1 (.input u y P)

theorem InputShape1.toInputShape {P : Proc S α ι} (h : InputShape1 P) : InputShape P := by
  cases h with
  | inp u y h => exact .inp u y h

/-- **The shape of Lemma 3.11**: emissions and receptions, then a single `\pwait`, then
receptions and a test — `C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]` with `C_L` built from
the instructions `u(x)` and `ū⟨v⟩` alone. -/
inductive WaitShape : Proc S α ι → Prop
  | /-- The `\pwait`, and after it the receptions — at least one — and the test. -/
    wait {P : Proc S α ι} : InputShape1 P → WaitShape (.wait P)
  | /-- An emission of `C_L`. -/
    out {τ υ : S.Srt} (u : Val S α ι τ) (v : Val S α ι υ) {P : Proc S α ι} :
      WaitShape P → WaitShape (.output u v P)
  | /-- A reception of `C_L`. -/
    inp {τ υ : S.Srt} (u : Val S α ι τ) (y : α υ) {P : Proc S α ι} :
      WaitShape P → WaitShape (.input u y P)

section Shapes

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The closure properties Lemma 3.9's construction needs of a shape, one per prefix it can add.
A shape may depend on the history and on its domain, because Proposition 3.6's does: its test
replaces exactly the values published *since* the phase change by fresh constants, and what tells
those apart from the values known before is that the others are diagonal. -/
structure ShapeSpec {Ω : Type}
    (Sh Sh1 : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) →
      Proc S α Unit → Prop)
    (ShW : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Finset S.Op →
      Proc S α Unit → Prop) : Prop where
  /-- A reception, in the emitting phase. The variable it binds is not bound again inside, which is
  what Proposition 3.6 needs to follow the values through the substitutions of the run. -/
  inp : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {τ υ : S.Srt} {P : Proc S α Unit} (u : Val S α Unit τ) (y : α υ), Dv ⊆ Dv' →
    (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → (⟨υ, y⟩ : Sigma α) ∉ P.boundVars →
    Sh ω σ' Dv' P → Sh ω σ Dv (.input u y P)
  /-- The first reception of the emitting phase. -/
  inp1 : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {τ υ : S.Srt} {P : Proc S α Unit} (u : Val S α Unit τ) (y : α υ), Dv ⊆ Dv' →
    (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → (⟨υ, y⟩ : Sigma α) ∉ P.boundVars →
    Sh ω σ' Dv' P → Sh1 ω σ Dv (.input u y P)
  /-- The `\pwait` of the phase change. Nothing has been emitted yet, so whatever the emissions are
  bounded by will do. -/
  wait : ∀ {ω : Ω} {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {F : Finset S.Op} {P : Proc S α Unit}, Sh1 ω σ Dv P → ShW ω σ Dv F P.wait
  /-- An emission before it, of a channel and a message the bound covers: a constant outside the
  bound is then fresh for every emission the attacker makes, which is what Proposition 3.6's signal
  has to be. -/
  out : ∀ {ω : Ω} {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {F F' : Finset S.Op} {τ υ : S.Srt} {P : Proc S α Unit} (u : Val S α Unit τ)
    (v : Val S α Unit υ), F ⊆ F' → termSymbols (u ()) ⊆ F' → termSymbols (v ()) ⊆ F' →
    ShW ω σ Dv F P → ShW ω σ Dv F' (.output u v P)
  /-- What the attacker keeps when a step leaves it alone: the shape survives the history
  growing. -/
  mono : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {P : Proc S α Unit}, Dv ⊆ Dv' → (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) →
    Sh ω σ' Dv' P → Sh ω σ Dv P
  /-- The same, for the shape after the first reception. -/
  mono1 : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {P : Proc S α Unit}, Dv ⊆ Dv' → (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) →
    Sh1 ω σ' Dv' P → Sh1 ω σ Dv P
  /-- And for the shape before the phase change. -/
  monoW : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {F : Finset S.Op} {P : Proc S α Unit}, Dv ⊆ Dv' → (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) →
    ShW ω σ' Dv' F P → ShW ω σ Dv F P
  /-- A reception before it. Before the phase change everything the attacker knows is diagonal, and
  the attacker's free variables are among the ones the history names. -/
  inpW : ∀ {ω : Ω} {σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv Dv' : Finset (Sigma α)}
    {F : Finset S.Op} {τ υ : S.Srt} {P : Proc S α Unit} (u : Val S α Unit τ) (y : α υ),
    Dv ⊆ Dv' → (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → (P.freeVars ⊆ (↑Dv' : Set (Sigma α))) →
    (∀ z ∈ Dv', Val.Diag (σ' z.1 z.2)) → (⟨υ, y⟩ : Sigma α) ∉ P.boundVars →
    ShW ω σ' Dv' F P → ShW ω σ Dv F (.input u y P)

/-- The shapes of Lemma 3.11 satisfy it. -/
theorem shapeSpec_inputShape :
    ShapeSpec (Ω := Unit) (fun _ (_ : ∀ τ : S.Srt, α τ → Val S α ι τ) (_ : Finset (Sigma α)) =>
      InputShape (S := S) (α := α) (ι := Unit)) (fun _ _ _ => InputShape1)
      (fun _ _ _ _ => WaitShape) where
  inp u y _ _ _ h := .inp u y h
  inp1 u y _ _ _ h := .inp u y h
  wait h := .wait h
  out u v _ _ _ h := .out u v h
  mono _ _ h := h
  mono1 _ _ h := h
  monoW _ _ h := h
  inpW u y _ _ _ _ _ h := .inp u y h

/-- Everything satisfies it when no shape is asked for. -/
theorem shapeSpec_true :
    ShapeSpec (Ω := Unit) (fun _ (_ : ∀ τ : S.Srt, α τ → Val S α ι τ) (_ : Finset (Sigma α))
      (_ : Proc S α Unit) => True) (fun _ _ _ _ => True) (fun _ _ _ _ _ => True) where
  inp _ _ _ _ _ _ := trivial
  inp1 _ _ _ _ _ _ := trivial
  wait _ := trivial
  out _ _ _ _ _ _ := trivial
  mono _ _ _ := trivial
  mono1 _ _ _ := trivial
  monoW _ _ _ := trivial
  inpW _ _ _ _ _ _ _ _ := trivial

end Shapes

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- `AttacksTo` with a shape. -/
def AttacksIn (E : Rules S α) (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α))
    (I : ExtConfig S α ι) (Φ : PreConfig S α ι → Prop)
    (Sh : (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Proc S α Unit → Prop) : Prop :=
  ∃ P : Proc S α Unit, AttacksTo E σ Dv I Φ P ∧ Sh σ Dv P

/-- **Lemma 3.9(1) after the phase change**: the divergence is (div-static), so the attacker is
the test between two terms naming the two deducible values. -/
theorem locSoundIn_diverges {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I : ExtConfig S α ι} (hN : Names σ Dv I.knows) (hOE : I.OnlyEmits)
    (h : OpenDiverges E I) :
    AttacksIn E σ Dv I (Diverges E) (fun _ _ => InputShape) := by
  obtain ⟨K, D⟩ := I
  obtain ⟨τ, u, v, hu, hv, hdiv⟩ := exists_static_of_onlyEmits hOE h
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

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **Lemma 3.9(2) after the phase change**: the rule (recv) needs a reception and (next)
something waiting, so the attacker either does nothing or gains one reception prefix. -/
theorem locSoundIn_step {σ : ∀ τ : S.Srt, α τ → Val S α ι τ} {Dv : Finset (Sigma α)}
    {I I' : ExtConfig S α ι} (hN : Names σ Dv I.knows)
    (hcl : I.config.AllClosed) (hOE : I.OnlyEmits) (hstep : OpenTransition E I I') :
    ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv' : Finset (Sigma α)),
      Names σ' Dv' I'.knows ∧ Dv ⊆ Dv' ∧ (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) ∧
        ((I'.knows = I.knows ∧
            ∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit),
              AttacksTo E σ' Dv' I' Φ P' → AttacksTo E σ Dv I Φ P')
          ∨ ∀ (Φ : PreConfig S α ι → Prop) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' Φ P' →
              ∃ (τ υ : S.Srt) (u : Val S α Unit τ) (y : α υ),
                (⟨υ, y⟩ : Sigma α) ∉ P'.boundVars ∧
                  AttacksTo E σ Dv I Φ (.input u y P')) := by
  cases hstep with
  | @step K K' D hstep =>
    refine ⟨σ, Dv, hN, Finset.Subset.refl _, fun _ _ => rfl, .inl ⟨rfl, ?_⟩⟩
    rintro Φ P ⟨hfv, hbv, hpub, hdiv⟩
    rcases hstep.comp_left_or_next (⟨fun _ => ∅, {P.dinst σ}, 0⟩ : PreConfig S α ι)
        (fun _ => rfl) with hc | ⟨-, hne⟩
    · exact ⟨hfv, hbv, hpub, exists_run_of_transitions (.single hc) hdiv⟩
    · exact absurd hOE.waiting hne
  | recv => exact (hOE.running _ (Multiset.mem_cons_self _ _)).elim
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    obtain ⟨Mv, hMv, hMvvar, rfl⟩ := hN.exists_term hv
    obtain ⟨y, hy⟩ := exists_fresh_var Dv υ
    have htcl : t.Closed :=
      Val.closed_of_subset_empty (hcl.1 _ (Multiset.mem_cons_self _ _)).2.1
    have hext : Specification.extend σ y t υ y = t := hN.hist.extend_self hy t
    refine ⟨Specification.extend σ y t, insert ⟨υ, y⟩ Dv, ⟨hN.hist.extend hy htcl, ?_, ?_⟩,
      Finset.subset_insert _ _, fun z hz => hN.hist.extend_of_mem hz, .inr ?_⟩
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
    · rintro Φ P' ⟨hfv, hbv, hpub, hdiv⟩
      have hyP' : (⟨υ, y⟩ : Sigma α) ∉ P'.boundVars := fun hc =>
        hbv _ hc (Finset.mem_insert_self _ _)
      refine ⟨_, _, fun _ => Mv, y, hyP', ?_, ?_, ⟨fun _ => hMv, hpub⟩,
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

/-- **The attacker after the phase change is a chain of receptions followed by whatever the base
case asks for.** What the run gives is a *transport*: any attacker for the end of the run, of the
shape the base case produces, becomes one for its start. The base case is applied by the caller, so
that what it writes down may depend on the run — which is what lets Proposition 3.6 take its signal
fresh for the emissions the prefixes make. -/
theorem attacksIn_of_openTransitions {Ω : Type} {Φ : Ω → PreConfig S α ι → Prop}
    {Sh Sh1 : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Proc S α Unit → Prop}
    {ShW : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Finset S.Op →
      Proc S α Unit → Prop} (hSh : ShapeSpec Sh Sh1 ShW)
    {Inv : (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → ExtConfig S α ι → Prop}
    (hInv : ∀ (σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv Dv' : Finset (Sigma α))
      (J J' : ExtConfig S α ι), OpenTransition E J J' → Dv ⊆ Dv' →
      (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → Inv σ Dv J → Inv σ' Dv' J')
    {I I' : ExtConfig S α ι} (hsteps : OpenTransitions E I I') :
    ∀ (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α)), Names σ Dv I.knows →
      I.config.AllClosed → I.OnlyEmits → Inv σ Dv I →
      ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv' : Finset (Sigma α)),
        Names σ' Dv' I'.knows ∧ I'.OnlyEmits ∧ Inv σ' Dv' I' ∧
        ∀ (ω : Ω) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' (Φ ω) P' →
          Sh ω σ' Dv' P' → ∃ P : Proc S α Unit, AttacksTo E σ Dv I (Φ ω) P ∧ Sh ω σ Dv P := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro σ Dv hN _ hOE hinv
    exact ⟨σ, Dv, hN, hOE, hinv, fun _ P' hP' hsh => ⟨P', hP', hsh⟩⟩
  | head hstep hrest ih =>
    intro σ Dv hN hcl hOE hinv
    obtain ⟨σ', Dv', hN', hsub, hagree, hcase⟩ := locSoundIn_step hN hcl hOE hstep
    obtain ⟨σ'', Dv'', hN'', hOE'', hinv'', htr⟩ :=
      ih σ' Dv' hN' (hstep.allClosed hN.closed hcl) (hstep.onlyEmits hOE)
        (hInv σ σ' Dv Dv' _ _ hstep hsub hagree hinv)
    refine ⟨σ'', Dv'', hN'', hOE'', hinv'', fun ω P' hP' hsh => ?_⟩
    obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
    rcases hcase with ⟨-, hkeep⟩ | hadd
    · exact ⟨P₁, hkeep _ P₁ hP₁, hSh.mono hsub hagree hsh₁⟩
    · obtain ⟨_, _, u, y, hy, hdata⟩ := hadd _ P₁ hP₁
      exact ⟨.input u y P₁, hdata, hSh.inp u y hsub hagree hy hsh₁⟩

/-- **The attacker after the phase change makes at least one reception.** Without one it would be
testing what it knew before the phase change, and that is diagonal: this is Lemma 3.11's
`n ≥ 1`. -/
theorem attacksIn1_of_openTransitions [Nonempty ι] {Ω : Type} {Φ : Ω → PreConfig S α ι → Prop}
    {Sh Sh1 : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Proc S α Unit → Prop}
    {ShW : Ω → (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → Finset S.Op →
      Proc S α Unit → Prop} (hSh : ShapeSpec Sh Sh1 ShW)
    {Inv : (∀ τ : S.Srt, α τ → Val S α ι τ) → Finset (Sigma α) → ExtConfig S α ι → Prop}
    (hInv : ∀ (σ σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv Dv' : Finset (Sigma α))
      (J J' : ExtConfig S α ι), OpenTransition E J J' → Dv ⊆ Dv' →
      (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → Inv σ Dv J → Inv σ' Dv' J')
    {I I' : ExtConfig S α ι} (hsteps : OpenTransitions E I I') (hdiv : OpenDiverges E I') :
    ∀ (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv : Finset (Sigma α)), Names σ Dv I.knows →
      I.config.AllClosed → I.OnlyEmits → (∀ k ∈ I.knows, Val.Diag (Sigma.snd k)) → Inv σ Dv I →
      ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α ι τ) (Dv' : Finset (Sigma α)),
        Names σ' Dv' I'.knows ∧ I'.OnlyEmits ∧ Inv σ' Dv' I' ∧
        ∀ (ω : Ω) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' (Φ ω) P' →
          Sh ω σ' Dv' P' → ∃ P : Proc S α Unit, AttacksTo E σ Dv I (Φ ω) P ∧ Sh1 ω σ Dv P := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro _ _ _ _ hOE hD _
    obtain ⟨_, u, v, hu, hv, hduv⟩ := exists_static_of_onlyEmits hOE hdiv
    exact absurd hduv (not_div_of_diag (hu.diag hD) (hv.diag hD))
  | head hstep hrest ih =>
    intro σ Dv hN hcl hOE hD hinv
    obtain ⟨σ', Dv', hN', hsub, hagree, hcase⟩ := locSoundIn_step hN hcl hOE hstep
    have hinv' := hInv σ σ' Dv Dv' _ _ hstep hsub hagree hinv
    rcases hcase with ⟨hk, hkeep⟩ | hadd
    · obtain ⟨σ'', Dv'', hN'', hOE'', hinv'', htr⟩ := ih σ' Dv' hN'
        (hstep.allClosed hN.closed hcl) (hstep.onlyEmits hOE) (hk ▸ hD) hinv'
      refine ⟨σ'', Dv'', hN'', hOE'', hinv'', fun ω P' hP' hsh => ?_⟩
      obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
      exact ⟨P₁, hkeep _ P₁ hP₁, hSh.mono1 hsub hagree hsh₁⟩
    · obtain ⟨σ'', Dv'', hN'', hOE'', hinv'', htr⟩ :=
        attacksIn_of_openTransitions hSh hInv hrest σ' Dv' hN'
          (hstep.allClosed hN.closed hcl) (hstep.onlyEmits hOE) hinv'
      refine ⟨σ'', Dv'', hN'', hOE'', hinv'', fun ω P' hP' hsh => ?_⟩
      obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
      obtain ⟨_, _, u, y, hy, hdata⟩ := hadd _ P₁ hP₁
      exact ⟨.input u y P₁, hdata, hSh.inp1 u y hsub hagree hy hsh₁⟩

end Inputs

/-! ## What `P*` puts behind its `\pwait` -/

section Star

section Body

variable [DecidableEq (Sigma α)]

/-- What sits behind the `\pwait` of `P*`, and behind every `\pwait` of every configuration
reachable from it: the emission on `c` of a `diff` between an instance of the secret and the name
the `new` creates. -/
def IsStarBody {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀)
    (R : Proc S α Bool) : Prop :=
  ∃ s : Term S α τ₀, (⟨τ₀, x⟩ : Sigma α) ∉ s.varFinset ∧
    R = .new x (.output (fun _ => constTerm hc rfl) (diffVal s (.var x)) .nil)

variable {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀} {R : Proc S α Bool}

/-- The body is *not* diagonal: that is the whole point of `P*`, and it is what a phase change
brings into the running processes. -/
theorem IsStarBody.notDiag (h : IsStarBody hc x R) : ¬ R.Diag := by
  obtain ⟨s, hx, rfl⟩ := h
  rintro ⟨-, hv, -⟩
  have hs : s = Term.var x := hv true false
  exact hx (by rw [hs]; simp)

/-- Instantiating the variables of the secret keeps the body in the same form. -/
theorem IsStarBody.substVar {υ : S.Srt} {y : α υ} {w : Val S α Bool υ} (hw : w.Closed)
    (h : IsStarBody hc x R) : IsStarBody hc x (R.substVar y w) := by
  obtain ⟨s, hx, rfl⟩ := h
  by_cases hxy : (⟨τ₀, x⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
  · rw [Proc.substVar, ite_eq_left hxy]
    exact ⟨s, hx, rfl⟩
  · rw [Proc.substVar, ite_eq_right hxy]
    refine ⟨s.subst (Term.substVar y (w true)), ?_, ?_⟩
    · intro hmem
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hmem
      obtain ⟨z, hz, hmem⟩ := hmem
      by_cases hzy : z = (⟨υ, y⟩ : Sigma α)
      · subst hzy
        rw [Term.substVar_self] at hmem
        simp [hw true] at hmem
      · rw [Term.substVar_of_ne _ _ _ hzy] at hmem
        simp only [Term.varFinset_var, Finset.mem_singleton] at hmem
        exact hx (hmem ▸ hz)
    · refine congrArg (Proc.new x) ?_
      simp only [Proc.substVar]
      refine congrArg₂ (fun u v => Proc.output u v Proc.nil) ?_ ?_
      · funext i
        simp only [Val.substVar, constTerm_subst]
      · funext i
        cases i with
        | true => simp only [Val.substVar, diffVal_true]
        | false =>
          simp only [Val.substVar, diffVal_false, Term.subst,
            Term.substVar_of_ne _ _ _ hxy]

end Body

section BodyEmits

variable [Kinds S]

/-- A public constant is deducible from nothing: the attacker writes it down itself. -/
theorem deducible_constTerm {c : S.Op} (hc : S.arity c = 0) (hpub : Kinds.Pub c)
    (D : Set (Know S α ι)) :
    Deducible D (fun _ => constTerm hc rfl : Val S α ι (S.resSort c)) := by
  have h := Deducible.app (D := D) (τ := S.resSort c) (f := c) rfl hpub
    (fun i => fun _ : ι => (Fin.cast hc i).elim0) (fun i => (Fin.cast hc i).elim0)
  refine cast (congrArg (fun u : Val S α ι (S.resSort c) => Deducible D u) ?_) h
  funext j
  exact congrArg _ (funext fun i => (Fin.cast hc i).elim0)

/-- The body can only emit, on a channel the attacker knows. -/
theorem IsStarBody.onlyEmits [DecidableEq (Sigma α)] {c : S.Op} {hc : S.arity c = 0}
    (hpub : Kinds.Pub c) {τ₀ : S.Srt} {x : α τ₀} {R : Proc S α Bool}
    (h : IsStarBody hc x R) : R.OnlyEmits := by
  obtain ⟨s, -, rfl⟩ := h
  exact ⟨deducible_constTerm hc hpub _, trivial⟩

end BodyEmits

end Star

/-! ## The invariant of `P*` before its phase change -/

section Invariant

section NoWait

/-- A process in one phase: no `\pwait` at all. This is Definition 3.9's hypothesis on
`P = C[Q]`. -/
def Proc.NoWait : Proc S α ι → Prop
  | .nil => True
  | .par P Q => P.NoWait ∧ Q.NoWait
  | .repl P => P.NoWait
  | .input _ _ P => P.NoWait
  | .output _ _ P => P.NoWait
  | .ite _ _ P Q => P.NoWait ∧ Q.NoWait
  | .new _ P => P.NoWait
  | .wait _ => False

/-- A context in one phase. -/
def Ctx.NoWait : Ctx S α ι → Prop
  | .hole => True
  | .parL C Q => C.NoWait ∧ Q.NoWait
  | .parR P C => P.NoWait ∧ C.NoWait
  | .repl C => C.NoWait
  | .input _ _ C => C.NoWait
  | .output _ _ C => C.NoWait
  | .iteL _ _ C Q => C.NoWait ∧ Q.NoWait
  | .iteR _ _ P C => P.NoWait ∧ C.NoWait
  | .new _ C => C.NoWait
  | .wait _ => False

theorem Proc.NoWait.map {P : Proc S α ι} (h : P.NoWait) (f : ι' → ι) : (P.map f).NoWait := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl _ ih => exact ih h
  | input _ _ _ ih => exact ih h
  | output _ _ _ ih => exact ih h
  | ite _ _ _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | new _ _ ih => exact ih h
  | wait => exact h.elim

theorem Ctx.NoWait.map {C : Ctx S α ι} (h : C.NoWait) (f : ι' → ι) : (C.map f).NoWait := by
  induction C with
  | hole => trivial
  | parL _ Q ih => exact ⟨ih h.1, h.2.map f⟩
  | parR P _ ih => exact ⟨h.1.map f, ih h.2⟩
  | repl _ ih => exact ih h
  | input _ _ _ ih => exact ih h
  | output _ _ _ ih => exact ih h
  | iteL _ _ _ Q ih => exact ⟨ih h.1, h.2.map f⟩
  | iteR _ _ P _ ih => exact ⟨h.1.map f, ih h.2⟩
  | new _ _ ih => exact ih h
  | wait => exact h.elim

end NoWait

section Waits

variable [DecidableEq (Sigma α)]

/-- Behind every `\pwait` of the process sits a star body. -/
def WaitsStar {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀) :
    Proc S α Bool → Prop
  | .nil => True
  | .par P Q => WaitsStar hc x P ∧ WaitsStar hc x Q
  | .repl P => WaitsStar hc x P
  | .input _ _ P => WaitsStar hc x P
  | .output _ _ P => WaitsStar hc x P
  | .ite _ _ P Q => WaitsStar hc x P ∧ WaitsStar hc x Q
  | .new _ P => WaitsStar hc x P
  | .wait R => IsStarBody hc x R

variable {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- A process with no `\pwait` at all has nothing to check. -/
theorem Proc.NoWait.waitsStar {P : Proc S α Bool} (h : P.NoWait) : WaitsStar hc x P := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl _ ih => exact ih h
  | input _ _ _ ih => exact ih h
  | output _ _ _ ih => exact ih h
  | ite _ _ _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | new _ _ ih => exact ih h
  | wait => exact h.elim

/-- Filling a `\pwait`-free context. -/
theorem Ctx.NoWait.waitsStar_fill {C : Ctx S α Bool} (hC : C.NoWait) {P : Proc S α Bool}
    (hP : WaitsStar hc x P) : WaitsStar hc x (C.fill P) := by
  induction C with
  | hole => exact hP
  | parL _ Q ih => exact ⟨ih hC.1, hC.2.waitsStar⟩
  | parR P _ ih => exact ⟨hC.1.waitsStar, ih hC.2⟩
  | repl _ ih => exact ih hC
  | input _ _ _ ih => exact ih hC
  | output _ _ _ ih => exact ih hC
  | iteL _ _ _ Q ih => exact ⟨ih hC.1, hC.2.waitsStar⟩
  | iteR _ _ P _ ih => exact ⟨hC.1.waitsStar, ih hC.2⟩
  | new _ _ ih => exact ih hC
  | wait => exact hC.elim

/-- Instantiating a variable keeps the star bodies in shape. -/
theorem WaitsStar.substVar {υ : S.Srt} {y : α υ} {w : Val S α Bool υ} (hw : w.Closed)
    {P : Proc S α Bool} (h : WaitsStar hc x P) : WaitsStar hc x (P.substVar y w) := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl _ ih => exact ih h
  | input _ z _ ih =>
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hz]; exact h
    · rw [Proc.substVar, ite_eq_right hz]; exact ih h
  | output _ _ _ ih => exact ih h
  | ite _ _ _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | new z _ ih =>
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hz]; exact h
    · rw [Proc.substVar, ite_eq_right hz]; exact ih h
  | wait R => exact IsStarBody.substVar hw h

end Waits

section Inv

variable [DecidableEq (Sigma α)] {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- The invariant the double configuration of `P*` satisfies before its phase change: the running
processes are diagonal outside their `\pwait`s, behind every `\pwait` sits a star body, and
everything waiting is one. -/
structure StarInv {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀)
    (I : ExtConfig S α Bool) : Prop where
  /-- The running processes are diagonal outside their `\pwait`s. -/
  diag : ∀ P ∈ I.config.running, P.Diag
  /-- Behind each of their `\pwait`s sits a star body. -/
  waits : ∀ P ∈ I.config.running, WaitsStar hc x P
  /-- And everything already waiting is one. -/
  waiting : ∀ P ∈ I.config.waiting, IsStarBody hc x P
  /-- What the attacker knows is diagonal: the `diff` is still behind the `\pwait`. -/
  knows : ∀ k ∈ I.knows, Val.Diag (Sigma.snd k)

theorem StarInv.toDiag {I : ExtConfig S α Bool} (h : StarInv hc x I) : I.Diag :=
  ⟨h.diag, h.knows⟩

end Inv

section Steps

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- **Only the rule (next) shrinks the waiting multiset.** Every other rule leaves it alone or,
in the case of (wait), adds to it. -/
theorem Transition.waiting_le_or_next {K K' : PreConfig S α ι} (h : Transition E K K') :
    K.waiting ≤ K'.waiting ∨ (K.waiting ≠ 0 ∧ K' = ⟨K.names, K.waiting, 0⟩) := by
  cases h with
  | nil => exact .inl le_rfl
  | par => exact .inl le_rfl
  | repl => exact .inl le_rfl
  | comm => exact .inl le_rfl
  | test_true => exact .inl le_rfl
  | test_false => exact .inl le_rfl
  | new => exact .inl le_rfl
  | wait => exact .inl (Multiset.le_cons_self _ _)
  | next hne => exact .inr ⟨hne, rfl⟩

variable {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- **The invariant survives every rule but (next).** -/
theorem Transition.starInv {K K' : PreConfig S α Bool} {D : Set (Know S α Bool)}
    (hcl : K.AllClosed) (hI : StarInv hc x ⟨K, D⟩) (h : Transition E K K')
    (hle : K.waiting ≤ K'.waiting) : StarInv hc x ⟨K', D⟩ := by
  cases h with
  | nil =>
    exact ⟨fun P hP => hI.diag P (Multiset.mem_cons_of_mem hP),
      fun P hP => hI.waits P (Multiset.mem_cons_of_mem hP), hI.waiting, hI.knows⟩
  | par =>
    have hd := hI.diag _ (Multiset.mem_cons_self _ _)
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hd.1
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hd.2
        · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hws.1
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hws.2
        · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | repl =>
    have hd := hI.diag _ (Multiset.mem_cons_self _ _)
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hd
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hd
        · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hws
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hws
        · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | comm =>
    have hin := hI.diag _ (Multiset.mem_cons_self _ _)
    have hout := hI.diag _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hwin := hI.waits _ (Multiset.mem_cons_self _ _)
    have hwout := hI.waits _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have htcl := Val.closed_of_subset_empty
      (hcl.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2.1
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact Proc.Diag.substVar hout.2.1 hin.2
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hout.2.2
        · exact hI.diag P (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hP))
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact WaitsStar.substVar htcl hwin
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact hwout
        · exact hI.waits P (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hP))
  | test_true =>
    have hd := hI.diag _ (Multiset.mem_cons_self _ _)
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hd.2.2.1
      · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hws.1
      · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | test_false =>
    have hd := hI.diag _ (Multiset.mem_cons_self _ _)
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hd.2.2.2
      · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hws.2
      · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | new hn hτ hfresh =>
    have hd := hI.diag _ (Multiset.mem_cons_self _ _)
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    have hncl := Val.closed_of_subset_empty
      (fun _ : Bool => by simp [nameTerm] : ∀ _ : Bool,
        ↑(nameTerm hn hτ : Term S α _).varFinset ⊆ (∅ : Set (Sigma α)))
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact Proc.Diag.substVar (Val.diag_const _) hd
      · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact WaitsStar.substVar hncl hws
      · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | wait =>
    have hws := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => hI.diag P (Multiset.mem_cons_of_mem hP),
      fun P hP => hI.waits P (Multiset.mem_cons_of_mem hP), fun P hP => ?_, hI.knows⟩
    rcases Multiset.mem_cons.mp hP with rfl | hP
    · exact hws
    · exact hI.waiting P hP
  | next hne => exact absurd (Multiset.le_zero.mp hle) hne

/-- The same for the open semantics: the message the attacker sends is deducible from a diagonal
knowledge, hence diagonal, and what it receives comes from a diagonal emission. -/
theorem OpenTransition.starInv {I I' : ExtConfig S α Bool}
    (hDcl : ∀ k ∈ I.knows, (Sigma.snd k).Closed) (hcl : I.config.AllClosed)
    (hI : StarInv hc x I) (h : OpenTransition E I I')
    (hle : I.config.waiting ≤ I'.config.waiting) : StarInv hc x I' := by
  cases h with
  | step hstep => exact hstep.starInv hcl hI hle
  | @recv N Pe Pa D τ υ u v z t P₀ ht hv huv =>
    have hin := hI.diag _ (Multiset.mem_cons_self _ _)
    have hwin := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, hI.knows⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact Proc.Diag.substVar (ht.diag hI.knows) hin.2
      · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact WaitsStar.substVar (ht.closed hDcl) hwin
      · exact hI.waits P (Multiset.mem_cons_of_mem hP)
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    have hout := hI.diag _ (Multiset.mem_cons_self _ _)
    have hwout := hI.waits _ (Multiset.mem_cons_self _ _)
    refine ⟨fun P hP => ?_, fun P hP => ?_, hI.waiting, fun k hk => ?_⟩
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hout.2.2
      · exact hI.diag P (Multiset.mem_cons_of_mem hP)
    · rcases Multiset.mem_cons.mp hP with rfl | hP
      · exact hwout
      · exact hI.waits P (Multiset.mem_cons_of_mem hP)
    · rcases hk with rfl | hk
      · exact hout.2.1
      · exact hI.knows k hk

end Steps

end Invariant

/-! ## Lemma 3.11 -/

section Shape

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- The rule (next) is the only open transition that shrinks the waiting multiset, and it leaves
the attacker's knowledge alone. -/
theorem OpenTransition.next_of_not_waiting_le {I I' : ExtConfig S α ι}
    (h : OpenTransition E I I') (hle : ¬ (I.config.waiting ≤ I'.config.waiting)) :
    I'.knows = I.knows ∧ I.config.waiting ≠ 0 ∧
      I'.config = ⟨I.config.names, I.config.waiting, 0⟩ := by
  cases h with
  | step hstep =>
    rcases hstep.waiting_le_or_next with h | ⟨hne, heq⟩
    · exact absurd h hle
    · exact ⟨rfl, hne, heq⟩
  | recv => exact absurd le_rfl hle
  | send => exact absurd le_rfl hle

variable [∀ τ : S.Srt, Infinite (α τ)] {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt}
  {x : α τ₀}

/-- **Lemma 3.11 for the open semantics.** Under the invariant of `P*`, the attacker of Lemma 3.9
has the shape Lemma 3.11 claims. The run splits at its first phase change: before it everything is
diagonal, so the divergence is still to come and the attacker only collects prefixes; the phase
change itself puts the attacker behind a `\pwait`; and after it the configuration can only emit,
so `attacksIn_of_openTransitions` applies. -/
theorem exists_waitShape_of_openTransitions {Ω : Type} {Φ : Ω → PreConfig S α Bool → Prop}
    {Sh Sh1 : Ω → (∀ τ : S.Srt, α τ → Val S α Bool τ) → Finset (Sigma α) →
      Proc S α Unit → Prop}
    {ShW : Ω → (∀ τ : S.Srt, α τ → Val S α Bool τ) → Finset (Sigma α) → Finset S.Op →
      Proc S α Unit → Prop} (hSh : ShapeSpec Sh Sh1 ShW)
    {Inv Inv' : (∀ τ : S.Srt, α τ → Val S α Bool τ) → Finset (Sigma α) →
      ExtConfig S α Bool → Prop}
    (hInv : ∀ (σ σ' : ∀ τ : S.Srt, α τ → Val S α Bool τ) (Dv Dv' : Finset (Sigma α))
      (J J' : ExtConfig S α Bool), OpenTransition E J J' → Dv ⊆ Dv' →
      (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → Inv σ Dv J → Inv σ' Dv' J')
    (hInv' : ∀ (σ σ' : ∀ τ : S.Srt, α τ → Val S α Bool τ) (Dv Dv' : Finset (Sigma α))
      (J J' : ExtConfig S α Bool), OpenTransition E J J' → Dv ⊆ Dv' →
      (∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) → Inv' σ Dv J → Inv' σ' Dv' J')
    (hbridge : ∀ (σ : ∀ τ : S.Srt, α τ → Val S α Bool τ) (Dv : Finset (Sigma α))
      (J J' : ExtConfig S α Bool), Names σ Dv J.knows → StarInv hc x J → Inv σ Dv J →
      J'.config = ⟨J.config.names, J.config.waiting, 0⟩ → J'.knows = J.knows → Inv' σ Dv J')
    (hpub : Kinds.Pub c) {I I' : ExtConfig S α Bool} (hsteps : OpenTransitions E I I')
    (hdiv : OpenDiverges E I') :
    ∀ (σ : ∀ τ : S.Srt, α τ → Val S α Bool τ) (Dv : Finset (Sigma α)), Names σ Dv I.knows →
      I.config.AllClosed → StarInv hc x I → Inv σ Dv I →
      ∃ (σ' : ∀ τ : S.Srt, α τ → Val S α Bool τ) (Dv' : Finset (Sigma α)) (F : Finset S.Op),
        Names σ' Dv' I'.knows ∧ I'.OnlyEmits ∧ Inv' σ' Dv' I' ∧
        ∀ (ω : Ω) (P' : Proc S α Unit), AttacksTo E σ' Dv' I' (Φ ω) P' →
          Sh ω σ' Dv' P' → ∃ P : Proc S α Unit, AttacksTo E σ Dv I (Φ ω) P ∧
            ShW ω σ Dv F P := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => intro σ Dv _ _ hSI _; exact absurd hdiv (not_openDiverges_of_diag hSI.toDiag)
  | @head I₀ I₁ hstep hrest ih =>
    intro σ Dv hN hcl hSI hinv
    rcases Classical.em (I₀.config.waiting ≤ I₁.config.waiting) with hle | hle
    · obtain ⟨σ', Dv', hN', hsub, hagree, hpull⟩ := locSound_step hN hcl hstep
      have hSI' : StarInv hc x I₁ := hstep.starInv hN.closed hcl hSI hle
      obtain ⟨σ'', Dv'', F, hN'', hOE'', hinv'', htr⟩ := ih σ' Dv' hN'
        (hstep.allClosed hN.closed hcl) hSI' (hInv σ σ' Dv Dv' _ _ hstep hsub hagree hinv)
      have hdiag' : ∀ z ∈ Dv', Val.Diag (σ' z.1 z.2) := fun z hz =>
        hSI'.knows ⟨z.1, σ' z.1 z.2⟩ (hN'.mem z hz)
      rcases hpull with hid | ⟨τ₁, υ₁, u, v, hout⟩ | ⟨τ₂, υ₂, u, y, hinp⟩ | ⟨hne, heq, -⟩
      · refine ⟨σ'', Dv'', F, hN'', hOE'', hinv'', fun ω P' hP' hsh => ?_⟩
        obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
        exact ⟨P₁, hid _ P₁ hP₁, hSh.monoW hsub hagree hsh₁⟩
      · refine ⟨σ'', Dv'', F ∪ termSymbols (u ()) ∪ termSymbols (v ()), hN'', hOE'', hinv'',
          fun ω P' hP' hsh => ?_⟩
        obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
        refine ⟨.output u v P₁, hout _ P₁ hP₁,
          hSh.out u v ?_ ?_ ?_ (hSh.monoW hsub hagree hsh₁)⟩
        · exact fun f hf => Finset.mem_union_left _ (Finset.mem_union_left _ hf)
        · exact fun f hf => Finset.mem_union_left _ (Finset.mem_union_right _ hf)
        · exact fun f hf => Finset.mem_union_right _ hf
      · refine ⟨σ'', Dv'', F, hN'', hOE'', hinv'', fun ω P' hP' hsh => ?_⟩
        obtain ⟨P₁, hP₁, hsh₁⟩ := htr ω P' hP' hsh
        obtain ⟨hy, hdata⟩ := hinp _ P₁ hP₁
        exact ⟨.input u y P₁, hdata, hSh.inpW u y hsub hagree hP₁.1 hdiag' hy hsh₁⟩
      · rw [heq] at hle
        exact absurd (Multiset.le_zero.mp hle) hne
    · obtain ⟨hknows, -, heq⟩ := hstep.next_of_not_waiting_le hle
      have hOE : I₁.OnlyEmits := by
        refine ⟨fun P hP => ?_, by rw [heq]⟩
        rw [heq] at hP
        exact (hSI.waiting P hP).onlyEmits hpub
      have hN₁ : Names σ Dv I₁.knows := by rw [hknows]; exact hN
      have hD₁ : ∀ k ∈ I₁.knows, Val.Diag (Sigma.snd k) := by rw [hknows]; exact hSI.knows
      obtain ⟨σ'', Dv'', hN'', hOE'', hinv'', htr⟩ := attacksIn1_of_openTransitions hSh hInv'
        hrest hdiv σ Dv hN₁ (hstep.allClosed hN.closed hcl) hOE hD₁
        (hbridge σ Dv I₀ I₁ hN hSI hinv heq hknows)
      refine ⟨σ'', Dv'', ∅, hN'', hOE'', hinv'', fun Φ P' hP' hsh => ?_⟩
      obtain ⟨P₁, ⟨h1, h2, h3, h4⟩, hsh₁⟩ := htr Φ P' hP' hsh
      refine ⟨.wait P₁, attacksTo_wait (K := I₀.config) (D := I₀.knows)
        ⟨h1, h2, h3, ?_⟩, hSh.wait hsh₁⟩
      rw [heq] at h4
      exact h4

/-- **Lemma 3.11**, from the open semantics: if `ℐ(𝒦(P*))` reaches a divergent configuration then
a single sequential public closed process of the shape `WaitShape` makes `𝒦(P*)` diverge. -/
theorem exists_waitShape_attacker (hpub : Kinds.Pub c) {K : PreConfig S α Bool}
    (hcl : K.AllClosed) (hSI : StarInv hc x (ExtConfig.of K))
    (h : OpenDivergesStar E (ExtConfig.of K)) :
    ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧ WaitShape P ∧
      DivergesStar E ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α Bool).comp K) := by
  obtain ⟨I', hsteps, hdiv⟩ := h
  obtain ⟨σ', Dv', -, hN', hOE', -, htr⟩ :=
    exists_waitShape_of_openTransitions shapeSpec_inputShape (Φ := fun _ => Diverges E)
      (Inv := fun _ _ _ => True) (Inv' := fun _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ => trivial) hpub hsteps hdiv (dsubstVars S α Bool) ∅
      ⟨hist_dsubstVars, by simp, by simp⟩ hcl hSI trivial
  obtain ⟨Pb, hPb, hshapeb⟩ := locSoundIn_diverges hN' hOE' hdiv
  obtain ⟨P, ⟨hfv, -, hpubP, hd⟩, hshape⟩ := htr () Pb hPb hshapeb
  refine ⟨P, ?_, hpubP, hshape, ?_⟩
  · rw [Proc.closed_iff]
    simpa using hfv
  · rwa [Proc.dinst_dsubstVars] at hd

/-- **Lemma 3.11.** Whatever public *closed* configuration `ℒ` makes the double configuration of
`P*` diverge, a single sequential public closed process of the shape
`C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]` does too. -/
theorem exists_waitShape_attacker_of_divergesStar (hinf : PubConstsInfinite S)
    (hfreenm : FreeNames E) (hpubfree : ∀ d : S.Op, Kinds.Pub d → S.arity d = 0 → FreeSem E d)
    (hpub : Kinds.Pub c) {K : PreConfig S α Bool} (hsimple : K.SimpleNames) (hcl : K.AllClosed)
    (hnm : K.AllNamesIn) (hSI : StarInv hc x (ExtConfig.of K)) {L : PreConfig S α Unit}
    (hL : L.Public) (hLcl : (diag L).AllClosed) (h : DivergesStar E ((diag L).comp K)) :
    ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧ WaitShape P ∧
      DivergesStar E ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α Bool).comp K) :=
  exists_waitShape_attacker hpub hcl hSI
    ((divergesStar_iff_openDivergesStar hinf hfreenm hpubfree hsimple hcl hnm).mp
      ⟨L, hL, hLcl, h⟩)

/-- **Lemma 3.11**, from the hypothesis it is stated with: if *some* public configuration makes
the double configuration of `P*` diverge — which is what `fst(P*) ≉diff snd(P*)` says — then a
single sequential one of the shape `C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]` does. -/
theorem exists_waitShape_of_not_noDiv (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ d : S.Op, Kinds.Pub d → S.arity d = 0 → FreeSem E d) (hpub : Kinds.Pub c)
    {K : PreConfig S α Bool} (hsimple : K.SimpleNames) (hcl : K.AllClosed)
    (hnm : K.AllNamesIn) (hSI : StarInv hc x (ExtConfig.of K)) (h : ¬ NoDiv E K) :
    ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧ WaitShape P ∧
      DivergesStar E ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α Bool).comp K) := by
  obtain ⟨L, hL, hLcl, hdiv⟩ : ∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
      DivergesStar E ((diag L).comp K) := by
    by_contra hcon
    exact h fun L hL hLcl hd => hcon ⟨L, hL, hLcl, hd⟩
  exact exists_waitShape_attacker_of_divergesStar hinf hfreenm hpubfree hpub hsimple hcl hnm
    hSI hL (by exact ⟨fun P hP => by
        obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.mp hP
        exact Proc.ClosedIn.map _ (hLcl.1 R hR),
      fun P hP => by
        obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.mp hP
        exact Proc.ClosedIn.map _ (hLcl.2 R hR)⟩) hdiv

end Shape

section Star311

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {c : S.Op} {hc : S.arity c = 0}
  {C : Ctx S α Unit} {Q : Proc S α Unit} {τ : S.Srt} {t : Val S α Unit τ} {x : α τ}

/-- **`𝒦(P*)` satisfies the invariant.** This is where Definition 3.9's hypotheses are used: `C`
and `Q` are in one phase, so the only `\pwait` of `P*` is the one it adds, and `x ∉ var(t)`, so
what sits behind it is not diagonal. -/
theorem starInv_starConfig (hC : C.NoWait) (hQ : Q.NoWait)
    (hx : (⟨τ, x⟩ : Sigma α) ∉ (t ()).varFinset) :
    StarInv hc x (ExtConfig.of (starConfig hc C Q t x)) where
  diag := diag_starConfig
  waits P hP := by
    obtain rfl := Multiset.mem_singleton.mp hP
    exact (hC.map _).waitsStar_fill ⟨(hQ.map _).waitsStar, ⟨t (), hx, rfl⟩⟩
  waiting P hP := absurd hP (by simp [starConfig])
  knows k hk := absurd hk (by simp)

/-- **Lemma 3.11 for Definition 3.9's `P*`.** If the secret `t` is not hidden off-line from the
point `Q` in `P = C[Q]` with respect to `≈diff`, then some *single sequential* public closed
process of the shape `C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]` — emissions and
receptions, then one `\pwait`, then at least one reception and a test — makes the double
configuration of `P*` diverge.

The hypotheses are Definition 3.9's: `c` is a public constant, `P = C[Q]` is closed and in one
phase, and `x ∉ var(t)`. Two more come from the convention of §3.1.4 that the double configuration
restricts *simple* names: the two projections of `P*` must mention the same names, which they do as
soon as the names of the secret occur in the protocol. -/
theorem exists_waitShape_of_not_hiddenOffline [∀ τ' : S.Srt, Infinite (α τ')] {E : Rules S α}
    (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ d : S.Op, Kinds.Pub d → S.arity d = 0 → FreeSem E d) (hpub : Kinds.Pub c)
    (hC : C.NoWait) (hQ : Q.NoWait) (hx : (⟨τ, x⟩ : Sigma α) ∉ (t ()).varFinset)
    (hclosed : (starProc hc C Q t x).Closed)
    (hnamesIn : (starProc hc C Q t x).NamesIn fun _ => procNames (starProc hc C Q t x).fst)
    (hnames : procNames (starProc hc C Q t x).fst = procNames (starProc hc C Q t x).snd)
    (h : ¬ HiddenOffline (DiffEquiv E) hc C Q t x) :
    ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧ WaitShape P ∧
      DivergesStar E ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α Bool).comp
        (starConfig hc C Q t x)) := by
  refine exists_waitShape_of_not_noDiv hinf hfreenm hpubfree hpub (fun _ _ => rfl)
    ⟨fun P hP => ?_, by simp [starConfig]⟩ ⟨fun P hP => ?_, by simp [starConfig]⟩
    (starInv_starConfig hC hQ hx) (not_noDiv_starConfig hnames h)
  · obtain rfl := Multiset.mem_singleton.mp hP
    exact hclosed
  · obtain rfl := Multiset.mem_singleton.mp hP
    exact hnamesIn

end Star311

/-! ## Towards Proposition 3.6

Proposition 3.6 says the four equivalences give the same notion of off-line hiding. By
Theorem 3.4 only `≈may ⊆ ≈diff` is at issue, and the thesis proves it by contraposition: from
`P₁* ≉diff P₂*`, Lemma 3.11 gives an attacker
`L = C_L[\pwait. c(x₁) … c(xₙ). if u = v then 0 else 0]`, and the may-test is `L` with the final
test replaced by
`if u = v \pand u' ≠ v' \pthen d̄⟨⟩ \pelse 0`, where `d` is a fresh public constant and
`(u', v')` is `(u, v)` with the received values replaced by names `y₁ … yₙ` the attacker creates
itself. On `P₁*` the receptions deliver the secret, the test `u = v` succeeds and `u' ≠ v'` holds
because the *other* component of Lemma 3.11's divergence is a family of fresh names; on `P₂*` the
receptions deliver fresh names too, so the two halves of the test say the same thing and it can
never succeed.

Both halves rest on the same fact about terms, which is what this section proves: a *public* test
cannot tell one family of fresh names from another. What remains of Proposition 3.6 is the
bookkeeping around it — exposing the configuration the run of `L | P*` reaches, which needs
Lemma 3.9's conclusion strengthened from "the run diverges" to "the run reaches a configuration
where the attacker's test is about to fire", and the closing substitution discussed in
`Specification.OpenShape`, which is what turns `P₁* ≉diff P₂*` into Lemma 3.11's hypothesis. -/

section Prop36

/-- Substitutions that agree on a term's variables give the same result. -/
theorem subst_eq_of_eq_on_varFinset [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ)
    {θ θ' : Subst S α α} (h : ∀ z ∈ t.varFinset, θ z.1 z.2 = θ' z.1 z.2) :
    t.subst θ = t.subst θ' := by
  induction t with
  | var x => exact h ⟨_, x⟩ (by simp)
  | app f hf ts ih =>
    rw [Term.subst_app, Term.subst_app]
    refine congrArg _ (funext fun i => ih i fun z hz => h z ?_)
    simp only [Term.varFinset_app, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, hz⟩

variable [Kinds S]

/-- A public term contains no name, so no symbol a name-replacement touches. -/
theorem notOccursAny_of_pubTerm {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hnm : ∀ f, Replaced g f → Kinds.Nm f) {τ : S.Srt} {M : Term S α τ} (hM : PubTerm M) :
    ¬ OccursAny (Replaced g) M := by
  rintro ⟨f, hf, hocc⟩
  exact Kinds.nm_not_pub f (hnm f hf) (hM f hocc)

variable [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

/-- **A public test that succeeds on the names a run created succeeds on anything.** Names are
free in `E`, so replacing them by arbitrary terms preserves `=ᴱ` (chapter 2's
`conv_replaceConsts`), and a public term has no name of its own for the replacement to disturb.
This is the whole of Proposition 3.6's equational argument:

* it makes the test unsatisfiable on `P₂*`, where the values the attacker receives *are* names, so
  that `u = v` forces `u' = v'`;
* read contrapositively, it carries the failure of the test on the fresh-name component of
  Lemma 3.11's divergence over to `u' ≠ v'`, which is what makes the test fire on `P₁*`;
* and it rules out the wrong orientation of that divergence, since a test that succeeded on the
  fresh names would succeed on the secret too. -/
theorem conv_subst_replaceConsts (hfree : FreeNames E)
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} (hnm : ∀ f, Replaced g f → Kinds.Nm f)
    {τ : S.Srt} {M M' : Term S α τ} (hM : PubTerm M) (hM' : PubTerm M') (θ : Subst S α α)
    (h : Conv E (M.subst θ) (M'.subst θ)) :
    Conv E (M.subst fun υ z => replaceConsts g (θ υ z))
      (M'.subst fun υ z => replaceConsts g (θ υ z)) := by
  rw [← replaceConsts_subst (notOccursAny_of_pubTerm hnm hM),
    ← replaceConsts_subst (notOccursAny_of_pubTerm hnm hM')]
  exact conv_replaceConsts (fun f hf => hfree f (hnm f hf)) h

/-- The history is *reducible* when replacing names turns each of its second components into the
corresponding first one. After the phase change of `P*` this is what the history looks like: the
attacker has received `diff[tᵢ, nᵢ]` for names `nᵢ` occurring nowhere else, so replacing each `nᵢ`
by `tᵢ` turns the second projection of the history into the first. Before the phase change the
history is diagonal, and the replacement has nothing to do. -/
def HistReducible [DecidableEq (Sigma α)] (σ : ∀ τ : S.Srt, α τ → Val S α Bool τ)
    (Dv : Finset (Sigma α)) : Prop :=
  ∃ g : ∀ f : S.Op, Option (Term S α (S.resSort f)),
    (∀ f, Replaced g f → Kinds.Nm f) ∧
    ∀ z ∈ Dv, replaceConsts g (σ z.1 z.2 false) = σ z.1 z.2 true

/-- **Lemma 3.11's divergence points the right way.** The test it exhibits succeeds on the
component that publishes the secret and fails on the one that publishes a fresh name. It could not
be the other way round: if the test succeeded on the fresh names, replacing each of them by the
secret it stands for — names are free in `E` — would make it succeed on the secret too, and then
the two components would agree, which is not a divergence. -/
theorem conv_true_and_not_conv_false [DecidableEq (Sigma α)] (hfree : FreeNames E)
    {σ : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv : Finset (Sigma α)}
    (hred : HistReducible σ Dv) {τ : S.Srt} {M M' : Term S α τ} (hM : PubTerm M)
    (hM' : PubTerm M') (hMvar : ↑M.varFinset ⊆ (↑Dv : Set (Sigma α)))
    (hM'var : ↑M'.varFinset ⊆ (↑Dv : Set (Sigma α)))
    (hdiv : Val.Div E (dsubst σ M) (dsubst σ M')) :
    Conv E (dsubst σ M true) (dsubst σ M' true) ∧
      ¬ Conv E (dsubst σ M false) (dsubst σ M' false) := by
  obtain ⟨g, hnm, hg⟩ := hred
  have hfalse : ¬ Conv E (dsubst σ M false) (dsubst σ M' false) := by
    intro hc
    refine hdiv.1 fun i => ?_
    have h := conv_subst_replaceConsts hfree hnm hM hM' (fun υ z => σ υ z false) hc
    rw [subst_eq_of_eq_on_varFinset M (θ' := fun υ z => σ υ z true)
        (fun z hz => hg z (hMvar (by simpa using hz))),
      subst_eq_of_eq_on_varFinset M' (θ' := fun υ z => σ υ z true)
        (fun z hz => hg z (hM'var (by simpa using hz)))] at h
    cases i with
    | true => exact h
    | false => exact hc
  refine ⟨?_, hfalse⟩
  by_contra hc
  exact hdiv.2 fun i => by cases i with | true => exact hc | false => exact hfalse

/-- **A public test cannot tell one family of fresh names from another.** A public term contains
no name — names are not public — so a renaming leaves the test itself alone and only permutes what
is substituted into it; and `=ᴱ` is stable under renaming (Lemma 3.3). This is both halves of
Proposition 3.6's argument: applied to the names a run created and the ones the attacker creates
itself, it turns the failure of the test on one component of Lemma 3.11's divergence into the
failure of the *primed* test, and it makes the primed conjunction unsatisfiable on `P₂*`. -/
theorem conv_subst_rename_iff (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {M M' : Term S α τ} (hM : PubTerm M) (hM' : PubTerm M') (θ : Subst S α α) :
    Conv E (M.subst fun υ z => renameTerm ρ (θ υ z))
        (M'.subst fun υ z => renameTerm ρ (θ υ z))
      ↔ Conv E (M.subst θ) (M'.subst θ) := by
  have h1 : renameTerm ρ (M.subst θ) = M.subst fun υ z => renameTerm ρ (θ υ z) := by
    rw [renameTerm_subst, renameTerm_of_pub ρ hM]
  have h2 : renameTerm ρ (M'.subst θ) = M'.subst fun υ z => renameTerm ρ (θ υ z) := by
    rw [renameTerm_subst, renameTerm_of_pub ρ hM']
  rw [← h1, ← h2]
  exact conv_renameTerm_iff ρ hfree

/-- The same for values, which is the form Lemma 3.11's divergence comes in: the two components
of a `diff` between a secret and a fresh name. -/
theorem eqv_dsubst_rename_iff (ρ : Renaming S) (hfree : FreeNames E) {τ : S.Srt}
    {M M' : Term S α τ} (hM : PubTerm M) (hM' : PubTerm M')
    (σ : ∀ υ : S.Srt, α υ → Val S α ι υ) :
    Val.Eqv E (dsubst (fun υ z => Val.rename ρ (σ υ z)) M)
        (dsubst (fun υ z => Val.rename ρ (σ υ z)) M')
      ↔ Val.Eqv E (dsubst σ M) (dsubst σ M') := by
  constructor
  · intro h i
    exact (conv_subst_rename_iff ρ hfree hM hM' (fun υ z => σ υ z i)).mp (h i)
  · intro h i
    exact (conv_subst_rename_iff ρ hfree hM hM' (fun υ z => σ υ z i)).mpr (h i)

end Prop36


/-! ## What the emitting phase looks like

Proposition 3.6 needs more about the phase after the phase change than `Proc.OnlyEmits` says: it
needs to know that each value the attacker receives there is a `diff` whose second component is a
*name*, and which secret that name stands for. `StarEmitting` records it, and the trick that makes
the bookkeeping light is to register the name when the `new` creates it — where the rule's own
freshness condition says the name is new — rather than when the emission is consumed.
-/

section Emitting

section Repl

variable [DecidableEq S.Op]

/-- Extending a constant-replacement at one symbol. -/
noncomputable def replUpdate (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) (n : S.Op)
    (s : Term S α (S.resSort n)) : ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : n = f then some (congrArg (fun m => Term S α (S.resSort m)) h ▸ s) else g f

@[simp] theorem replUpdate_self (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) (n : S.Op)
    (s : Term S α (S.resSort n)) : replUpdate g n s n = some s := by simp [replUpdate]

theorem replUpdate_of_ne (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) (n : S.Op)
    (s : Term S α (S.resSort n)) {f : S.Op} (h : n ≠ f) : replUpdate g n s f = g f := by
  simp [replUpdate, h]

theorem replaced_replUpdate {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {n : S.Op}
    {s : Term S α (S.resSort n)} {f : S.Op} (h : Replaced (replUpdate g n s) f) :
    f = n ∨ Replaced g f := by
  by_cases hf : n = f
  · exact .inl hf.symm
  · rw [Replaced, replUpdate_of_ne g n s hf] at h
    exact .inr h

/-- A replacement that does not touch the symbols of a term leaves it alone. -/
theorem replaceConsts_replUpdate_of_not_occurs
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {n : S.Op}
    {s : Term S α (S.resSort n)} {τ : S.Srt} {t : Term S α τ} (h : ¬ Occurs n t) :
    replaceConsts (replUpdate g n s) t = replaceConsts g t :=
  replaceConsts_congr fun _ hf => replUpdate_of_ne g n s fun hfn => h (hfn ▸ hf)

end Repl

section Subst

variable [Kinds S]

/-- Replacing a name: what the replacement says it is. -/
theorem replaceConsts_nameTerm {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {n : S.Op}
    (hn : Kinds.Nm n) {τ : S.Srt} (hτ : S.resSort n = τ)
    {u : Term S α (S.resSort n)} (hg : g n = some u) :
    replaceConsts g (nameTerm hn hτ : Term S α τ) = hτ ▸ u :=
  replaceConsts_app_some hg hτ _

end Subst

section SubstVar

variable [DecidableEq (Sigma α)]

/-- Substituting for a variable a term does not touch does nothing. -/
theorem subst_substVar_eq_self {υ : S.Srt} {y : α υ} {t : Term S α υ} {τ : S.Srt}
    {s : Term S α τ} (h : (⟨υ, y⟩ : Sigma α) ∉ s.varFinset) :
    s.subst (Term.substVar y t) = s := by
  rw [subst_eq_of_eq_on_varFinset s (θ' := fun _ z => Term.var z)
    (fun z hz => Term.substVar_of_ne y t z.2 fun hc => h (hc ▸ hz))]
  induction s with
  | var z => rfl
  | app f hf ts ih =>
    rw [Term.subst_app]
    exact congrArg _ (funext fun i => ih i fun hc => h (by
      simp only [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hc⟩))

end SubstVar

section Star

variable [Kinds S] [DecidableEq (Sigma α)]
  {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- A process a phase change of `P*` promotes, after any number of steps: the emission of the
secret on the public constant `c`, before or after its `new` has fired, or the empty process the
emission leaves behind. `N₀` bounds the secret's own names — they are the names of the phase
change — and `g` records, for each name a `new` has created, the secret it stands for. -/
inductive StarEmitting {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀)
    (N₀ : Finset S.Op) (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) :
    Proc S α Bool → Prop
  | /-- The emission is over. -/
    nil : StarEmitting hc x N₀ g .nil
  | /-- The name is still to be created. -/
    new {s : Term S α τ₀} (hx : (⟨τ₀, x⟩ : Sigma α) ∉ s.varFinset)
      (hs : Specification.NamesIn N₀ s) :
      StarEmitting hc x N₀ g
        (.new x (.output (fun _ => constTerm hc rfl) (diffVal s (.var x)) .nil))
  | /-- The name has been created, and `g` says which secret it stands for. -/
    out {s : Term S α τ₀} (hs : Specification.NamesIn N₀ s) {n : S.Op} (hn : Kinds.Nm n)
      (hτ : S.resSort n = τ₀) (hg : replaceConsts g (nameTerm hn hτ : Term S α τ₀) = s) :
      StarEmitting hc x N₀ g
        (.output (fun _ => constTerm hc rfl) (diffVal s (nameTerm hn hτ)) .nil)

/-- The invariant the extended configuration satisfies after the phase change of `P*`: every
running process is an emission of the secret, nothing waits, and everything the attacker knows is a
`diff` whose second component the replacement `g` turns into the first. -/
structure EmitInv {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀) (N₀ : Finset S.Op)
    (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) (I : ExtConfig S α Bool) : Prop where
  /-- Every running process is an emission of the secret. -/
  running : ∀ P ∈ I.config.running, StarEmitting hc x N₀ g P
  /-- Nothing waits, so the phase cannot change again. -/
  waiting : I.config.waiting = 0
  /-- The names of the configuration are restricted. -/
  namesIn : I.config.AllNamesIn
  /-- And they include the names of the phase change. -/
  base : ∀ i, N₀ ⊆ I.config.names i
  /-- Only names are replaced. -/
  replNm : ∀ f, Replaced g f → Kinds.Nm f
  /-- Replacing them turns the second projection of what the attacker knows into the first. -/
  knowsRepl : ∀ k ∈ I.knows, replaceConsts g (Sigma.snd k false) = Sigma.snd k true
  /-- What the attacker knows is restricted. -/
  knowsNames : ∀ k ∈ I.knows, Val.NamesIn I.config.names (Sigma.snd k)
  /-- And its first projection was already there at the phase change. -/
  knowsBase : ∀ k ∈ I.knows, Specification.NamesIn N₀ (Sigma.snd k true)

/-- An emitting process can only emit. -/
theorem StarEmitting.onlyEmits {N₀ : Finset S.Op}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} (hpub : Kinds.Pub c) {P : Proc S α Bool}
    (h : StarEmitting hc x N₀ g P) : P.OnlyEmits := by
  cases h with
  | nil => trivial
  | new => exact ⟨deducible_constTerm hc hpub _, trivial⟩
  | out => exact ⟨deducible_constTerm hc hpub _, trivial⟩

theorem EmitInv.onlyEmits {N₀ : Finset S.Op}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} (hpub : Kinds.Pub c)
    {I : ExtConfig S α Bool} (hI : EmitInv hc x N₀ g I) : I.OnlyEmits :=
  ⟨fun P hP => (hI.running P hP).onlyEmits hpub, hI.waiting⟩

/-- **The invariant of the emitting phase makes the history reducible**, which is what orients
Lemma 3.11's divergence and what Proposition 3.6's test is built on. -/
theorem EmitInv.histReducible {N₀ : Finset S.Op}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {I : ExtConfig S α Bool}
    (hI : EmitInv hc x N₀ g I) {σ : ∀ τ : S.Srt, α τ → Val S α Bool τ}
    {Dv : Finset (Sigma α)} (hN : Names σ Dv I.knows) : HistReducible σ Dv :=
  ⟨g, hI.replNm, fun z hz => hI.knowsRepl ⟨z.1, σ z.1 z.2⟩ (hN.mem z hz)⟩

/-- **The invariant of the emitting phase holds right after the phase change.** What the phase
change promotes is what sat behind the `\pwait`s, and nothing has been created yet, so the
replacement is empty and the first and second projections of what the attacker knows still
agree. -/
theorem emitInv_of_starInv {J J' : ExtConfig S α Bool} (hSI : StarInv hc x J)
    (hnm : J.config.AllNamesIn)
    (hkn : ∀ k ∈ J.knows, Val.NamesIn J.config.names (Sigma.snd k))
    (hsimple : J.config.SimpleNames)
    (heq : J'.config = ⟨J.config.names, J.config.waiting, 0⟩) (hknows : J'.knows = J.knows) :
    EmitInv hc x (J.config.names true) (fun _ => none) J' where
  running P hP := by
    rw [heq] at hP
    obtain ⟨s, hx, rfl⟩ := hSI.waiting P hP
    refine .new hx fun n hn hocc => ?_
    refine (hnm.2 _ hP).2.1 true n hn ?_
    rw [diffVal_true]
    exact hocc
  waiting := by rw [heq]
  namesIn := by
    refine ⟨fun P hP => ?_, fun P hP => absurd hP (by rw [heq]; simp)⟩
    rw [heq] at hP ⊢
    exact hnm.2 P hP
  base i := by rw [heq]; exact (hsimple true i).subset
  replNm f hf := absurd hf (by simp [Replaced])
  knowsRepl k hk := by
    rw [hknows] at hk
    rw [replaceConsts_eq_self fun _ _ => rfl]
    exact (hSI.knows k hk) false true
  knowsNames k hk i := by
    rw [hknows] at hk
    rw [heq]
    exact hkn k hk i
  knowsBase k hk := by
    rw [hknows] at hk
    exact fun n hn hocc => (hsimple true true) ▸ hkn k hk true n hn hocc

variable [DecidableEq S.Op] {E : Rules S α}

/-- Growing `g` at a name the configuration does not yet restrict keeps the description valid. -/
theorem StarEmitting.replUpdate {N₀ : Finset S.Op}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {m : S.Op}
    {u : Term S α (S.resSort m)} {N : Bool → Finset S.Op} (hm : ∀ i, m ∉ N i)
    {P : Proc S α Bool} (h : StarEmitting hc x N₀ g P) (hnames : P.NamesIn N) :
    StarEmitting hc x N₀ (Specification.replUpdate g m u) P := by
  cases h with
  | nil => exact .nil
  | new hx hs => exact .new hx hs
  | @out s hs n hn hτ hg =>
    refine .out hs hn hτ ?_
    have hnm : n ∈ N false := hnames.2.1 false n hn (by
      rw [diffVal_false]
      exact occurs_constTerm (Kinds.nm_arity n hn) hτ)
    rw [replaceConsts_replUpdate_of_not_occurs (n := m) (fun hocc => hm false (by
      rwa [eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ hocc]))]
    exact hg


/-- **The invariant of the emitting phase survives an open transition.** The rules that need a
reception, a test or a `\pwait` cannot fire, and neither can (next); (new) registers the name it
creates, which its own freshness condition makes new to `g`, and (send) publishes an emission whose
second component `g` already knows how to replace. -/
theorem OpenTransition.emitInv {N₀ : Finset S.Op}
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {I I' : ExtConfig S α Bool}
    (hI : EmitInv hc x N₀ g I) (h : OpenTransition E I I') :
    ∃ g' : ∀ f : S.Op, Option (Term S α (S.resSort f)), EmitInv hc x N₀ g' I' := by
  cases h with
  | @step K K' D hstep =>
    cases hstep with
    | @nil N Pe Pa =>
      exact ⟨g, fun P hP => hI.running P (Multiset.mem_cons_of_mem hP), hI.waiting,
        Transition.allNamesIn (E := E) .nil hI.namesIn, hI.base, hI.replNm, hI.knowsRepl,
        hI.knowsNames, hI.knowsBase⟩
    | par => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | repl => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | comm => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | test_true => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | test_false =>
      exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | wait => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
    | @next N Pe Pa hne => exact absurd hI.waiting hne
    | @new N Pe Pa τ z P₀ n hn hτ hfresh =>
      have hstar := hI.running _ (Multiset.mem_cons_self _ _)
      cases hstar with
      | @new s hx hs =>
        subst hτ
        refine ⟨Specification.replUpdate g n s, fun P hP => ?_, hI.waiting,
          Transition.allNamesIn (E := E) (.new hn rfl hfresh) hI.namesIn,
          fun i => (hI.base i).trans (Finset.subset_insert _ _), fun f hf => ?_,
          fun k hk => ?_, fun k hk i => ?_, hI.knowsBase⟩
        · rcases Multiset.mem_cons.mp hP with rfl | hP
          · have hsub : (Proc.output (fun _ : Bool => constTerm hc rfl)
                  (diffVal s (Term.var x)) Proc.nil).substVar x
                (fun _ : Bool => nameTerm hn rfl)
                = Proc.output (fun _ => constTerm hc rfl)
                  (diffVal s (nameTerm hn rfl)) Proc.nil := by
              refine congrArg₂ (fun u v => Proc.output u v Proc.nil) ?_ ?_
              · funext i
                simp only [Val.substVar, constTerm_subst]
              · funext i
                cases i with
                | true => simp only [Val.substVar, diffVal_true, subst_substVar_eq_self hx]
                | false => simp only [Val.substVar, diffVal_false, Term.subst, Term.substVar_self]
            rw [hsub]
            exact .out hs hn rfl (by
              rw [replaceConsts_nameTerm hn rfl (Specification.replUpdate_self g n s)])
          · exact (hI.running P (Multiset.mem_cons_of_mem hP)).replUpdate hfresh
              (hI.namesIn.1 P (Multiset.mem_cons_of_mem hP))
        · rcases replaced_replUpdate hf with rfl | hf'
          · exact hn
          · exact hI.replNm f hf'
        · rw [Specification.replaceConsts_replUpdate_of_not_occurs
            (fun hocc => hfresh false (hI.knowsNames k hk false n hn hocc))]
          exact hI.knowsRepl k hk
        · exact fun m hm hocc => Finset.mem_insert_of_mem (hI.knowsNames k hk i m hm hocc)
  | recv => exact absurd (hI.running _ (Multiset.mem_cons_self _ _)) (by rintro h; cases h)
  | @send N Pe Pa D τ υ u v t Q hv huv =>
    have hstar := hI.running _ (Multiset.mem_cons_self _ _)
    cases hstar with
    | @out s hs n hn hτ hg =>
      refine ⟨g, fun P hP => ?_, hI.waiting, ⟨fun P hP => ?_, hI.namesIn.2⟩,
        hI.base, hI.replNm, fun k hk => ?_, fun k hk i => ?_, fun k hk => ?_⟩
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · exact .nil
        · exact hI.running P (Multiset.mem_cons_of_mem hP)
      · rcases Multiset.mem_cons.mp hP with rfl | hP
        · trivial
        · exact hI.namesIn.1 P (Multiset.mem_cons_of_mem hP)
      · rcases hk with rfl | hk'
        · exact hg
        · exact hI.knowsRepl k hk'
      · rcases hk with rfl | hk'
        · exact (hI.namesIn.1 _ (Multiset.mem_cons_self _ _)).2.1 i
        · exact hI.knowsNames k hk' i
      · rcases hk with rfl | hk'
        · exact hs
        · exact hI.knowsBase k hk'

end Star

end Emitting

/-! ## The invariants Proposition 3.6 threads through the two phases -/

section Threading

variable [Kinds S] [DecidableEq (Sigma α)] {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt}
  {x : α τ₀}

/-- What the *first* phase preserves: Definition 3.1's two halves, and the convention that the
double configuration restricts simple names. -/
def PreHist (_σ : ∀ τ : S.Srt, α τ → Val S α Bool τ) (_Dv : Finset (Sigma α))
    (I : ExtConfig S α Bool) : Prop :=
  I.config.AllNamesIn ∧ (∀ k ∈ I.knows, Val.NamesIn I.config.names (Sigma.snd k)) ∧
    I.config.SimpleNames

/-- What the *emitting* phase preserves: the description of the configuration, and the split of
the history into the diagonal part learned before the phase change and the values published
since. -/
def EmitHist (hc : S.arity c = 0) (x : α τ₀) (σ : ∀ τ : S.Srt, α τ → Val S α Bool τ)
    (Dv : Finset (Sigma α)) (I : ExtConfig S α Bool) : Prop :=
  (∃ (N₀ : Finset S.Op) (g : ∀ f : S.Op, Option (Term S α (S.resSort f))),
      EmitInv hc x N₀ g I) ∧
    ∃ Dpre : Finset (Sigma α), Dpre ⊆ Dv ∧ ∀ z ∈ Dpre, Val.Diag (σ z.1 z.2)

/-- **The bridge at the phase change.** What the first phase guarantees turns into what the
emitting phase needs: the promoted processes are the emissions of the secret, and the history so
far is diagonal because everything the attacker knew was. -/
theorem emitHist_of_preHist {σ : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv : Finset (Sigma α)}
    {J J' : ExtConfig S α Bool} (hN : Names σ Dv J.knows) (hSI : StarInv hc x J)
    (hI : PreHist σ Dv J) (heq : J'.config = ⟨J.config.names, J.config.waiting, 0⟩)
    (hknows : J'.knows = J.knows) : EmitHist hc x σ Dv J' :=
  ⟨⟨J.config.names true, fun _ => none,
      emitInv_of_starInv hSI hI.1 hI.2.1 hI.2.2 heq hknows⟩,
    Dv, Finset.Subset.refl _, fun z hz => hSI.knows ⟨z.1, σ z.1 z.2⟩ (hN.mem z hz)⟩

variable [DecidableEq S.Op] {E : Rules S α}

theorem PreHist.step {σ σ' : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv Dv' : Finset (Sigma α)}
    {J J' : ExtConfig S α Bool} (h : OpenTransition E J J') (_ : Dv ⊆ Dv')
    (_ : ∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) (hI : PreHist σ Dv J) : PreHist σ' Dv' J' :=
  ⟨(h.namesIn hI.2.1 hI.1).1, (h.namesIn hI.2.1 hI.1).2, h.simpleNames hI.2.2⟩

theorem EmitHist.step {σ σ' : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv Dv' : Finset (Sigma α)}
    {J J' : ExtConfig S α Bool} (h : OpenTransition E J J') (hsub : Dv ⊆ Dv')
    (hagree : ∀ z ∈ Dv, σ' z.1 z.2 = σ z.1 z.2) (hI : EmitHist hc x σ Dv J) :
    EmitHist hc x σ' Dv' J' := by
  obtain ⟨⟨N₀, g, hE⟩, Dpre, hpre, hdiag⟩ := hI
  obtain ⟨g', hE'⟩ := h.emitInv hE
  refine ⟨⟨N₀, g', hE'⟩, Dpre, hpre.trans hsub, fun z hz => ?_⟩
  rw [hagree z (hpre hz)]
  exact hdiag z hz

end Threading

/-! ## Fresh public constants, and the replacement that undoes them -/

section FreshConsts

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **A substitution into fresh public constants, together with the replacement that sends each
back to the value it stands for.** Proposition 3.6's test uses this where the thesis uses
`new y₁ … new yₙ`: the attacker writes down constants §3.1.1 entitles it to instead of creating
names, and `conv_replaceConsts` then undoes the substitution. -/
theorem exists_fresh_subst_repl (hinf : PubConstsInfinite S) (F : Finset S.Op)
    (D : Finset (Sigma α)) (val : ∀ z : Sigma α, Term S α z.1) :
    ∃ (θ : Subst S α α) (g : ∀ f : S.Op, Option (Term S α (S.resSort f))),
      (∀ z ∈ D, PubTerm (θ z.1 z.2) ∧ (θ z.1 z.2).varFinset = ∅ ∧
          replaceConsts g (θ z.1 z.2) = val z) ∧
      (∀ z : Sigma α, z ∉ D → θ z.1 z.2 = Term.var z.2) ∧
      ∀ f, Replaced g f → f ∉ F ∧ Kinds.Pub f ∧ S.arity f = 0 := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨fun _ w => .var w, fun _ => none, by simp, fun _ _ => rfl, by simp [Replaced]⟩
  | @insert a s ha ih =>
    obtain ⟨θ, g, hθ, hid, hdom⟩ := ih
    obtain ⟨aτ, aw⟩ := a
    obtain ⟨c, hcpub, hcar, hcsort, hcF⟩ :=
      exists_fresh_pubConst hinf (F ∪ s.biUnion fun z => termSymbols (θ z.1 z.2)) aτ
    subst hcsort
    refine ⟨fun υ w => (Term.substVar aw (constTerm hcar rfl) υ w).subst θ,
      Specification.replUpdate g c (val ⟨_, aw⟩), fun z hz => ?_, fun z hz => ?_, fun f hf => ?_⟩
    · dsimp only
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · rw [Term.substVar_self, constTerm_subst]
        refine ⟨fun f hf => ?_, by simp, ?_⟩
        · rw [eq_of_occurs_constTerm hcar rfl hf]
          exact hcpub
        · rw [constTerm,
            replaceConsts_app_some (Specification.replUpdate_self g c (val ⟨_, aw⟩)) rfl]
      · have hne : (⟨z.1, z.2⟩ : Sigma α) ≠ ⟨S.resSort c, aw⟩ := fun hc => ha (hc ▸ hzs)
        rw [Term.substVar_of_ne _ _ _ hne, Term.subst_var]
        refine ⟨(hθ z hzs).1, (hθ z hzs).2.1, ?_⟩
        rw [Specification.replaceConsts_replUpdate_of_not_occurs (fun hocc => hcF
          (Finset.mem_union_right F (Finset.mem_biUnion.mpr
            ⟨z, hzs, occurs_iff_mem_symbols.mp hocc⟩)))]
        exact (hθ z hzs).2.2
    · have hne : (⟨z.1, z.2⟩ : Sigma α) ≠ ⟨S.resSort c, aw⟩ := fun hc =>
        hz (hc ▸ Finset.mem_insert_self _ _)
      dsimp only
      rw [Term.substVar_of_ne _ _ _ hne, Term.subst_var]
      exact hid z fun hc => hz (Finset.mem_insert_of_mem hc)
    · rcases Specification.replaced_replUpdate hf with rfl | hf'
      · exact ⟨fun hc => hcF (Finset.mem_union_left _ hc), hcpub, hcar⟩
      · exact hdom f hf'

end FreshConsts


/-! ## The may-test fires on the first component and not on the second -/

section MayTest

/-- Proposition 3.6's may-test, after the receptions: the test Lemma 3.11's divergence exhibits,
guarded so that it fires only when the same test *fails* with fresh public constants in place of the
values published since the phase change. -/
def dictTest {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt} (Mu Mv Mu' Mv' : Val S α ι τ) :
    Proc S α ι :=
  .ite Mu Mv (.ite Mu' Mv' .nil
    (.output (fun _ => constTerm hd rfl) (fun _ => constTerm hd rfl) .nil)) .nil

@[simp] theorem map_dictTest (f : ι' → ι) {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt}
    (Mu Mv Mu' Mv' : Val S α ι τ) : (dictTest hd Mu Mv Mu' Mv').map f
      = dictTest hd (Mu.map f) (Mv.map f) (Mu'.map f) (Mv'.map f) := rfl

@[simp] theorem dinst_dictTest
    (σ : ∀ τ : S.Srt, α τ → Val S α ι τ) {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt}
    (Mu Mv Mu' Mv' : Term S α τ) :
    (dictTest hd (fun _ => Mu) (fun _ => Mv) (fun _ => Mu') (fun _ => Mv')).dinst σ
      = dictTest hd (dsubst σ Mu) (dsubst σ Mv) (dsubst σ Mu') (dsubst σ Mv') := by
  simp only [dictTest, Proc.dinst, Proc.vmap]
  refine congrArg₂ (fun A B => Proc.ite (dsubst σ Mu) (dsubst σ Mv) (.ite (dsubst σ Mu')
    (dsubst σ Mv') .nil (.output A B .nil)) .nil) ?_ ?_ <;>
    exact funext fun i => constTerm_subst hd rfl _

variable [Kinds S] {E : Rules S α}

/-- **The may-test reaches its emission**: the outer test succeeds, the inner one fails, and the
signal is left running. -/
theorem barb_dictTest [DecidableEq (Sigma α)] [DecidableEq S.Op] {d : S.Op}
    (hd : S.arity d = 0) {τ : S.Srt}
    {Mu Mv Mu' Mv' : Val S α Unit τ} (houter : Val.Eqv E Mu Mv) (hinner : Val.Neqv E Mu' Mv')
    {N : Unit → Finset S.Op} {Pe Pa : Multiset (Proc S α Unit)} :
    Barb E ⟨N, dictTest hd Mu Mv Mu' Mv' ::ₘ Pe, Pa⟩ (signalChan hd) := by
  refine ⟨⟨N, signalProc hd ::ₘ Pe, Pa⟩,
    .head (.test_true houter) (.single (.test_false hinner)), ?_⟩
  exact ⟨signalProc hd, Multiset.mem_cons_self _ _, S.resSort d, fun _ => constTerm hd rfl,
    fun _ => constTerm hd rfl, .nil, rfl, fun _ => Relation.EqvGen.refl _⟩

variable [DecidableEq (Sigma α)]

/-! ## The shape of Proposition 3.6's may-test

The may-test is built by Lemma 3.9's construction, so what is known of it is what the construction
carries: a shape. The shape has to say enough for the run against the second projection to be
followed — which is what `DictRun` needs — and no more than the construction can keep.

The substitution `θ` is the heart of it. The test's inner half is its outer half with `θ` put in,
and `θ` must leave alone every variable naming a value known *before* the phase change: otherwise
the outer test could succeed where the inner one fails, and the may-test would signal against the
second projection too. What tells those variables apart is that their values are diagonal, and that
is a condition on the history, which is why the shape is indexed by it.
-/

section DictShape

/-- What the construction knows of the substitution its test puts in: each variable either keeps its
name or goes to a closed public term. -/
def ThetaOk (θ : Subst S α α) : Prop :=
  ∀ z : Sigma α, θ z.1 z.2 = Term.var z.2 ∨
    ((θ z.1 z.2).varFinset = ∅ ∧ PubTerm (θ z.1 z.2))

variable [DecidableEq S.Op] {d : S.Op}

/-- A state of the tail of the may-test: the receptions still to come, then the guarded test whose
inner half is its outer half with `θ` put in for the values still to be published and the
replacement `g` for the names published already. -/
inductive DictState {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt} (θ : Subst S α α)
    (g : ∀ f : S.Op, Option (Term S α (S.resSort f))) : Nat → Proc S α Unit → Prop
  | /-- The guarded test. -/
    test (A B : Val S α Unit τ) :
      DictState hd θ g 0 (dictTest hd A B (fun i => replaceConsts g ((A i).subst θ))
        (fun i => replaceConsts g ((B i).subst θ)))
  | /-- A reception still to come. It binds a variable it does not bind again inside. -/
    inp {k : Nat} {σ' υ : S.Srt} (u : Val S α Unit σ') (y : α υ) {Q : Proc S α Unit}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars) (h : DictState hd (τ := τ) θ g k Q) :
      DictState hd (τ := τ) θ g (k + 1) (.input u y Q)

/-- The whole may-test: emissions and receptions, the `\pwait`, then the tail. Each reception before
the `\pwait` binds a variable the test leaves alone, or one the rest of the test does not use. -/
inductive DictShapeW {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt} (θ : Subst S α α) :
    Finset S.Op → Proc S α Unit → Prop
  | /-- The phase change, and behind it the tail, with nothing replaced yet and nothing emitted. -/
    wait {F : Finset S.Op} {k : Nat} {Q : Proc S α Unit}
      (h : DictState hd (τ := τ) θ (fun _ => none) k Q) : DictShapeW hd (τ := τ) θ F Q.wait
  | /-- An emission before it, of a channel and a message the bound covers. -/
    out {F : Finset S.Op} {σ' υ : S.Srt} (u : Val S α Unit σ') (v : Val S α Unit υ)
      (hu : termSymbols (u ()) ⊆ F) (hv : termSymbols (v ()) ⊆ F) {Q : Proc S α Unit}
      (h : DictShapeW hd (τ := τ) θ F Q) : DictShapeW hd (τ := τ) θ F (.output u v Q)
  | /-- A reception before it. -/
    inp {F : Finset S.Op} {σ' υ : S.Srt} (u : Val S α Unit σ') (y : α υ) {Q : Proc S α Unit}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars)
      (hθ : θ υ y = Term.var y ∨ (⟨υ, y⟩ : Sigma α) ∉ Q.freeVars)
      (h : DictShapeW hd (τ := τ) θ F Q) : DictShapeW hd (τ := τ) θ F (.input u y Q)

/-- Proposition 3.6's shape after the phase change: the tail of the may-test, for a substitution
that leaves alone every value the history says is diagonal. -/
def DictSh (hd : S.arity d = 0) (σ : ∀ τ' : S.Srt, α τ' → Val S α Bool τ')
    (Dv : Finset (Sigma α)) (P : Proc S α Unit) : Prop :=
  ∃ (τ : S.Srt) (θ : Subst S α α) (k : Nat), ThetaOk θ ∧
    (∀ z ∈ Dv, Val.Diag (σ z.1 z.2) → θ z.1 z.2 = Term.var z.2) ∧
    DictState hd (τ := τ) θ (fun _ => none) k P

/-- And its shape before the phase change. -/
def DictShW (hd : S.arity d = 0) (σ : ∀ τ' : S.Srt, α τ' → Val S α Bool τ')
    (Dv : Finset (Sigma α)) (F : Finset S.Op) (P : Proc S α Unit) : Prop :=
  ∃ (τ : S.Srt) (θ : Subst S α α), ThetaOk θ ∧
    (∀ z ∈ Dv, Val.Diag (σ z.1 z.2) → θ z.1 z.2 = Term.var z.2) ∧
    DictShapeW hd (τ := τ) θ F P

/-- The bound on the emissions is monotone. -/
theorem DictShW.monoF {hd : S.arity d = 0} {σ : ∀ τ' : S.Srt, α τ' → Val S α Bool τ'}
    {Dv : Finset (Sigma α)} {F F' : Finset S.Op} (hF : F ⊆ F') {P : Proc S α Unit}
    (h : DictShW hd σ Dv F P) : DictShW hd σ Dv F' P := by
  obtain ⟨τ, θ, hθ, hdiag, h⟩ := h
  refine ⟨τ, θ, hθ, hdiag, ?_⟩
  induction h with
  | wait h => exact .wait h
  | out u v hu hv h ih => exact .out u v (hu.trans hF) (hv.trans hF) ih
  | inp u y hy hθ' h ih => exact .inp u y hy hθ' ih

/-- **Proposition 3.6's shape is one Lemma 3.9's construction can build**, for whichever constant
the base case ends up signalling on. The only step that asks anything of the substitution is a
reception before the phase change: what it binds is diagonal, since everything the attacker knows
then is, so the test leaves it alone. -/
theorem shapeSpec_dict :
    ShapeSpec (Ω := {d : S.Op // S.arity d = 0}) (fun ω => DictSh ω.2 (α := α))
      (fun ω => DictSh ω.2) (fun ω => DictShW ω.2) where
  inp u y hsub hagree hy := fun ⟨τ, θ, k, hθ, hdiag, h⟩ =>
    ⟨τ, θ, k + 1, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz),
      .inp u y hy h⟩
  inp1 u y hsub hagree hy := fun ⟨τ, θ, k, hθ, hdiag, h⟩ =>
    ⟨τ, θ, k + 1, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz),
      .inp u y hy h⟩
  wait := fun ⟨τ, θ, k, hθ, hdiag, h⟩ => ⟨τ, θ, hθ, hdiag, .wait h⟩
  out u v hF hu hv h := by
    obtain ⟨τ, θ, hθ, hdiag, h'⟩ := DictShW.monoF hF h
    exact ⟨τ, θ, hθ, hdiag, .out u v hu hv h'⟩
  mono hsub hagree := fun ⟨τ, θ, k, hθ, hdiag, h⟩ =>
    ⟨τ, θ, k, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz), h⟩
  mono1 hsub hagree := fun ⟨τ, θ, k, hθ, hdiag, h⟩ =>
    ⟨τ, θ, k, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz), h⟩
  monoW hsub hagree := fun ⟨τ, θ, hθ, hdiag, h⟩ =>
    ⟨τ, θ, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz), h⟩
  inpW u y hsub hagree hfv hdiagAll hy := by
    rintro ⟨τ, θ, hθ, hdiag, h⟩
    refine ⟨τ, θ, hθ, fun z hz hdz => hdiag z (hsub hz) (by rw [hagree z hz]; exact hdz),
      .inp u y hy ?_ h⟩
    by_cases hθy : θ _ y = Term.var y
    · exact Or.inl hθy
    · refine Or.inr fun hc => hθy ?_
      exact hdiag _ (by simpa using hfv hc) (hdiagAll _ (by simpa using hfv hc))

end DictShape

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **Substituting fresh public constants for the values published since the phase change cannot
make the test succeed.** Undoing the substitution sends it back to the second component of
Lemma 3.11's divergence, where it fails. This is the inner test of Proposition 3.6's may-test
failing, which is what lets the emission on `d` be reached. -/
theorem not_conv_subst_fresh
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f)
    {σ : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv Dpre : Finset (Sigma α)}
    (hdiag : ∀ z ∈ Dpre, Val.Diag (σ z.1 z.2))
    {θ : Subst S α α} {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hθ : ∀ z ∈ Dv \ Dpre, (θ z.1 z.2).varFinset = ∅ ∧
      replaceConsts g (θ z.1 z.2) = σ z.1 z.2 false)
    (hid : ∀ z : Sigma α, z ∉ Dv \ Dpre → θ z.1 z.2 = Term.var z.2)
    (hdom : ∀ f, Replaced g f → Kinds.Pub f ∧ S.arity f = 0)
    (hσfresh : ∀ z ∈ Dpre, ∀ f, Replaced g f → ¬ Occurs f (σ z.1 z.2 true))
    {τ : S.Srt} {M M' : Term S α τ} (hMfresh : ∀ f, Replaced g f → ¬ Occurs f M)
    (hM'fresh : ∀ f, Replaced g f → ¬ Occurs f M')
    (hMvar : ↑M.varFinset ⊆ (↑Dv : Set (Sigma α)))
    (hM'var : ↑M'.varFinset ⊆ (↑Dv : Set (Sigma α)))
    (hfalse : ¬ Conv E (M.subst fun υ w => σ υ w false) (M'.subst fun υ w => σ υ w false)) :
    ¬ Conv E ((M.subst θ).subst fun υ w => σ υ w true)
        ((M'.subst θ).subst fun υ w => σ υ w true) := by
  intro hc
  refine hfalse ?_
  have key : ∀ {N : Term S α τ}, (∀ f, Replaced g f → ¬ Occurs f N) →
      ↑N.varFinset ⊆ (↑Dv : Set (Sigma α)) →
      replaceConsts g ((N.subst θ).subst fun υ w => σ υ w true)
        = N.subst fun υ w => σ υ w false := by
    intro N hNfresh hNvar
    rw [Term.subst_subst,
      replaceConsts_subst (fun ⟨f, hf, hocc⟩ => hNfresh f hf hocc)]
    refine subst_eq_of_eq_on_varFinset N fun z hz => ?_
    by_cases hzp : z ∈ Dv \ Dpre
    · rw [Term.subst_eq_self_of_closed (hθ z hzp).1]
      exact (hθ z hzp).2
    · have hzpre : z ∈ Dpre := by
        by_contra hcon
        exact hzp (Finset.mem_sdiff.mpr ⟨by simpa using hNvar (by simpa using hz), hcon⟩)
      rw [hid z hzp, Term.subst_var,
        replaceConsts_eq_self fun f hf => by
          by_contra hcon
          exact hσfresh z hzpre f (Option.isSome_iff_ne_none.mpr hcon) hf]
      exact (hdiag z hzpre) true false
  rw [← key hMfresh hMvar, ← key hM'fresh hM'var]
  exact conv_replaceConsts (fun f hf => hpubfree f (hdom f hf).1 (hdom f hf).2) hc


variable [DecidableEq S.Op] {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}



/-- **Proposition 3.6's base case.** At the divergence the attacker writes down the test
Lemma 3.11 exhibits, guarded by the same test with fresh public constants in place of the values
published since the phase change. On the first component the outer test succeeds — the divergence is
oriented that way — and the inner one fails, so the run reaches the signal on `d`.

The constant `d` is *produced* here, not given: its sort has to be the sort of the test, which is
what makes it non-degenerate and so lets Corollary 2.4 exclude the signal, and it has to avoid `F` —
the symbols of everything the may-test does besides signalling, which the construction hands over
before the base case is reached. -/
theorem attacksIn_dictTest (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f) (F : Finset S.Op)
    {σ : ∀ τ : S.Srt, α τ → Val S α Bool τ} {Dv : Finset (Sigma α)} {J : ExtConfig S α Bool}
    (hN : Names σ Dv J.knows) (hOE : J.OnlyEmits) (hEH : EmitHist hc x σ Dv J)
    (hdiv : OpenDiverges E J) :
    ∃ (d : S.Op) (hd : S.arity d = 0), Kinds.Pub d ∧ d ∉ F ∧ ¬ Degenerate E (S.resSort d) ∧
      ∃ P : Proc S α Unit, AttacksTo E σ Dv J
          (fun M => Barb E (M.map fun _ : Unit => true) (signalChan hd)) P ∧
        DictSh hd σ Dv P := by
  classical
  obtain ⟨τ, u, v, hu, hv, hduv⟩ := exists_static_of_onlyEmits hOE hdiv
  obtain ⟨d, hdpub, hd, hdsort, hdF⟩ := exists_fresh_pubConst hinf F τ
  refine ⟨d, hd, hdpub, hdF, by
    rw [hdsort]
    exact fun hdeg => hduv.1 fun i => hdeg (u i) (v i), ?_⟩
  obtain ⟨Mu, hMu, hMuvar, rfl⟩ := hN.exists_term hu
  obtain ⟨Mv, hMv, hMvvar, rfl⟩ := hN.exists_term hv
  obtain ⟨⟨N₀, g₀, hE⟩, -⟩ := hEH
  -- the values known before the phase change are the diagonal ones
  set Dpre : Finset (Sigma α) := Dv.filter (fun z => Val.Diag (σ z.1 z.2)) with hDpre
  have hpre : Dpre ⊆ Dv := Finset.filter_subset _ _
  have hdiag : ∀ z ∈ Dpre, Val.Diag (σ z.1 z.2) := fun z hz => (Finset.mem_filter.mp hz).2
  obtain ⟨htrue, hfalse⟩ :=
    conv_true_and_not_conv_false hfreenm (hE.histReducible hN) hMu hMv hMuvar hMvvar hduv
  obtain ⟨θ, g, hθ, hid, hdom⟩ :=
    exists_fresh_subst_repl hinf (termSymbols Mu ∪ termSymbols Mv ∪
      Dv.biUnion fun z => termSymbols (σ z.1 z.2 true) ∪ termSymbols (σ z.1 z.2 false))
      (Dv \ Dpre) (fun z => σ z.1 z.2 false)
  have hfresh : ∀ f, Replaced g f → f ∉ termSymbols Mu ∧ f ∉ termSymbols Mv ∧
      ∀ z ∈ Dv, f ∉ termSymbols (σ z.1 z.2 true) := by
    intro f hf
    have hnot := (hdom f hf).1
    refine ⟨fun hc => hnot ?_, fun hc => hnot ?_, fun z hz hc => hnot ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hc)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_union_left _ hc⟩)
  have hsubvar : ∀ {M : Term S α τ}, ↑M.varFinset ⊆ (↑Dv : Set (Sigma α)) →
      ↑(M.subst θ).varFinset ⊆ (↑Dv : Set (Sigma α)) := by
    intro M hM z hz
    rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    by_cases hwp : w ∈ Dv \ Dpre
    · rw [(hθ w hwp).2.1] at hz
      simp at hz
    · rw [hid w hwp] at hz
      simp only [Term.varFinset_var, Finset.mem_singleton] at hz
      exact hz ▸ hM (by simpa using hw)
  have hsubpub : ∀ {M : Term S α τ}, PubTerm M → PubTerm (M.subst θ) := by
    intro M hM
    refine hM.subst fun υ w => ?_
    by_cases hwp : (⟨υ, w⟩ : Sigma α) ∈ Dv \ Dpre
    · exact (hθ ⟨υ, w⟩ hwp).1
    · rw [hid ⟨υ, w⟩ hwp]
      exact pubTerm_var w
  have hinner : ¬ Conv E ((Mu.subst θ).subst fun υ w => σ υ w true)
      ((Mv.subst θ).subst fun υ w => σ υ w true) :=
    not_conv_subst_fresh hpubfree hdiag
      (fun z hz => ⟨(hθ z hz).2.1, (hθ z hz).2.2⟩) hid (fun f hf => (hdom f hf).2)
      (fun z hz f hf hocc => (hfresh f hf).2.2 z (hpre hz)
        (occurs_iff_mem_symbols.mp hocc))
      (fun f hf hocc => (hfresh f hf).1 (occurs_iff_mem_symbols.mp hocc))
      (fun f hf hocc => (hfresh f hf).2.1 (occurs_iff_mem_symbols.mp hocc))
      hMuvar hMvvar hfalse
  have h0 : ∀ (t : Term S α τ), replaceConsts (fun _ : S.Op => none) t = t := fun t =>
    replaceConsts_eq_self fun _ _ => rfl
  have hshape : DictSh hd σ Dv (dictTest hd (fun _ : Unit => Mu) (fun _ => Mv)
      (fun _ => Mu.subst θ) (fun _ => Mv.subst θ)) := by
    refine ⟨τ, θ, 0, fun z => ?_, fun z hz hdz => ?_, ?_⟩
    · by_cases hzD : z ∈ Dv \ Dpre
      · exact Or.inr ⟨(hθ z hzD).2.1, (hθ z hzD).1⟩
      · exact Or.inl (hid z hzD)
    · exact hid z fun hc => (Finset.mem_sdiff.mp hc).2 (Finset.mem_filter.mpr ⟨hz, hdz⟩)
    · rw [show (fun _ : Unit => Mu.subst θ)
            = (fun i : Unit => replaceConsts (fun _ => none) (((fun _ : Unit => Mu) i).subst θ))
          from funext fun _ => (h0 _).symm,
        show (fun _ : Unit => Mv.subst θ)
            = (fun i : Unit => replaceConsts (fun _ => none) (((fun _ : Unit => Mv) i).subst θ))
          from funext fun _ => (h0 _).symm]
      exact .test _ _
  refine ⟨dictTest hd (fun _ => Mu) (fun _ => Mv) (fun _ => Mu.subst θ) (fun _ => Mv.subst θ),
    ⟨?_, ?_, ?_, _, .refl, ?_⟩, hshape⟩
  · rw [← Proc.closedIn_iff]
    exact ⟨fun _ => hMuvar, fun _ => hMvvar,
      ⟨fun _ => hsubvar hMuvar, fun _ => hsubvar hMvvar, trivial,
        fun _ => by simp, fun _ => by simp, trivial⟩, trivial⟩
  · simp [dictTest, Proc.boundVars]
  · exact ⟨fun _ => hMu, fun _ => hMv, ⟨fun _ => hsubpub hMu, fun _ => hsubpub hMv, trivial,
      fun _ f hf => by rw [eq_of_occurs_constTerm hd rfl hf]; exact hdpub,
      fun _ f hf => by rw [eq_of_occurs_constTerm hd rfl hf]; exact hdpub, trivial⟩, trivial⟩
  · dsimp only
    rw [show ((⟨fun _ => ∅, {(dictTest hd (fun _ => Mu) (fun _ => Mv) (fun _ => Mu.subst θ)
            (fun _ => Mv.subst θ)).dinst σ}, 0⟩ : PreConfig S α Bool).comp J.config).map
          (fun _ : Unit => true)
        = ⟨fun _ => ∅ ∪ J.config.names true,
            dictTest hd (fun _ => dsubst σ Mu true) (fun _ => dsubst σ Mv true)
                (fun _ => dsubst σ (Mu.subst θ) true) (fun _ => dsubst σ (Mv.subst θ) true)
              ::ₘ J.config.running.map (Proc.map fun _ => true),
            J.config.waiting.map (Proc.map fun _ => true)⟩ from by
      simp only [PreConfig.comp, PreConfig.map, dinst_dictTest, map_dictTest,
        Multiset.singleton_add, zero_add, Multiset.map_cons, Function.comp_def]]
    exact barb_dictTest hd (fun _ => htrue) (fun _ => hinner)


/-- **The positive half of Proposition 3.6.** If `ℐ(𝒦(P*))` reaches a divergent configuration, some
public closed process makes the *first* projection signal on a fresh public constant. The
construction is Lemma 3.9's, with the may-test in place of the divergence at the base — and the
constant comes out of it, fresh for every emission the may-test makes, which is what the second
projection's half of the proposition needs of it. -/
theorem exists_barb_of_openDivergesStar (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f) (hpub : Kinds.Pub c)
    (F : Finset S.Op) {K : PreConfig S α Bool} (hcl : K.AllClosed) (hnm : K.AllNamesIn)
    (hsimple : K.SimpleNames) (hSI : StarInv hc x (ExtConfig.of K))
    (h : OpenDivergesStar E (ExtConfig.of K)) :
    ∃ (d : S.Op) (hd : S.arity d = 0), Kinds.Pub d ∧ d ∉ F ∧ ¬ Degenerate E (S.resSort d) ∧
      ∃ (P : Proc S α Unit) (F' : Finset S.Op), d ∉ F' ∧ P.Closed ∧ P.Public ∧
        DictShW hd (dsubstVars S α Bool) ∅ F' P ∧
        Barb E ((⟨fun _ => ∅, {P}, 0⟩ : PreConfig S α Unit).comp K.fst) (signalChan hd) := by
  obtain ⟨I', hsteps, hdiv⟩ := h
  obtain ⟨σ', Dv', F', hN', hOE', hinv', htr⟩ :=
    exists_waitShape_of_openTransitions (shapeSpec_dict (α := α))
      (Φ := fun ω M => Barb E (M.map fun _ : Unit => true) (signalChan ω.2)) (Inv := PreHist)
      (Inv' := EmitHist hc x)
      (fun _ _ _ _ _ _ hstep hsub hagree hI => PreHist.step hstep hsub hagree hI)
      (fun _ _ _ _ _ _ hstep hsub hagree hI => EmitHist.step hstep hsub hagree hI)
      (fun _ _ _ _ hN'' hSI'' hI heq hknows => emitHist_of_preHist hN'' hSI'' hI heq hknows)
      hpub hsteps hdiv (dsubstVars S α Bool) ∅ ⟨hist_dsubstVars, by simp, by simp⟩ hcl hSI
      ⟨hnm, by simp, hsimple⟩
  obtain ⟨d, hd, hdpub, hdF, hdnd, Pb, hPb, hshapeb⟩ :=
    attacksIn_dictTest hinf hfreenm hpubfree (F ∪ F') hN' hOE' hinv' hdiv
  obtain ⟨P, ⟨hfv, -, hpubP, hbarb⟩, hshape⟩ := htr ⟨d, hd⟩ Pb hPb hshapeb
  refine ⟨d, hd, hdpub, fun hcon => hdF (Finset.mem_union_left _ hcon), hdnd, P, F',
    fun hcon => hdF (Finset.mem_union_right _ hcon), ?_, hpubP, hshape, ?_⟩
  · rw [Proc.closed_iff]
    simpa using hfv
  · obtain ⟨M, hrun, hΦ⟩ := hbarb
    rw [Proc.dinst_dsubstVars] at hrun
    rw [show (⟨fun _ => ∅, {P}, 0⟩ : PreConfig S α Unit).comp K.fst
        = ((⟨fun _ => ∅, {P.map fun _ => ()}, 0⟩ : PreConfig S α Bool).comp K).map
          fun _ : Unit => true from by
      simp [PreConfig.comp, PreConfig.map, Function.comp_def,
        show (fun _ : Unit => (() : Unit)) = id from rfl]]
    exact Barb.of_transitions (hrun.map fun _ : Unit => true) hΦ

end MayTest

/-! ## Why the may-test cannot fire on the second projection

`¬ Barb E (L' | P₂*) d` is a statement about *every* run of a **closed** system, so none of §3.3's
theorems reach it: they are all statements modulo an arbitrary attacker, and with an attacker the
emission really is reachable — an attacker offering `c₀` on `c` after the phase change makes the
test fire. What it rests on instead is the shape of what a phase change of `P₂*` can promote: since
`P = C[Q]` is in one phase, the only thing behind its `\pwait` is `new x. c̄⟨x⟩`, so every value the
attacker receives on `c` after the phase change is a name the `new` has just created.
-/

section SndPhase

/-- **A configuration can only signal on `d` if `d` occurs in the channel.** This is chapter 2's
Corollary 2.4: a term headed by a free symbol of non-degenerate sort is not `=ᴱ` to any term
avoiding that symbol. It is what excludes the emission on `d` in Proposition 3.6's second half — and
it is why `d` has to be taken of the *sort of the test*: the divergence Lemma 3.11 exhibits makes
that sort non-degenerate, whereas an arbitrary fresh public constant would carry no such
guarantee. -/
theorem occurs_of_conv_constTerm {E : Rules S α} [∀ τ : S.Srt, Infinite (α τ)] {d : S.Op}
    (hfree : FreeSem E d) (hnd : ¬ Degenerate E (S.resSort d)) (hd : S.arity d = 0)
    {u : Term S α (S.resSort d)} (h : Conv E u (constTerm hd rfl)) : Occurs d u := by
  by_contra hocc
  exact cor_2_4 hfree hnd hocc (Relation.EqvGen.symm _ _ h)

/-- The sort of a pair of values that disagree is not degenerate, so Lemma 3.11's divergence
supplies the non-degeneracy the previous lemma needs. -/
theorem not_degenerate_of_div {E : Rules S α} {τ : S.Srt} {u v : Val S α ι τ}
    (h : Val.Div E u v) : ¬ Degenerate E τ := by
  intro hdeg
  exact h.1 fun i => hdeg (u i) (v i)

variable [Kinds S] {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- What a phase change of `P₂*` promotes, after any number of steps: the publication on `c` of the
name its `new` creates, before or after the creation, or the empty process the publication leaves
behind. This is `StarEmitting` with the `diff` stripped out, on the second projection. `N₀` are the
names the phase change starts with, and a created name is never one of them. -/
inductive SndEmitting {c : S.Op} (hc : S.arity c = 0) {τ₀ : S.Srt} (x : α τ₀)
    (N₀ : Finset S.Op) : Proc S α Unit → Prop
  | /-- The publication is over. -/
    nil : SndEmitting hc x N₀ .nil
  | /-- The name is still to be created. -/
    new : SndEmitting hc x N₀
      (.new x (.output (fun _ => constTerm hc rfl) (fun _ => Term.var x) .nil))
  | /-- The name has been created, and it is a new one. -/
    out {n : S.Op} (hn : Kinds.Nm n) (hτ : S.resSort n = τ₀) (hn₀ : n ∉ N₀) :
      SndEmitting hc x N₀
        (.output (fun _ => constTerm hc rfl) (fun _ => nameTerm hn hτ) .nil)

variable {N₀ : Finset S.Op}

/-- Such a process can only emit. -/
theorem SndEmitting.onlyEmits (hpub : Kinds.Pub c) {Q : Proc S α Unit}
    (h : SndEmitting hc x N₀ Q) : Q.OnlyEmits := by
  cases h with
  | nil => trivial
  | new => exact ⟨deducible_constTerm hc hpub _, trivial⟩
  | out => exact ⟨deducible_constTerm hc hpub _, trivial⟩

/-- And whatever it emits is a name. -/
theorem SndEmitting.isName {Q : Proc S α Unit} (h : SndEmitting hc x N₀ Q) {υ σ' : S.Srt}
    {u : Val S α Unit υ} {t : Val S α Unit σ'} {R : Proc S α Unit}
    (heq : Q = .output u t R) :
    ∃ (n : S.Op) (hn : Kinds.Nm n) (hτ : S.resSort n = σ'), t = fun _ => nameTerm hn hτ := by
  cases h with
  | nil => exact absurd heq (by simp)
  | new => exact absurd heq (by simp)
  | @out n hn hτ =>
    cases heq
    exact ⟨n, hn, hτ, rfl⟩

section Avail

variable [DecidableEq S.Op]

/-- A publication still to come survives the may-test being given one more name, as long as it is
not the one it is about to publish. -/
theorem SndEmitting.insert' {N₀ : Finset S.Op} {Q : Proc S α Unit}
    (h : SndEmitting hc x N₀ Q) {n : S.Op} (hav : Q.Avoids n) :
    SndEmitting hc x (insert n N₀) Q := by
  cases h with
  | nil => exact .nil
  | new => exact .new
  | out hn hτ hn₀ =>
    refine .out hn hτ fun hmem => ?_
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact hav.2.1 () (occurs_constTerm (Kinds.nm_arity _ hn) hτ)
    · exact hn₀ hmem

end Avail

end SndPhase

/-! ## The states of the may-test after the phase change

The residual of the may-test is *not* its own shape with a substitution applied uniformly: the
whole point of the test is that the outer half has received the protocol's values where the inner
half has the fresh constants, so the two halves accumulate *different* substitutions. What is
preserved is the pair, and `DictPost` records the only thing the argument needs of it — that the
outer test succeeding forces the inner one to, which is what makes the else branch with the signal
unreachable.
-/

section DictPost

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α} {d : S.Op}

/-- A state of Proposition 3.6's may-test after the phase change: the receptions it has still to
make, or the guarded test with the implication that blocks its else branch. The reception clause is
quantified over the *names* the protocol can supply, which is what `SndEmitting.isName` provides. -/
inductive DictPost (hd : S.arity d = 0) (E : Rules S α) : Finset S.Op → Proc S α Unit → Prop
  | /-- Nothing left. -/
    nil {Nav : Finset S.Op} : DictPost hd E Nav .nil
  | /-- The inner test: its two sides agree, so the else branch cannot be taken. -/
    inner {Nav : Finset S.Op} {τ : S.Srt} {A B : Val S α Unit τ} (heq : Val.Eqv E A B) :
      DictPost hd E Nav (.ite A B .nil (signalProc hd))
  | /-- The guarded test — `dictTest`, written out: if the outer sides agree then so do the inner
    ones, so the else branch that signals is out of reach. -/
    test {Nav : Finset S.Op} {τ : S.Srt} {A B A' B' : Val S α Unit τ}
      (himp : Val.Eqv E A B → Val.Eqv E A' B') :
      DictPost hd E Nav (.ite A B (.ite A' B' .nil (signalProc hd)) .nil)
  | /-- A reception, of whatever name the protocol publishes — provided it is a name the may-test
    has not already been given, which is why the received ones are added to `Nav`. Distinct copies
    of the emission publish distinct names, and that is what keeps the replacement of the names by
    the constants a function. -/
    inp {Nav : Finset S.Op} {τ υ : S.Srt} (u : Val S α Unit τ) (y : α υ) {Q : Proc S α Unit}
      (h : ∀ (n : S.Op) (hn : Kinds.Nm n) (hτ : S.resSort n = υ), n ∉ Nav → Q.Avoids n →
        DictPost hd E (insert n Nav) (Q.substVar y fun _ => nameTerm hn hτ)) :
      DictPost hd E Nav (.input u y Q)

/-- The condition on the names is monotone: the more the may-test is forbidden to receive, the
weaker the requirement. -/
theorem DictPost.mono {hd : S.arity d = 0} {Nav Nav' : Finset S.Op} (hsub : Nav ⊆ Nav')
    {Q : Proc S α Unit} (h : DictPost hd E Nav Q) : DictPost hd E Nav' Q := by
  induction h generalizing Nav' with
  | nil => exact .nil
  | inner heq => exact .inner heq
  | test himp => exact .test himp
  | inp u y h ih =>
    refine .inp u y fun n hn hτ hnav hav => ?_
    exact ih n hn hτ (fun hc => hnav (hsub hc)) hav (Finset.insert_subset_insert _ hsub)

/-- **A state of the may-test is never an emission**, so it can never signal. -/
theorem DictPost.not_output {hd : S.arity d = 0} {Nav : Finset S.Op} {Q : Proc S α Unit}
    (h : DictPost hd E Nav Q)
    {τ υ : S.Srt} {u : Val S α Unit τ} {t : Val S α Unit υ} {R : Proc S α Unit} :
    Q ≠ .output u t R := by
  cases h <;> simp [signalProc]

end DictPost

/-! ## The states of the may-test before the phase change

Before its `\pwait` the may-test does nothing but emit and receive, and what it receives is
whatever the protocol sends: the clause for a reception is therefore quantified over every closed
value that avoids the fresh constant. All the work of relating the two halves of the test happens
where the test is built, not here.
-/

section DictPre

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α} {d : S.Op}

/-- A state of Proposition 3.6's may-test before its `\pwait`: a chain of emissions and receptions
none of which is on the fresh constant, ending in a `\pwait` that hides a state of the second
phase. -/
inductive DictPre (hd : S.arity d = 0) (E : Rules S α) : Proc S α Unit → Prop
  | /-- Nothing left. -/
    nil : DictPre hd E .nil
  | /-- An emission, on a channel and of a message that avoid the fresh constant. -/
    out {τ υ : S.Srt} (u : Val S α Unit τ) (v : Val S α Unit υ) (hu : u.Avoids d)
      (hv : v.Avoids d) {Q : Proc S α Unit} (h : DictPre hd E Q) :
      DictPre hd E (.output u v Q)
  | /-- A reception, of whatever the protocol sends. Nothing is asked of its channel: a reception
    is not an emission, so it cannot signal. -/
    inp {τ υ : S.Srt} (u : Val S α Unit τ) (y : α υ) {Q : Proc S α Unit}
      (h : ∀ t : Val S α Unit υ, t.Closed → t.Avoids d → DictPre hd E (Q.substVar y t)) :
      DictPre hd E (.input u y Q)
  | /-- The phase change, behind which the second phase waits. -/
    wait {Q : Proc S α Unit} (h : DictPost hd E ∅ Q) : DictPre hd E Q.wait

/-- **A state of the may-test before the phase change never emits on the fresh constant.** -/
theorem DictPre.avoids_output {hd : S.arity d = 0} {Q : Proc S α Unit} (h : DictPre hd E Q)
    {τ υ : S.Srt} {u : Val S α Unit τ} {t : Val S α Unit υ} {R : Proc S α Unit}
    (heq : Q = .output u t R) : u.Avoids d := by
  cases h with
  | nil => exact absurd heq (by simp)
  | out u' v' hu' hv' h' =>
    cases heq
    exact hu'
  | inp => exact absurd heq (by simp)
  | wait => exact absurd heq (by simp)

end DictPre

/-! ## What the second projection promotes -/

section SndWaits

variable {c : S.Op} {τ₀ : S.Srt}

/-- The process a phase change of the second projection promotes: the creation of the name and its
publication on the public constant `c`. -/
def newProc (hc : S.arity c = 0) (x : α τ₀) : Proc S α Unit :=
  .new x (.output (fun _ => constTerm hc rfl) (fun _ => Term.var x) .nil)

variable {hc : S.arity c = 0} {x : α τ₀}

/-- Every `\pwait` of the process hides the creation of a name and its publication: this is what
the second projection of `P*` puts on hold. -/
def SndWaits (hc : S.arity c = 0) (x : α τ₀) : Proc S α Unit → Prop
  | .nil => True
  | .par P Q => SndWaits hc x P ∧ SndWaits hc x Q
  | .repl P => SndWaits hc x P
  | .input _ _ P => SndWaits hc x P
  | .output _ _ P => SndWaits hc x P
  | .ite _ _ P Q => SndWaits hc x P ∧ SndWaits hc x Q
  | .new _ P => SndWaits hc x P
  | .wait R => R = newProc hc x

/-- A process with no `\pwait` has nothing to check. -/
theorem Proc.NoWait.sndWaits {P : Proc S α Unit} (h : P.NoWait) : SndWaits hc x P := by
  induction P with
  | nil => trivial
  | par _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl _ ih => exact ih h
  | input _ _ _ ih => exact ih h
  | output _ _ _ ih => exact ih h
  | ite _ _ _ _ ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | new _ _ ih => exact ih h
  | wait _ _ => exact h.elim

section Kinds

variable [Kinds S]

/-- The promoted process has no name of its own. -/
theorem newProc_avoids {n : S.Op} (hn : Kinds.Nm n) (hpub : Kinds.Pub c) :
    (newProc hc x).Avoids n := by
  refine ⟨fun _ hocc => ?_, fun _ hocc => Occurs.var_inv hocc, trivial⟩
  exact Kinds.nm_not_pub n hn (eq_of_occurs_constTerm hc rfl hocc ▸ hpub)

end Kinds

section Subst

variable [DecidableEq (Sigma α)]

/-- Substituting into it changes nothing, since the name it publishes is the one it creates. -/
@[simp] theorem newProc_substVar {υ : S.Srt} (y : α υ) (t : Val S α Unit υ) :
    (newProc hc x).substVar y t = newProc hc x := by
  unfold newProc
  rw [Proc.substVar]
  by_cases hy : (⟨τ₀, x⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
  · rw [ite_eq_left hy]
  · have hne : (Term.var x : Term S α τ₀).subst (Term.substVar y (t ())) = Term.var x :=
      Term.substVar_of_ne y (t ()) x hy
    have h1 : Val.substVar (fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c))) y t
        = fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c)) :=
      funext fun _ => constTerm_subst ..
    have h2 : Val.substVar (fun _ : Unit => (Term.var x : Term S α τ₀)) y t
        = fun _ : Unit => (Term.var x : Term S α τ₀) := funext fun _ => hne
    rw [ite_eq_right hy, Proc.substVar, h1, h2, Proc.substVar]

/-- Substituting into the process leaves what its `\pwait`s hide alone. -/
theorem SndWaits.substVar {υ : S.Srt} {y : α υ} {t : Val S α Unit υ} {P : Proc S α Unit}
    (h : SndWaits hc x P) : SndWaits hc x (P.substVar y t) := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih h
  | output u v P ih => exact ih h
  | ite u v P Q ihP ihQ => exact ⟨ihP h.1, ihQ h.2⟩
  | wait P ih =>
    change SndWaits hc x ((P.substVar y t).wait)
    rw [SndWaits, show P = newProc hc x from h]
    exact newProc_substVar y t
  | input u z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
      exact h
    · rw [ite_eq_right hz]
      exact ih h
  | new z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
      exact h
    · rw [ite_eq_right hz]
      exact ih h

end Subst

end SndWaits

/-! ## Inverting the states of the may-test -/

section DictInv

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α} {d : S.Op}
  {hd : S.arity d = 0}

/-- What a state before the phase change that emits is: its channel, its message and its
continuation all avoid the fresh constant. -/
theorem DictPre.output_inv {τ υ : S.Srt} {u : Val S α Unit τ} {t : Val S α Unit υ}
    {R : Proc S α Unit} (h : DictPre hd E (.output u t R)) :
    u.Avoids d ∧ t.Avoids d ∧ DictPre hd E R := by
  cases h with
  | out u' v' hu' hv' h' => exact ⟨hu', hv', h'⟩

/-- A state before the phase change that receives accepts whatever closed value the protocol
sends. -/
theorem DictPre.input_inv {τ υ : S.Srt} {u : Val S α Unit τ} {y : α υ} {R : Proc S α Unit}
    (h : DictPre hd E (.input u y R)) (t : Val S α Unit υ) (htcl : t.Closed)
    (htd : t.Avoids d) : DictPre hd E (R.substVar y t) := by
  cases h with
  | inp u' y' h' => exact h' t htcl htd

/-- And what its `\pwait` hides is a state of the second phase. -/
theorem DictPre.wait_inv {R : Proc S α Unit} (h : DictPre hd E R.wait) :
    DictPost hd E ∅ R := by
  cases h with
  | wait h' => exact h'

/-- A state after the phase change that receives accepts any name the protocol has not already
given it. -/
theorem DictPost.input_inv {Nav : Finset S.Op} {τ υ : S.Srt} {u : Val S α Unit τ} {y : α υ}
    {R : Proc S α Unit} (h : DictPost hd E Nav (.input u y R)) (n : S.Op) (hn : Kinds.Nm n)
    (hτ : S.resSort n = υ) (hnav : n ∉ Nav) (hav : R.Avoids n) :
    DictPost hd E (insert n Nav) (R.substVar y fun _ => nameTerm hn hτ) := by
  cases h with
  | inp u' y' h' => exact h' n hn hτ hnav hav

/-- **A successful test takes a state of the may-test to a state of the may-test**: at the guarded
test this is where the implication is used. -/
theorem DictPost.ite_true {Nav : Finset S.Op} {τ : S.Srt} {u v : Val S α Unit τ}
    {P Q : Proc S α Unit} (h : DictPost hd E Nav (.ite u v P Q)) (heq : Val.Eqv E u v) :
    DictPost hd E Nav P := by
  cases h with
  | inner _ => exact .nil
  | test himp => exact .inner (himp heq)

/-- **And so does a failed one**: the else branch that signals is only reachable from the inner
test, whose two sides agree. -/
theorem DictPost.ite_false {Nav : Finset S.Op} {τ : S.Srt} {u v : Val S α Unit τ}
    {P Q : Proc S α Unit} (h : DictPost hd E Nav (.ite u v P Q)) (hne : Val.Neqv E u v) :
    DictPost hd E Nav Q := by
  cases h with
  | inner heq => exact absurd (heq ()) (hne ())
  | test _ => exact .nil

end DictInv

/-! ## The run of the may-test against the second projection

What is left of Proposition 3.6 is that the may-test makes the *first* projection signal and the
second one not. The second half is a statement about every run of `L′ | P₂*`, and this is its
invariant. Before the phase change the protocol avoids the fresh constant and every `\pwait` of it
hides the publication of a name, while the may-test is a chain of prefixes; after the phase change
the protocol only publishes names and the may-test only receives them, and the guarded test's
implication puts its else branch out of reach.

The one thing the argument really needs of the semantics is that distinct copies publish *distinct*
names: were the may-test to receive the same name for two different constants, the replacement
relating the two halves of its test would not be a function and the implication would fail. That is
what `holdCount` records — at most one process at a time holds a given name.
-/

section DictRun

open Classical in
/-- How many processes of the multiset hold the name `n`. -/
noncomputable def holdCount (n : S.Op) (A : Multiset (Proc S α Unit)) : Nat :=
  A.countP fun P => ¬ P.Avoids n

section HoldCount

variable {n : S.Op} {P P' : Proc S α Unit} {A : Multiset (Proc S α Unit)}

theorem holdCount_cons_of_avoids (h : P.Avoids n) : holdCount n (P ::ₘ A) = holdCount n A := by
  rw [holdCount, holdCount, Multiset.countP_cons, ite_eq_right (not_not.mpr h)]
  omega

theorem holdCount_cons_of_holds (h : ¬ P.Avoids n) :
    holdCount n (P ::ₘ A) = holdCount n A + 1 := by
  rw [holdCount, holdCount, Multiset.countP_cons, ite_eq_left h]

theorem holdCount_le_cons : holdCount n A ≤ holdCount n (P ::ₘ A) := by
  by_cases h : P.Avoids n
  · rw [holdCount_cons_of_avoids h]
  · rw [holdCount_cons_of_holds h]
    omega

/-- Replacing a process by one that holds no more names keeps the bound. -/
theorem holdCount_cons_le_cons (h : ¬ P'.Avoids n → ¬ P.Avoids n) :
    holdCount n (P' ::ₘ A) ≤ holdCount n (P ::ₘ A) := by
  by_cases h' : P'.Avoids n
  · rw [holdCount_cons_of_avoids h']
    exact holdCount_le_cons
  · rw [holdCount_cons_of_holds h', holdCount_cons_of_holds (h h')]

theorem holdCount_eq_zero {A : Multiset (Proc S α Unit)} (h : ∀ P ∈ A, P.Avoids n) :
    holdCount n A = 0 := by
  induction A using Multiset.induction with
  | empty => rw [holdCount]; rfl
  | cons a s ih =>
    rw [holdCount_cons_of_avoids (h a (Multiset.mem_cons_self ..))]
    exact ih fun P hP => h P (Multiset.mem_cons_of_mem hP)

theorem holdCount_cons_le_succ (n : S.Op) (P : Proc S α Unit) (A : Multiset (Proc S α Unit)) :
    holdCount n (P ::ₘ A) ≤ holdCount n A + 1 := by
  by_cases h : P.Avoids n
  · rw [holdCount_cons_of_avoids h]
    omega
  · rw [holdCount_cons_of_holds h]

/-- Dropping a process that holds no name. -/
theorem holdCount_cons_nil_cons {n : S.Op} {P : Proc S α Unit} {A : Multiset (Proc S α Unit)} :
    holdCount n (P ::ₘ (Proc.nil : Proc S α Unit) ::ₘ A) = holdCount n (P ::ₘ A) := by
  rw [Multiset.cons_swap, holdCount_cons_of_avoids (P := (Proc.nil : Proc S α Unit)) trivial]

/-- If no process of the multiset holds the name, none of them does. -/
theorem avoids_of_holdCount {n : S.Op} {A : Multiset (Proc S α Unit)} (h : holdCount n A = 0)
    {P : Proc S α Unit} (hP : P ∈ A) : P.Avoids n := by
  by_contra hcon
  obtain ⟨B, hB⟩ := Multiset.exists_cons_of_mem hP
  rw [hB, holdCount_cons_of_holds hcon] at h
  omega

end HoldCount

section Names

variable [Kinds S]

theorem holdCount_of_namesIn {n : S.Op} (hn : Kinds.Nm n) {N : Unit → Finset S.Op}
    {A : Multiset (Proc S α Unit)} (h : ∀ P ∈ A, P.NamesIn N) (hnot : ∀ i, n ∉ N i) :
    holdCount n A = 0 :=
  holdCount_eq_zero fun P hP => (h P hP).avoids hn hnot

end Names

section Emitting

variable [Kinds S] {d c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- Such a process only emits on `c`, so its emissions avoid any other constant. -/
theorem SndEmitting.avoids (hne : d ≠ c) {N₀ : Finset S.Op} {Q : Proc S α Unit}
    (h : SndEmitting hc x N₀ Q) {υ σ : S.Srt} {u : Val S α Unit υ} {t : Val S α Unit σ}
    {R : Proc S α Unit} (heq : Q = .output u t R) : u.Avoids d := by
  cases h with
  | nil => exact absurd heq (by simp)
  | new => exact absurd heq (by simp)
  | out hn hτ hn₀ =>
    cases heq
    exact fun _ hocc => hne (eq_of_occurs_constTerm hc rfl hocc)

end Emitting

section Kinds

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α} {d : S.Op}
  {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- The invariant of a run of the may-test against the second projection *before* the phase change:
every running process is either the protocol, which avoids the fresh constant and whose `\pwait`s
hide the publication of a name, or a state of the may-test; and what waits is what the phase change
will promote. -/
structure DictPreInv (hd : S.arity d = 0) (E : Rules S α) (hc : S.arity c = 0) (x : α τ₀)
    (M : PreConfig S α Unit) : Prop where
  /-- Every running process is the protocol or the may-test. -/
  running : ∀ P ∈ M.running, (P.Avoids d ∧ SndWaits hc x P) ∨ DictPre hd E P
  /-- What waits is a publication or the second phase of the may-test. -/
  waiting : ∀ P ∈ M.waiting, P = newProc hc x ∨ DictPost hd E ∅ P
  /-- The processes are closed. -/
  closed : M.AllClosed
  /-- And their names are restricted. -/
  namesIn : M.AllNamesIn

/-- The invariant *after* the phase change: every process is a promoted copy of the publication or a
state of the may-test, nothing waits any more, and no name created since the phase change is held by
two processes at once. -/
structure DictPostInv (hd : S.arity d = 0) (E : Rules S α) (hc : S.arity c = 0) (x : α τ₀)
    (N₀ : Finset S.Op) (M : PreConfig S α Unit) : Prop where
  /-- Every running process publishes a name or is a state of the may-test. -/
  running : ∀ P ∈ M.running, SndEmitting hc x N₀ P ∨ DictPost hd E N₀ P
  /-- Nothing waits, so the phase cannot change again. -/
  waiting : M.waiting = 0
  /-- The names are restricted. -/
  namesIn : M.AllNamesIn
  /-- And they include the names of the phase change. -/
  base : ∀ i, N₀ ⊆ M.names i
  /-- No name created since the phase change is held by two processes at once. -/
  fresh : ∀ n : S.Op, Kinds.Nm n → n ∉ N₀ → holdCount n M.running ≤ 1

/-- **The invariant after the phase change is preserved.** The rules (par), (repl) and (wait) cannot
fire — no state of either side is a parallel composition, a replication or a `\pwait` — and neither
can (next), since nothing waits. What (comm) delivers is a name, by `SndEmitting.isName`, and it is
one the may-test does not already hold, by the count. -/
theorem DictPostInv.step (hpub : Kinds.Pub c) {hd : S.arity d = 0} {N₀ : Finset S.Op}
    {M M' : PreConfig S α Unit} (hI : DictPostInv hd E hc x N₀ M) (hstep : Transition E M M') :
    ∃ N₁ : Finset S.Op, N₀ ⊆ N₁ ∧ DictPostInv hd E hc x N₁ M' := by
  have hnm : M'.AllNamesIn := hstep.allNamesIn hI.namesIn
  have hbase : ∀ i, N₀ ⊆ M'.names i := fun i => (hI.base i).trans (hstep.names_subset i)
  cases hstep with
  | @nil N Pe Pa =>
    exact ⟨N₀, Finset.Subset.refl _, fun P hP => hI.running P (Multiset.mem_cons_of_mem hP),
      hI.waiting, hnm, hbase, fun n hn hn₀ => le_trans holdCount_le_cons (hI.fresh n hn hn₀)⟩
  | @par N Pe Pa P Q =>
    rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h <;> cases h
  | @repl N Pe Pa P =>
    rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h <;> cases h
  | @wait N Pe Pa P =>
    rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h <;> cases h
  | @next N Pe Pa hPa => exact absurd hI.waiting hPa
  | @test_true N Pe Pa τ u v P₁ P₂ hEqv =>
    have hdp : DictPost hd E N₀ (.ite u v P₁ P₂) := by
      rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h
      · cases h
      · exact h
    refine ⟨N₀, Finset.Subset.refl _, fun R hR => ?_, hI.waiting, hnm, hbase,
      fun n hn hn₀ => ?_⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inr (hdp.ite_true hEqv)
      · exact hI.running R (Multiset.mem_cons_of_mem hR)
    · exact le_trans (holdCount_cons_le_cons (P := Proc.ite u v P₁ P₂) (P' := P₁)
        fun hcon hav => hcon hav.2.2.1) (hI.fresh n hn hn₀)
  | @test_false N Pe Pa τ u v P₁ P₂ hNeqv =>
    have hdp : DictPost hd E N₀ (.ite u v P₁ P₂) := by
      rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h
      · cases h
      · exact h
    refine ⟨N₀, Finset.Subset.refl _, fun R hR => ?_, hI.waiting, hnm, hbase,
      fun n hn hn₀ => ?_⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Or.inr (hdp.ite_false hNeqv)
      · exact hI.running R (Multiset.mem_cons_of_mem hR)
    · exact le_trans (holdCount_cons_le_cons (P := Proc.ite u v P₁ P₂) (P' := P₂)
        fun hcon hav => hcon hav.2.2.2) (hI.fresh n hn hn₀)
  | @new N Pe Pa τ y P n hn hτ hfresh =>
    have hse : SndEmitting hc x N₀ (.new y P) := by
      rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h
      · exact h
      · cases h
    cases hse with
    | new =>
      have hn₀ : n ∉ N₀ := fun hmem => hfresh () (hI.base () hmem)
      have h1 : Val.substVar (fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c))) x
            (fun _ => (nameTerm hn hτ : Term S α τ₀))
          = fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c)) :=
        funext fun _ => constTerm_subst ..
      have h2 : Val.substVar (fun _ : Unit => (Term.var x : Term S α τ₀)) x
            (fun _ => (nameTerm hn hτ : Term S α τ₀))
          = fun _ : Unit => (nameTerm hn hτ : Term S α τ₀) :=
        funext fun _ => Term.substVar_self ..
      have hsub : (Proc.output (fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c)))
            (fun _ : Unit => (Term.var x : Term S α τ₀)) Proc.nil).substVar x
              (fun _ => (nameTerm hn hτ : Term S α τ₀))
          = Proc.output (fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c)))
            (fun _ : Unit => (nameTerm hn hτ : Term S α τ₀)) Proc.nil := by
        rw [Proc.substVar, h1, h2, Proc.substVar]
      rw [hsub] at hnm hbase ⊢
      refine ⟨N₀, Finset.Subset.refl _, fun R hR => ?_, hI.waiting, hnm, hbase,
        fun m hm hm₀ => ?_⟩
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact Or.inl (.out hn hτ hn₀)
        · exact hI.running R (Multiset.mem_cons_of_mem hR)
      · by_cases hmn : m = n
        · subst hmn
          have hzero : holdCount m Pe = 0 :=
            holdCount_of_namesIn hm
              (fun P hP => hI.namesIn.1 P (Multiset.mem_cons_of_mem hP)) hfresh
          exact le_trans (holdCount_cons_le_succ ..) (by omega)
        · refine le_trans (le_of_eq (holdCount_cons_of_avoids ?_)) ?_
          · refine ⟨fun _ hocc => ?_, fun _ hocc => hmn (eq_of_occurs_constTerm _ hτ hocc), trivial⟩
            exact Kinds.nm_not_pub m hm (eq_of_occurs_constTerm hc rfl hocc ▸ hpub)
          · exact le_trans holdCount_le_cons (hI.fresh m hm hm₀)
  | @comm N Pe Pa τ υ u v y t P₀ Q hEqv =>
    have hdp : DictPost hd E N₀ (.input u y P₀) := by
      rcases hI.running _ (Multiset.mem_cons_self _ _) with h | h
      · cases h
      · exact h
    have hse : SndEmitting hc x N₀ (.output v t Q) := by
      rcases hI.running _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) with h | h
      · exact h
      · exact absurd rfl h.not_output
    cases hse with
    | @out n hn hτ hn₀ =>
      have hout : ¬ (Proc.output (fun _ : Unit => (constTerm hc rfl : Term S α (S.resSort c)))
          (fun _ : Unit => (nameTerm hn hτ : Term S α τ₀)) Proc.nil).Avoids n :=
        fun hav => hav.2.1 () (occurs_constTerm (Kinds.nm_arity n hn) hτ)
      have hcount := hI.fresh n hn hn₀
      rw [Multiset.cons_swap, holdCount_cons_of_holds hout] at hcount
      have hzero : holdCount n (Proc.input u y P₀ ::ₘ Pe) = 0 := by omega
      have hav : P₀.Avoids n :=
        (avoids_of_holdCount hzero (Multiset.mem_cons_self _ _)).2
      have hnN : n ∈ N () :=
        (hI.namesIn.1 _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).2.1 () n hn
          (occurs_constTerm (Kinds.nm_arity n hn) hτ)
      refine ⟨insert n N₀, Finset.subset_insert _ _, fun R hR => ?_, hI.waiting, hnm,
        fun i => Finset.insert_subset hnN (hI.base i), fun m hm hm₀ => ?_⟩
      · rcases Multiset.mem_cons.mp hR with rfl | hR
        · exact Or.inr (hdp.input_inv n hn hτ hn₀ hav)
        · rcases Multiset.mem_cons.mp hR with rfl | hR
          · exact Or.inl .nil
          · have havR : R.Avoids n := avoids_of_holdCount hzero (Multiset.mem_cons_of_mem hR)
            rcases hI.running R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR)) with h | h
            · exact Or.inl (h.insert' havR)
            · exact Or.inr (h.mono (Finset.subset_insert _ _))
      · have hmn : m ≠ n := fun hcon => hm₀ (hcon ▸ Finset.mem_insert_self _ _)
        have hm₀' : m ∉ N₀ := fun hcon => hm₀ (Finset.mem_insert_of_mem hcon)
        refine le_trans (le_of_eq holdCount_cons_nil_cons) ?_
        refine le_trans (holdCount_cons_le_cons (P := Proc.input u y P₀) fun hcon hh => ?_)
          (le_trans holdCount_le_cons (Multiset.cons_swap .. ▸ hI.fresh m hm hm₀'))
        refine hcon (Proc.Avoids.substVar ?_ hh.2)
        exact fun _ hocc => hmn (eq_of_occurs_constTerm _ hτ hocc)

/-- **The invariant before the phase change is preserved, and the phase change takes it to the
invariant of the second phase** — with the names of the configuration as the names the second phase
starts from, so that no name created later is held by two processes at once. -/
theorem DictPreInv.step (hdpub : Kinds.Pub d) {hd : S.arity d = 0} {M M' : PreConfig S α Unit}
    (hI : DictPreInv hd E hc x M) (hstep : Transition E M M') :
    DictPreInv hd E hc x M' ∨ ∃ N₀ : Finset S.Op, DictPostInv hd E hc x N₀ M' := by
  have hnm : M'.AllNamesIn := hstep.allNamesIn hI.namesIn
  have hcl : M'.AllClosed := hstep.allClosed hI.closed
  cases hstep with
  | @nil N Pe Pa =>
    exact Or.inl ⟨fun P hP => hI.running P (Multiset.mem_cons_of_mem hP), hI.waiting, hcl, hnm⟩
  | @par N Pe Pa P Q =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · exact Or.inl ⟨hav.1, hw.1⟩
      · cases hdp
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · rcases h with ⟨hav, hw⟩ | hdp
        · exact Or.inl ⟨hav.2, hw.2⟩
        · cases hdp
      · exact hI.running R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · exact Or.inl ⟨hav, hw⟩
      · cases hdp
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact h
      · exact hI.running R (Multiset.mem_cons_of_mem hR)
  | @test_true N Pe Pa τ u v P₁ P₂ hEqv =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · exact Or.inl ⟨hav.2.2.1, hw.1⟩
      · cases hdp
    · exact hI.running R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P₁ P₂ hNeqv =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · exact Or.inl ⟨hav.2.2.2, hw.2⟩
      · cases hdp
    · exact hI.running R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ y P n hn hτ hfresh =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · refine Or.inl ⟨Proc.Avoids.substVar (P := P) ?_ hav, SndWaits.substVar (P := P) hw⟩
        refine fun _ hocc => ?_
        obtain rfl : d = n := eq_of_occurs_constTerm (Kinds.nm_arity n hn) hτ hocc
        exact Kinds.nm_not_pub d hn hdpub
      · cases hdp
    · exact hI.running R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P =>
    have h := hI.running _ (Multiset.mem_cons_self _ _)
    refine Or.inl ⟨fun R hR => hI.running R (Multiset.mem_cons_of_mem hR), fun R hR => ?_,
      hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases h with ⟨hav, hw⟩ | hdp
      · exact Or.inl hw
      · exact Or.inr hdp.wait_inv
    · exact hI.waiting R hR
  | @comm N Pe Pa τ υ u v y t P₀ Q hEqv =>
    have hin := hI.running _ (Multiset.mem_cons_self _ _)
    have hout := hI.running _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have htcl : t.Closed :=
      Val.closed_of_subset_empty (hI.closed.1 _ (Multiset.mem_cons_of_mem
        (Multiset.mem_cons_self _ _))).2.1
    have htav : t.Avoids d := by
      rcases hout with ⟨hav, -⟩ | hdp
      · exact hav.2.1
      · exact hdp.output_inv.2.1
    refine Or.inl ⟨fun R hR => ?_, hI.waiting, hcl, hnm⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · rcases hin with ⟨hav, hw⟩ | hdp
      · exact Or.inl ⟨Proc.Avoids.substVar (P := P₀) htav hav.2,
          SndWaits.substVar (P := P₀) hw⟩
      · exact Or.inr (hdp.input_inv t htcl htav)
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · rcases hout with ⟨hav, hw⟩ | hdp
        · exact Or.inl ⟨hav.2.2, hw⟩
        · exact Or.inr hdp.output_inv.2.2
      · exact hI.running R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @next N Pe Pa hPa =>
    refine Or.inr ⟨N (), fun P hP => ?_, rfl, hnm, fun _ => Finset.Subset.refl _,
      fun n hn hn₀ => ?_⟩
    · rcases hI.waiting P hP with rfl | hdp
      · exact Or.inl .new
      · exact Or.inr (hdp.mono (Finset.empty_subset _))
    · rw [holdCount_eq_zero fun P hP => (hnm.1 P hP).avoids hn fun _ => hn₀]
      exact Nat.zero_le 1

/-- The invariant of a run of the may-test against the second projection, in either phase. -/
def DictRun (hd : S.arity d = 0) (E : Rules S α) (hc : S.arity c = 0) (x : α τ₀)
    (M : PreConfig S α Unit) : Prop :=
  DictPreInv hd E hc x M ∨ ∃ N₀ : Finset S.Op, DictPostInv hd E hc x N₀ M

variable {hd : S.arity d = 0}

/-- **Every step keeps it.** -/
theorem DictRun.step (hdpub : Kinds.Pub d) (hpub : Kinds.Pub c) {M M' : PreConfig S α Unit}
    (hI : DictRun hd E hc x M) (hstep : Transition E M M') : DictRun hd E hc x M' := by
  rcases hI with hI | ⟨N₀, hI⟩
  · exact hI.step hdpub hstep
  · obtain ⟨N₁, -, hI'⟩ := hI.step hpub hstep
    exact Or.inr ⟨N₁, hI'⟩

/-- And so does every run. -/
theorem DictRun.transitions (hdpub : Kinds.Pub d) (hpub : Kinds.Pub c)
    {M M' : PreConfig S α Unit} (hI : DictRun hd E hc x M) (hsteps : Transitions E M M') :
    DictRun hd E hc x M' := by
  induction hsteps with
  | refl => exact hI
  | tail _ hlast ih => exact ih.step hdpub hpub hlast

/-- **No run of the may-test against the second projection signals.** Before the phase change the
protocol and the may-test both avoid the fresh constant; after it, the protocol publishes on `c`
and the may-test's only emission is the signal, which sits behind a test that cannot fail. This is
the negative half of Proposition 3.6. -/
theorem DictRun.not_barb [∀ τ' : S.Srt, Infinite (α τ')] (hfree : FreeSem E d)
    (hnd : ¬ Degenerate E (S.resSort d)) (hne : d ≠ c) (hdpub : Kinds.Pub d) (hpub : Kinds.Pub c)
    {M : PreConfig S α Unit} (hI : DictRun hd E hc x M) : ¬ Barb E M (signalChan hd) := by
  rintro ⟨M', hsteps, P, hP, υ, v, t, R, rfl, hv⟩
  have hocc : Occurs d (v ()) := occurs_of_conv_constTerm hfree hnd hd (hv ())
  rcases hI.transitions hdpub hpub hsteps with hI' | ⟨N₀, hI'⟩
  · rcases hI'.running _ hP with ⟨hav, -⟩ | hdp
    · exact hav.1 () hocc
    · exact hdp.output_inv.1 () hocc
  · rcases hI'.running _ hP with hse | hdp
    · exact hse.avoids hne rfl () hocc
    · exact absurd rfl hdp.not_output

end Kinds

end DictRun

/-! ## From the shape to the states of the run

The shape says what the may-test *is*; `DictRun` needs to know what it *does*. The step from one to
the other is where the bookkeeping the invariant was designed to avoid gets done, once: a reception
after the phase change puts a name where the inner half of the test holds a constant, so the
replacement relating the two halves has to be extended by it — and a reception before the phase
change puts the same value on both sides, so the replacement is left alone.
-/

section Establish

variable [DecidableEq (Sigma α)] {d : S.Op}

/-- Replacing constants by closed terms in a closed term leaves it closed. -/
theorem varFinset_replaceConsts {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hg : ∀ (f : S.Op) (w : Term S α (S.resSort f)), g f = some w → w.varFinset = ∅)
    {σ₀ : S.Srt} {t : Term S α σ₀} (ht : t.varFinset = ∅) :
    (replaceConsts g t).varFinset = ∅ := by
  induction t with
  | var x => simp at ht
  | app f hf ts ih =>
    cases hgf : g f with
    | some w =>
      subst hf
      rw [replaceConsts_app_some hgf rfl]
      exact hg f w hgf
    | none =>
      rw [replaceConsts_app_none hgf, Term.varFinset_app]
      rw [Term.varFinset_app] at ht
      refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
      obtain ⟨i, -, hz⟩ := Finset.mem_biUnion.mp hz
      refine absurd hz ?_
      rw [ih i (Finset.eq_empty_of_forall_notMem fun w hw => ?_)]
      · simp
      · exact absurd (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hw⟩) (by rw [ht]; simp)

/-- A closed replacement can be pushed through a substitution. -/
theorem replaceConsts_subst_of_varFinset {g : ∀ f : S.Op, Option (Term S α (S.resSort f))}
    (hg : ∀ (f : S.Op) (w : Term S α (S.resSort f)), g f = some w → w.varFinset = ∅)
    {σ₀ : S.Srt} (t : Term S α σ₀) (ς : Subst S α α) :
    replaceConsts g (t.subst ς) = (replaceConsts g t).subst fun ω w => replaceConsts g (ς ω w) :=
  replaceConsts_subst_of_closed
    (fun f w hgf ς' => Term.subst_eq_self_of_closed (hg f w hgf) ς') t ς

/-- Substituting does not change which variables a process binds. -/
theorem Proc.boundVars_substVar {υ : S.Srt} (y : α υ) (t : Val S α ι υ) (P : Proc S α ι) :
    (P.substVar y t).boundVars = P.boundVars := by
  induction P with
  | nil => rfl
  | par P Q ihP ihQ => rw [Proc.substVar, boundVars, boundVars, ihP, ihQ]
  | repl P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | output u v P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | ite u v P Q ihP ihQ => rw [Proc.substVar, boundVars, boundVars, ihP, ihQ]
  | wait P ih => rw [Proc.substVar, boundVars, boundVars, ih]
  | input u z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
      rfl
    · rw [ite_eq_right hz, boundVars, boundVars, ih]
  | new z P ih =>
    rw [Proc.substVar]
    by_cases hz : (⟨_, z⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
    · rw [ite_eq_left hz]
    · rw [ite_eq_right hz, boundVars, boundVars, ih]

/-- Substituting into the guarded test. -/
theorem substVar_dictTest {hd : S.arity d = 0} {υ : S.Srt} (y : α υ) (t : Val S α Unit υ)
    {τ : S.Srt} (A B A' B' : Val S α Unit τ) :
    (dictTest hd A B A' B').substVar y t
      = dictTest hd (A.substVar y t) (B.substVar y t) (A'.substVar y t) (B'.substVar y t) := by
  simp only [dictTest, Proc.substVar]
  rw [show Val.substVar (fun _ : Unit => (constTerm hd rfl : Term S α (S.resSort d))) y t
      = (fun _ : Unit => (constTerm hd rfl : Term S α (S.resSort d))) from
    funext fun _ => constTerm_subst ..]

section Repl

variable [Kinds S] {E : Rules S α}

/-- **The computation behind a reception after the phase change.** The name the protocol publishes
goes into the outer half of the test, where the inner half holds the fresh constant it stands for,
so the replacement relating the two gains that name. When the test replaces nothing at that
variable the name goes into both halves instead, and the replacement is left as it was — which is
why it must not already move that name. -/
theorem exists_repl_substVar {θ : Subst S α α} (hθ : ThetaOk θ)
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} (hgnm : ∀ f, Replaced g f → Kinds.Nm f)
    (hgcl : ∀ (f : S.Op) (w : Term S α (S.resSort f)), g f = some w → w.varFinset = ∅)
    {υ : S.Srt} (y : α υ) {n : S.Op} (hn : Kinds.Nm n) (hτ : S.resSort n = υ)
    (hng : ¬ Replaced g n) :
    ∃ g' : ∀ f : S.Op, Option (Term S α (S.resSort f)),
      (∀ f, Replaced g' f → Kinds.Nm f) ∧
      (∀ (f : S.Op) (w : Term S α (S.resSort f)), g' f = some w → w.varFinset = ∅) ∧
      (∀ f, Replaced g' f → f = n ∨ Replaced g f) ∧
      ∀ {σ₀ : S.Srt} (M : Term S α σ₀), ¬ Occurs n M →
        (replaceConsts g (M.subst θ)).subst (Term.substVar y (nameTerm hn hτ))
          = replaceConsts g' ((M.subst (Term.substVar y (nameTerm hn hτ))).subst θ) := by
  classical
  subst hτ
  -- the published name survives a replacement that does not move it, and it is closed
  have hnname : replaceConsts g (nameTerm hn rfl : Term S α (S.resSort n)) = nameTerm hn rfl :=
    replaceConsts_eq_self fun f hf => by
      rw [eq_of_occurs_constTerm (Kinds.nm_arity n hn) rfl hf]
      exact eq_none_of_not_replaced hng
  -- no value of `θ` contains a name, so no replacement of names touches one
  have hθnm : ∀ z : Sigma α, ¬ Occurs n (θ z.1 z.2) := by
    intro z hocc
    rcases hθ z with hz | ⟨-, hpub⟩
    · rw [hz] at hocc
      exact Occurs.var_inv hocc
    · exact hpub.not_occurs_nm hn hocc
  -- and the values of `θ` are left alone by the reception
  have hfix : ∀ z : Sigma α, z ≠ (⟨S.resSort n, y⟩ : Sigma α) →
      (replaceConsts g (θ z.1 z.2)).subst (Term.substVar y (nameTerm hn rfl))
        = replaceConsts g (θ z.1 z.2) := by
    intro z hzy
    rcases hθ z with hz | ⟨hzcl, -⟩
    · rw [hz]
      change (Term.var z.2).subst (Term.substVar y (nameTerm hn rfl)) = Term.var z.2
      exact Term.substVar_of_ne y (nameTerm hn rfl) z.2 hzy
    · exact Term.subst_eq_self_of_closed (varFinset_replaceConsts hgcl hzcl) _
  -- the shape of the computation, for whichever replacement the two cases give
  have key : ∀ g' : ∀ f : S.Op, Option (Term S α (S.resSort f)),
      (∀ (f : S.Op) (w : Term S α (S.resSort f)), g' f = some w → w.varFinset = ∅) →
      (∀ z : Sigma α, replaceConsts g' (((Term.substVar y (nameTerm hn rfl)) z.1 z.2).subst θ)
        = (replaceConsts g (θ z.1 z.2)).subst (Term.substVar y (nameTerm hn rfl))) →
      (∀ {σ₀ : S.Srt} (M : Term S α σ₀), ¬ Occurs n M →
        replaceConsts g' M = replaceConsts g M) →
      ∀ {σ₀ : S.Srt} (M : Term S α σ₀), ¬ Occurs n M →
        (replaceConsts g (M.subst θ)).subst (Term.substVar y (nameTerm hn rfl))
          = replaceConsts g' ((M.subst (Term.substVar y (nameTerm hn rfl))).subst θ) := by
    intro g' hgcl' hz hMeq σ₀ M hM
    rw [replaceConsts_subst_of_varFinset hgcl, Term.subst_subst, Term.subst_subst,
      replaceConsts_subst_of_varFinset hgcl', hMeq M hM]
    exact congrArg (fun ς : Subst S α α => Term.subst ς (replaceConsts g M))
      (funext fun ω => funext fun w => (hz ⟨ω, w⟩).symm)
  rcases hθ (⟨S.resSort n, y⟩ : Sigma α) with hy | ⟨hycl, hypub⟩
  · -- the test replaces nothing at `y`: the name goes into both halves
    refine ⟨g, hgnm, hgcl, fun f hf => Or.inr hf, key g hgcl (fun z => ?_) fun _ _ => rfl⟩
    by_cases hzy : z = (⟨S.resSort n, y⟩ : Sigma α)
    · subst hzy
      rw [Term.substVar_self, nameTerm_subst, hnname, hy]
      change (nameTerm hn rfl : Term S α (S.resSort n))
        = (Term.var y).subst (Term.substVar y (nameTerm hn rfl))
      rw [Term.subst_var, Term.substVar_self]
    · rw [Term.substVar_of_ne y (nameTerm hn rfl) z.2 hzy, hfix z hzy]
      rfl
  · -- the test holds a constant at `y`: the replacement gains the name
    refine ⟨replUpdate g n (θ (S.resSort n) y), fun f hf => ?_, fun f w hgf => ?_,
      fun f hf => replaced_replUpdate hf, key _ (fun f w hgf => ?_) (fun z => ?_)
        fun M hM => replaceConsts_replUpdate_of_not_occurs hM⟩
    · rcases replaced_replUpdate hf with rfl | hf'
      · exact hn
      · exact hgnm f hf'
    · by_cases hfn : n = f
      · subst hfn
        rw [replUpdate_self] at hgf
        rw [← Option.some_inj.mp hgf]
        exact hycl
      · rw [replUpdate_of_ne g n _ hfn] at hgf
        exact hgcl f w hgf
    · by_cases hfn : n = f
      · subst hfn
        rw [replUpdate_self] at hgf
        rw [← Option.some_inj.mp hgf]
        exact hycl
      · rw [replUpdate_of_ne g n _ hfn] at hgf
        exact hgcl f w hgf
    · by_cases hzy : z = (⟨S.resSort n, y⟩ : Sigma α)
      · subst hzy
        rw [Term.substVar_self, nameTerm_subst,
          replaceConsts_nameTerm hn rfl (replUpdate_self g n (θ (S.resSort n) y)),
          replaceConsts_eq_self (t := θ (S.resSort n) y) fun f hf =>
            eq_none_of_not_replaced fun hc => Kinds.nm_not_pub f (hgnm f hc) (hypub f hf),
          Term.subst_eq_self_of_closed hycl]
      · rw [Term.substVar_of_ne y (nameTerm hn rfl) z.2 hzy, hfix z hzy]
        change replaceConsts (replUpdate g n (θ (S.resSort n) y)) (θ z.1 z.2)
          = replaceConsts g (θ z.1 z.2)
        exact replaceConsts_replUpdate_of_not_occurs (hθnm z)

/-- **A reception takes a state of the chain to a state of the chain**, with the replacement
extended by the name received. -/
theorem DictState.substVar {hd : S.arity d = 0} {τ : S.Srt} {θ : Subst S α α} (hθ : ThetaOk θ)
    {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} (hgnm : ∀ f, Replaced g f → Kinds.Nm f)
    (hgcl : ∀ (f : S.Op) (w : Term S α (S.resSort f)), g f = some w → w.varFinset = ∅)
    {k : Nat} {Q : Proc S α Unit} (h : DictState hd (τ := τ) θ g k Q)
    {υ : S.Srt} {y : α υ} (hyQ : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars)
    {n : S.Op} (hn : Kinds.Nm n) (hτ : S.resSort n = υ) (hnQ : Q.Avoids n)
    (hng : ¬ Replaced g n) :
    ∃ g' : ∀ f : S.Op, Option (Term S α (S.resSort f)),
      (∀ f, Replaced g' f → Kinds.Nm f) ∧
      (∀ (f : S.Op) (w : Term S α (S.resSort f)), g' f = some w → w.varFinset = ∅) ∧
      (∀ f, Replaced g' f → f = n ∨ Replaced g f) ∧
      DictState hd (τ := τ) θ g' k (Q.substVar y fun _ => nameTerm hn hτ) := by
  classical
  obtain ⟨g', hgnm', hgcl', hdom', hkey⟩ := exists_repl_substVar hθ hgnm hgcl y hn hτ hng
  refine ⟨g', hgnm', hgcl', hdom', ?_⟩
  induction h with
  | test A B =>
    rw [substVar_dictTest,
      show Val.substVar (fun i => replaceConsts g ((A i).subst θ)) y
            (fun _ => (nameTerm hn hτ : Term S α υ))
          = (fun i => replaceConsts g' (((A.substVar y fun _ => nameTerm hn hτ) i).subst θ)) from
        funext fun _ => hkey (A ()) (hnQ.1 ()),
      show Val.substVar (fun i => replaceConsts g ((B i).subst θ)) y
            (fun _ => (nameTerm hn hτ : Term S α υ))
          = (fun i => replaceConsts g' (((B.substVar y fun _ => nameTerm hn hτ) i).subst θ)) from
        funext fun _ => hkey (B ()) (hnQ.2.1 ())]
    exact .test _ _
  | inp u y' hy' h' ih =>
    have hne : (⟨_, y'⟩ : Sigma α) ≠ (⟨υ, y⟩ : Sigma α) := fun hcon =>
      hyQ (hcon ▸ Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hne]
    refine .inp _ y' ?_ (ih (fun hcon => hyQ (Set.mem_insert_of_mem _ hcon)) hnQ.2)
    rw [Proc.boundVars_substVar]
    exact hy'

/-- Substituting a closed value for a variable the test leaves alone commutes with the test's own
substitution: this is why a reception *before* the phase change puts the same value into both halves
of the test. -/
theorem subst_substVar_comm {θ : Subst S α α} (hθ : ThetaOk θ) {υ : S.Srt} {y : α υ}
    (hθy : θ υ y = Term.var y) {t : Term S α υ} (htcl : t.varFinset = ∅) {σ₀ : S.Srt}
    (M : Term S α σ₀) :
    (M.subst θ).subst (Term.substVar y t) = (M.subst (Term.substVar y t)).subst θ := by
  rw [Term.subst_subst, Term.subst_subst]
  refine congrArg (fun ς : Subst S α α => M.subst ς) (funext fun ω => funext fun w => ?_)
  by_cases hw : (⟨ω, w⟩ : Sigma α) = (⟨υ, y⟩ : Sigma α)
  · obtain ⟨rfl, hw'⟩ := Sigma.mk.injEq .. ▸ hw
    obtain rfl := eq_of_heq hw'
    rw [hθy, Term.subst_var, Term.substVar_self]
    exact (Term.subst_eq_self_of_closed htcl θ).symm
  · rw [Term.substVar_of_ne y t w hw, Term.subst_var]
    rcases hθ (⟨ω, w⟩ : Sigma α) with hz | ⟨hzcl, -⟩
    · rw [hz]
      exact Term.substVar_of_ne y t w hw
    · exact Term.subst_eq_self_of_closed hzcl _

/-- **A reception before the phase change leaves the tail of the may-test a tail of the may-test.**
Both halves of its test receive the value, so the replacement relating them is untouched. -/
theorem DictState.substVarClosed {hd : S.arity d = 0} {τ : S.Srt} {θ : Subst S α α}
    (hθ : ThetaOk θ) {k : Nat} {Q : Proc S α Unit}
    (h : DictState hd (τ := τ) θ (fun _ => none) k Q) {υ : S.Srt} {y : α υ}
    (hyQ : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars) (hθy : θ υ y = Term.var y)
    {t : Val S α Unit υ} (htcl : t.Closed) :
    DictState hd (τ := τ) θ (fun _ => none) k (Q.substVar y t) := by
  have h0 : ∀ {σ₀ : S.Srt} (M : Term S α σ₀),
      replaceConsts (fun _ : S.Op => none) M = M := fun M =>
    replaceConsts_eq_self fun _ _ => rfl
  induction h with
  | test A B =>
    have hAB : ∀ M : Val S α Unit τ,
        (fun i => replaceConsts (fun _ : S.Op => none) ((M i).subst θ))
          = fun i => (M i).subst θ := fun M => funext fun _ => h0 _
    rw [hAB A, hAB B, substVar_dictTest,
      show Val.substVar (fun i => (A i).subst θ) y t
          = (fun i => replaceConsts (fun _ => none) (((A.substVar y t) i).subst θ)) from by
        rw [hAB (A.substVar y t)]
        exact funext fun _ => subst_substVar_comm hθ hθy (htcl ()) (A ()),
      show Val.substVar (fun i => (B i).subst θ) y t
          = (fun i => replaceConsts (fun _ => none) (((B.substVar y t) i).subst θ)) from by
        rw [hAB (B.substVar y t)]
        exact funext fun _ => subst_substVar_comm hθ hθy (htcl ()) (B ())]
    exact .test _ _
  | inp u y' hy' h' ih =>
    have hne : (⟨_, y'⟩ : Sigma α) ≠ (⟨υ, y⟩ : Sigma α) := fun hcon =>
      hyQ (hcon ▸ Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hne]
    refine .inp _ y' ?_ (ih fun hcon => hyQ (Set.mem_insert_of_mem _ hcon))
    rw [Proc.boundVars_substVar]
    exact hy'


/-- A reception before the phase change whose variable the tail does not use leaves the tail
alone. -/
theorem DictState.substVarFree {hd : S.arity d = 0} {τ : S.Srt} {θ : Subst S α α}
    (hθ : ThetaOk θ) {k : Nat} {Q : Proc S α Unit}
    (h : DictState hd (τ := τ) θ (fun _ => none) k Q) {υ : S.Srt} {y : α υ}
    (hyQ : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars) (hfree : (⟨υ, y⟩ : Sigma α) ∉ Q.freeVars)
    {t : Val S α Unit υ} :
    DictState hd (τ := τ) θ (fun _ => none) k (Q.substVar y t) := by
  have h0 : ∀ {σ₀ : S.Srt} (M : Term S α σ₀),
      replaceConsts (fun _ : S.Op => none) M = M := fun M =>
    replaceConsts_eq_self fun _ _ => rfl
  induction h with
  | test A B =>
    have hAB : ∀ M : Val S α Unit τ,
        (fun i => replaceConsts (fun _ : S.Op => none) ((M i).subst θ))
          = fun i => (M i).subst θ := fun M => funext fun _ => h0 _
    have hvars : ∀ M : Val S α Unit τ, (⟨υ, y⟩ : Sigma α) ∉ (M ()).varFinset →
        (⟨υ, y⟩ : Sigma α) ∉ ((M ()).subst θ).varFinset := by
      intro M hM hc
      rw [Term.varFinset_subst, Finset.mem_biUnion] at hc
      obtain ⟨w, hw, hc⟩ := hc
      rcases hθ w with hz | ⟨hzcl, -⟩
      · rw [hz] at hc
        simp only [Term.varFinset_var, Finset.mem_singleton] at hc
        exact hM (hc ▸ hw)
      · rw [hzcl] at hc
        simp at hc
    have hA : (⟨υ, y⟩ : Sigma α) ∉ (A ()).varFinset := by
      intro hc
      refine hfree ?_
      simp only [dictTest, Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion]
      exact Or.inl (Or.inl (Or.inl ⟨(), by simpa using hc⟩))
    have hB : (⟨υ, y⟩ : Sigma α) ∉ (B ()).varFinset := by
      intro hc
      refine hfree ?_
      simp only [dictTest, Proc.freeVars, Val.vars, Set.mem_union, Set.mem_iUnion]
      exact Or.inl (Or.inl (Or.inr ⟨(), by simpa using hc⟩))
    rw [hAB A, hAB B, substVar_dictTest,
      show (A.substVar y t : Val S α Unit τ) = A from
        funext fun _ => subst_substVar_eq_self hA,
      show (B.substVar y t : Val S α Unit τ) = B from
        funext fun _ => subst_substVar_eq_self hB,
      show Val.substVar (fun i => (A i).subst θ) y t = (fun i => (A i).subst θ) from
        funext fun _ => subst_substVar_eq_self (hvars A hA),
      show Val.substVar (fun i => (B i).subst θ) y t = (fun i => (B i).subst θ) from
        funext fun _ => subst_substVar_eq_self (hvars B hB), ← hAB A, ← hAB B]
    exact .test _ _
  | inp u y' hy' h' ih =>
    have hne : (⟨_, y'⟩ : Sigma α) ≠ (⟨υ, y⟩ : Sigma α) := fun hcon =>
      hyQ (hcon ▸ Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hne]
    refine .inp _ y' ?_ (ih (fun hcon => hyQ (Set.mem_insert_of_mem _ hcon)) ?_)
    · rw [Proc.boundVars_substVar]
      exact hy'
    · intro hc
      refine hfree ?_
      simp only [Proc.freeVars, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      exact Or.inr ⟨hc, fun hcon => hne hcon.symm⟩


/-- The shape of the may-test before the phase change, with the signal constant fixed: the prefixes
avoid it, and behind the `\pwait` is a chain. The index counts the prefixes, which is what the
induction to `DictPre` goes by — a reception substitutes into the tail, so the statement cannot be
read off the derivation. -/
inductive DictPreShape {d : S.Op} (hd : S.arity d = 0) {τ : S.Srt} (θ : Subst S α α) :
    Nat → Proc S α Unit → Prop
  | wait {k : Nat} {Q : Proc S α Unit} (h : DictState hd (τ := τ) θ (fun _ => none) k Q) :
      DictPreShape hd θ 0 Q.wait
  | out {n : Nat} {σ' υ : S.Srt} (u : Val S α Unit σ') (v : Val S α Unit υ)
      (hu : u.Avoids d) (hv : v.Avoids d) {Q : Proc S α Unit}
      (h : DictPreShape hd (τ := τ) θ n Q) : DictPreShape hd (τ := τ) θ (n + 1) (.output u v Q)
  | inp {n : Nat} {σ' υ : S.Srt} (u : Val S α Unit σ') (y : α υ) {Q : Proc S α Unit}
      (hy : (⟨υ, y⟩ : Sigma α) ∉ Q.boundVars)
      (hθ : θ υ y = Term.var y ∨ (⟨υ, y⟩ : Sigma α) ∉ Q.freeVars)
      (h : DictPreShape hd (τ := τ) θ n Q) : DictPreShape hd (τ := τ) θ (n + 1) (.input u y Q)

/-- **A reception before the phase change takes the shape to the shape.** -/
theorem DictPreShape.substVar {hd : S.arity d = 0} {τ : S.Srt} {θ : Subst S α α}
    (hθ : ThetaOk θ) {n : Nat} {P : Proc S α Unit}
    (h : DictPreShape hd (τ := τ) θ n P) {υ : S.Srt} {y : α υ}
    (hyP : (⟨υ, y⟩ : Sigma α) ∉ P.boundVars)
    (hθy : θ υ y = Term.var y ∨ (⟨υ, y⟩ : Sigma α) ∉ P.freeVars)
    {t : Val S α Unit υ} (htcl : t.Closed) (htd : t.Avoids d) :
    DictPreShape hd (τ := τ) θ n (P.substVar y t) := by
  induction h with
  | wait h =>
    rw [Proc.substVar]
    rcases hθy with hθy | hfree
    · exact .wait (h.substVarClosed hθ hyP hθy htcl)
    · exact .wait (h.substVarFree hθ hyP hfree)
  | out u v hu hv h ih =>
    rw [Proc.substVar]
    refine .out _ _ (Proc.Val.Avoids.substVar hu htd) (Proc.Val.Avoids.substVar hv htd)
      (ih hyP ?_)
    rcases hθy with hθy | hfree
    · exact Or.inl hθy
    · refine Or.inr fun hc => hfree ?_
      simp only [Proc.freeVars, Set.mem_union]
      exact Or.inr hc
  | @inp n σ'' υ'' u y' Q hy' hθ' h ih =>
    have hne : (⟨υ'', y'⟩ : Sigma α) ≠ (⟨υ, y⟩ : Sigma α) := fun hcon =>
      hyP (hcon ▸ Set.mem_insert _ _)
    rw [Proc.substVar, ite_eq_right hne]
    refine .inp _ y' ?_ ?_ (ih (fun hcon => hyP (Set.mem_insert_of_mem _ hcon)) ?_)
    · rw [Proc.boundVars_substVar]
      exact hy'
    · rcases hθ' with hθ' | hfree'
      · exact Or.inl hθ'
      · refine Or.inr fun hc => hfree' ?_
        have hsub : (Q.substVar y t).ClosedIn Q.freeVars :=
          Proc.ClosedIn.substVar htcl
            ((Q.closedIn_iff _).mpr fun z hz => Set.mem_insert_of_mem _ hz)
        exact ((Q.substVar y t).closedIn_iff _).mp hsub hc
    · rcases hθy with hθy | hfree
      · exact Or.inl hθy
      · refine Or.inr fun hc => hfree ?_
        simp only [Proc.freeVars, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
        exact Or.inr ⟨hc, fun hcon => hne hcon.symm⟩


variable [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]

/-- **A state of the chain is a state of the run.** The implication the guarded test needs is that
convertibility survives both a substitution and a replacement of free constants, which is
Proposition 2.5's corollary; the receptions are handled by extending the replacement, and each one
adds the name it receives to those the may-test may no longer be given. -/
theorem dictPost_of_dictState (hfreenm : FreeNames E) {hd : S.arity d = 0} {τ : S.Srt}
    {θ : Subst S α α} (hθ : ThetaOk θ) :
    ∀ (k : Nat) {g : ∀ f : S.Op, Option (Term S α (S.resSort f))} {Nav : Finset S.Op}
      {Q : Proc S α Unit}, (∀ f, Replaced g f → Kinds.Nm f) →
      (∀ (f : S.Op) (w : Term S α (S.resSort f)), g f = some w → w.varFinset = ∅) →
      (∀ f, Replaced g f → f ∈ Nav) → DictState hd (τ := τ) θ g k Q → DictPost hd E Nav Q := by
  intro k
  induction k with
  | zero =>
    intro g Nav Q hgnm hgcl hgdom h
    cases h with
    | test A B =>
      exact .test fun heq i =>
        conv_replaceConsts (fun f hf => hfreenm f (hgnm f hf)) (conv_subst (heq i) θ)
  | succ k ih =>
    intro g Nav Q hgnm hgcl hgdom h
    cases h with
    | inp u y hy h' =>
      refine .inp u y fun n hn hτ hnav hav => ?_
      obtain ⟨g', hgnm', hgcl', hdom', h''⟩ :=
        DictState.substVar hθ hgnm hgcl h' hy hn hτ hav fun hcon => hnav (hgdom n hcon)
      refine ih hgnm' hgcl' (fun f hf => ?_) h''
      rcases hdom' f hf with rfl | hf'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hgdom f hf')


/-- **From the shape to the states of the run before the phase change.** What the `\pwait` hides
becomes a state of the second phase by `dictPost_of_dictState`, with nothing replaced yet; each
reception before it is answered by substituting into the shape. -/
theorem dictPre_of_dictPreShape (hfreenm : FreeNames E) {hd : S.arity d = 0} {τ : S.Srt}
    {θ : Subst S α α} (hθ : ThetaOk θ) :
    ∀ (n : Nat) {P : Proc S α Unit}, DictPreShape hd (τ := τ) θ n P → DictPre hd E P := by
  intro n
  induction n with
  | zero =>
    intro P h
    cases h with
    | wait h =>
      exact .wait (dictPost_of_dictState hfreenm hθ _ (by simp [Replaced]) (by simp)
        (by simp [Replaced]) h)
  | succ n ih =>
    intro P h
    cases h with
    | out u v hu hv h => exact .out u v hu hv (ih h)
    | inp u y hy hθ' h => exact .inp u y fun t htcl htd => ih (h.substVar hθ hy hθ' htcl htd)

/-- **The may-test the construction builds is a state of the run**, once the signal is known to
avoid the emissions the prefixes make. -/
theorem dictPre_of_dictShW (hfreenm : FreeNames E) {hd : S.arity d = 0}
    {σ : ∀ τ' : S.Srt, α τ' → Val S α Bool τ'} {Dv : Finset (Sigma α)} {F : Finset S.Op}
    (hdF : d ∉ F) {P : Proc S α Unit} (h : DictShW hd σ Dv F P) : DictPre hd E P := by
  obtain ⟨τ, θ, hθ, -, h⟩ := h
  -- the bound on the emissions says the signal avoids them
  have hpre : ∀ {P' : Proc S α Unit}, DictShapeW hd (τ := τ) θ F P' →
      ∃ n : Nat, DictPreShape hd (τ := τ) θ n P' := by
    intro P' h'
    induction h' with
    | wait h => exact ⟨0, .wait h⟩
    | out u v hu hv h ih =>
      obtain ⟨n, ih⟩ := ih
      exact ⟨n + 1, .out u v (fun _ hc => hdF (hu (occurs_iff_mem_symbols.mp hc)))
        (fun _ hc => hdF (hv (occurs_iff_mem_symbols.mp hc))) ih⟩
    | inp u y hy hθ' h ih =>
      obtain ⟨n, ih⟩ := ih
      exact ⟨n + 1, .inp u y hy hθ' ih⟩
  obtain ⟨n, h⟩ := hpre h
  exact dictPre_of_dictPreShape hfreenm hθ n h

end Repl

end Establish

/-! ## The negative half of Proposition 3.6

`¬ Barb E (L′ | P₂*) d` at last: the invariant of the run holds at the start, so `DictRun.not_barb`
applies. What the protocol side has to supply is that it avoids the fresh constant and that its only
`\pwait` hides the publication of the name — which is what Definition 3.9's `P = C[Q]` in one phase
gives.
-/

section Negative

section Symbols

variable [DecidableEq S.Op]

/-- The symbols occurring in a simple process. -/
noncomputable def procSymbols : Proc S α Unit → Finset S.Op
  | .nil => ∅
  | .par P Q => procSymbols P ∪ procSymbols Q
  | .repl P => procSymbols P
  | .input u _ P => termSymbols (u ()) ∪ procSymbols P
  | .output u v P => termSymbols (u ()) ∪ termSymbols (v ()) ∪ procSymbols P
  | .ite u v P Q => termSymbols (u ()) ∪ termSymbols (v ()) ∪ procSymbols P ∪ procSymbols Q
  | .new _ P => procSymbols P
  | .wait P => procSymbols P

/-- A symbol the process does not contain, it avoids. -/
theorem Proc.avoids_of_not_mem_procSymbols {f : S.Op} {P : Proc S α Unit}
    (h : f ∉ procSymbols P) : P.Avoids f := by
  induction P with
  | nil => trivial
  | par P Q ihP ihQ =>
    exact ⟨ihP fun hc' => h (Finset.mem_union_left _ hc'),
      ihQ fun hc' => h (Finset.mem_union_right _ hc')⟩
  | repl P ih => exact ih h
  | input u y P ih =>
    refine ⟨fun _ hocc => h (Finset.mem_union_left _ (occurs_iff_mem_symbols.mp hocc)), ?_⟩
    exact ih fun hc' => h (Finset.mem_union_right _ hc')
  | output u v P ih =>
    refine ⟨fun _ hocc => h (Finset.mem_union_left _ (Finset.mem_union_left _
        (occurs_iff_mem_symbols.mp hocc))), fun _ hocc => h (Finset.mem_union_left _
        (Finset.mem_union_right _ (occurs_iff_mem_symbols.mp hocc))), ?_⟩
    exact ih fun hc' => h (Finset.mem_union_right _ hc')
  | ite u v P Q ihP ihQ =>
    refine ⟨fun _ hocc => h (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (occurs_iff_mem_symbols.mp hocc)))),
      fun _ hocc => h (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (occurs_iff_mem_symbols.mp hocc)))), ?_, ?_⟩
    · exact ihP fun hc' => h (Finset.mem_union_left _ (Finset.mem_union_right _ hc'))
    · exact ihQ fun hc' => h (Finset.mem_union_right _ hc')
  | new y P ih => exact ih h
  | wait P ih => exact ih h

end Symbols

section Waits

variable {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}

/-- Filling a `\pwait`-free context keeps what the `\pwait`s hide. -/
theorem Ctx.NoWait.sndWaits_fill {C : Ctx S α Unit} (hC : C.NoWait) {P : Proc S α Unit}
    (hP : SndWaits hc x P) : SndWaits hc x (C.fill P) := by
  induction C with
  | hole => exact hP
  | parL _ Q ih => exact ⟨ih hC.1, hC.2.sndWaits⟩
  | parR P _ ih => exact ⟨hC.1.sndWaits, ih hC.2⟩
  | repl _ ih => exact ih hC
  | input _ _ _ ih => exact ih hC
  | output _ _ _ ih => exact ih hC
  | iteL _ _ _ Q ih => exact ⟨ih hC.1, hC.2.sndWaits⟩
  | iteR _ _ P _ ih => exact ⟨hC.1.sndWaits, ih hC.2⟩
  | new _ _ ih => exact ih hC
  | wait => exact hC.elim

end Waits

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
  {E : Rules S α} {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}
  {C : Ctx S α Unit} {Q : Proc S α Unit} {t : Val S α Unit τ₀}

/-- **A state of the may-test alongside the protocol does not signal.** -/
theorem not_barb_of_dictPre {hd : S.arity d = 0} (hfree : FreeSem E d)
    (hnd : ¬ Degenerate E (S.resSort d)) (hne : d ≠ c) (hdpub : Kinds.Pub d)
    (hpub : Kinds.Pub c) {P R : Proc S α Unit} (hP : DictPre hd E P) (hPcl : P.Closed)
    (hPpub : P.Public) (hRav : R.Avoids d) (hRw : SndWaits hc x R) (hRcl : R.Closed)
    {N : Unit → Finset S.Op} (hRnm : R.NamesIn N) :
    ¬ Barb E ⟨N, P ::ₘ {R}, 0⟩ (signalChan hd) := by
  refine DictRun.not_barb (hc := hc) (x := x) hfree hnd hne hdpub hpub
    (Or.inl ⟨fun Z hZ => ?_, by simp,
    ⟨fun Z hZ => ?_, by simp⟩, ⟨fun Z hZ => ?_, by simp⟩⟩)
  · rcases Multiset.mem_cons.mp (show Z ∈ P ::ₘ {R} from hZ) with rfl | hZ
    · exact Or.inr hP
    · rw [Multiset.mem_singleton.mp hZ]
      exact Or.inl ⟨hRav, hRw⟩
  · rcases Multiset.mem_cons.mp (show Z ∈ P ::ₘ {R} from hZ) with rfl | hZ
    · exact hPcl
    · rw [Multiset.mem_singleton.mp hZ]
      exact hRcl
  · rcases Multiset.mem_cons.mp (show Z ∈ P ::ₘ {R} from hZ) with rfl | hZ
    · exact hPpub.namesIn N
    · rw [Multiset.mem_singleton.mp hZ]
      exact hRnm

/-- **Both halves of Proposition 3.6.** If the double configuration of `P*` reaches a divergence,
some public closed process signals on a fresh public constant alongside the *first* projection and
never alongside the second. The constant comes from the construction, fresh for `c` and for every
symbol of the protocol and of the may-test's own emissions, which is what the second half needs. -/
theorem exists_barb_and_not_barb (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f) (hpub : Kinds.Pub c)
    (hC : C.NoWait) (hQ : Q.NoWait) (hclosed : (starProc hc C Q t x).Closed)
    (hnamesIn : (starProc hc C Q t x).NamesIn fun _ => procNames (starProc hc C Q t x).fst)
    (hsimple : (starConfig hc C Q t x).SimpleNames)
    (hSI : StarInv hc x (ExtConfig.of (starConfig hc C Q t x)))
    (h : OpenDivergesStar E (ExtConfig.of (starConfig hc C Q t x))) :
    ∃ (e : S.Op) (he : S.arity e = 0), Kinds.Pub e ∧ ∃ P : Proc S α Unit, P.Closed ∧ P.Public ∧
      Barb E ((⟨fun _ => ∅, {P}, 0⟩ : PreConfig S α Unit).comp
          (starConfig hc C Q t x).fst) (signalChan he) ∧
      ¬ Barb E ((⟨fun _ => ∅, {P}, 0⟩ : PreConfig S α Unit).comp
          (starConfig hc C Q t x).snd) (signalChan he) := by
  classical
  obtain ⟨e, he, hepub, heF, hend, P, F', heF', hPcl, hPpub, hshape, hbarb⟩ :=
    exists_barb_of_openDivergesStar hinf hfreenm hpubfree hpub
      (insert c (procSymbols (starProc hc C Q t x).snd))
      ⟨fun R hR => by
        obtain rfl := Multiset.mem_singleton.mp hR
        exact hclosed, by simp [starConfig]⟩
      ⟨fun R hR => by
        obtain rfl := Multiset.mem_singleton.mp hR
        exact hnamesIn, by simp [starConfig]⟩ hsimple hSI h
  refine ⟨e, he, hepub, P, hPcl, hPpub, hbarb, ?_⟩
  have hne : e ≠ c := fun hcon => heF (Finset.mem_insert.mpr (Or.inl hcon))
  have hRav : ((starProc hc C Q t x).snd).Avoids e :=
    Proc.avoids_of_not_mem_procSymbols fun hcon => heF (Finset.mem_insert_of_mem hcon)
  have hRw : SndWaits hc x ((starProc hc C Q t x).snd) := by
    rw [snd_starProc]
    exact hC.sndWaits_fill ⟨hQ.sndWaits, rfl⟩
  have hRcl : ((starProc hc C Q t x).snd).Closed := hclosed.map _
  have hRnm : ((starProc hc C Q t x).snd).NamesIn
      fun _ => procNames (starProc hc C Q t x).fst := hnamesIn.map _
  rw [show (⟨fun _ => ∅, {P}, 0⟩ : PreConfig S α Unit).comp (starConfig hc C Q t x).snd
      = ⟨fun _ => procNames (starProc hc C Q t x).fst,
          P ::ₘ {(starProc hc C Q t x).snd}, 0⟩ from by
    simp [PreConfig.comp, PreConfig.map, starConfig]]
  exact not_barb_of_dictPre (hpubfree e hepub he) hend hne hepub hpub
    (dictPre_of_dictShW hfreenm heF' hshape) hPcl hPpub hRav hRw hRcl hRnm

end Negative

/-! ## Proposition 3.6

The four equivalences of §3.1.3 agree on the configurations of Definition 3.9. Three of the
implications are the general inclusions `≈diff ⊆ ≈bf ⊆ ≈b ⊆ ≈may` of `equiv_incl`; what closes the
circle is the may-test built above, which separates the two projections as soon as the double
configuration diverges.
-/

section Prop36

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
  {E : Rules S α} {c : S.Op} {hc : S.arity c = 0} {τ₀ : S.Srt} {x : α τ₀}
  {C : Ctx S α Unit} {Q : Proc S α Unit} {t : Val S α Unit τ₀}

/-- **Proposition 3.6, the implication that needs the may-test**: a secret hidden off-line for
may-testing is hidden off-line for the diff-equivalence. -/
theorem hiddenOffline_diffEquiv_of_mayEquiv (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f) (hpub : Kinds.Pub c)
    (hC : C.NoWait) (hQ : Q.NoWait) (hx : (⟨τ₀, x⟩ : Sigma α) ∉ (t ()).varFinset)
    (hclosed : (starProc hc C Q t x).Closed)
    (hnamesIn : (starProc hc C Q t x).NamesIn fun _ => procNames (starProc hc C Q t x).fst)
    (hnames : procNames (starProc hc C Q t x).fst = procNames (starProc hc C Q t x).snd)
    (h : HiddenOffline (MayEquiv E) hc C Q t x) : HiddenOffline (DiffEquiv E) hc C Q t x := by
  by_contra hdiff
  -- the divergence the failure of `≈diff` gives, read in the open semantics
  have hcl : (starConfig hc C Q t x).AllClosed := ⟨fun P hP => by
      obtain rfl := Multiset.mem_singleton.mp hP
      exact hclosed, by simp [starConfig]⟩
  have hnm : (starConfig hc C Q t x).AllNamesIn := ⟨fun P hP => by
      obtain rfl := Multiset.mem_singleton.mp hP
      exact hnamesIn, by simp [starConfig]⟩
  have hnd := not_noDiv_starConfig hnames hdiff
  obtain ⟨L, hL, hLcl, hdivL⟩ : ∃ L : PreConfig S α Unit, L.Public ∧ L.AllClosed ∧
      DivergesStar E ((diag L).comp (starConfig hc C Q t x)) := by
    by_contra hcon
    exact hnd fun L hL hLcl hd => hcon ⟨L, hL, hLcl, hd⟩
  have hopen : OpenDivergesStar E (ExtConfig.of (starConfig hc C Q t x)) :=
    (divergesStar_iff_openDivergesStar hinf hfreenm hpubfree (fun _ _ => rfl) hcl hnm).mp
      ⟨L, hL, ⟨fun P hP => by
          obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.mp hP
          exact Proc.ClosedIn.map _ (hLcl.1 R hR),
        fun P hP => by
          obtain ⟨R, hR, rfl⟩ := Multiset.mem_map.mp hP
          exact Proc.ClosedIn.map _ (hLcl.2 R hR)⟩, hdivL⟩
  -- the may-test, and the barb it makes on one projection only
  obtain ⟨e, he, hepub, P, hPcl, hPpub, hbarb, hnbarb⟩ :=
    exists_barb_and_not_barb hinf hfreenm hpubfree hpub hC hQ hclosed hnamesIn
      (fun _ _ => rfl) (starInv_starConfig hC hQ hx) hopen
  refine hnbarb (((?_ : MayEquiv E (starConfig hc C Q t x).fst (starConfig hc C Q t x).snd)
    ⟨fun _ => ∅, {P}, 0⟩ ⟨fun _ => rfl, fun R hR => by
        obtain rfl := Multiset.mem_singleton.mp hR
        exact hPpub, by simp⟩
    ⟨fun R hR => by
        obtain rfl := Multiset.mem_singleton.mp hR
        exact hPcl, by simp⟩ (signalChan he)
    ⟨fun f hf => by rw [eq_of_occurs_constTerm he rfl hf]; exact hepub,
      varFinset_constTerm he rfl⟩).mp hbarb)
  rw [show (starConfig hc C Q t x).fst = configOf (C.fill (.par Q
        (.wait (.new x (.output (fun _ => constTerm hc rfl) t .nil))))) from by
      simp only [starConfig, configOf, PreConfig.map, Function.comp_def, Multiset.map_singleton,
        Multiset.map_zero, fst_starProc],
    show (starConfig hc C Q t x).snd = configOf (C.fill (.par Q
        (.wait (.new x (.output (fun _ => constTerm hc rfl) (fun _ => .var x) .nil))))) from by
      simp only [starConfig, configOf, PreConfig.map, Function.comp_def, Multiset.map_singleton,
        Multiset.map_zero, hnames, snd_starProc]]
  exact h

/-- **Proposition 3.6.** On the configurations of Definition 3.9 the four equivalences of §3.1.3
coincide: the may-test above turns any failure of the diff-equivalence into a failure of
may-testing, and the general inclusions give the other three implications. -/
theorem hiddenOffline_iff (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ f : S.Op, Kinds.Pub f → S.arity f = 0 → FreeSem E f) (hpub : Kinds.Pub c)
    (hC : C.NoWait) (hQ : Q.NoWait) (hx : (⟨τ₀, x⟩ : Sigma α) ∉ (t ()).varFinset)
    (hclosed : (starProc hc C Q t x).Closed)
    (hnamesIn : (starProc hc C Q t x).NamesIn fun _ => procNames (starProc hc C Q t x).fst)
    (hnames : procNames (starProc hc C Q t x).fst = procNames (starProc hc C Q t x).snd) :
    (HiddenOffline (MayEquiv E) hc C Q t x ↔ HiddenOffline (DiffEquiv E) hc C Q t x) ∧
      (HiddenOffline (BarbedCong E) hc C Q t x ↔ HiddenOffline (DiffEquiv E) hc C Q t x) ∧
      (HiddenOffline (StrongBarbedCong E) hc C Q t x ↔ HiddenOffline (DiffEquiv E) hc C Q t x) := by
  have hmay := hiddenOffline_diffEquiv_of_mayEquiv hinf hfreenm hpubfree hpub hC hQ hx hclosed
    hnamesIn hnames
  refine ⟨⟨hmay, fun h => (equiv_incl.2.2 (equiv_incl.2.1 (equiv_incl.1 h)))⟩,
    ⟨fun h => hmay (equiv_incl.2.2 h), fun h => equiv_incl.2.1 (equiv_incl.1 h)⟩,
    ⟨fun h => hmay (equiv_incl.2.2 (equiv_incl.2.1 h)), fun h => equiv_incl.1 h⟩⟩

end Prop36

end Specification
