import Specification.Examples
import Specification.OpenSound
import Specification.Publication

/-!
# Local completeness of the open semantics (Lemma 3.8), and Theorem 3.10

Lemma 3.8 is the direction that shows the open semantics does not *miss* anything: whatever a
public configuration alongside `𝒦` can do, the open semantics on `𝒦; 𝒮` can follow. The
configuration reached along the run is decomposed, after publishing the attacker's own names
(`Specification.Publication`), into the part `𝒦₁` that the open semantics tracks and an attacker
part `𝒦₂` restricting no name and built only out of what the attacker knows.

This file collects what the case analysis needs — inverting a multiset sum at a `cons`, the
symbols of a configuration as a finite set, and two closure properties of `Deducible` — and then
proves Lemma 3.8 and Theorem 3.10.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The symbols of a term, a process and a configuration -/

section Symbols

variable [DecidableEq S.Op]

/-- The function symbols occurring in a term, as a finite set. -/
def termSymbols : ∀ {τ : S.Srt}, Term S α τ → Finset S.Op
  | _, .var _ => ∅
  | _, .app f _ ts => insert f (Finset.univ.biUnion fun i => termSymbols (ts i))

theorem occurs_iff_mem_symbols {f : S.Op} {τ : S.Srt} {t : Term S α τ} :
    Occurs f t ↔ f ∈ termSymbols t := by
  induction t with
  | var x =>
    simp only [termSymbols, Finset.notMem_empty, iff_false]
    intro h
    cases h
  | app g hg ts ih =>
    simp only [termSymbols, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro h
      cases h with
      | head _ _ => exact Or.inl rfl
      | arg _ i hi => exact Or.inr ⟨i, (ih i).mp hi⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact Occurs.head hg ts
      · exact Occurs.arg ts i ((ih i).mpr hi)

variable [Fintype ι]

/-- The symbols of a value. -/
def valSymbols {τ : S.Srt} (u : Val S α ι τ) : Finset S.Op :=
  Finset.univ.biUnion fun i => termSymbols (u i)

/-- The symbols of a process. -/
def Proc.symbols : Proc S α ι → Finset S.Op
  | .nil => ∅
  | .par P Q => P.symbols ∪ Q.symbols
  | .repl P => P.symbols
  | .input u _ P => valSymbols u ∪ P.symbols
  | .output u v P => valSymbols u ∪ valSymbols v ∪ P.symbols
  | .ite u v P Q => valSymbols u ∪ valSymbols v ∪ P.symbols ∪ Q.symbols
  | .new _ P => P.symbols
  | .wait P => P.symbols

/-- The symbols of a configuration. -/
def PreConfig.symbols (K : PreConfig S α ι) : Finset S.Op :=
  (K.running.map Proc.symbols).sup ⊔ (K.waiting.map Proc.symbols).sup

theorem Proc.symbols_subset_of_mem_running {K : PreConfig S α ι} {P : Proc S α ι}
    (h : P ∈ K.running) : P.symbols ⊆ K.symbols :=
  le_trans (Multiset.le_sup (Multiset.mem_map_of_mem _ h)) le_sup_left

theorem Proc.symbols_subset_of_mem_waiting {K : PreConfig S α ι} {P : Proc S α ι}
    (h : P ∈ K.waiting) : P.symbols ⊆ K.symbols :=
  le_trans (Multiset.le_sup (Multiset.mem_map_of_mem _ h)) le_sup_right

/-- A symbol outside the symbols of a configuration occurs in none of its values. -/
theorem noOccurs_of_notMem_symbols [Kinds S] {c : S.Op} {K : PreConfig S α ι}
    (hc : c ∉ K.symbols) : ∀ P, (P ∈ K.running ∨ P ∈ K.waiting) →
      ∀ (τ : S.Srt) (u : Val S α ι τ), (⟨τ, u⟩ : Know S α ι) ∈ P.exprs →
        ∀ i, ¬ Occurs c (u i) := by
  intro P hP τ u hu i hocc
  refine hc ?_
  have hsub : P.symbols ⊆ K.symbols :=
    hP.elim Proc.symbols_subset_of_mem_running Proc.symbols_subset_of_mem_waiting
  refine hsub ?_
  clear hsub hc hP
  induction P with
  | nil => exact absurd hu (by simp [Proc.exprs])
  | par P Q ihP ihQ =>
    rcases hu with h | h
    · exact Finset.mem_union_left _ (ihP h)
    · exact Finset.mem_union_right _ (ihQ h)
  | repl P ih => exact ih hu
  | input v y P ih =>
    rcases hu with h | h
    · obtain ⟨rfl, hv⟩ := Sigma.ext_iff.mp h
      obtain rfl := eq_of_heq hv
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, occurs_iff_mem_symbols.mp hocc⟩)
    · exact Finset.mem_union_right _ (ih h)
  | output v w P ih =>
    rcases hu with h | h | h
    · obtain ⟨rfl, hv⟩ := Sigma.ext_iff.mp h
      obtain rfl := eq_of_heq hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, occurs_iff_mem_symbols.mp hocc⟩))
    · obtain ⟨rfl, hv⟩ := Sigma.ext_iff.mp h
      obtain rfl := eq_of_heq hv
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ i, occurs_iff_mem_symbols.mp hocc⟩))
    · exact Finset.mem_union_right _ (ih h)
  | ite v w P Q ihP ihQ =>
    rcases hu with h | h | h | h
    · obtain ⟨rfl, hv⟩ := Sigma.ext_iff.mp h
      obtain rfl := eq_of_heq hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, occurs_iff_mem_symbols.mp hocc⟩)))
    · obtain ⟨rfl, hv⟩ := Sigma.ext_iff.mp h
      obtain rfl := eq_of_heq hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, occurs_iff_mem_symbols.mp hocc⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (ihP h))
    · exact Finset.mem_union_right _ (ihQ h)
  | new y P ih => exact ih hu
  | wait P ih => exact ih hu

end Symbols

/-! ## Two closure properties of deducibility -/

section Deducible

variable [Kinds S] [DecidableEq (Sigma α)]

/-- A *closed* deducible value needs no variable: this is why the `𝒳¹` of the thesis'
`ℱpub[𝒳¹ ∪ 𝒮]` is superfluous for the values of a configuration, which are closed. -/
theorem Deducible.of_closed [Nonempty ι] {D : Set (Know S α ι)} {τ : S.Srt}
    {u : Val S α ι τ} (hu : u.Closed) (h : Deducible (diagVars S α ι ∪ D) u) :
    Deducible D u := by
  induction h with
  | @known τ' v hv =>
    rcases hv with hv' | hv'
    · obtain ⟨υ, y, hy⟩ := hv'
      obtain ⟨rfl, hv''⟩ := Sigma.mk.injEq .. ▸ hy
      obtain ⟨i⟩ := ‹Nonempty ι›
      have hcl := hu i
      rw [eq_of_heq hv''] at hcl
      exact absurd hcl (by simp)
    · exact .known hv'
  | @app τ' f hf hpub us _ ih =>
    refine .app hf hpub us fun i => ih i fun j => ?_
    refine Finset.eq_empty_of_forall_notMem fun z hz => ?_
    have := hu j
    simp only [Term.varFinset_app, Finset.eq_empty_iff_forall_notMem,
      Finset.mem_biUnion] at this
    exact this z ⟨i, Finset.mem_univ i, hz⟩

/-- Deducibility survives substituting a deducible value for a variable. -/
theorem Deducible.substVar {D : Set (Know S α ι)} (hD : ∀ k ∈ D, (Sigma.snd k).Closed)
    {υ₀ : S.Srt} {x : α υ₀} {t : Val S α ι υ₀} (ht : Deducible (diagVars S α ι ∪ D) t)
    {τ : S.Srt} {u : Val S α ι τ} (h : Deducible (diagVars S α ι ∪ D) u) :
    Deducible (diagVars S α ι ∪ D) (u.substVar x t) := by
  induction h with
  | @known τ' v hv =>
    rcases hv with hv' | hv'
    · obtain ⟨υ, y, hy⟩ := hv'
      obtain ⟨rfl, hv''⟩ := Sigma.mk.injEq .. ▸ hy
      rw [eq_of_heq hv'']
      by_cases hy' : (⟨τ', y⟩ : Sigma α) = ⟨υ₀, x⟩
      · obtain ⟨rfl, hy''⟩ := Sigma.mk.injEq .. ▸ hy'
        obtain rfl := eq_of_heq hy''
        rw [show Val.substVar (fun _ => Term.var y : Val S α ι τ') y t = t from
          funext fun i => by simp [Val.substVar]]
        exact ht
      · rw [show Val.substVar (fun _ => Term.var y : Val S α ι τ') x t
            = fun _ => Term.var y from
          funext fun i => by simp [Val.substVar, Term.substVar_of_ne _ _ _ hy']]
        exact .known (Or.inl (mem_diagVars y))
    · rw [Val.substVar_eq_self (hD _ hv')]
      exact .known (Or.inr hv')
  | @app τ' f hf hpub us _ ih =>
    have heq : Val.substVar (fun j => Term.app f hf fun i => us i j) x t
        = fun j => Term.app f hf fun i => (us i).substVar x t j := by
      funext j
      simp only [Val.substVar, Term.subst_app]
    rw [heq]
    exact .app hf hpub _ ih

end Deducible

section Exhausted

variable {E : Rules S α}

/-! ## The attacker keeps building its values out of what it knows -/

section ExprsIn

variable [Kinds S] [DecidableEq (Sigma α)] {D : Set (Know S α ι)}

/-- Substituting a known value into a process keeps its values known. -/
theorem Proc.ExprsIn.substVar (hD : ∀ k ∈ D, (Sigma.snd k).Closed) {υ₀ : S.Srt} {x : α υ₀}
    {t : Val S α ι υ₀} (ht : Deducible (diagVars S α ι ∪ D) t) :
    ∀ {P : Proc S α ι}, P.ExprsIn D → (P.substVar x t).ExprsIn D := by
  intro P
  induction P with
  | nil => intro _ k hk; simp [Proc.substVar, Proc.exprs] at hk
  | par P Q ihP ihQ =>
    intro hP k hk
    rcases hk with h | h
    · exact ihP (fun k' hk' => hP k' (Or.inl hk')) k h
    · exact ihQ (fun k' hk' => hP k' (Or.inr hk')) k h
  | repl P ih => intro hP k hk; exact ih hP k hk
  | input u y P ih =>
    intro hP k hk
    rw [Proc.substVar] at hk
    simp only [Proc.exprs, Set.mem_insert_iff] at hk
    rcases hk with rfl | hk
    · exact Deducible.substVar hD ht (hP _ (Set.mem_insert _ _))
    · by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
      · rw [ite_eq_left hy] at hk
        exact hP k (Set.mem_insert_of_mem _ hk)
      · rw [ite_eq_right hy] at hk
        exact ih (fun k' hk' => hP k' (Set.mem_insert_of_mem _ hk')) k hk
  | output u v P ih =>
    intro hP k hk
    simp only [Proc.substVar, Proc.exprs, Set.mem_insert_iff] at hk
    rcases hk with rfl | rfl | hk
    · exact Deducible.substVar hD ht (hP _ (Set.mem_insert _ _))
    · exact Deducible.substVar hD ht
        (hP _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact ih (fun k' hk' =>
        hP k' (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hk'))) k hk
  | ite u v P Q ihP ihQ =>
    intro hP k hk
    simp only [Proc.substVar, Proc.exprs, Set.mem_insert_iff] at hk
    rcases hk with rfl | rfl | hk | hk
    · exact Deducible.substVar hD ht (hP _ (Set.mem_insert _ _))
    · exact Deducible.substVar hD ht
        (hP _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    · exact ihP (fun k' hk' => hP k'
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hk')))) k hk
    · exact ihQ (fun k' hk' => hP k'
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hk')))) k hk
  | new y P ih =>
    intro hP k hk
    rw [Proc.substVar] at hk
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [ite_eq_left hy] at hk
      exact hP k hk
    · rw [ite_eq_right hy] at hk
      exact ih hP k hk
  | wait P ih => intro hP k hk; exact ih hP k hk

variable [DecidableEq S.Op] [Nonempty ι] {E : Rules S α}

/-- **Every rule but (new) keeps the attacker's values known.** The rule (new) is the exception:
it puts a *name* into the process, which the attacker cannot build — which is exactly why §3.3.2
publishes it as a public constant. -/
theorem Transition.exprsIn (hD : ∀ k ∈ D, (Sigma.snd k).Closed) {K K' : PreConfig S α ι}
    (h : Transition E K K') (hex : K.ExprsIn D) (hnames : ∀ i, K'.names i = K.names i) :
    K'.ExprsIn D := by
  obtain ⟨hrun, hwait⟩ := hex
  induction h with
  | @nil N Pe Pa => exact ⟨fun P hP => hrun P (Multiset.mem_cons_of_mem hP), hwait⟩
  | @par N Pe Pa P Q =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact fun k hk => h0 k (Or.inl hk)
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact fun k hk => h0 k (Or.inr hk)
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact h0
    · exact hrun R hR
  | @comm N Pe Pa τ υ u v x t P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have hin := hrun _ (Multiset.mem_cons_self _ _)
    have hout := hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.ExprsIn.substVar hD
        (hout _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (fun k hk => hin k (Set.mem_insert_of_mem _ hk))
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact fun k hk =>
          hout k (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hk))
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact fun k hk => h0 k (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl hk)))
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q hconv =>
    refine ⟨fun R hR => ?_, hwait⟩
    have h0 := hrun _ (Multiset.mem_cons_self _ _)
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact fun k hk => h0 k (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr hk)))
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P n hn hτ hfresh =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hins : insert n (N i₀) = N i₀ := hnames i₀
    exact absurd (hins ▸ Finset.mem_insert_self n (N i₀)) (hfresh i₀)
  | @wait N Pe Pa P =>
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hrun (Proc.wait R) (Multiset.mem_cons_self _ _)
    · exact hwait R hR
  | @next N Pe Pa hPa => exact ⟨hwait, by simp⟩

end ExprsIn

/-! ## An exhausted protocol part

The rule (next) is the one case of Lemma 3.8(2) that the thesis' case analysis omits, and it is
the one case where the open semantics genuinely *cannot* follow: (next) drops every running
process, the protocol's included, and replaces them by the waiting ones. If all the waiting
processes happen to be the attacker's, the part `𝒦₁` that the open semantics tracks is left with
nothing running and nothing waiting, and there is no open transition taking it there.

Nothing is lost, though: such a `𝒦₁` is *stuck*, and the only divergence it admits is
(div-static), which depends on `𝒮` alone and was therefore already available before the step.
That is what `openDivergesStar_of_empty` records, and it is how the proof of Theorem 3.10 gets
past the omission.
-/

theorem not_diverges_empty {K : PreConfig S α ι} (h : Diverges E K) {N : ι → Finset S.Op}
    (hK : K = ⟨N, 0, 0⟩) : False := by
  cases h with
  | comm => simp only [PreConfig.mk.injEq] at hK; simp at hK
  | test => simp only [PreConfig.mk.injEq] at hK; simp at hK

variable [Kinds S]

theorem openDiverges_empty_static {I : ExtConfig S α ι} (h : OpenDiverges E I)
    {N : ι → Finset S.Op} {D : Set (Know S α ι)} (hI : I = ⟨⟨N, 0, 0⟩, D⟩) :
    ∃ (τ : S.Srt) (u v : Val S α ι τ), Deducible D u ∧ Deducible D v ∧ Val.Div E u v := by
  cases h with
  | @inner K D' hd =>
    simp only [ExtConfig.mk.injEq] at hI
    obtain ⟨rfl, rfl⟩ := hI
    exact absurd hd fun hc => not_diverges_empty hc rfl
  | recv => simp only [ExtConfig.mk.injEq, PreConfig.mk.injEq] at hI; simp at hI
  | send => simp only [ExtConfig.mk.injEq, PreConfig.mk.injEq] at hI; simp at hI
  | @static K D' τ u v hu hv hdiv =>
    simp only [ExtConfig.mk.injEq] at hI
    obtain ⟨-, rfl⟩ := hI
    exact ⟨τ, u, v, hu, hv, hdiv⟩

variable [DecidableEq (Sigma α)] [DecidableEq S.Op]

theorem not_openTransition_empty {I I' : ExtConfig S α ι} (h : OpenTransition E I I')
    {N : ι → Finset S.Op} {D : Set (Know S α ι)} (hI : I = ⟨⟨N, 0, 0⟩, D⟩) : False := by
  cases h with
  | step hstep =>
    simp only [ExtConfig.mk.injEq] at hI
    exact not_transition_empty hstep hI.1
  | recv => simp only [ExtConfig.mk.injEq, PreConfig.mk.injEq] at hI; simp at hI
  | send => simp only [ExtConfig.mk.injEq, PreConfig.mk.injEq] at hI; simp at hI

/-- **The one case Lemma 3.8(2) omits.** When (next) leaves the tracked part with nothing
running and nothing waiting, any divergence it later reaches is a static one, and a static
divergence depends only on what the attacker knows — so it was available before the step. -/
theorem openDivergesStar_of_empty {N : ι → Finset S.Op} {D : Set (Know S α ι)}
    {Kp : PreConfig S α ι} (h : OpenDivergesStar E ⟨⟨N, 0, 0⟩, D⟩) :
    OpenDivergesStar E ⟨Kp, D⟩ := by
  obtain ⟨I', hsteps, hdiv⟩ := h
  rcases (Relation.reflTransGen_iff_eq_or_transGen.mp hsteps) with rfl | hgen
  · obtain ⟨τ, u, v, hu, hv, hdd⟩ := openDiverges_empty_static hdiv rfl
    exact ⟨⟨Kp, D⟩, .refl, .static hu hv hdd⟩
  · obtain ⟨M, hfirst, -⟩ := Relation.TransGen.head'_iff.mp hgen
    exact absurd hfirst fun hc => not_openTransition_empty hc rfl

end Exhausted

/-! ## The invariant of Lemma 3.8 -/

section LocComplete

section Inv

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op]

/-- The invariant of Lemma 3.8: once the attacker's own names are published, the configuration
`𝒦` splits into the part `𝒦₁` that the open semantics tracks and an attacker part `𝒦₂` which
restricts no name and whose values the attacker can build from what it knows. -/
structure Decomp (ρ : Publication S) (D : Set (Know S α ι))
    (K Kp Ka : PreConfig S α ι) : Prop where
  /-- `𝒦 ≼pub_n 𝒦₁ | 𝒦₂`. -/
  eq : K.publish ρ = Kp.comp Ka
  /-- The attacker restricts no name. -/
  names : ∀ i, Ka.names i = ∅
  /-- `expr(𝒦₂) ⊆ ℱpub[𝒳¹ ∪ 𝒮]`. -/
  exprs : Ka.ExprsIn D
  /-- The published constants occur nowhere in `𝒦`. -/
  noImg : K.NoImg ρ
  /-- The published names are restricted in `𝒦`. -/
  dom : ∀ i, ρ.dom ⊆ K.names i
  /-- What the attacker knows is closed. -/
  knowsClosed : ∀ k ∈ D, (Sigma.snd k).Closed
  /-- And so are the processes of `𝒦`. -/
  allClosed : K.AllClosed

end Inv

/-! ### Reading a channel of the attacker off the invariant -/

section Channels

variable [Kinds S] [DecidableEq (Sigma α)] [Nonempty ι] {E : Rules S α}

theorem deducible_channel_output {D : Set (Know S α ι)} {Ka : PreConfig S α ι}
    (hex : Ka.ExprsIn D) (hcl : Ka.AllClosed) {τ υ : S.Srt} {v : Val S α ι τ}
    {t : Val S α ι υ} {Q : Proc S α ι} (hP : Proc.output v t Q ∈ Ka.running) :
    Deducible D v :=
  Deducible.of_closed (Val.closed_of_subset_empty (hcl.1 _ hP).1)
    (hex.1 _ hP ⟨τ, v⟩ (Set.mem_insert _ _))

theorem deducible_channel_input {D : Set (Know S α ι)} {Ka : PreConfig S α ι}
    (hex : Ka.ExprsIn D) (hcl : Ka.AllClosed) {τ υ : S.Srt} {u : Val S α ι τ} {x : α υ}
    {P : Proc S α ι} (hP : Proc.input u x P ∈ Ka.running) : Deducible D u :=
  Deducible.of_closed (Val.closed_of_subset_empty (hcl.1 _ hP).1)
    (hex.1 _ hP ⟨τ, u⟩ (Set.mem_insert _ _))

theorem deducible_test {D : Set (Know S α ι)} {Ka : PreConfig S α ι} (hex : Ka.ExprsIn D)
    (hcl : Ka.AllClosed) {τ : S.Srt} {u v : Val S α ι τ} {P Q : Proc S α ι}
    (hP : Proc.ite u v P Q ∈ Ka.running) : Deducible D u ∧ Deducible D v :=
  ⟨Deducible.of_closed (Val.closed_of_subset_empty (hcl.1 _ hP).1)
      (hex.1 _ hP ⟨τ, u⟩ (Set.mem_insert _ _)),
    Deducible.of_closed (Val.closed_of_subset_empty (hcl.1 _ hP).2.1)
      (hex.1 _ hP ⟨τ, v⟩ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))⟩

end Channels

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [Nonempty ι] {E : Rules S α}

/-! ## Lemma 3.8(1): a divergence is seen by the open semantics -/

/-- The case analysis of Lemma 3.8(1), with the composed configuration generalised so that
`Diverges` can be inverted. -/
theorem locComplete_diverges_aux {D : Set (Know S α ι)} {M Kp Ka : PreConfig S α ι}
    (hex : Ka.ExprsIn D) (hcla : Ka.AllClosed) (h : Diverges E M) (hM : M = Kp.comp Ka) :
    OpenDiverges E ⟨Kp, D⟩ := by
  obtain ⟨Np, Pep, Pap⟩ := Kp
  obtain ⟨Na, Pea, Paa⟩ := Ka
  cases h with
  | @comm N Pe Pa τ υ u v x t P Q hdiv =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM
    obtain ⟨-, hrun, -⟩ := hM
    rcases cons_eq_add_cases hrun with ⟨X, hX, hrest⟩ | ⟨Y, hY, hrest⟩
    · rcases cons_eq_add_cases hrest with ⟨X', hX', -⟩ | ⟨Y', hY', -⟩
      · subst hX
        subst hX'
        exact .inner (.comm hdiv)
      · subst hX
        exact .recv (deducible_channel_output hex hcla
          (by rw [hY']; exact Multiset.mem_cons_self _ _)) hdiv
    · rcases cons_eq_add_cases hrest with ⟨X', hX', -⟩ | ⟨Y', hY', -⟩
      · subst hX'
        exact .send (deducible_channel_input hex hcla
          (by rw [hY]; exact Multiset.mem_cons_self _ _)) hdiv.symm
      · exact .static
          (deducible_channel_input hex hcla (by rw [hY]; exact Multiset.mem_cons_self _ _))
          (deducible_channel_output hex hcla
            (by rw [hY, hY']; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
          hdiv
  | @test N Pe Pa τ u v P Q hdiv =>
    simp only [PreConfig.comp, PreConfig.mk.injEq] at hM
    obtain ⟨-, hrun, -⟩ := hM
    rcases cons_eq_add_cases hrun with ⟨X, hX, -⟩ | ⟨Y, hY, -⟩
    · subst hX
      exact .inner (.test hdiv)
    · obtain ⟨hu, hv⟩ :=
        deducible_test hex hcla (by rw [hY]; exact Multiset.mem_cons_self _ _)
      exact .static hu hv hdiv

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **Lemma 3.8(1).** Whether the divergence sits inside `𝒦₁`, across the two, or inside the
attacker, the open semantics accounts for it: by (div-comm)/(div-test), by (div-recv) or
(div-send), or by (div-static). -/
theorem locComplete_diverges {ρ : Publication S} (hfree : FreePub ρ E)
    {D : Set (Know S α ι)} {K Kp Ka : PreConfig S α ι} (hs : Decomp ρ D K Kp Ka)
    (h : Diverges E K) : OpenDiverges E ⟨Kp, D⟩ := by
  have hclp : (Kp.comp Ka).AllClosed := hs.eq ▸ hs.allClosed.publish ρ
  refine locComplete_diverges_aux hs.exprs
    ⟨fun P hP => hclp.1 P (Multiset.mem_add.mpr (Or.inr hP)),
      fun P hP => hclp.2 P (Multiset.mem_add.mpr (Or.inr hP))⟩
    (Diverges.publish ρ hfree hs.noImg h) hs.eq

end LocComplete

end Specification
