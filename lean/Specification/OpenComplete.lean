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

section NoImgCons

variable [Kinds S] [DecidableEq S.Op]

/-- Extending the publication keeps "no published constant occurs", provided the new constant
does not occur either. -/
theorem Proc.NoImg.cons (ρ : Publication S) {n c : S.Op} (hn : Kinds.Nm n)
    (hc : Kinds.Pub c) (harity : S.arity c = 0) (hres : S.resSort c = S.resSort n)
    (hnd : n ∉ ρ.dom) (hcd : ∀ m ∈ ρ.dom, ρ.img m ≠ c) :
    ∀ {Q : Proc S α ι}, Q.NoImg ρ →
    (∀ (τ : S.Srt) (u : Val S α ι τ), (⟨τ, u⟩ : Know S α ι) ∈ Q.exprs →
      ∀ i, ¬ Occurs c (u i)) → Q.NoImg (ρ.cons hn hc harity hres hnd hcd) := by
  have hval : ∀ {τ : S.Srt} {u : Val S α ι τ}, u.NoImg ρ → (∀ i, ¬ Occurs c (u i)) →
      u.NoImg (ρ.cons hn hc harity hres hnd hcd) := by
    intro τ u hu hcu i m hm
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · rw [Publication.cons_img_self]
      exact hcu i
    · rw [Publication.cons_img_of_ne ρ hn hc harity hres hnd hcd
        (fun hcc => hnd (hcc ▸ hm'))]
      exact hu i m hm'
  intro Q
  induction Q with
  | nil => exact fun _ _ => trivial
  | par P Q ihP ihQ =>
    exact fun h hc' => ⟨ihP h.1 fun τ u hu => hc' τ u (Or.inl hu),
      ihQ h.2 fun τ u hu => hc' τ u (Or.inr hu)⟩
  | repl P ih => exact fun h hc' => ih h hc'
  | input u y P ih =>
    exact fun h hc' => ⟨hval h.1 (hc' _ u (Set.mem_insert _ _)),
      ih h.2 fun τ w hw => hc' τ w (Set.mem_insert_of_mem _ hw)⟩
  | output u v P ih =>
    exact fun h hc' => ⟨hval h.1 (hc' _ u (Set.mem_insert _ _)),
      hval h.2.1 (hc' _ v (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
      ih h.2.2 fun τ w hw =>
        hc' τ w (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hw))⟩
  | ite u v P Q ihP ihQ =>
    exact fun h hc' => ⟨hval h.1 (hc' _ u (Set.mem_insert _ _)),
      hval h.2.1 (hc' _ v (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
      ihP h.2.2.1 (fun τ w hw => hc' τ w (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Or.inl hw)))),
      ihQ h.2.2.2 fun τ w hw => hc' τ w (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ (Or.inr hw)))⟩
  | new y P ih => exact fun h hc' => ih h hc'
  | wait P ih => exact fun h hc' => ih h hc'

end NoImgCons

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

section PubExprs

variable [Kinds S]

/-! ## Theorem 3.10 -/

/-- A public configuration read diagonally builds all its values out of nothing: they are the
diagonals of public terms. -/
theorem PreConfig.exprsIn_empty_of_public {L : PreConfig S α Unit} (hL : L.Public) :
    (L.map fun _ : ι => ()).ExprsIn (∅ : Set (Know S α ι)) := by
  have hproc : ∀ P : Proc S α Unit, P.Public →
      (P.map fun _ : ι => ()).ExprsIn (∅ : Set (Know S α ι)) := by
    have hval : ∀ (τ : S.Srt) (u : Val S α Unit τ), u.Pub →
        Deducible (diagVars S α ι ∪ ∅) (u.map fun _ : ι => ()) := by
      intro τ u hu
      refine Deducible.mono Set.subset_union_left ?_
      refine (deducible_diagVars_iff).mpr ⟨u (), hu (), ?_⟩
      funext i
      simp [dsubst, dsubstVars]
    intro P
    induction P with
    | nil => intro _ k hk; simp [Proc.exprs] at hk
    | par P Q ihP ihQ =>
      intro hP k hk
      rcases hk with h | h
      · exact ihP hP.1 k h
      · exact ihQ hP.2 k h
    | repl P ih => intro hP k hk; exact ih hP k hk
    | input u y P ih =>
      intro hP k hk
      rcases hk with rfl | hk
      · exact hval _ u hP.1
      · exact ih hP.2 k hk
    | output u v P ih =>
      intro hP k hk
      rcases hk with rfl | rfl | hk
      · exact hval _ u hP.1
      · exact hval _ v hP.2.1
      · exact ih hP.2.2 k hk
    | ite u v P Q ihP ihQ =>
      intro hP k hk
      rcases hk with rfl | rfl | hk | hk
      · exact hval _ u hP.1
      · exact hval _ v hP.2.1
      · exact ihP hP.2.2.1 k hk
      · exact ihQ hP.2.2.2 k hk
    | new y P ih => intro hP k hk; exact ih hP k hk
    | wait P ih => intro hP k hk; exact ih hP k hk
  constructor
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact hproc Q (hL.running Q hQ)
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact hproc Q (hL.waiting Q hQ)

end PubExprs

/-! ## The invariant of Lemma 3.8 -/

section LocComplete

section Inv

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]

/-- The invariant of Lemma 3.8: once the attacker's own names are published, the configuration
`𝒦` splits into the part `𝒦₁` that the open semantics tracks and an attacker part `𝒦₂` which
restricts no name and whose values the attacker can build from what it knows. -/
structure Decomp (E : Rules S α) (ρ : Publication S) (D : Set (Know S α ι))
    (K Kp Ka : PreConfig S α ι) : Prop where
  /-- The published names and the constants they become are free in `E`. -/
  free : FreePub ρ E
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
  /-- The names of `𝒦` are restricted. -/
  allNamesIn : K.AllNamesIn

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

theorem deducible_message_output {D : Set (Know S α ι)} {Ka : PreConfig S α ι}
    (hex : Ka.ExprsIn D) (hcl : Ka.AllClosed) {τ υ : S.Srt} {v : Val S α ι τ}
    {t : Val S α ι υ} {Q : Proc S α ι} (hP : Proc.output v t Q ∈ Ka.running) :
    Deducible D t :=
  Deducible.of_closed (Val.closed_of_subset_empty (hcl.1 _ hP).2.1)
    (hex.1 _ hP ⟨υ, t⟩ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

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
theorem locComplete_diverges {ρ : Publication S} {D : Set (Know S α ι)}
    {K Kp Ka : PreConfig S α ι} (hs : Decomp E ρ D K Kp Ka) (h : Diverges E K) :
    OpenDiverges E ⟨Kp, D⟩ := by
  have hclp : (Kp.comp Ka).AllClosed := hs.eq ▸ hs.allClosed.publish ρ
  refine locComplete_diverges_aux hs.exprs
    ⟨fun P hP => hclp.1 P (Multiset.mem_add.mpr (Or.inr hP)),
      fun P hP => hclp.2 P (Multiset.mem_add.mpr (Or.inr hP))⟩
    (Diverges.publish ρ hs.free hs.noImg h) hs.eq

/-! ## Lemma 3.8(2): whatever the configuration does, the open semantics accounts for it

The conclusion is the implication `𝒦₁'; 𝒮' ⇑o → 𝒦₁; 𝒮 ⇑o`, not `𝒦₁; 𝒮 →o* 𝒦₁'; 𝒮'`: the latter
is false for the rule (next), see `openDivergesStar_of_empty` above.
-/

theorem locComplete_step [Finite ι] (hinf : PubConstsInfinite S) (hfreenm : FreeNames E)
    (hpubfree : ∀ c : S.Op, Kinds.Pub c → S.arity c = 0 → FreeSem E c)
    {ρ : Publication S} {D : Set (Know S α ι)} {K Kp Ka K' : PreConfig S α ι}
    (hs : Decomp E ρ D K Kp Ka) (hstep : Transition E K K') :
    ∃ (ρ' : Publication S) (D' : Set (Know S α ι)) (Kp' Ka' : PreConfig S α ι),
      Decomp E ρ' D' K' Kp' Ka' ∧
      (OpenDivergesStar E ⟨Kp', D'⟩ → OpenDivergesStar E ⟨Kp, D⟩) := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hnoImg' : K'.NoImg ρ := Transition.noImg ρ hstep hs.noImg
  have hcl' : K'.AllClosed := hstep.allClosed hs.allClosed
  have hnmIn' : K'.AllNamesIn := hstep.allNamesIn hs.allNamesIn
  have hdom' : ∀ i, ρ.dom ⊆ K'.names i := fun i => (hs.dom i).trans (hstep.names_subset i)
  have hpubstep : Transition E (Kp.comp Ka) (K'.publish ρ) :=
    hs.eq ▸ Transition.publish ρ hs.free hs.noImg hs.dom hstep
  -- the names of `𝒦₁ | 𝒦₂`, which `𝒦₂` contributes nothing to
  have hKpnames : ∀ i, Kp.names i = K.names i \ ρ.dom := fun i => by
    have := congrArg (fun L => PreConfig.names L i) hs.eq
    simp only [PreConfig.publish_names, PreConfig.comp_names, hs.names i,
      Finset.union_empty] at this
    exact this.symm
  cases hpubstep.comp_inv rfl with
  | left Kp' hst hn hM =>
    exact ⟨ρ, D, Kp', Ka, ⟨hs.free, hM, hs.names, hs.exprs, hnoImg', hdom', hs.knowsClosed,
      hcl', hnmIn'⟩, fun h => h.of_transitions (.single (.step hst))⟩
  | right Ka' hst hn hM =>
    exact ⟨ρ, D, Kp, Ka', ⟨hs.free, hM, fun i => by rw [hn i]; exact hs.names i,
      Transition.exprsIn hs.knowsClosed hst hs.exprs hn, hnoImg', hdom', hs.knowsClosed,
      hcl', hnmIn'⟩, id⟩
  | @newLeft τ x P Pe₁ n hnm hτ hfresh h₁ hM =>
    -- the protocol creates the name: `𝒦₁` performs the (new) itself
    refine ⟨ρ, D, ⟨fun i => insert n (Kp.names i),
      P.substVar x (fun _ => nameTerm hnm hτ) ::ₘ Pe₁, Kp.waiting⟩, Ka,
      ⟨hs.free, ?_, hs.names, hs.exprs, hnoImg', hdom', hs.knowsClosed, hcl', hnmIn'⟩,
      fun h => h.of_transitions (.single (.step ?_))⟩
    · rw [hM]
      simp only [PreConfig.comp, PreConfig.mk.injEq, Multiset.cons_add, and_true]
      exact funext fun i => by rw [Finset.insert_union]
    · have hKp : Kp = ⟨Kp.names, Proc.new x P ::ₘ Pe₁, Kp.waiting⟩ := by
        cases Kp; simp_all
      rw [hKp]
      exact .new hnm hτ fun i hc => hfresh i (Finset.mem_union_left _ hc)
  | @newRight τ x P Pe₂ n hnm hτ hfresh h₂ hM =>
    -- the attacker creates the name: it is published as a fresh public constant
    have hnKp : n ∉ Kp.names i₀ := fun hc => hfresh i₀ (Finset.mem_union_left _ hc)
    -- the created name is the one the original transition created, so it is fresh for `𝒦`
    have hnK : ∀ i, n ∉ K.names i := by
      rcases hstep.new_or_names_eq with ⟨n', hnm', hfresh', hnames'⟩ | hnames'
      · have hnd' : ∀ i, n' ∉ ρ.dom := fun i hc => hfresh' i (hs.dom i hc)
        have heq : n = n' := by
          by_contra hne
          refine hfresh i₀ (Finset.mem_union_left _ ?_)
          have h1 : insert n (Kp.names i₀ ∪ Ka.names i₀) = K'.names i₀ \ ρ.dom := by
            have := congrArg (fun L => PreConfig.names L i₀) hM
            simpa using this.symm
          rw [hs.names i₀, Finset.union_empty, hnames' i₀] at h1
          have h2 : n ∈ insert n' (K.names i₀) \ ρ.dom := by rw [← h1]; simp
          rw [Finset.mem_sdiff, Finset.mem_insert] at h2
          rcases h2.1 with hcc | hcc
          · exact absurd hcc hne
          · rw [hKpnames i₀, Finset.mem_sdiff]
            exact ⟨hcc, h2.2⟩
        subst heq
        exact hfresh'
      · exfalso
        have h1 : insert n (Kp.names i₀ ∪ Ka.names i₀) = K'.names i₀ \ ρ.dom := by
          have := congrArg (fun L => PreConfig.names L i₀) hM
          simpa using this.symm
        rw [hs.names i₀, Finset.union_empty, hnames' i₀, ← hKpnames i₀] at h1
        exact absurd (h1 ▸ Finset.mem_insert_self n (Kp.names i₀)) hnKp
    have hnd : n ∉ ρ.dom := fun hc => hnK i₀ (hs.dom i₀ hc)
    -- a public constant of the right sort, fresh for `𝒦'` and for the published constants
    obtain ⟨c, hcpub, hcar, hcres, hcfresh⟩ :=
      exists_fresh_pubConst hinf (K'.symbols ∪ ρ.dom.image ρ.img) (S.resSort n)
    have hcK' : c ∉ K'.symbols := fun hc => hcfresh (Finset.mem_union_left _ hc)
    have hcd : ∀ m ∈ ρ.dom, ρ.img m ≠ c := fun m hm hcc =>
      hcfresh (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm, hcc⟩))
    set ρ' : Publication S := ρ.cons hnm hcpub hcar hcres hnd hcd with hρ'
    set σ₁ : Publication S := Publication.single hnm hcpub hcar hcres with hσ₁
    -- the processes of both parts carry only the names of the composition
    have hall : (Kp.comp Ka).AllNamesIn := hs.eq ▸ PreConfig.allNamesIn_publish ρ hs.allNamesIn
    have hnames' : ∀ i, K'.names i = insert n (K.names i) := by
      rcases hstep.new_or_names_eq with ⟨n', -, -, hnames'⟩ | hnames'
      · have h1 : insert n (Kp.names i₀ ∪ Ka.names i₀) = K'.names i₀ \ ρ.dom := by
          have := congrArg (fun L => PreConfig.names L i₀) hM
          simpa using this.symm
        intro i
        rw [hnames' i]
        congr 1
        by_contra hne
        refine hfresh i₀ (Finset.mem_union_left _ ?_)
        rw [hs.names i₀, Finset.union_empty, hnames' i₀] at h1
        have h2 : n ∈ insert n' (K.names i₀) \ ρ.dom := by rw [← h1]; simp
        rw [Finset.mem_sdiff, Finset.mem_insert] at h2
        rcases h2.1 with hcc | hcc
        · exact absurd hcc.symm hne
        · rw [hKpnames i₀, Finset.mem_sdiff]
          exact ⟨hcc, h2.2⟩
      · exfalso
        have h1 : insert n (Kp.names i₀ ∪ Ka.names i₀) = K'.names i₀ \ ρ.dom := by
          have := congrArg (fun L => PreConfig.names L i₀) hM
          simpa using this.symm
        rw [hs.names i₀, Finset.union_empty, hnames' i₀, ← hKpnames i₀] at h1
        exact absurd (h1 ▸ Finset.mem_insert_self n (Kp.names i₀)) hnKp
    -- publishing the new name leaves both parts alone
    have hσfix : ∀ Q : Proc S α ι, Q.NamesIn (Kp.comp Ka).names → Q.publish σ₁ = Q :=
      fun Q hQ => Proc.publish_eq_self σ₁ (fun i m hm => by
        simp only [hσ₁, Publication.single, Finset.mem_singleton] at hm
        subst hm
        simpa using hfresh i) hQ
    have hmapfix : ∀ M : Multiset (Proc S α ι),
        (∀ Q ∈ M, Q.NamesIn (Kp.comp Ka).names) → M.map (Proc.publish σ₁) = M := fun M hM' => by
      rw [Multiset.map_congr rfl fun Q hQ => hσfix Q (hM' Q hQ), Multiset.map_id']
    have hnewmem : Proc.new x P ∈ Ka.running := by rw [h₂]; exact Multiset.mem_cons_self _ _
    have hPname : P.NamesIn (Kp.comp Ka).names :=
      hall.1 (Proc.new x P) (Multiset.mem_add.mpr (Or.inr hnewmem))
    have hPe₂ : ∀ Q ∈ Pe₂, Q.NamesIn (Kp.comp Ka).names := fun Q hQ =>
      hall.1 Q (Multiset.mem_add.mpr (Or.inr (by rw [h₂]; exact Multiset.mem_cons_of_mem hQ)))
    -- the constant the attacker now uses instead of its name
    have hdc : Deducible (diagVars S α ι ∪ D)
        (fun _ : ι => constTerm hcar (hcres.trans hτ)) := by
      exact Deducible.app (D := diagVars S α ι ∪ D) (f := c) (hcres.trans hτ) hcpub
        (fun i _ => (Fin.cast hcar i).elim0) (fun i => (Fin.cast hcar i).elim0)
    refine ⟨ρ', D, Kp, ⟨fun _ => ∅,
      P.substVar x (fun _ : ι => constTerm hcar (hcres.trans hτ)) ::ₘ Pe₂, Ka.waiting⟩,
      ⟨?_, ?_, fun _ => rfl, ⟨fun R hR => ?_, fun R hR => hs.exprs.2 R hR⟩, ?_, ?_,
        hs.knowsClosed, hcl', hnmIn'⟩, id⟩
    · -- the published names and constants are free in `E`
      refine ⟨fun m hm => ?_, fun f hf => ?_⟩
      · rcases Finset.mem_insert.mp hm with rfl | hm'
        · exact hfreenm _ hnm
        · exact hs.free.dom m hm'
      · by_cases hfc : f = c
        · rw [hfc]
          exact hpubfree c hcpub hcar
        · have hinv : ρ'.inv f = ρ.inv f :=
            Publication.cons_inv_of_ne ρ hnm hcpub hcar hcres hnd hcd hfc
          have h1 : ρ.inv f ∈ insert n ρ.dom := by rw [← hinv]; exact hf.1
          have h2 : ρ'.img (ρ'.inv f) = f := hf.2
          rcases Finset.mem_insert.mp h1 with hcc | hcc
          · exact absurd (by rw [hinv, hcc, Publication.cons_img_self] at h2; exact h2.symm) hfc
          · refine hs.free.img f ⟨hcc, ?_⟩
            rwa [hinv, Publication.cons_img_of_ne ρ hnm hcpub hcar hcres hnd hcd
              fun hcc2 => hnd (hcc2 ▸ hcc)] at h2
    · -- the decomposition, once the new name is published
      rw [PreConfig.publish_cons_eq ρ hnm hcpub hcar hcres hnd hcd, hM]
      simp only [PreConfig.publish, PreConfig.comp, PreConfig.mk.injEq, Multiset.map_cons,
        Multiset.map_add]
      refine ⟨funext fun i => ?_, ?_, ?_⟩
      · simp only [hs.names i, Finset.union_empty]
        ext m
        simp only [Finset.mem_sdiff, Finset.mem_insert, Publication.single,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hm, hne⟩
          · exact absurd rfl hne
          · exact hm
        · intro hm
          refine ⟨Or.inr hm, fun hcc => hfresh i (Finset.mem_union_left _ ?_)⟩
          rw [← hcc]
          exact hm
      · have h1 : Multiset.map (Proc.publish σ₁) Kp.running = Kp.running :=
          hmapfix _ fun Q hQ => hall.1 Q (Multiset.mem_add.mpr (Or.inl hQ))
        have h2 : Multiset.map (Proc.publish σ₁) Pe₂ = Pe₂ := hmapfix _ hPe₂
        have h3 : (P.substVar x (fun _ : ι => nameTerm hnm hτ)).publish σ₁
            = P.substVar x (fun _ : ι => constTerm hcar (hcres.trans hτ)) := by
          rw [Proc.publish_substVar, hσfix P hPname]
          refine congrArg (fun w => Proc.substVar x w P) (funext fun i => ?_)
          exact publish_single_nameTerm hnm hcpub hcar hcres hτ
        rw [h1, h2, h3, Multiset.add_cons]
      · rw [hmapfix _ (fun Q hQ => hall.2 Q (Multiset.mem_add.mpr (Or.inl hQ))),
          hmapfix _ (fun Q hQ => hall.2 Q (Multiset.mem_add.mpr (Or.inr hQ)))]
    · -- the attacker still builds its values out of what it knows
      rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact Proc.ExprsIn.substVar hs.knowsClosed hdc
          (hs.exprs.1 (Proc.new x P) hnewmem)
      · exact hs.exprs.1 R (by rw [h₂]; exact Multiset.mem_cons_of_mem hR)
    · -- no published constant occurs in `𝒦'`
      have hcocc := noOccurs_of_notMem_symbols (K := K') hcK'
      exact ⟨fun Q hQ => Proc.NoImg.cons ρ hnm hcpub hcar hcres hnd hcd
          (hnoImg'.1 Q hQ) (hcocc Q (Or.inl hQ)),
        fun Q hQ => Proc.NoImg.cons ρ hnm hcpub hcar hcres hnd hcd
          (hnoImg'.2 Q hQ) (hcocc Q (Or.inr hQ))⟩
    · -- the published names are restricted in `𝒦'`
      intro i m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · rw [hnames' i]
        exact Finset.mem_insert_self _ _
      · exact hdom' i hm'
  | @commLR τ υ u v x t P Q Pe₁ Pe₂ heqv h₁ h₂ hM =>
    have hall : (Kp.comp Ka).AllNamesIn := hs.eq ▸ PreConfig.allNamesIn_publish ρ hs.allNamesIn
    have hclp : (Kp.comp Ka).AllClosed := hs.eq ▸ hs.allClosed.publish ρ
    have hcla : Ka.AllClosed :=
      ⟨fun R hR => hclp.1 R (Multiset.mem_add.mpr (Or.inr hR)),
        fun R hR => hclp.2 R (Multiset.mem_add.mpr (Or.inr hR))⟩
    have hout : Proc.output v t Q ∈ Ka.running := h₂ ▸ Multiset.mem_cons_self _ _
    refine ⟨ρ, D, ⟨Kp.names, P.substVar x t ::ₘ Pe₁, Kp.waiting⟩,
      ⟨fun _ => ∅, Q ::ₘ Pe₂, Ka.waiting⟩,
      ⟨hs.free, ?_, fun _ => rfl, ⟨fun R hR => ?_, fun R hR => hs.exprs.2 R hR⟩,
        hnoImg', hdom', hs.knowsClosed, hcl', hnmIn'⟩,
      fun h => by
        refine h.of_transitions (.single ?_)
        have hKp : Kp = (⟨Kp.names, Proc.input u x P ::ₘ Pe₁, Kp.waiting⟩ :
            PreConfig S α ι) := by cases Kp; simp_all
        rw [hKp]
        exact .recv (deducible_message_output hs.exprs hcla hout)
          (deducible_channel_output hs.exprs hcla hout) heqv⟩
    · rw [hM, PreConfig.comp]
      simp only [PreConfig.mk.injEq]
      refine ⟨funext fun i => ?_, ?_, ?_⟩
      · rw [hs.names i]
      · simp only [Multiset.cons_add, Multiset.add_cons]
        all_goals exact Multiset.cons_swap _ _ _
      · simp
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact fun k hk => hs.exprs.1 _ hout k
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hk))
      · exact hs.exprs.1 R (by rw [h₂]; exact Multiset.mem_cons_of_mem hR)
  | @commRL τ υ u v x t P Q Pe₁ Pe₂ heqv h₁ h₂ hM =>
    have hclp : (Kp.comp Ka).AllClosed := hs.eq ▸ hs.allClosed.publish ρ
    have hcla : Ka.AllClosed :=
      ⟨fun R hR => hclp.1 R (Multiset.mem_add.mpr (Or.inr hR)),
        fun R hR => hclp.2 R (Multiset.mem_add.mpr (Or.inr hR))⟩
    have hin : Proc.input u x P ∈ Ka.running := h₁ ▸ Multiset.mem_cons_self _ _
    have houtmem : Proc.output v t Q ∈ Kp.running := by
      rw [h₂]
      exact Multiset.mem_cons_self _ _
    have htcl : t.Closed :=
      Val.closed_of_subset_empty
        (hclp.1 (Proc.output v t Q) (Multiset.mem_add.mpr (Or.inl houtmem))).2.1
    have hD' : ∀ k ∈ insert (⟨υ, t⟩ : Know S α ι) D, (Sigma.snd k).Closed := by
      rintro k (rfl | hk)
      · exact htcl
      · exact hs.knowsClosed k hk
    have htD : Deducible (diagVars S α ι ∪ insert (⟨υ, t⟩ : Know S α ι) D) t :=
      .known (Or.inr (Set.mem_insert _ _))
    refine ⟨ρ, insert ⟨υ, t⟩ D, ⟨Kp.names, Q ::ₘ Pe₁, Kp.waiting⟩,
      ⟨fun _ => ∅, P.substVar x t ::ₘ Pe₂, Ka.waiting⟩,
      ⟨hs.free, ?_, fun _ => rfl, ⟨fun R hR => ?_, fun R hR => ?_⟩,
        hnoImg', hdom', hD', hcl', hnmIn'⟩,
      fun h => by
        refine h.of_transitions (.single ?_)
        have hKp : Kp = (⟨Kp.names, Proc.output v t Q ::ₘ Pe₁, Kp.waiting⟩ :
            PreConfig S α ι) := by cases Kp; simp_all
        rw [hKp]
        exact .send (deducible_channel_input hs.exprs hcla hin) heqv.symm⟩
    · rw [hM, PreConfig.comp]
      simp only [PreConfig.mk.injEq]
      refine ⟨funext fun i => ?_, ?_, ?_⟩
      · rw [hs.names i]
      · simp only [Multiset.cons_add, Multiset.add_cons]
      · simp
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · refine Proc.ExprsIn.substVar hD' htD fun k hk => ?_
        exact (hs.exprs.1 _ hin k (Set.mem_insert_of_mem _ hk)).mono
          (Set.union_subset_union_right _ (Set.subset_insert _ _))
      · exact fun k hk => (hs.exprs.1 R (by rw [h₁]; exact Multiset.mem_cons_of_mem hR) k hk).mono
          (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · exact fun k hk => (hs.exprs.2 R hR k hk).mono
        (Set.union_subset_union_right _ (Set.subset_insert _ _))
  | next hne hM =>
    refine ⟨ρ, D, ⟨Kp.names, Kp.waiting, 0⟩, ⟨fun _ => ∅, Ka.waiting, 0⟩,
      ⟨hs.free, ?_, fun _ => rfl, ⟨fun R hR => hs.exprs.2 R hR, by simp⟩,
        hnoImg', hdom', hs.knowsClosed, hcl', hnmIn'⟩, ?_⟩
    · rw [hM, PreConfig.comp]
      simp only [PreConfig.mk.injEq]
      refine ⟨funext fun i => ?_, ?_, ?_⟩
      · rw [hs.names i]
      · simp
      · simp
    · by_cases hKw : Kp.waiting = 0
      · intro h
        refine openDivergesStar_of_empty (N := Kp.names) ?_
        rwa [show (⟨Kp.names, Kp.waiting, 0⟩ : PreConfig S α ι) = ⟨Kp.names, 0, 0⟩ from by
          rw [hKw]] at h
      · intro h
        refine h.of_transitions (.single (.step ?_))
        have hKp : Kp = ⟨Kp.names, Kp.running, Kp.waiting⟩ := by cases Kp; rfl
        rw [hKp]
        exact .next hKw

/-- The induction of Theorem 3.10: along the run, the open semantics keeps up. -/
theorem openDivergesStar_of_decomp [Finite ι] (hinf : PubConstsInfinite S)
    (hfreenm : FreeNames E) (hpubfree : ∀ c : S.Op, Kinds.Pub c → S.arity c = 0 → FreeSem E c)
    {K₀ M : PreConfig S α ι} (hsteps : Transitions E K₀ M) (hdiv : Diverges E M) :
    ∀ (ρ : Publication S) (D : Set (Know S α ι)) (Kp Ka : PreConfig S α ι),
      Decomp E ρ D K₀ Kp Ka → OpenDivergesStar E ⟨Kp, D⟩ := by
  induction hsteps using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun ρ D Kp Ka hs => ⟨⟨Kp, D⟩, .refl, locComplete_diverges hs hdiv⟩
  | head hstep hrest ih =>
    intro ρ D Kp Ka hs
    obtain ⟨ρ', D', Kp', Ka', hs', hpull⟩ := locComplete_step hinf hfreenm hpubfree hs hstep
    exact hpull (ih ρ' D' Kp' Ka' hs')

/-- **Theorem 3.10, (i) ⇒ (ii).** If some public configuration makes `𝒦` diverge, then the
extended configuration `ℐ(𝒦)` reaches a divergent one. -/
theorem openDivergesStar_of_divergesStar [Finite ι] (hinf : PubConstsInfinite S)
    (hfreenm : FreeNames E) (hpubfree : ∀ c : S.Op, Kinds.Pub c → S.arity c = 0 → FreeSem E c)
    {K : PreConfig S α ι} (hcl : K.AllClosed) (hnm : K.AllNamesIn)
    {L : PreConfig S α Unit} (hL : L.Public) (hLcl : (L.map fun _ : ι => ()).AllClosed)
    (h : DivergesStar E ((L.map fun _ : ι => ()).comp K)) :
    OpenDivergesStar E (ExtConfig.of K) := by
  obtain ⟨M, hsteps, hdivM⟩ := h
  refine openDivergesStar_of_decomp hinf hfreenm hpubfree hsteps hdivM Publication.nil ∅ K
    (L.map fun _ : ι => ()) ⟨freePub_nil, ?_, ?_, ?_, noImg_nil, by simp [Publication.nil],
      by simp, ?_, ?_⟩
  · rw [PreConfig.publish_nil_eq, PreConfig.comp_comm]
  · intro i
    simpa using hL.names ()
  · exact PreConfig.exprsIn_empty_of_public hL
  · exact ⟨fun P hP => (Multiset.mem_add.mp hP).elim (fun h => hLcl.1 P h) (fun h => hcl.1 P h),
      fun P hP => (Multiset.mem_add.mp hP).elim (fun h => hLcl.2 P h) fun h => hcl.2 P h⟩
  · refine ⟨fun P hP => ?_, fun P hP => ?_⟩ <;>
    · rcases Multiset.mem_add.mp hP with h | h
      · exact Proc.Public.namesIn (by
          first
          | exact (hL.map (fun _ : ι => ())).running P h
          | exact (hL.map (fun _ : ι => ())).waiting P h) _
      · exact Proc.NamesIn.mono (fun i => Finset.subset_union_right)
          (by first | exact hnm.1 P h | exact hnm.2 P h)

/-- **Theorem 3.10.** For a double configuration `𝒦`, some public configuration makes it
diverge exactly when the extended configuration `ℐ(𝒦) = 𝒦; ∅` reaches a divergent one. This is
what removes the quantifier over the attacker: the safety properties of §3.2 become reachability
for the open semantics. -/
theorem divergesStar_iff_openDivergesStar [Finite ι] (hinf : PubConstsInfinite S)
    (hfreenm : FreeNames E) (hpubfree : ∀ c : S.Op, Kinds.Pub c → S.arity c = 0 → FreeSem E c)
    {K : PreConfig S α ι} (hsimple : K.SimpleNames) (hcl : K.AllClosed) (hnm : K.AllNamesIn) :
    (∃ L : PreConfig S α Unit, L.Public ∧ (L.map fun _ : ι => ()).AllClosed ∧
        DivergesStar E ((L.map fun _ : ι => ()).comp K))
      ↔ OpenDivergesStar E (ExtConfig.of K) := by
  constructor
  · rintro ⟨L, hL, hLcl, h⟩
    exact openDivergesStar_of_divergesStar hinf hfreenm hpubfree hcl hnm hL hLcl h
  · intro h
    obtain ⟨P, hPcl, hPpub, -, hd⟩ := exists_attacker_of_openDivergesStar hsimple hcl h
    refine ⟨⟨fun _ => ∅, {P}, 0⟩, ⟨fun _ => rfl, ?_, by simp⟩, ⟨?_, by simp⟩, ?_⟩
    · intro Q hQ
      obtain rfl := Multiset.mem_singleton.mp hQ
      exact hPpub
    · intro Q hQ
      obtain rfl := Multiset.mem_singleton.mp (by simpa [PreConfig.map] using hQ)
      exact Proc.ClosedIn.map _ hPcl
    · simpa [PreConfig.map, Function.comp_def] using hd

end LocComplete

end Specification
