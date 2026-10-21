import Specification.Equivalences

/-!
# The equivalences have content (§3.1.5)

`th:equiv_incl` orders the four observational equivalences, but says nothing about any of them being
inhabited or proper: it would read the same if `≈diff` were empty, or `≈bf` everything. The remarks
that follow it in §3.1.5 are what pins this down, and this file proves them.

* `≈diff` is reflexive — the thesis' remark after `def:diff_equiv` — witnessed by the diagonal
  double configuration, which never diverges (`noDiv_diag`). So the chain of `th:equiv_incl` relates
  something.
* `0 | 0 ≉bf 0` and `!0 ≉bf 0` (§3.1.5): the number of transitions is observable. Both come
  from one observation, that a configuration with nothing running and nothing waiting is stuck
  (`not_transition_empty`), and they are why `≈bf` deserves to be called *strong*.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The diagonal never diverges -/

section NoInstances

variable {E : Rules S α}

/-- Two diagonal values never disagree. -/
theorem not_div_diag {τ : S.Srt} (u v : Val S α Unit τ) :
    ¬ Val.Div E (u.map fun _ : Bool => ()) (v.map fun _ : Bool => ()) := by
  rintro ⟨hne, hnn⟩
  rcases Classical.em (Conv E (u ()) (v ())) with hc | hc
  · exact hne fun _ => hc
  · exact hnn fun _ => hc

/-- A diagonal double configuration does not diverge: both components of each of its values
are the same, so no test and no communication can disagree. -/
theorem not_diverges_diag {K₀ : PreConfig S α Bool} (h : Diverges E K₀)
    {X : PreConfig S α Unit} (hK₀ : K₀ = diag X) : False := by
  obtain ⟨N, Pe, Pa⟩ := X
  cases h with
  | @comm N' Pe' Pa' τ υ u v x t P Q hdiv =>
    simp only [diag, PreConfig.map, PreConfig.mk.injEq] at hK₀
    obtain ⟨-, hPe, -⟩ := hK₀
    obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u₀, P₀, rfl, hu, -⟩ := Proc.exists_input_of_map hR
    obtain ⟨R', rest', rfl, hR', -⟩ := exists_cons_of_map_eq_cons hrest
    obtain ⟨v₀, t₀, Q₀, rfl, hv, -, -⟩ := Proc.exists_output_of_map hR'
    subst hu; subst hv
    exact not_div_diag u₀ v₀ hdiv
  | @test N' Pe' Pa' τ u v P Q hdiv =>
    simp only [diag, PreConfig.map, PreConfig.mk.injEq] at hK₀
    obtain ⟨-, hPe, -⟩ := hK₀
    obtain ⟨R, rest, rfl, hR, -⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u₀, v₀, P₀, Q₀, rfl, hu, hv, -, -⟩ := Proc.exists_ite_of_map hR
    subst hu; subst hv
    exact not_div_diag u₀ v₀ hdiv

end NoInstances

section Diagonal

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-- A transition out of a diagonal double configuration lands on a diagonal one: by
`Transition.of_map` it is the image of a transition of the simple configuration. -/
theorem exists_diag_of_transition {X : PreConfig S α Unit} {M : PreConfig S α Bool}
    (h : Transition E (diag X) M) : ∃ Y : PreConfig S α Unit, M = diag Y := by
  obtain ⟨Y, -, hY⟩ := h.of_map rfl (fun _ _ => rfl) (fun hc => not_diverges _ hc)
  exact ⟨Y, hY.symm⟩

/-- Hence every configuration reachable from a diagonal one is diagonal. -/
theorem exists_diag_of_transitions {K₀ M : PreConfig S α Bool} (h : Transitions E K₀ M) :
    ∀ X : PreConfig S α Unit, K₀ = diag X → ∃ Y : PreConfig S α Unit, M = diag Y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun X hX => ⟨X, hX⟩
  | head hstep _ ih =>
    intro X hX
    subst hX
    obtain ⟨Y, rfl⟩ := exists_diag_of_transition hstep
    exact ih Y rfl

/-- **A diagonal double configuration is without divergence.** -/
theorem noDiv_diag (X : PreConfig S α Unit) : NoDiv E (diag X) := by
  intro L _ _ hdiv
  obtain ⟨M, hstep, hdivM⟩ := hdiv
  rw [← diag_comp] at hstep
  obtain ⟨Y, rfl⟩ := exists_diag_of_transitions hstep _ rfl
  exact not_diverges_diag hdivM rfl

/-- **`≈diff` is reflexive**, as the thesis remarks after `def:diff_equiv`, so the chain of
inclusions of `th:equiv_incl` is not vacuous. -/
theorem diffEquiv_refl (K : PreConfig S α Unit) : DiffEquiv E K K :=
  ⟨diag K, fun _ _ => rfl, noDiv_diag K, by simp, by simp⟩

end Diagonal

section Strong

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {E : Rules S α}

/-! ## The number of transitions is observable -/

/-- A configuration with nothing running and nothing waiting is stuck. -/
theorem not_transition_empty {K₀ K' : PreConfig S α ι} (h : Transition E K₀ K')
    {N : ι → Finset S.Op} (hK₀ : K₀ = ⟨N, 0, 0⟩) : False := by
  induction h with
  | @next N' Pe' Pa' hPa =>
    simp only [PreConfig.mk.injEq] at hK₀
    exact hPa hK₀.2.2
  | _ =>
    simp only [PreConfig.mk.injEq] at hK₀
    exact (Multiset.cons_ne_zero hK₀.2.1).elim

/-- The configuration of `0` has one transition, to the stuck configuration. -/
theorem transition_nil_eq {K₀ K' : PreConfig S α ι} (h : Transition E K₀ K')
    {N : ι → Finset S.Op} (hK₀ : K₀ = ⟨N, {Proc.nil}, 0⟩) : K' = ⟨N, 0, 0⟩ := by
  induction h with
  | @nil N' Pe' Pa' =>
    simp only [PreConfig.mk.injEq] at hK₀
    obtain ⟨rfl, hPe, rfl⟩ := hK₀
    rw [show Pe' = 0 from ((Multiset.singleton_eq_cons_iff Pe').mp hPe.symm).2]
  | @next N' Pe' Pa' hPa =>
    simp only [PreConfig.mk.injEq] at hK₀
    exact absurd hK₀.2.2 hPa
  | @par N' Pe' Pa' P Q =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.par P Q : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @repl N' Pe' Pa' P =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.repl P : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @comm N' Pe' Pa' τ υ u v x t P Q hconv =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.input u x P : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @test_true N' Pe' Pa' τ u v P Q hconv =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.ite u v P Q : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @test_false N' Pe' Pa' τ u v P Q hne =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.ite u v P Q : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @new N' Pe' Pa' τ x P n hn hτ hfresh =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.new x P : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem
  | @wait N' Pe' Pa' P =>
    simp only [PreConfig.mk.injEq] at hK₀
    have hmem : (Proc.wait P : Proc S α ι) ∈ ({Proc.nil} : Multiset (Proc S α ι)) := by
      rw [← hK₀.2.1]; exact Multiset.mem_cons_self _ _
    simp at hmem

/-- **`0 | 0 ≉bf 0`**: the composition takes one transition more, and a strong barbed
pre-congruence has to match transitions one for one. -/
theorem not_strongBarbedCong_par_nil {N : ι → Finset S.Op} :
    ¬ StrongBarbedCong E (⟨N, {Proc.par .nil .nil}, 0⟩ : PreConfig S α ι)
      ⟨N, {Proc.nil}, 0⟩ := by
  rintro ⟨R, hR, hpair⟩
  obtain ⟨K₂', hstep₂, hR₂⟩ := hR.step hpair (Transition.par (P := .nil) (Q := .nil))
  obtain rfl := transition_nil_eq hstep₂ rfl
  obtain ⟨K₃', hstep₃, -⟩ := hR.step hR₂ (Transition.nil (Pe := {Proc.nil}))
  exact not_transition_empty hstep₃ rfl

/-- **`!0 ≉bf 0`**: same reason, with the replication. -/
theorem not_strongBarbedCong_repl_nil {N : ι → Finset S.Op} :
    ¬ StrongBarbedCong E (⟨N, {Proc.repl .nil}, 0⟩ : PreConfig S α ι) ⟨N, {Proc.nil}, 0⟩ := by
  rintro ⟨R, hR, hpair⟩
  obtain ⟨K₂', hstep₂, hR₂⟩ := hR.step hpair (Transition.repl (P := .nil))
  obtain rfl := transition_nil_eq hstep₂ rfl
  obtain ⟨K₃', hstep₃, -⟩ := hR.step hR₂ (Transition.nil (Pe := {Proc.repl .nil}))
  exact not_transition_empty hstep₃ rfl

/-- **`P | Q ≈bf Q | P`** (§3.1.5): parallel composition commutes for the strong barbed congruence,
because after the (par) rule the two running multisets are equal. With `not_diffEquiv_par_comm` this
makes the first inclusion of `th:equiv_incl` strict. -/
theorem strongBarbedCong_par_comm (P Q : Proc S α ι) (N : ι → Finset S.Op) :
    StrongBarbedCong E (⟨N, {Proc.par P Q}, 0⟩ : PreConfig S α ι) ⟨N, {Proc.par Q P}, 0⟩ := by
  -- the two configurations, up to one swapped parallel composition
  refine ⟨fun M₁ M₂ => M₁ = M₂ ∨ ∃ (N' : ι → Finset S.Op) (Pe Pa : Multiset (Proc S α ι)),
    (M₁ = ⟨N', .par P Q ::ₘ Pe, Pa⟩ ∧ M₂ = ⟨N', .par Q P ::ₘ Pe, Pa⟩) ∨
    (M₁ = ⟨N', .par Q P ::ₘ Pe, Pa⟩ ∧ M₂ = ⟨N', .par P Q ::ₘ Pe, Pa⟩), ?_,
    Or.inr ⟨N, 0, 0, Or.inl ⟨rfl, rfl⟩⟩⟩
  -- the swap is a strong barbed pre-congruence
  have hemits : ∀ (N' : ι → Finset S.Op) (Pe Pa : Multiset (Proc S α ι)) (R T : Proc S α ι)
      (c : Chan S α), Emits E (⟨N', .par R T ::ₘ Pe, Pa⟩ : PreConfig S α ι) c →
      ∀ R' T' : Proc S α ι, Emits E (⟨N', .par R' T' ::ₘ Pe, Pa⟩ : PreConfig S α ι) c := by
    rintro N' Pe Pa R T c ⟨A, hA, υ, v, t, W, rfl, hv⟩ R' T'
    refine ⟨_, ?_, υ, v, t, W, rfl, hv⟩
    rcases Multiset.mem_cons.mp hA with hA' | hA'
    · exact absurd hA' (by simp)
    · exact Multiset.mem_cons_of_mem hA'
  have hstep : ∀ (N' : ι → Finset S.Op) (Pe Pa : Multiset (Proc S α ι)) (R T : Proc S α ι)
      (M : PreConfig S α ι), Transition E ⟨N', .par R T ::ₘ Pe, Pa⟩ M →
      ∃ M', Transition E (⟨N', .par T R ::ₘ Pe, Pa⟩ : PreConfig S α ι) M' ∧
        (M = M' ∨ ∃ (N'' : ι → Finset S.Op) (Pe'' Pa'' : Multiset (Proc S α ι)),
          (M = ⟨N'', .par R T ::ₘ Pe'', Pa''⟩ ∧ M' = ⟨N'', .par T R ::ₘ Pe'', Pa''⟩)) := by
    intro N' Pe Pa R T M h
    rcases h.cons_inv rfl (.par R T) with
      ⟨N'', Pe'', Pa'', rfl, hall⟩ | ⟨rfl, hPa⟩ | ⟨hnil, -⟩ | ⟨R₀, T₀, heq, rfl⟩ | ⟨R₀, hnil, -⟩
    · exact ⟨⟨N'', .par T R ::ₘ Pe'', Pa''⟩, hall _, Or.inr ⟨N'', Pe'', Pa'', rfl, rfl⟩⟩
    · exact ⟨⟨N', Pa, 0⟩, .next hPa, Or.inl rfl⟩
    · exact absurd hnil (by simp)
    · obtain ⟨rfl, rfl⟩ := Proc.par.injEq .. ▸ heq
      refine ⟨⟨N', T ::ₘ R ::ₘ Pe, Pa⟩, .par, Or.inl ?_⟩
      rw [Multiset.cons_swap R T Pe]
    · exact absurd hnil (by simp)
  constructor
  · rintro M₁ M₂ (rfl | ⟨N', Pe, Pa, h | h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨N', Pe, Pa, Or.inr ⟨h.2, h.1⟩⟩
    · exact Or.inr ⟨N', Pe, Pa, Or.inl ⟨h.2, h.1⟩⟩
  · rintro M₁ M₂ (rfl | ⟨N', Pe, Pa, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) c hc hem
    · exact hem
    · exact hemits N' Pe Pa P Q c hem Q P
    · exact hemits N' Pe Pa Q P c hem P Q
  · rintro M₁ M₂ M₁' (rfl | ⟨N', Pe, Pa, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) hstep₁
    · exact ⟨M₁', hstep₁, Or.inl rfl⟩
    · obtain ⟨M', hM', hrel⟩ := hstep N' Pe Pa P Q M₁' hstep₁
      rcases hrel with rfl | ⟨N'', Pe'', Pa'', rfl, rfl⟩
      · exact ⟨_, hM', Or.inl rfl⟩
      · exact ⟨_, hM', Or.inr ⟨N'', Pe'', Pa'', Or.inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨M', hM', hrel⟩ := hstep N' Pe Pa Q P M₁' hstep₁
      rcases hrel with rfl | ⟨N'', Pe'', Pa'', rfl, rfl⟩
      · exact ⟨_, hM', Or.inl rfl⟩
      · exact ⟨_, hM', Or.inr ⟨N'', Pe'', Pa'', Or.inr ⟨rfl, rfl⟩⟩⟩
  · rintro M₁ M₂ (rfl | ⟨N', Pe, Pa, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) L hL _
    · exact Or.inl rfl
    · refine Or.inr ⟨fun i => L.names i ∪ N' i, L.running + Pe, L.waiting + Pa, Or.inl ?_⟩
      constructor <;> simp [PreConfig.comp, Multiset.add_cons]
    · refine Or.inr ⟨fun i => L.names i ∪ N' i, L.running + Pe, L.waiting + Pa, Or.inr ?_⟩
      constructor <;> simp [PreConfig.comp, Multiset.add_cons]

end Strong

section Diff

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
  {E : Rules S α}

/-- An emission on a constant channel, of that same constant. -/
def emitProc {f : S.Op} (h0 : S.arity f = 0) {τ : S.Srt} (hτ : S.resSort f = τ) :
    Proc S α Unit :=
  .output (fun _ => constTerm h0 hτ) (fun _ => constTerm h0 hτ) .nil

/-- **`P | Q ≉diff Q | P`** (§3.1.5): diff-equivalence sees the structure of a configuration, not
only the values in it. Here `P` and `Q` emit on two public constants that `E` keeps apart: a double
configuration projecting to both orders has to pair the two emissions the wrong way round, and a
listener on the first constant then makes it diverge. With `strongBarbedCong_par_comm` this makes
the inclusion `≈diff ⊆ ≈bf` of `th:equiv_incl` strict. -/
theorem not_diffEquiv_par_comm {a b : S.Op} (ha : S.arity a = 0) (hb : S.arity b = 0)
    (hab : S.resSort b = S.resSort a) (hpub : Kinds.Pub a)
    (hdist : ¬ Conv E (constTerm ha rfl : Term S α (S.resSort a)) (constTerm hb hab))
    (N : Unit → Finset S.Op) :
    ¬ DiffEquiv E ⟨N, {Proc.par (emitProc ha rfl) (emitProc hb hab)}, 0⟩
      ⟨N, {Proc.par (emitProc hb hab) (emitProc ha rfl)}, 0⟩ := by
  rintro ⟨K, -, hnd, hfst, hsnd⟩
  -- the witnessing configuration runs a single double process
  simp only [PreConfig.map, PreConfig.mk.injEq] at hfst hsnd
  obtain ⟨-, hrun₁, -⟩ := hfst
  obtain ⟨-, hrun₂, -⟩ := hsnd
  rw [← Multiset.cons_zero] at hrun₁
  obtain ⟨X, rest, hKrun, hX₁, hrest⟩ := exists_cons_of_map_eq_cons hrun₁
  obtain rfl : rest = 0 := Multiset.map_eq_zero.mp hrest
  obtain ⟨X₁, X₂, rfl, hX₁', hX₂'⟩ := Proc.exists_par_of_map hX₁
  -- its second projection pairs the two emissions the other way round
  rw [hKrun] at hrun₂
  simp only [Multiset.cons_zero, Multiset.map_singleton, Multiset.singleton_inj,
    Proc.map_par, Proc.par.injEq] at hrun₂
  obtain ⟨hX₁'', -⟩ := hrun₂
  -- so the channel of the first emission is `a` on the left and `b` on the right
  obtain ⟨u, v, W, rfl, hu₁, -, -⟩ := Proc.exists_output_of_map hX₁'
  simp only [emitProc, Proc.map_output, Proc.output.injEq, heq_eq_eq, true_and] at hX₁''
  obtain ⟨hu₂, -, -⟩ := hX₁''
  have hutrue : u true = constTerm ha rfl := congrFun hu₁ ()
  have hufalse : u false = constTerm hb hab := congrFun hu₂ ()
  -- a listener on `a` then makes the configuration diverge
  set x : α (S.resSort a) := Classical.arbitrary (α (S.resSort a)) with hx
  set L : PreConfig S α Unit :=
    ⟨fun _ => ∅, {Proc.input (fun _ => constTerm ha rfl) x Proc.nil}, 0⟩ with hL
  have hLpub : L.Public := by
    refine ⟨fun _ => rfl, fun R hR => ?_, by simp [hL]⟩
    rw [hL] at hR
    simp only [Multiset.mem_singleton] at hR
    subst hR
    refine ⟨fun _ f hf => ?_, trivial⟩
    rw [eq_of_occurs_constTerm ha rfl hf]
    exact hpub
  have hLcl : L.AllClosed := by
    refine ⟨fun R hR => ?_, by simp [hL]⟩
    rw [hL] at hR
    simp only [Multiset.mem_singleton] at hR
    subst hR
    exact ⟨fun _ => by simp, trivial⟩
  -- one (par) step brings the emission alongside the listener
  have hstep : Transition E ((diag L).comp K) ⟨fun i => (diag L).names i ∪ K.names i,
      Proc.output u v W ::ₘ X₂ ::ₘ {Proc.input (fun _ => constTerm ha rfl) x Proc.nil},
      (diag L).waiting + K.waiting⟩ := by
    rw [show (diag L).comp K = ⟨fun i => (diag L).names i ∪ K.names i,
        Proc.par (Proc.output u v W) X₂ ::ₘ
          {Proc.input (fun _ => constTerm ha rfl) x Proc.nil},
        (diag L).waiting + K.waiting⟩ from by
      simp only [PreConfig.comp, hL, diag, PreConfig.map, hKrun,
        Multiset.map_zero, Multiset.cons_zero, Multiset.map_singleton, Multiset.singleton_add,
        PreConfig.mk.injEq, true_and, and_true]
      simpa using Multiset.cons_swap
        (Proc.input (fun _ => constTerm ha rfl) x Proc.nil) ((Proc.output u v W).par X₂) 0]
    exact .par
  -- and there the listener and the emission disagree
  have hdiv : Diverges E (⟨fun i => (diag L).names i ∪ K.names i,
      Proc.output u v W ::ₘ X₂ ::ₘ {Proc.input (fun _ => constTerm ha rfl) x Proc.nil},
      (diag L).waiting + K.waiting⟩ : PreConfig S α Bool) := by
    rw [show (Proc.output u v W ::ₘ X₂ ::ₘ
          {Proc.input (fun _ => constTerm ha rfl) x Proc.nil} : Multiset (Proc S α Bool))
        = Proc.input (fun _ => constTerm ha rfl) x Proc.nil ::ₘ
          Proc.output u v W ::ₘ X₂ ::ₘ 0 from by
      rw [← Multiset.cons_zero (Proc.input (fun _ => constTerm ha rfl) x Proc.nil)]
      exact (cons_swap₂ (Proc.input (fun _ => constTerm ha rfl) x Proc.nil)
        (Proc.output u v W) X₂ 0).symm]
    exact Diverges.comm ⟨fun hc => hdist (hufalse ▸ hc false),
      fun hc => hc true (hutrue ▸ Relation.EqvGen.refl _)⟩
  exact hnd L hLpub hLcl ⟨_, .single hstep, hdiv⟩

end Diff

end Specification
