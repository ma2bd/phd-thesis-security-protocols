import Specification.Equivalences

/-!
# The equivalences have content (§3.1.5)

Theorem 3.4 orders the four observational equivalences, but says nothing about any of them
being inhabited or proper: it would read the same if `≈diff` were empty, or `≈bf` everything.
The remarks that follow it in §3.1.5 are what pins this down, and this file proves them.

* `≈diff` is reflexive — the thesis' remark after Definition 3.5 — witnessed by the diagonal
  double configuration, which never diverges (`noDiv_diag`). So the chain of Theorem 3.4
  relates something.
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
  intro L _ hdiv
  obtain ⟨M, hstep, hdivM⟩ := hdiv
  rw [← diag_comp] at hstep
  obtain ⟨Y, rfl⟩ := exists_diag_of_transitions hstep _ rfl
  exact not_diverges_diag hdivM rfl

/-- **`≈diff` is reflexive**, as the thesis remarks after Definition 3.5, so the chain of
inclusions of Theorem 3.4 is not vacuous. -/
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

end Strong

end Specification
