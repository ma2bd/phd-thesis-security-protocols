import Specification.SymbComplete

/-!
# Local soundness of the symbolic semantics (Lemma 3.14)

The converse of Lemma 3.13: a *coherent* symbolic configuration is realised by an open one.
Coherence — the two projections of the system have the same solutions — is what makes a
solution of one projection a solution of the other, so that a single double first-order
solution `λ` reads the configuration on both sides at once.

Part (1) is here: a divergent coherent configuration has an instance that diverges by
(div-static). The two recipes the failure of S-equivalence exhibits are deducible from the
instantiated frame, and the components disagree on them, which is exactly the rule.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-- Two values whose components disagree on convertibility diverge. -/
theorem div_of_not_iff {E : Rules S α} {τ : S.Srt} {a b : Val S α Bool τ}
    (h : ¬ (Conv E (a true) (b true) ↔ Conv E (a false) (b false))) : Val.Div E a b := by
  constructor
  · exact fun heq => h ⟨fun _ => heq false, fun _ => heq true⟩
  · exact fun hne => h ⟨fun hc => absurd hc (hne true), fun hc => absurd hc (hne false)⟩

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

/-- What the failure of S-equivalence gives on a coherent system: a solution and two recipes
the two components disagree on. -/
theorem exists_recipe_div_of_symbDiverges {Γ : CSystem S α Bool} (hcoh : Coherent E Γ)
    (hdiv : ¬ SEquiv E (csFst Γ) (csSnd Γ)) :
    ∃ (θ : Subst S α α) (τ : S.Srt) (M N : Term S α τ), Sol E Γ θ ∧ Recipe Γ M ∧
      Recipe Γ N ∧ Val.Div E (dsubst (fo θ Γ) M) (dsubst (fo θ Γ) N) := by
  rw [SEquiv_iff] at hdiv
  obtain ⟨τ, hτ⟩ := Classical.not_forall.mp hdiv
  obtain ⟨M, hM'⟩ := Classical.not_forall.mp hτ
  obtain ⟨N, hN'⟩ := Classical.not_forall.mp hM'
  obtain ⟨θ, hne⟩ := Classical.not_forall.mp hN'
  simp only [Recipe_csProj, csFst, csSnd, ← fo_map, dsubst_mapSubst, eqv_proj_iff] at hne
  have hsolOf : ∀ i : Bool, Sol E (csMap (fun _ : Unit => i) Γ) θ → Sol E Γ θ := by
    intro i hi
    refine Sol_iff_forall_proj.mpr fun j => ?_
    cases i <;> cases j <;> first
      | exact hi
      | exact (hcoh θ).mp hi
      | exact (hcoh θ).mpr hi
  by_cases hA : Sol E (csMap (fun _ : Unit => true) Γ) θ ∧ Recipe Γ M ∧ Recipe Γ N ∧
      Conv E (dsubst (fo θ Γ) M true) (dsubst (fo θ Γ) N true)
  · obtain ⟨hsolT, hM, hN, hconv⟩ := hA
    refine ⟨θ, τ, M, N, hsolOf true hsolT, hM, hN, div_of_not_iff fun hiff => hne ?_⟩
    exact ⟨fun _ => ⟨(hcoh θ).mp hsolT, hM, hN, hiff.mp hconv⟩,
      fun _ => ⟨hsolT, hM, hN, hconv⟩⟩
  · have hB : Sol E (csMap (fun _ : Unit => false) Γ) θ ∧ Recipe Γ M ∧ Recipe Γ N ∧
        Conv E (dsubst (fo θ Γ) M false) (dsubst (fo θ Γ) N false) := by
      by_contra hB
      exact hne ⟨fun h => absurd h hA, fun h => absurd h hB⟩
    obtain ⟨hsolF, hM, hN, hconv⟩ := hB
    refine ⟨θ, τ, M, N, hsolOf false hsolF, hM, hN, div_of_not_iff fun hiff => hne ?_⟩
    exact ⟨fun _ => ⟨hsolF, hM, hN, hconv⟩,
      fun _ => ⟨(hcoh θ).mpr hsolF, hM, hN, hiff.mpr hconv⟩⟩

/-- **Lemma 3.14(1)**: a coherent symbolic configuration that diverges has an instance that
diverges, by the rule (div-static). -/
theorem symbSound_diverges {J : SymbConfig S α Bool} (hwf : J.WF)
    (hcoh : SymbCoherent E J) (hdiv : SymbDiverges E J) :
    ∃ I : ExtConfig S α Bool, Inst E I J ∧ OpenDiverges E I := by
  obtain ⟨θ, τ, M, N, hsol, hM, hN, hdv⟩ := exists_recipe_div_of_symbDiverges hcoh hdiv
  refine ⟨⟨J.config.inst (fo θ J.sys), frameKnows (fo θ J.sys) J.sys⟩, ⟨θ, hsol, rfl, rfl⟩, ?_⟩
  exact .static ((deducible_frameKnows_iff hwf.sys).mpr ⟨M, hM, rfl⟩)
    ((deducible_frameKnows_iff hwf.sys).mpr ⟨N, hN, rfl⟩) hdv

end Sound

end Specification
