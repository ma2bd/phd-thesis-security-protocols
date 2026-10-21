import Specification.OpenComplete
import Specification.SymbComplete

/-!
# Local soundness of the symbolic semantics (`lem:corr_loc_symb`)

The converse of `lem:compl_loc_symb`: a *coherent* symbolic configuration is realised by an open
one. Coherence — the two projections of the system have the same solutions — is what makes a
solution of one projection a solution of the other, so that a single double first-order solution `λ`
reads the configuration on both sides at once.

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

/-- **`lem:corr_loc_symb`(1)**: a coherent symbolic configuration that diverges has an instance that
diverges, by the rule (div-static). -/
theorem symbSound_diverges {J : SymbConfig S α Bool} (hwf : J.WF)
    (hcoh : SymbCoherent E J) (hdiv : SymbDiverges E J) :
    ∃ I : ExtConfig S α Bool, Inst E I J ∧ OpenDiverges E I := by
  obtain ⟨θ, τ, M, N, hsol, hM, hN, hdv⟩ := exists_recipe_div_of_symbDiverges hcoh hdiv
  refine ⟨⟨J.config.inst (fo θ J.sys), frameKnows (fo θ J.sys) J.sys⟩, ⟨θ, hsol, rfl, rfl⟩, ?_⟩
  exact .static ((deducible_frameKnows_iff hwf.sys).mpr ⟨M, hM, rfl⟩)
    ((deducible_frameKnows_iff hwf.sys).mpr ⟨N, hN, rfl⟩) hdv

end Sound

section Incoherent

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

/-! ## An incoherent extension exhibits a divergence -/

/-- If a system stays coherent nowhere after a test is added, the two components disagree on
that test. -/
theorem div_of_not_coherent_eq {Γ : CSystem S α Bool} {τ : S.Srt} {u v : Val S α Bool τ}
    (hcoh : Coherent E Γ) (hinc : ¬ Coherent E (Γ ++ [Item.eq u v])) :
    ∃ θ : Subst S α α, Sol E Γ θ ∧
      Val.Div E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v) := by
  obtain ⟨θ, hθ⟩ := Classical.not_forall.mp hinc
  have hproj : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.eq u v])) θ ↔
      (Sol E (csProj i Γ) θ ∧
        Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i)) := by
    intro i
    rw [csProj, csMap_append, csMap_singleton, Sol_snoc]
    exact and_congr_right fun _ => itemOk_eq_proj i Γ u v
  rw [hproj true, hproj false] at hθ
  have hsolT : Sol E (csProj true Γ) θ := by
    by_contra hc
    exact hθ ⟨fun h => absurd h.1 hc, fun h => absurd ((hcoh θ).mpr h.1) hc⟩
  refine ⟨θ, Sol_iff_forall_proj.mpr fun i => by cases i; exacts [(hcoh θ).mp hsolT, hsolT], ?_⟩
  refine div_of_not_iff fun hiff => hθ ?_
  exact ⟨fun h => ⟨(hcoh θ).mp h.1, hiff.mp h.2⟩, fun h => ⟨(hcoh θ).mpr h.1, hiff.mpr h.2⟩⟩

/-- The same for a disequality test. -/
theorem div_of_not_coherent_neq {Γ : CSystem S α Bool} {τ : S.Srt} {u v : Val S α Bool τ}
    (hcoh : Coherent E Γ) (hinc : ¬ Coherent E (Γ ++ [Item.neq u v])) :
    ∃ θ : Subst S α α, Sol E Γ θ ∧
      Val.Div E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v) := by
  obtain ⟨θ, hθ⟩ := Classical.not_forall.mp hinc
  have hproj : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.neq u v])) θ ↔
      (Sol E (csProj i Γ) θ ∧
        ¬ Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i)) := by
    intro i
    rw [csProj, csMap_append, csMap_singleton, Sol_snoc]
    exact and_congr_right fun _ => itemOk_neq_proj i Γ u v
  rw [hproj true, hproj false] at hθ
  have hsolT : Sol E (csProj true Γ) θ := by
    by_contra hc
    exact hθ ⟨fun h => absurd h.1 hc, fun h => absurd ((hcoh θ).mpr h.1) hc⟩
  refine ⟨θ, Sol_iff_forall_proj.mpr fun i => by cases i; exacts [(hcoh θ).mp hsolT, hsolT], ?_⟩
  refine div_of_not_iff fun hiff => hθ ?_
  exact ⟨fun h => ⟨(hcoh θ).mp h.1, fun hc => h.2 (hiff.mpr hc)⟩,
    fun h => ⟨(hcoh θ).mpr h.1, fun hc => h.2 (hiff.mp hc)⟩⟩

/-- The same for the three items a (recv) step appends: the channel the attacker uses and the
channel of the waiting input then disagree. -/
theorem div_of_not_coherent_recv {Γ : CSystem S α Bool} {τ υ : S.Srt} {u : Val S α Bool τ}
    {y : α υ} {z : α τ} (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hu : Val.vars u ⊆ csDed Γ) (hcoh : Coherent E Γ)
    (hinc : ¬ Coherent E (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) :
    ∃ θ : Subst S α α, Sol E Γ θ ∧ Recipe Γ (θ τ z) ∧
      Val.Div E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) := by
  obtain ⟨θ, hθ⟩ := Classical.not_forall.mp hinc
  have hassoc : Γ ++ [Item.ded y, Item.ded z,
      Item.eq (fun _ => (Term.var z : Term S α τ)) u] =
      ((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++
        [Item.eq (fun _ => (Term.var z : Term S α τ)) u] := by simp
  have hside : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.ded y, Item.ded z,
      Item.eq (fun _ => .var z) u])) θ →
        Sol E (csProj i Γ) θ ∧ Recipe Γ (θ υ y) ∧ Recipe Γ (θ τ z) := by
    intro i hi
    rw [hassoc] at hi
    simp only [csProj, csMap_append, csMap_singleton, Item.map, Sol_snoc, ItemOk,
      Recipe_append_ded, Recipe_csProj] at hi
    exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2⟩
  have hsome : ∃ i : Bool, Sol E (csProj i (Γ ++ [Item.ded y, Item.ded z,
      Item.eq (fun _ => .var z) u])) θ := by
    by_cases hA : Sol E (csProj true (Γ ++ [Item.ded y, Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u])) θ
    · exact ⟨true, hA⟩
    · by_cases hB : Sol E (csProj false (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => (Term.var z : Term S α τ)) u])) θ
      · exact ⟨false, hB⟩
      · exact absurd ⟨fun h => absurd h hA, fun h => absurd h hB⟩ hθ
  obtain ⟨i₀, hi₀⟩ := hsome
  obtain ⟨hsol₀, hry, hrz⟩ := hside i₀ hi₀
  have hsolAll : ∀ i : Bool, Sol E (csProj i Γ) θ := by
    intro i
    cases i₀ <;> cases i <;>
      first
        | exact hsol₀
        | exact (hcoh θ).mp hsol₀
        | exact (hcoh θ).mpr hsol₀
  have hsol : Sol E Γ θ := Sol_iff_forall_proj.mpr hsolAll
  refine ⟨θ, hsol, hrz, div_of_not_iff fun hiff => hθ ?_⟩
  have hiffi : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.ded y, Item.ded z,
      Item.eq (fun _ => .var z) u])) θ ↔
        Conv E (dsubst (fo θ Γ) (θ τ z) i) (Val.isubst (fo θ Γ) u i) := by
    intro i
    exact sol_proj_append_recv i hy hz hu hry hrz (hsolAll i)
  rw [hiffi true, hiffi false]
  exact hiff

/-- The same for a (send) step. -/
theorem div_of_not_coherent_send {Γ : CSystem S α Bool} {τ υ : S.Srt} {u : Val S α Bool τ}
    {t : Val S α Bool υ} {z : α τ} {w : α υ} (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hu : Val.vars u ⊆ csDed Γ) (hcoh : Coherent E Γ)
    (hinc : ¬ Coherent E (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t])) :
    ∃ θ : Subst S α α, Sol E Γ θ ∧ Recipe Γ (θ τ z) ∧
      Val.Div E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) := by
  obtain ⟨θ, hθ⟩ := Classical.not_forall.mp hinc
  have hassoc : Γ ++ [Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u,
      Item.pub w t] = ((Γ ++ [Item.ded z]) ++
        [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) ++ [Item.pub w t] := by simp
  have hside : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
      Item.pub w t])) θ → Sol E (csProj i Γ) θ ∧ Recipe Γ (θ τ z) := by
    intro i hi
    rw [hassoc] at hi
    simp only [csProj, csMap_append, csMap_singleton, Item.map, Sol_snoc, ItemOk,
      Recipe_csProj] at hi
    exact ⟨hi.1.1.1, hi.1.1.2⟩
  have hsome : ∃ i : Bool, Sol E (csProj i (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
      Item.pub w t])) θ := by
    by_cases hA : Sol E (csProj true (Γ ++ [Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u, Item.pub w t])) θ
    · exact ⟨true, hA⟩
    · by_cases hB : Sol E (csProj false (Γ ++ [Item.ded z,
          Item.eq (fun _ => (Term.var z : Term S α τ)) u, Item.pub w t])) θ
      · exact ⟨false, hB⟩
      · exact absurd ⟨fun h => absurd h hA, fun h => absurd h hB⟩ hθ
  obtain ⟨i₀, hi₀⟩ := hsome
  obtain ⟨hsol₀, hrz⟩ := hside i₀ hi₀
  have hsolAll : ∀ i : Bool, Sol E (csProj i Γ) θ := by
    intro i
    cases i₀ <;> cases i <;>
      first
        | exact hsol₀
        | exact (hcoh θ).mp hsol₀
        | exact (hcoh θ).mpr hsol₀
  have hsol : Sol E Γ θ := Sol_iff_forall_proj.mpr hsolAll
  refine ⟨θ, hsol, hrz, div_of_not_iff fun hiff => hθ ?_⟩
  have hiffi : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
      Item.pub w t])) θ ↔
        Conv E (dsubst (fo θ Γ) (θ τ z) i) (Val.isubst (fo θ Γ) u i) := by
    intro i
    exact sol_proj_append_send i hz hu hrz (hsolAll i)
  rw [hiffi true, hiffi false]
  exact hiff

/-! ## `lem:corr_loc_symb`(2): a step from a coherent configuration -/

variable [DecidableEq S.Op]

/-- The shape of the answer: either the target is incoherent, and then an instance of the
source diverges, or every instance of the target is reached from one of the source. -/
theorem symbSound_step_of_cases {J J' : SymbConfig S α Bool}
    (hdiv : ¬ SymbCoherent E J' → ∃ I, Inst E I J ∧ OpenDiverges E I)
    (hstep : ∀ θ : Subst S α α, Sol E J'.sys θ →
      ∃ I, Inst E I J ∧ OpenTransition E I
        ⟨J'.config.inst (fo θ J'.sys), frameKnows (fo θ J'.sys) J'.sys⟩) :
    (∃ I, Inst E I J ∧ OpenDiverges E I) ∨
      (SymbCoherent E J' ∧ ∀ I', Inst E I' J' →
        ∃ I, Inst E I J ∧ OpenTransition E I I') := by
  by_cases hcoh' : SymbCoherent E J'
  · refine Or.inr ⟨hcoh', fun I' hI' => ?_⟩
    obtain ⟨θ, hsol, hcfg, hknows⟩ := hI'
    obtain ⟨Kc, D⟩ := I'
    dsimp only at hcfg hknows
    subst hcfg
    subst hknows
    exact hstep θ hsol
  · exact Or.inl (hdiv hcoh')

/-- **`lem:corr_loc_symb`(2)**: a step from a coherent symbolic configuration either exhibits an
open divergence, or leaves the configuration coherent and is matched by an open transition into
every instance of its target. -/
theorem symbSound_step {J J' : SymbConfig S α Bool} (hwf : J.WF) (hcoh : SymbCoherent E J)
    (hstep : SymbTransition J J') :
    (∃ I, Inst E I J ∧ OpenDiverges E I) ∨
      (SymbCoherent E J' ∧ ∀ I', Inst E I' J' →
        ∃ I, Inst E I J ∧ OpenTransition E I I') := by
  cases hstep with
  | @nil N Pe Pa Γ =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.nil (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ)))
    simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_nil] using this
  | @par N Pe Pa P Q Γ =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.par (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ)) (Q := Q.inst (fo θ Γ))
    simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_par] using this
  | @repl N Pe Pa P Γ =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.repl (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
    simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_repl] using this
  | @new N Pe Pa τ x P Γ n hn hτ hfresh =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    have hx : (⟨τ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
      simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
        (Set.mem_insert _ _))
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.new (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ))) (x := x) (P := P.inst (fo θ Γ)) hn hτ hfresh
    simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_new,
      Proc.inst_substVar (hist_fo hwf.sys hsol) hx, Val.isubst_const, nameTerm] using this
  | @wait N Pe Pa P Γ =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.wait (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
    simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_wait] using this
  | @next N Pe Pa Γ hPa =>
    refine symbSound_step_of_cases (fun hc => absurd hcoh hc) fun θ hsol => ?_
    refine ⟨⟨_, _⟩, ⟨θ, hsol, rfl, rfl⟩, .step ?_⟩
    have := Transition.next (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
      (Pa := Pa.map (Proc.inst (fo θ Γ))) (by simpa using hPa)
    simpa only [PreConfig.inst_mk, Multiset.map_zero] using this
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hx : (⟨υ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
      simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
        (Set.mem_insert _ _))
    refine symbSound_step_of_cases (fun hc => ?_) fun θ hsol => ?_
    · obtain ⟨θ, hsolΓ, hdv⟩ := div_of_not_coherent_eq hcoh hc
      exact ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .inner (by
        simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_input, Proc.inst_output]
          using Diverges.comm (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
            (Pa := Pa.map (Proc.inst (fo θ Γ))) (x := x) (t := Val.isubst (fo θ Γ) t)
            (P := P.inst (fo θ Γ)) (Q := Q.inst (fo θ Γ)) hdv)⟩
    · obtain ⟨hsolΓ, hitem⟩ := Sol_snoc.mp hsol
      rw [ItemOk] at hitem
      rw [fo_append_eq, frameKnows_append_eq]
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .step ?_⟩
      have := Transition.comm (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
        (Pa := Pa.map (Proc.inst (fo θ Γ))) (x := x) (t := Val.isubst (fo θ Γ) t)
        (P := P.inst (fo θ Γ)) (Q := Q.inst (fo θ Γ)) hitem
      simpa only [fo_append_eq, PreConfig.inst_mk, Multiset.map_cons, Proc.inst_input,
        Proc.inst_output, Proc.inst_substVar (hist_fo hwf.sys hsolΓ) hx] using this
  | @test_true N Pe Pa τ u v P Q Γ =>
    refine symbSound_step_of_cases (fun hc => ?_) fun θ hsol => ?_
    · obtain ⟨θ, hsolΓ, hdv⟩ := div_of_not_coherent_eq hcoh hc
      exact ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .inner (by
        simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_ite]
          using Diverges.test (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
            (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
            (Q := Q.inst (fo θ Γ)) hdv)⟩
    · obtain ⟨hsolΓ, hitem⟩ := Sol_snoc.mp hsol
      rw [ItemOk] at hitem
      rw [fo_append_eq, frameKnows_append_eq]
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .step ?_⟩
      have := Transition.test_true (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
        (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
        (Q := Q.inst (fo θ Γ)) hitem
      simpa only [fo_append_eq, PreConfig.inst_mk, Multiset.map_cons, Proc.inst_ite] using this
  | @test_false N Pe Pa τ u v P Q Γ =>
    refine symbSound_step_of_cases (fun hc => ?_) fun θ hsol => ?_
    · obtain ⟨θ, hsolΓ, hdv⟩ := div_of_not_coherent_neq hcoh hc
      exact ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .inner (by
        simpa only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_ite]
          using Diverges.test (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
            (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
            (Q := Q.inst (fo θ Γ)) hdv)⟩
    · obtain ⟨hsolΓ, hitem⟩ := Sol_snoc.mp hsol
      rw [ItemOk] at hitem
      rw [fo_append_neq, frameKnows_append_neq]
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, .step ?_⟩
      have := Transition.test_false (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
        (Pa := Pa.map (Proc.inst (fo θ Γ))) (P := P.inst (fo θ Γ))
        (Q := Q.inst (fo θ Γ)) hitem
      simpa only [fo_append_neq, PreConfig.inst_mk, Multiset.map_cons, Proc.inst_ite] using this
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl hp)
    have hx : (⟨υ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
      simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
        (Set.mem_insert _ _))
    have hassoc : Γ ++ [Item.ded y, Item.ded z,
        Item.eq (fun _ => (Term.var z : Term S α τ)) u] =
          ((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++
            [Item.eq (fun _ => (Term.var z : Term S α τ)) u] := by simp
    have hlam : ∀ (θ : Subst S α α) (ν : S.Srt) (w : α ν), (⟨ν, w⟩ : Sigma α) ≠ ⟨υ, y⟩ →
        (⟨ν, w⟩ : Sigma α) ≠ ⟨τ, z⟩ →
        fo θ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) ν w =
          fo θ Γ ν w := fun θ ν w h1 h2 =>
      fo_append_of_not_mem (θ := θ) (Γ := Γ) (not_mem_csBound_recv h1 h2)
    refine symbSound_step_of_cases (fun hc => ?_) fun θ hsol => ?_
    · obtain ⟨θ, hsolΓ, hrz, hdv⟩ := div_of_not_coherent_recv hy hz huvars hcoh hc
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, ?_⟩
      have hded : Deducible (frameKnows (fo θ Γ) Γ) (dsubst (fo θ Γ) (θ τ z)) :=
        (deducible_frameKnows_iff hwf.sys).mpr ⟨_, hrz, rfl⟩
      simp only [Multiset.map_cons, Proc.inst_input]
      exact OpenDiverges.recv (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
        (Pa := Pa.map (Proc.inst (fo θ Γ))) (x := x) (P := P.inst (fo θ Γ)) hded hdv.symm
    · have hpieces : Sol E Γ θ ∧ Recipe Γ (θ υ y) ∧ Recipe Γ (θ τ z) := by
        rw [hassoc] at hsol
        obtain ⟨hsol3, -⟩ := Sol_snoc.mp hsol
        obtain ⟨hsol2, hrz⟩ := Sol_snoc.mp hsol3
        obtain ⟨hsolΓ, hry⟩ := Sol_snoc.mp hsol2
        exact ⟨hsolΓ, hry, (Recipe_append_ded _ _).mp hrz⟩
      obtain ⟨hsolΓ, hry, hrz⟩ := hpieces
      have heq : Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) :=
        (sol_append_recv hy hz huvars hry hrz hsolΓ).mp hsol
      have hwfS : SysWF (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) :=
        sysWF_append_recv hwf.sys hy hz hyz huvars
      have hxS : (⟨υ, x⟩ : Sigma α) ∉
          csBoundFinset (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) := by
        have hxb : (⟨υ, x⟩ : Sigma α) ∈
            PreConfig.boundVars ⟨N, Proc.input u x P ::ₘ Pe, Pa⟩ :=
          PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) (Set.mem_insert _ _)
        simp only [mem_csBoundFinset, csBound_append, Set.mem_union, not_or]
        exact ⟨by simpa using hx, not_mem_csBound_recv (fun hc => hyb (hc ▸ hxb))
          (fun hc => hzb (hc ▸ hxb))⟩
      have hlamy : fo θ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) υ y =
          dsubst (fo θ Γ) (θ υ y) := by
        have h1 : Γ ++ [Item.ded y, Item.ded z,
            Item.eq (fun _ => (Term.var z : Term S α τ)) u] =
              (Γ ++ [Item.ded y, Item.ded z]) ++
                [Item.eq (fun _ => (Term.var z : Term S α τ)) u] := by simp
        rw [h1, fo_append_eq, fo_ded_ded_left hyz]
      have hinst : ∀ Q : Proc S α Bool, Q ∈ Proc.input u x P ::ₘ Pe →
          Q.inst (fo θ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) =
            Q.inst (fo θ Γ) := by
        intro Q hQ
        refine Proc.inst_congr fun p hp => hlam θ p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · exact hy (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
          · exact hyb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
        · rcases hp with hp | hp
          · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
          · exact hzb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
      have hPaEq : ∀ Q : Proc S α Bool, Q ∈ Pa →
          Q.inst (fo θ (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) =
            Q.inst (fo θ Γ) := by
        intro Q hQ
        refine Proc.inst_congr fun p hp => hlam θ p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · exact hy (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
          · exact hyb (hc ▸ Or.inr (Set.mem_biUnion hQ hp))
        · rcases hp with hp | hp
          · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
          · exact hzb (hc ▸ Or.inr (Set.mem_biUnion hQ hp))
      have hPeq : P.inst (fo θ (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => .var z) u])) = P.inst (fo θ Γ) := by
        refine Proc.inst_congr fun p hp => hlam θ p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · refine hy (csDed_subset_csBound Γ (hc ▸ hwf.running _
              (Multiset.mem_cons_self _ _) ?_))
            by_cases hpx : p = (⟨υ, x⟩ : Sigma α)
            · exact absurd (hc ▸ hpx ▸ PreConfig.mem_boundVars_running
                (Multiset.mem_cons_self _ _) (Set.mem_insert _ _)) hyb
            · exact Or.inr ⟨hp, hpx⟩
          · exact hyb (hc ▸ PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
              (Set.mem_insert_of_mem _ hp))
        · rcases hp with hp | hp
          · refine hz (csDed_subset_csBound Γ (hc ▸ hwf.running _
              (Multiset.mem_cons_self _ _) ?_))
            by_cases hpx : p = (⟨υ, x⟩ : Sigma α)
            · exact absurd (hc ▸ hpx ▸ PreConfig.mem_boundVars_running
                (Multiset.mem_cons_self _ _) (Set.mem_insert _ _)) hzb
            · exact Or.inr ⟨hp, hpx⟩
          · exact hzb (hc ▸ PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
              (Set.mem_insert_of_mem _ hp))
      have hknows : frameKnows (fo θ (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => .var z) u]))
            (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) =
          frameKnows (fo θ Γ) Γ := by
        rw [hassoc, frameKnows_append_eq, frameKnows_append_ded, frameKnows_append_ded,
          ← hassoc]
        exact frameKnows_congr hwf.sys fun p hp => hlam θ p.1 p.2
          (fun hc => hy (hc ▸ csDed_subset_csBound Γ hp))
          (fun hc => hz (hc ▸ csDed_subset_csBound Γ hp))
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, ?_⟩
      have hdedt : Deducible (frameKnows (fo θ Γ) Γ) (dsubst (fo θ Γ) (θ υ y)) :=
        (deducible_frameKnows_iff hwf.sys).mpr ⟨_, hry, rfl⟩
      have hdedv : Deducible (frameKnows (fo θ Γ) Γ) (dsubst (fo θ Γ) (θ τ z)) :=
        (deducible_frameKnows_iff hwf.sys).mpr ⟨_, hrz, rfl⟩
      have hstep := OpenTransition.recv (E := E) (N := N)
        (Pe := Pe.map (Proc.inst (fo θ Γ))) (Pa := Pa.map (Proc.inst (fo θ Γ))) (x := x)
        (P := P.inst (fo θ Γ)) hdedt hdedv (fun i => (heq i).symm)
      rw [hknows]
      simp only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_input,
        Multiset.map_congr rfl hPaEq, Multiset.map_congr rfl
          (fun Q hQ => hinst Q (Multiset.mem_cons_of_mem hQ)),
        Proc.inst_substVar (hist_fo hwfS hsol) hxS, isubst_var, hlamy, hPeq]
      exact hstep
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl (Or.inl hp))
    have htvars : Val.vars t ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl (Or.inr hp))
    have hassoc : Γ ++ [Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u,
        Item.pub w t] = ((Γ ++ [Item.ded z]) ++
          [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) ++ [Item.pub w t] := by simp
    have hlam : ∀ (θ : Subst S α α) (ν : S.Srt) (v : α ν), (⟨ν, v⟩ : Sigma α) ≠ ⟨τ, z⟩ →
        (⟨ν, v⟩ : Sigma α) ≠ ⟨υ, w⟩ →
        fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t]) ν v =
          fo θ Γ ν v := fun θ ν v h1 h2 =>
      fo_append_of_not_mem (θ := θ) (Γ := Γ) (not_mem_csBound_send h1 h2)
    refine symbSound_step_of_cases (fun hc => ?_) fun θ hsol => ?_
    · obtain ⟨θ, hsolΓ, hrz, hdv⟩ := div_of_not_coherent_send hz huvars hcoh hc
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, ?_⟩
      have hded : Deducible (frameKnows (fo θ Γ) Γ) (dsubst (fo θ Γ) (θ τ z)) :=
        (deducible_frameKnows_iff hwf.sys).mpr ⟨_, hrz, rfl⟩
      simp only [Multiset.map_cons, Proc.inst_output]
      exact OpenDiverges.send (E := E) (N := N) (Pe := Pe.map (Proc.inst (fo θ Γ)))
        (Pa := Pa.map (Proc.inst (fo θ Γ))) (t := Val.isubst (fo θ Γ) t)
        (P := Q.inst (fo θ Γ)) hded hdv.symm
    · have hpieces : Sol E Γ θ ∧ Recipe Γ (θ τ z) := by
        rw [hassoc] at hsol
        obtain ⟨hsol3, -⟩ := Sol_snoc.mp hsol
        obtain ⟨hsol2, -⟩ := Sol_snoc.mp hsol3
        exact Sol_snoc.mp hsol2
      obtain ⟨hsolΓ, hrz⟩ := hpieces
      have heq : Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) :=
        (sol_append_send hz huvars hrz hsolΓ).mp hsol
      have hinst : ∀ R : Proc S α Bool, R ∈ Proc.output u t Q ::ₘ Pe →
          R.inst (fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t])) =
            R.inst (fo θ Γ) := by
        intro R hR
        refine Proc.inst_congr fun p hp => hlam θ p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running R hR hp))
          · exact hzb (hc ▸ PreConfig.mem_boundVars_running hR hp)
        · rcases hp with hp | hp
          · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.running R hR hp))
          · exact hwb (hc ▸ PreConfig.mem_boundVars_running hR hp)
      have hPaEq : ∀ R : Proc S α Bool, R ∈ Pa →
          R.inst (fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t])) =
            R.inst (fo θ Γ) := by
        intro R hR
        refine Proc.inst_congr fun p hp => hlam θ p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.waiting R hR hp))
          · exact hzb (hc ▸ Or.inr (Set.mem_biUnion hR hp))
        · rcases hp with hp | hp
          · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.waiting R hR hp))
          · exact hwb (hc ▸ Or.inr (Set.mem_biUnion hR hp))
      have hQeq : Q.inst (fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
          Item.pub w t])) = Q.inst (fo θ Γ) :=
        Proc.inst_congr fun p hp =>
          hlam θ p.1 p.2
            (fun hc => by
              rcases hp with hp | hp
              · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running _
                  (Multiset.mem_cons_self _ _) (Or.inr hp)))
              · exact hzb (hc ▸ PreConfig.mem_boundVars_running
                  (P := Proc.output u t Q) (Multiset.mem_cons_self _ _) hp))
            (fun hc => by
              rcases hp with hp | hp
              · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.running _
                  (Multiset.mem_cons_self _ _) (Or.inr hp)))
              · exact hwb (hc ▸ PreConfig.mem_boundVars_running
                  (P := Proc.output u t Q) (Multiset.mem_cons_self _ _) hp))
      have htEq : Val.isubst (fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
          Item.pub w t])) t = Val.isubst (fo θ Γ) t :=
        Val.isubst_congr fun p hp => hlam θ p.1 p.2
          (fun hc => hz (hc ▸ csDed_subset_csBound Γ (htvars hp)))
          (fun hc => hw (hc ▸ csDed_subset_csBound Γ (htvars hp)))
      have hknows : frameKnows (fo θ (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
          Item.pub w t])) (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t]) =
            insert ⟨υ, Val.isubst (fo θ Γ) t⟩ (frameKnows (fo θ Γ) Γ) := by
        rw [hassoc, frameKnows_append_pub, frameKnows_append_eq, frameKnows_append_ded,
          ← hassoc, htEq]
        exact congrArg _ (frameKnows_congr hwf.sys fun p hp => hlam θ p.1 p.2
          (fun hc => hz (hc ▸ csDed_subset_csBound Γ hp))
          (fun hc => hw (hc ▸ csDed_subset_csBound Γ hp)))
      refine ⟨⟨_, _⟩, ⟨θ, hsolΓ, rfl, rfl⟩, ?_⟩
      have hdedv : Deducible (frameKnows (fo θ Γ) Γ) (dsubst (fo θ Γ) (θ τ z)) :=
        (deducible_frameKnows_iff hwf.sys).mpr ⟨_, hrz, rfl⟩
      have hstep := OpenTransition.send (E := E) (N := N)
        (Pe := Pe.map (Proc.inst (fo θ Γ))) (Pa := Pa.map (Proc.inst (fo θ Γ)))
        (t := Val.isubst (fo θ Γ) t) (Q := Q.inst (fo θ Γ)) hdedv (fun i => (heq i).symm)
      rw [hknows]
      simp only [PreConfig.inst_mk, Multiset.map_cons, Proc.inst_output,
        Multiset.map_congr rfl hPaEq, Multiset.map_congr rfl
          (fun R hR => hinst R (Multiset.mem_cons_of_mem hR)), hQeq]
      exact hstep

end Incoherent

/-! ## `th:cc_sem_symb` -/

section StarSound

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
  {E : Rules S α}

/-- Along a symbolic run from a coherent configuration, either an instance of the source
diverges outright, or the run is realised. -/
theorem openDivergesStar_of_symbDivergesStar {J J' : SymbConfig S α Bool}
    (h : SymbTransitions J J') :
    ∀ (_ : J.WF), SymbCoherent E J → SymbDiverges E J' →
      ∃ I, Inst E I J ∧ OpenDivergesStar E I := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hwf hcoh hdiv
    obtain ⟨I, hinst, hd⟩ := symbSound_diverges hwf hcoh hdiv
    exact ⟨I, hinst, I, .refl, hd⟩
  | @head J₀ J₁ hstep _ ih =>
    intro hwf hcoh hdiv
    rcases symbSound_step hwf hcoh hstep with ⟨I, hinst, hd⟩ | ⟨hcoh₁, hmatch⟩
    · exact ⟨I, hinst, I, .refl, hd⟩
    · obtain ⟨I₁, hinst₁, hdiv₁⟩ := ih (hstep.wf hwf) hcoh₁ hdiv
      obtain ⟨I₀, hinst₀, hstep₀⟩ := hmatch I₁ hinst₁
      exact ⟨I₀, hinst₀, hdiv₁.of_transitions (.single hstep₀)⟩

end StarSound

section Star

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [Nonempty S.Srt]
  [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}

/-- Along an open run, the symbolic semantics keeps up. -/
theorem symbDivergesStar_of_openDivergesStar (hinf : FreeConstsInfinite E)
    {I I' : ExtConfig S α Bool} (h : OpenTransitions E I I') :
    ∀ {J : SymbConfig S α Bool}, J.WF → Inst E I J → OpenDiverges E I' →
      SymbDivergesStar E J := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun hwf hinst hdiv => symbComplete_diverges hinf hwf hinst hdiv
  | head hstep _ ih =>
    intro J hwf hinst hdiv
    obtain ⟨J₁, hJ₁, hinst₁⟩ := symbComplete_step hwf hinst hstep
    exact (ih (hJ₁.wf hwf) hinst₁ hdiv).of_transitions (.single hJ₁)

/-- **`th:cc_sem_symb`, (ii) ⇔ (iii)**: the extended configuration `ℐ(𝒦)` reaches a divergent one
exactly when the symbolic configuration `𝒥(𝒦)` does. With `th:cc_sem_ouv` this adds the third item
to the characterisation of §3.3. -/
theorem openDivergesStar_iff_symbDivergesStar (hinf : FreeConstsInfinite E)
    {K : PreConfig S α Bool} (hcl : K.AllClosed) :
    OpenDivergesStar E (.of K) ↔ SymbDivergesStar E (.of K) := by
  have hwf : (SymbConfig.of K).WF :=
    ⟨.nil, fun P hP => by
      simpa [csDed] using (Proc.closedIn_iff P ∅).mp (hcl.1 P hP),
      fun P hP => by simpa [csDed] using (Proc.closedIn_iff P ∅).mp (hcl.2 P hP),
      fun p _ => by simp [csBound]⟩
  have hcoh : SymbCoherent E (SymbConfig.of K) := fun θ => Iff.rfl
  constructor
  · rintro ⟨I', hsteps, hdiv⟩
    exact symbDivergesStar_of_openDivergesStar hinf hsteps hwf (inst_of K) hdiv
  · rintro ⟨J', hsteps, hdiv⟩
    obtain ⟨I, hinst, hd⟩ := openDivergesStar_of_symbDivergesStar hsteps hwf hcoh hdiv
    obtain ⟨θ, -, hcfg, hknows⟩ := hinst
    obtain ⟨Kc, D⟩ := I
    dsimp only at hcfg hknows
    simpa [hcfg, hknows, ExtConfig.of] using hd

/-- **`th:cc_sem_symb`** in full: a public configuration makes `𝒦` diverge exactly when the extended
configuration `ℐ(𝒦)` reaches a divergent one, and exactly when the symbolic configuration `𝒥(𝒦)`
does. The first equivalence is `th:cc_sem_ouv`. -/
theorem divergesStar_iff_symbDivergesStar (hinf : FreeConstsInfinite E)
    (hfreenm : FreeNames E) {K : PreConfig S α Bool} (hsimple : K.SimpleNames)
    (hcl : K.AllClosed) (hnm : K.AllNamesIn) :
    (∃ L : PreConfig S α Unit, L.Public ∧ (L.map fun _ : Bool => ()).AllClosed ∧
        DivergesStar E ((L.map fun _ : Bool => ()).comp K))
      ↔ SymbDivergesStar E (.of K) :=
  (divergesStar_iff_openDivergesStar hinf hfreenm hsimple hcl hnm).trans
    (openDivergesStar_iff_symbDivergesStar hinf hcl)

end Star

end Specification
