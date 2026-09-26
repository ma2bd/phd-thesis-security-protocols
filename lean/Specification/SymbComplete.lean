import Specification.Symbolic

/-!
# Local completeness of the symbolic semantics (Lemma 3.13)

An open run is matched, step by step, by a symbolic one: if `ℐ ≼ 𝒥` then every open
divergence of `ℐ` makes `𝒥` reach a divergent symbolic configuration, and every open
transition of `ℐ` is matched by a symbolic transition of `𝒥`.

Two things carry the proof.

* **Recipes are deducibility.** Under the regularity conditions the instantiated frame is
  exactly what the attacker knows, so `Deducible` on `𝒮` and `Recipe` on `Φ` are the same
  thing (`deducible_frameKnows_iff`). This is `exists_dsubst_of_deducible` of §3.3 read
  through the frame.
* **A constraint that separates the projections is a divergence.** Each divergence rule of
  the open semantics rests on two values the components disagree on. Recording that
  disagreement as a constraint gives a system whose two projections have *different
  solutions*, so they are not equivalent, and by Proposition 3.12(1) not S-equivalent
  either: the rule (div-Σ) applies.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The instantiated frame is what the attacker knows -/

section Frame

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

theorem frameKnows_eq_img {Γ : CSystem S α ι} (hwf : SysWF Γ) :
    frameKnows (fo θ Γ) Γ = img (fo θ Γ) (csPars Γ) := by
  ext k
  constructor
  · rintro ⟨τ, w, t, hmem, rfl⟩
    exact ⟨⟨τ, w⟩, List.mem_map.mpr ⟨_, hmem, rfl⟩, by rw [hwf.fo_pub hmem]⟩
  · rintro ⟨⟨τ, w⟩, hw, rfl⟩
    obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hw
    cases it with
    | pub w' t =>
      simp only [Item.par, Option.some.injEq] at hpar
      obtain ⟨rfl, hw'⟩ := Sigma.ext_iff.mp hpar
      obtain rfl := eq_of_heq hw'
      exact ⟨_, w', t, hit, by rw [hwf.fo_pub hit]⟩
    | ded x => simp [Item.par] at hpar
    | eq u v => simp [Item.par] at hpar
    | neq u v => simp [Item.par] at hpar

variable [Kinds S]

/-- What the attacker can build out of the frame is exactly what a recipe computes. -/
theorem deducible_frameKnows_iff {Γ : CSystem S α ι} (hwf : SysWF Γ) {τ : S.Srt}
    {u : Val S α ι τ} :
    Deducible (frameKnows (fo θ Γ) Γ) u ↔
      ∃ M : Term S α τ, Recipe Γ M ∧ u = dsubst (fo θ Γ) M := by
  rw [frameKnows_eq_img hwf]
  constructor
  · intro h
    obtain ⟨M, hM, hvar, hu⟩ := exists_dsubst_of_deducible h
    exact ⟨M, ⟨hM, hvar⟩, hu⟩
  · rintro ⟨M, ⟨hM, hvar⟩, rfl⟩
    exact deducible_dsubst hM hvar

end Frame

/-! ## A constraint the two projections disagree on -/

section Div

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- Reading an equality constraint in one component. -/
theorem itemOk_eq_proj (i : ι) (Γ : CSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ) :
    ItemOk E θ (csProj i Γ) (Item.eq (Val.map (fun _ : Unit => i) u)
        (Val.map (fun _ : Unit => i) v)) ↔
      Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
  simp only [ItemOk, ← fo_map, isubst_proj, Val.Eqv]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- Reading a disequality constraint in one component. -/
theorem itemOk_neq_proj (i : ι) (Γ : CSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ) :
    ItemOk E θ (csProj i Γ) (Item.neq (Val.map (fun _ : Unit => i) u)
        (Val.map (fun _ : Unit => i) v)) ↔
      ¬ Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
  simp only [ItemOk, ← fo_map, isubst_proj, Val.Neqv]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- Appending a constraint the two components disagree on breaks the equivalence of the two
projections. -/
theorem not_cEquiv_append_eq {Γ : CSystem S α Bool} {τ : S.Srt} {u v : Val S α Bool τ}
    (hsol : Sol E Γ θ) (hdiv : Val.Div E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v)) :
    ¬ CEquiv E (csFst (Γ ++ [.eq u v])) (csSnd (Γ ++ [.eq u v])) := by
  intro hEq
  have hsol' := Sol_iff_forall_proj.mp hsol
  have key : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.eq u v])) θ ↔
      Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
    intro i
    rw [csProj, csMap_append, csMap_singleton, Sol_snoc]
    exact ⟨fun h => (itemOk_eq_proj i Γ u v).mp h.2,
      fun h => ⟨hsol' i, (itemOk_eq_proj i Γ u v).mpr h⟩⟩
  obtain ⟨hne, hnn⟩ := hdiv
  rcases Classical.not_forall.mp hne with ⟨i, hi⟩
  rcases Classical.not_forall.mp hnn with ⟨j, hj⟩
  rw [not_not] at hj
  have hij : i ≠ j := fun h => hi (h ▸ hj)
  have h1 : Sol E (csFst (Γ ++ [Item.eq u v])) θ ↔ Sol E (csSnd (Γ ++ [Item.eq u v])) θ :=
    hEq θ
  rcases Bool.eq_false_or_eq_true i with rfl | rfl <;>
    rcases Bool.eq_false_or_eq_true j with rfl | rfl <;> simp_all

/-- The same for a disequality constraint. -/
theorem not_cEquiv_append_neq {Γ : CSystem S α Bool} {τ : S.Srt} {u v : Val S α Bool τ}
    (hsol : Sol E Γ θ) (hdiv : Val.Div E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v)) :
    ¬ CEquiv E (csFst (Γ ++ [.neq u v])) (csSnd (Γ ++ [.neq u v])) := by
  intro hEq
  have hsol' := Sol_iff_forall_proj.mp hsol
  have key : ∀ i : Bool, Sol E (csProj i (Γ ++ [Item.neq u v])) θ ↔
      ¬ Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
    intro i
    rw [csProj, csMap_append, csMap_singleton, Sol_snoc]
    exact ⟨fun h => (itemOk_neq_proj i Γ u v).mp h.2,
      fun h => ⟨hsol' i, (itemOk_neq_proj i Γ u v).mpr h⟩⟩
  obtain ⟨hne, hnn⟩ := hdiv
  rcases Classical.not_forall.mp hne with ⟨i, hi⟩
  rcases Classical.not_forall.mp hnn with ⟨j, hj⟩
  rw [not_not] at hj
  have h1 : Sol E (csFst (Γ ++ [Item.neq u v])) θ ↔ Sol E (csSnd (Γ ++ [Item.neq u v])) θ :=
    hEq θ
  rcases Bool.eq_false_or_eq_true i with rfl | rfl <;>
    rcases Bool.eq_false_or_eq_true j with rfl | rfl <;> simp_all

/-- Incoherence is divergence: by Proposition 3.12(1) two systems that are not equivalent are
not S-equivalent either, so the rule (div-Σ) applies. -/
theorem symbDiverges_of_not_cEquiv [Nonempty S.Srt] [∀ τ : S.Srt, Infinite (α τ)]
    (hinf : FreeConstsInfinite E) {J : SymbConfig S α Bool}
    (h : ¬ CEquiv E (csFst J.sys) (csSnd J.sys)) : SymbDiverges E J :=
  fun hSe => h (hSe.cEquiv hinf)

/-! ### The system a (recv) or a (send) step appends -/

end Div

section Append

variable [DecidableEq (Sigma α)] {θ : Subst S α α}

/-- The value of the first of two consecutive `ded` variables. -/
theorem fo_ded_ded_left {Γ : CSystem S α ι} {τ υ : S.Srt} {y : α υ} {z : α τ}
    (hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩) :
    fo θ (Γ ++ [Item.ded y, Item.ded z]) υ y = dsubst (fo θ Γ) (θ υ y) := by
  have h : Γ ++ [Item.ded y, Item.ded z] = (Γ ++ [Item.ded y]) ++ [Item.ded z] := by simp
  rw [h, fo_append_ded, updSubst_of_ne _ _ _ _ hyz, fo_append_ded, updSubst_self]

theorem Val.vars_map (f : ι' → ι) {τ : S.Srt} (u : Val S α ι τ) :
    Val.vars (Val.map f u) ⊆ Val.vars u := by
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact Set.mem_iUnion.mpr ⟨f i, hi⟩

end Append

section AppendRecipe

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- The value of the second, whose recipe cannot mention the first. -/
theorem fo_ded_ded_right {Γ : CSystem S α ι} {τ υ : S.Srt} {y : α υ} {z : α τ}
    (hy : (⟨υ, y⟩ : Sigma α) ∉ csPars Γ) (hrz : Recipe Γ (θ τ z)) :
    fo θ (Γ ++ [Item.ded y, Item.ded z]) τ z = dsubst (fo θ Γ) (θ τ z) := by
  have h : Γ ++ [Item.ded y, Item.ded z] = (Γ ++ [Item.ded y]) ++ [Item.ded z] := by simp
  rw [h, fo_append_ded, updSubst_self, fo_append_ded]
  exact dsubst_congr fun ν w hw => updSubst_of_ne _ _ _ _ fun hwy => hy (hwy ▸ hrz.2 hw)

/-- What a (recv) step demands in one component: the recipe for the channel has to agree
with the channel of the waiting input. -/
theorem sol_proj_append_recv (i : ι) {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ}
    {y : α υ} {z : α τ} (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ)
    (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ) (hu : Val.vars u ⊆ csDed Γ)
    (hry : Recipe Γ (θ υ y)) (hrz : Recipe Γ (θ τ z)) (hsol : Sol E (csProj i Γ) θ) :
    Sol E (csProj i (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) θ ↔
      Conv E (dsubst (fo θ Γ) (θ τ z) i) (Val.isubst (fo θ Γ) u i) := by
  have hpar : (⟨υ, y⟩ : Sigma α) ∉ csPars (csProj i Γ) := by
    rw [csPars_csMap]; exact not_mem_csPars_of_not_mem_csBound hy
  have hsplit : csProj i (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) =
      ((csProj i Γ ++ [Item.ded y]) ++ [Item.ded z]) ++
        [Item.eq (fun _ => .var z) (Val.map (fun _ : Unit => i) u)] := by
    simp [csProj, csMap, Item.map, Val.map]
  have hsplit2 : csProj i Γ ++ [Item.ded y, Item.ded z] =
      (csProj i Γ ++ [Item.ded y]) ++ [Item.ded z] := by simp
  have hue : Val.isubst (fo θ (csProj i Γ ++ [Item.ded y, Item.ded z]))
        (Val.map (fun _ : Unit => i) u) = fun _ => Val.isubst (fo θ Γ) u i := by
    rw [isubst_append_of_not_mem (Δ := [Item.ded y, Item.ded z]) fun p hp hpb => ?_]
    · rw [← fo_map, isubst_proj]
    · have hpd : p ∈ csDed Γ := hu (Val.vars_map _ u hp)
      have : p = ⟨υ, y⟩ ∨ p = ⟨τ, z⟩ := by
        simpa [csBound, Item.bound, eq_comm] using hpb
      rcases this with rfl | rfl
      · exact hy (csDed_subset_csBound Γ hpd)
      · exact hz (csDed_subset_csBound Γ hpd)
  rw [hsplit, Sol_snoc, Sol_snoc, Sol_snoc, ItemOk, ItemOk, ItemOk, Recipe_append_ded,
    isubst_var, ← hsplit2, fo_ded_ded_right hpar (by rwa [Recipe, csPars_csMap, ← Recipe]),
    Recipe_csProj, Recipe_csProj, hue]
  constructor
  · rintro ⟨-, heq⟩
    simpa [dsubst, ← fo_map, mapSubst] using heq ()
  · intro h
    refine ⟨⟨⟨hsol, hry⟩, hrz⟩, fun _ => ?_⟩
    simpa [dsubst, ← fo_map, mapSubst] using h

end AppendRecipe

/-! ## Lemma 3.13(1): an open divergence is matched symbolically -/

section Complete

theorem eqv_proj_iff {E : Rules S α} (i : ι) {τ : S.Srt} (a b : Val S α ι τ) :
    Val.Eqv E (Val.map (fun _ : Unit => i) a) (Val.map (fun _ : Unit => i) b) ↔
      Conv E (a i) (b i) :=
  ⟨fun h => h (), fun h _ => h⟩

variable [Kinds S] [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}
  {θ : Subst S α α}

/-- Two recipes the components disagree on: the rule (div-Σ) applies. -/
theorem symbDiverges_of_recipe_div {Γ : CSystem S α Bool} {τ : S.Srt} {M N : Term S α τ}
    (hsol : Sol E Γ θ) (hM : Recipe Γ M) (hN : Recipe Γ N)
    (hdiv : Val.Div E (dsubst (fo θ Γ) M) (dsubst (fo θ Γ) N)) :
    ¬ SEquiv E (csFst Γ) (csSnd Γ) := by
  intro hSe
  have key := SEquiv_iff.mp hSe τ M N θ
  have hsol' := Sol_iff_forall_proj.mp hsol
  simp only [Recipe_csProj, csFst, csSnd, ← fo_map, dsubst_mapSubst] at key
  rw [eqv_proj_iff, eqv_proj_iff] at key
  obtain ⟨hne, hnn⟩ := hdiv
  rcases Classical.not_forall.mp hne with ⟨i, hi⟩
  rcases Classical.not_forall.mp hnn with ⟨j, hj⟩
  rw [not_not] at hj
  have hiff : Conv E (dsubst (fo θ Γ) M true) (dsubst (fo θ Γ) N true) ↔
      Conv E (dsubst (fo θ Γ) M false) (dsubst (fo θ Γ) N false) := by
    constructor
    · intro h
      exact ((key.mp ⟨hsol' true, hM, hN, h⟩).2.2.2)
    · intro h
      exact ((key.mpr ⟨hsol' false, hM, hN, h⟩).2.2.2)
  rcases Bool.eq_false_or_eq_true i with rfl | rfl <;>
    rcases Bool.eq_false_or_eq_true j with rfl | rfl <;> simp_all

end Complete

end Specification
