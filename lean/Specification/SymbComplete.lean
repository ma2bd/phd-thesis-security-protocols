import Specification.Symbolic

/-!
# Local completeness of the symbolic semantics (`lem:compl_loc_symb`)

An open run is matched, step by step, by a symbolic one: if `ℐ ≼ 𝒥` then every open
divergence of `ℐ` makes `𝒥` reach a divergent symbolic configuration, and every open
transition of `ℐ` is matched by a symbolic transition of `𝒥`.

Two things carry the proof.

* **Recipes are deducibility.** Under the regularity conditions the instantiated frame is
  exactly what the attacker knows, so `Deducible` on `𝒮` and `Recipe` on `Φ` are the same
  thing (`deducible_frameKnows_iff`). This is `exists_dsubst_of_deducible` of §3.3 read
  through the frame.
* **A constraint that separates the projections is a divergence.** Each divergence rule of
  the open semantics rests on two values the components disagree on. Recording that disagreement as
  a constraint gives a system whose two projections have *different solutions*, so they are not
  equivalent, and by `prop:rel_sat_equiv`(1) not S-equivalent either: the rule (div-Σ) applies.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-- Reading a double equality in one component. -/
theorem eqv_proj_iff {E : Rules S α} (i : ι) {τ : S.Srt} (a b : Val S α ι τ) :
    Val.Eqv E (Val.map (fun _ : Unit => i) a) (Val.map (fun _ : Unit => i) b) ↔
      Conv E (a i) (b i) :=
  ⟨fun h => h (), fun h _ => h⟩

theorem conv_comm {τ : S.Srt} {a b : Term S α τ} : Conv E a b ↔ Conv E b a :=
  ⟨fun h => h.symm, fun h => h.symm⟩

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

/-- **The value a solution gives a `ded` variable is deducible from the frame**: it is what the
recipe computes out of the messages published before it. -/
theorem Sol.deducible_fo {E : Rules S α} : ∀ {Γ : CSystem S α ι}, SysWF Γ → Sol E Γ θ →
    ∀ {τ : S.Srt} {x : α τ}, (⟨τ, x⟩ : Sigma α) ∈ csDed Γ →
      Deducible (frameKnows (fo θ Γ) Γ) (fo θ Γ τ x) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ _ _ _ hx; simp [csDed] at hx
  | append_singleton Γ it ih =>
    intro hwf hsol τ x hx
    obtain ⟨hwf', hb, hv⟩ := hwf.snoc_inv
    obtain ⟨hsolΓ, hit⟩ := Sol_snoc.mp hsol
    -- the new item binds nothing the frame already mentions, so the knowledge is unchanged
    have hnew : ∀ p ∈ csBound [it], p ∉ csBound Γ := by
      intro p hp
      obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hp
      rw [List.mem_singleton.mp hit'] at hbd
      exact hb p hbd
    have hfo : ∀ p ∈ csDed Γ, fo θ (Γ ++ [it]) p.1 p.2 = fo θ Γ p.1 p.2 := fun p hp =>
      fo_append_of_not_mem fun hc => hnew p hc (csDed_subset_csBound Γ hp)
    have hfk : frameKnows (fo θ (Γ ++ [it])) Γ = frameKnows (fo θ Γ) Γ :=
      frameKnows_congr hwf' hfo
    have hxΓ : (⟨τ, x⟩ : Sigma α) ∈ csDed Γ → Deducible (frameKnows (fo θ (Γ ++ [it])) Γ)
        (fo θ (Γ ++ [it]) τ x) := by
      intro hxΓ
      rw [hfk, hfo ⟨τ, x⟩ hxΓ]
      exact ih hwf' hsolΓ hxΓ
    rw [csDed_append, Set.mem_union] at hx
    cases it with
    | pub w t =>
      rw [frameKnows_append_pub]
      rcases hx with hx | hx
      · exact (hxΓ hx).mono (Set.subset_insert _ _)
      · rw [csDed_pub] at hx
        exact absurd hx (Set.notMem_empty _)
    | ded x' =>
      rw [frameKnows_append_ded]
      rcases hx with hx | hx
      · exact hxΓ hx
      · rw [csDed_ded, Set.mem_singleton_iff] at hx
        obtain ⟨rfl, hx'⟩ := Sigma.ext_iff.mp hx
        obtain rfl := eq_of_heq hx'
        rw [hfk, fo_append_ded, updSubst_self]
        exact (deducible_frameKnows_iff hwf').mpr ⟨θ τ x, hit, rfl⟩
    | eq u v =>
      rw [frameKnows_append_eq]
      rcases hx with hx | hx
      · exact hxΓ hx
      · rw [csDed_eq] at hx
        exact absurd hx (Set.notMem_empty _)
    | neq u v =>
      rw [frameKnows_append_neq]
      rcases hx with hx | hx
      · exact hxΓ hx
      · rw [csDed_neq] at hx
        exact absurd hx (Set.notMem_empty _)

/-- **An equality constraint of a well-formed system holds of its first-order solution**, read
in the whole system rather than in the prefix before it. -/
theorem Sol.eqv_of_mem {E : Rules S α} : ∀ {Γ : CSystem S α ι}, SysWF Γ → Sol E Γ θ →
    ∀ {τ : S.Srt} {u v : Val S α ι τ}, Item.eq u v ∈ Γ →
      Val.Eqv E (Val.isubst (fo θ Γ) u) (Val.isubst (fo θ Γ) v) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro _ _ _ _ _ hmem; simp at hmem
  | append_singleton Γ it ih =>
    intro hwf hsol τ u v hmem
    obtain ⟨hwf', hb, hv⟩ := hwf.snoc_inv
    obtain ⟨hsolΓ, hit⟩ := Sol_snoc.mp hsol
    have hnew : ∀ p ∈ csBound [it], p ∉ csBound Γ := by
      intro p hp
      obtain ⟨it', hit', hbd⟩ := List.mem_map.mp hp
      rw [List.mem_singleton.mp hit'] at hbd
      exact hb p hbd
    have hkeep : ∀ {τ' : S.Srt} {t : Val S α ι τ'}, Val.vars t ⊆ csDed Γ →
        Val.isubst (fo θ (Γ ++ [it])) t = Val.isubst (fo θ Γ) t := fun ht =>
      isubst_append_of_not_mem fun p hp hpb => hnew p hpb (csDed_subset_csBound Γ (ht hp))
    rcases List.mem_append.mp hmem with h | h
    · have hvars : Item.varSet (Item.eq u v) ⊆ csDed Γ := hwf'.varSet_subset _ h
      rw [Item.varSet] at hvars
      rw [hkeep (Set.subset_union_left.trans hvars),
        hkeep (Set.subset_union_right.trans hvars)]
      exact ih hwf' hsolΓ h
    · obtain rfl : Item.eq u v = it := List.mem_singleton.mp h
      rw [fo_append_eq]
      exact hit

end Frame

/-! ## A constraint the two projections disagree on -/

/-- A value the two components disagree on gives two conditions that are not equivalent. -/
theorem not_iff_of_div {τ : S.Srt} {a b : Val S α Bool τ} (h : Val.Div E a b) :
    ¬ (Conv E (a true) (b true) ↔ Conv E (a false) (b false)) := by
  obtain ⟨hne, hnn⟩ := h
  rcases Classical.not_forall.mp hne with ⟨i, hi⟩
  rcases Classical.not_forall.mp hnn with ⟨j, hj⟩
  rw [not_not] at hj
  rcases Bool.eq_false_or_eq_true i with rfl | rfl <;>
    rcases Bool.eq_false_or_eq_true j with rfl | rfl <;> simp_all


section Div

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- Reading an equality constraint in one component. -/
theorem itemOk_eq_proj (i : ι) (Γ : CSystem S α ι) {τ : S.Srt} (u v : Val S α ι τ) :
    ItemOk E θ (csProj i Γ) (Item.eq (Val.map (fun _ : Unit => i) u)
        (Val.map (fun _ : Unit => i) v)) ↔
      Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
  simp only [ItemOk, ← fo_map, isubst_proj, Val.Eqv]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- Reading an equality constraint in one component, through a system with the same
first-order solution. -/
theorem itemOk_eq_proj' (i : ι) {Γ Δ : CSystem S α ι} {τ : S.Srt} (u v : Val S α ι τ)
    (hfo : fo θ (csProj i Δ) = fo θ (csProj i Γ)) :
    ItemOk E θ (csProj i Δ) (Item.eq (Val.map (fun _ : Unit => i) u)
        (Val.map (fun _ : Unit => i) v)) ↔
      Conv E (Val.isubst (fo θ Γ) u i) (Val.isubst (fo θ Γ) v i) := by
  rw [ItemOk, hfo, ← itemOk_eq_proj i Γ u v, ItemOk]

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

/-- Incoherence is divergence: by `prop:rel_sat_equiv`(1) two systems that are not equivalent are
not S-equivalent either, so the rule (div-Σ) applies. -/
theorem symbDiverges_of_not_cEquiv [Nonempty S.Srt] [∀ τ : S.Srt, Infinite (α τ)]
    (hinf : FreeConstsInfinite E) {J : SymbConfig S α Bool}
    (h : ¬ CEquiv E (csFst J.sys) (csSnd J.sys)) : SymbDiverges E J :=
  fun hSe => h (hSe.cEquiv hinf)

/-- Two projections whose solutions differ are not equivalent. -/
theorem not_cEquiv_of_iff {Γ : CSystem S α Bool} {p : Bool → Prop}
    (hsol : ∀ i, Sol E (csProj i Γ) θ ↔ p i) (hne : ¬ (p true ↔ p false)) :
    ¬ CEquiv E (csFst Γ) (csSnd Γ) := fun hEq =>
  hne (((hsol true).symm.trans (hEq θ)).trans (hsol false))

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

/-- What a (recv) step demands: the recipe for the channel has to agree with the channel of
the waiting input. -/
theorem sol_append_recv {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ} {y : α υ}
    {z : α τ} (hy : (⟨υ, y⟩ : Sigma α) ∉ csBound Γ) (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hu : Val.vars u ⊆ csDed Γ) (hry : Recipe Γ (θ υ y)) (hrz : Recipe Γ (θ τ z))
    (hsol : Sol E Γ θ) :
    Sol E (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) θ ↔
      Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) := by
  have hpar : (⟨υ, y⟩ : Sigma α) ∉ csPars Γ := not_mem_csPars_of_not_mem_csBound hy
  have hassoc : Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u] =
      ((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++ [Item.eq (fun _ => .var z) u] := by simp
  have hassoc2 : Γ ++ [Item.ded y, Item.ded z] = (Γ ++ [Item.ded y]) ++ [Item.ded z] := by simp
  have hue : Val.isubst (fo θ (Γ ++ [Item.ded y, Item.ded z])) u = Val.isubst (fo θ Γ) u := by
    refine isubst_append_of_not_mem fun p hp hpb => ?_
    have hpd : p ∈ csDed Γ := hu hp
    have : p = ⟨υ, y⟩ ∨ p = ⟨τ, z⟩ := by simpa [csBound, Item.bound, eq_comm] using hpb
    rcases this with rfl | rfl
    · exact hy (csDed_subset_csBound Γ hpd)
    · exact hz (csDed_subset_csBound Γ hpd)
  rw [hassoc, Sol_snoc, Sol_snoc, Sol_snoc, ItemOk, ItemOk, ItemOk, Recipe_append_ded,
    isubst_var, ← hassoc2, hue, fo_ded_ded_right hpar hrz]
  exact ⟨fun h => h.2, fun h => ⟨⟨⟨hsol, hry⟩, hrz⟩, h⟩⟩

/-- What a (send) step demands. -/
theorem sol_append_send {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ}
    {t : Val S α ι υ} {z : α τ} {w : α υ} (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hu : Val.vars u ⊆ csDed Γ) (hrz : Recipe Γ (θ τ z)) (hsol : Sol E Γ θ) :
    Sol E (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t]) θ ↔
      Val.Eqv E (dsubst (fo θ Γ) (θ τ z)) (Val.isubst (fo θ Γ) u) := by
  have hassoc : Γ ++ [Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u,
      Item.pub w t] = ((Γ ++ [Item.ded z]) ++ [Item.eq (fun _ => .var z) u]) ++
        [Item.pub w t] := by simp
  have hue : Val.isubst (fo θ (Γ ++ [Item.ded z])) u = Val.isubst (fo θ Γ) u := by
    refine isubst_append_of_not_mem fun p hp hpb => ?_
    have hpd : p ∈ csDed Γ := hu hp
    have : p = (⟨τ, z⟩ : Sigma α) := by simpa [csBound, Item.bound, eq_comm] using hpb
    exact hz (this ▸ csDed_subset_csBound Γ hpd)
  rw [hassoc, Sol_snoc, Sol_snoc, Sol_snoc, ItemOk, ItemOk, ItemOk, isubst_var, hue,
    fo_append_ded, updSubst_self]
  simp only [and_true]
  exact ⟨fun h => h.2, fun h => ⟨⟨hsol, hrz⟩, h⟩⟩

/-- What a (send) step demands in one component. The published message adds nothing: a `pub`
item constrains no recipe. -/
theorem sol_proj_append_send (i : ι) {Γ : CSystem S α ι} {τ υ : S.Srt} {u : Val S α ι τ}
    {t : Val S α ι υ} {z : α τ} {w : α υ} (hz : (⟨τ, z⟩ : Sigma α) ∉ csBound Γ)
    (hu : Val.vars u ⊆ csDed Γ) (hrz : Recipe Γ (θ τ z)) (hsol : Sol E (csProj i Γ) θ) :
    Sol E (csProj i (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t])) θ ↔
      Conv E (dsubst (fo θ Γ) (θ τ z) i) (Val.isubst (fo θ Γ) u i) := by
  have hsplit : csProj i (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t]) =
      ((csProj i Γ ++ [Item.ded z]) ++
          [Item.eq (fun _ => .var z) (Val.map (fun _ : Unit => i) u)]) ++
        [Item.pub w (Val.map (fun _ : Unit => i) t)] := by
    simp [csProj, csMap, Item.map, Val.map]
  have hue : Val.isubst (fo θ (csProj i Γ ++ [Item.ded z])) (Val.map (fun _ : Unit => i) u)
      = Val.map (fun _ : Unit => i) (Val.isubst (fo θ Γ) u) := by
    rw [isubst_append_of_not_mem (Δ := [Item.ded z]) fun p hp hpb => ?_]
    · rw [← fo_map, isubst_proj]; rfl
    · have hpd : p ∈ csDed Γ := hu (Val.vars_map _ u hp)
      have : p = ⟨τ, z⟩ := by simpa [csBound, Item.bound, eq_comm] using hpb
      exact hz (this ▸ csDed_subset_csBound Γ hpd)
  rw [hsplit, Sol_snoc, Sol_snoc, Sol_snoc, ItemOk, ItemOk, ItemOk, isubst_var, hue,
    fo_append_ded, updSubst_self, Recipe_csProj, ← fo_map, dsubst_mapSubst, eqv_proj_iff]
  simp only [and_true]
  exact ⟨fun h => h.2, fun h => ⟨⟨hsol, hrz⟩, h⟩⟩

end AppendRecipe

/-! ## `lem:compl_loc_symb`(1): an open divergence is matched symbolically -/

section Complete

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

variable [DecidableEq S.Op] [Nonempty S.Srt]

/-- **`lem:compl_loc_symb`(1)**: an open divergence of `ℐ ≼ 𝒥` is matched by a symbolic one. -/
theorem symbComplete_diverges (hinf : FreeConstsInfinite E) {I : ExtConfig S α Bool}
    {J : SymbConfig S α Bool} (hwf : J.WF) (h : Inst E I J) (hdiv : OpenDiverges E I) :
    SymbDivergesStar E J := by
  obtain ⟨θ, hsol, hcfg, hknows⟩ := h
  obtain ⟨K, D⟩ := I
  obtain ⟨⟨N, Pe, Pa⟩, Γ⟩ := J
  dsimp only at hcfg hknows
  simp only [PreConfig.inst] at hcfg
  have hsolp : ∀ i : Bool, Sol E (csProj i Γ) θ := Sol_iff_forall_proj.mp hsol
  cases hdiv with
  | @static K' D' τ u v hu hv hdv =>
    rw [hknows] at hu hv
    obtain ⟨M, hM, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hu
    obtain ⟨M', hM', rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hv
    exact ⟨_, .refl, symbDiverges_of_recipe_div hsol hM hM' hdv⟩
  | @inner K' D' hd =>
    cases hd with
    | @comm N₁ Pe₁ Pa₁ τ υ u₁ v₁ x t₁ P₁ Q₁ hdv =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨-, hPe, -⟩ := hcfg
      obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨Pout, rest', rfl, hPout, -⟩ := exists_cons_of_map_eq_cons hrest
      obtain ⟨u, P₀, rfl, hu, -⟩ := Proc.exists_input_of_inst hPin
      obtain ⟨v, t, Q₀, rfl, hv, -, -⟩ := Proc.exists_output_of_inst hPout
      exact ⟨_, .single SymbTransition.comm, symbDiverges_of_not_cEquiv hinf
        (not_cEquiv_append_eq hsol (by rw [hu, hv]; exact hdv))⟩
    | @test N₁ Pe₁ Pa₁ τ u₁ v₁ P₁ Q₁ hdv =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨-, hPe, -⟩ := hcfg
      obtain ⟨Pite, rest, rfl, hPite, -⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, -, -⟩ := Proc.exists_ite_of_inst hPite
      exact ⟨_, .single SymbTransition.test_true, symbDiverges_of_not_cEquiv hinf
        (not_cEquiv_append_eq hsol (by rw [hu, hv]; exact hdv))⟩
  | @recv N₁ Pe₁ Pa₁ D₁ τ υ u₁ v x P₁ hvded hdv =>
    rw [PreConfig.mk.injEq] at hcfg
    obtain ⟨-, hPe, -⟩ := hcfg
    obtain ⟨Pin, rest, rfl, hPin, -⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, P₀, rfl, hu, -⟩ := Proc.exists_input_of_inst hPin
    rw [hknows] at hvded
    obtain ⟨M, hM, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hvded
    obtain ⟨y, hy, hyb, -⟩ :=
      exists_fresh_config (α := α) υ Γ ⟨N₁, Proc.input u x P₀ ::ₘ rest, Pa⟩ ∅
    obtain ⟨z, hz, hzb, hzy⟩ :=
      exists_fresh_config (α := α) τ Γ ⟨N₁, Proc.input u x P₀ ::ₘ rest, Pa⟩ {⟨υ, y⟩}
    obtain ⟨c, hcpub, hcar, hcsort, -, -⟩ := exists_fresh_freeConst hinf ∅ υ
    have hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc => hzy (by simp [hc])
    set θ' := updRecipe (updRecipe θ y (constTerm hcar hcsort)) z M with hθ'
    have hθz : θ' τ z = M := by rw [hθ', updRecipe_self]
    have hθy : θ' υ y = constTerm hcar hcsort := by
      rw [hθ', updRecipe_of_ne _ _ _ _ hyz, updRecipe_self]
    have hagree : ∀ (ν : S.Srt) (w : α ν), (⟨ν, w⟩ : Sigma α) ∈ csDed Γ → θ ν w = θ' ν w := by
      intro ν w hw
      have hwz : (⟨ν, w⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc =>
        hz (hc ▸ csDed_subset_csBound Γ hw)
      have hwy : (⟨ν, w⟩ : Sigma α) ≠ ⟨υ, y⟩ := fun hc =>
        hy (hc ▸ csDed_subset_csBound Γ hw)
      rw [hθ', updRecipe_of_ne _ _ _ _ hwz, updRecipe_of_ne _ _ _ _ hwy]
    have hfo : fo θ' Γ = fo θ Γ := (fo_congr hagree).symm
    have hsolp' : ∀ i : Bool, Sol E (csProj i Γ) θ' := fun i =>
      (Sol_congr (Γ := csProj i Γ) (by simpa using hagree)).mp (hsolp i)
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (by
        simp only [Proc.freeVars]; exact Or.inl hp)
    have hry : Recipe Γ (θ' υ y) := by
      rw [hθy]
      exact ⟨fun g hg => eq_of_occurs_constTerm hcar hcsort hg ▸ hcpub, by simp⟩
    have hrz : Recipe Γ (θ' τ z) := by rw [hθz]; exact hM
    refine ⟨_, .single (SymbTransition.recv hy hz hyz hyb hzb),
      symbDiverges_of_not_cEquiv hinf ?_⟩
    refine not_cEquiv_of_iff (θ := θ')
      (p := fun i => Conv E (dsubst (fo θ Γ) M i) (Val.isubst (fo θ Γ) u i)) (fun i => ?_) ?_
    · rw [sol_proj_append_recv i hy hz huvars hry hrz (hsolp' i), hfo, hθz]
    · rw [hu]
      exact fun hiff => not_iff_of_div hdv (conv_comm.trans (hiff.trans conv_comm))
  | @send N₁ Pe₁ Pa₁ D₁ τ υ u₁ v t₁ P₁ hvded hdv =>
    rw [PreConfig.mk.injEq] at hcfg
    obtain ⟨-, hPe, -⟩ := hcfg
    obtain ⟨Pout, rest, rfl, hPout, -⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, t, Q₀, rfl, hu, -, -⟩ := Proc.exists_output_of_inst hPout
    rw [hknows] at hvded
    obtain ⟨M, hM, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hvded
    obtain ⟨z, hz, hzb, -⟩ :=
      exists_fresh_config (α := α) τ Γ ⟨N, Proc.output u t Q₀ ::ₘ rest, Pa⟩ ∅
    obtain ⟨w, hw, hwb, hwz⟩ :=
      exists_fresh_config (α := α) υ Γ ⟨N, Proc.output u t Q₀ ::ₘ rest, Pa⟩ {⟨τ, z⟩}
    have hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩ := fun hc => hwz (by simp [hc])
    set θ' := updRecipe θ z M with hθ'
    have hθz : θ' τ z = M := by rw [hθ', updRecipe_self]
    have hagree : ∀ (ν : S.Srt) (x : α ν), (⟨ν, x⟩ : Sigma α) ∈ csDed Γ → θ ν x = θ' ν x := by
      intro ν x hx
      have hxz : (⟨ν, x⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc =>
        hz (hc ▸ csDed_subset_csBound Γ hx)
      rw [hθ', updRecipe_of_ne _ _ _ _ hxz]
    have hfo : fo θ' Γ = fo θ Γ := (fo_congr hagree).symm
    have hsolp' : ∀ i : Bool, Sol E (csProj i Γ) θ' := fun i =>
      (Sol_congr (Γ := csProj i Γ) (by simpa using hagree)).mp (hsolp i)
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (by
        simp only [Proc.freeVars]; exact Or.inl (Or.inl hp))
    have hrz : Recipe Γ (θ' τ z) := by rw [hθz]; exact hM
    refine ⟨_, .single (SymbTransition.send hz hw hzw hzb hwb),
      symbDiverges_of_not_cEquiv hinf ?_⟩
    refine not_cEquiv_of_iff (θ := θ')
      (p := fun i => Conv E (dsubst (fo θ Γ) M i) (Val.isubst (fo θ Γ) u i)) (fun i => ?_) ?_
    · rw [sol_proj_append_send i hz huvars hrz (hsolp' i), hfo, hθz]
    · rw [hu]
      exact fun hiff => not_iff_of_div hdv (conv_comm.trans (hiff.trans conv_comm))

end Complete

/-! ## `lem:compl_loc_symb`(2): an open transition is matched symbolically -/

section Step

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] [∀ τ : S.Srt, Infinite (α τ)]
  {E : Rules S α}


/-- **`lem:compl_loc_symb`(2)**: an open transition of `ℐ ≼ 𝒥` is matched by a symbolic transition.
-/
theorem symbComplete_step {I I' : ExtConfig S α Bool} {J : SymbConfig S α Bool}
    (hwf : J.WF) (h : Inst E I J) (hstep : OpenTransition E I I') :
    ∃ J', SymbTransition J J' ∧ Inst E I' J' := by
  obtain ⟨θ, hsol, hcfg, hknows⟩ := h
  obtain ⟨K, D⟩ := I
  obtain ⟨⟨N, Pe, Pa⟩, Γ⟩ := J
  dsimp only at hcfg hknows
  subst hknows
  have hhist : Hist (fo θ Γ) (csBoundFinset Γ) := hist_fo hwf.sys hsol
  cases hstep with
  | @step K₁ K₂ D₁ htr =>
    cases htr with
    | @nil N₁ Pe₁ Pa₁ =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨P₀, rest, rfl, hP₀, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain rfl := Proc.eq_nil_of_inst hP₀
      exact ⟨_, .nil, θ, hsol, by simp [← hrest], rfl⟩
    | @par N₁ Pe₁ Pa₁ P₁ Q₁ =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨P₀, Q₀, rfl, hP₀, hQ₀⟩ := Proc.exists_par_of_inst hR
      exact ⟨_, .par, θ, hsol, by simp [← hrest, hP₀, hQ₀], rfl⟩
    | @repl N₁ Pe₁ Pa₁ P₁ =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_repl_of_inst hR
      exact ⟨_, .repl, θ, hsol, by simp [← hrest, hP₀], rfl⟩
    | @comm N₁ Pe₁ Pa₁ τ υ u₁ v₁ x t₁ P₁ Q₁ heqv =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨Pout, rest', rfl, hPout, hrest'⟩ := exists_cons_of_map_eq_cons hrest
      obtain ⟨u, P₀, rfl, hu, hP₀⟩ := Proc.exists_input_of_inst hPin
      obtain ⟨v, t, Q₀, rfl, hv, ht, hQ₀⟩ := Proc.exists_output_of_inst hPout
      have hx : (⟨υ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
        simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
          (Set.mem_insert _ _))
      refine ⟨_, .comm, θ, ?_, ?_, by simp⟩
      · rw [Sol_snoc]
        exact ⟨hsol, by rw [ItemOk, hu, hv]; exact heqv⟩
      · simp only [fo_append_eq, PreConfig.inst_mk, Multiset.map_cons, ← hrest', ← hP₀, ← hQ₀,
          ← ht, Proc.inst_substVar hhist hx]
    | @test_true N₁ Pe₁ Pa₁ τ u₁ v₁ P₁ Q₁ heqv =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, hP₀, hQ₀⟩ := Proc.exists_ite_of_inst hR
      refine ⟨_, .test_true, θ, ?_, by simp [← hrest, hP₀], by simp⟩
      rw [Sol_snoc]
      exact ⟨hsol, by rw [ItemOk, hu, hv]; exact heqv⟩
    | @test_false N₁ Pe₁ Pa₁ τ u₁ v₁ P₁ Q₁ hneqv =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨u, v, P₀, Q₀, rfl, hu, hv, hP₀, hQ₀⟩ := Proc.exists_ite_of_inst hR
      refine ⟨_, .test_false, θ, ?_, by simp [← hrest, hQ₀], by simp⟩
      rw [Sol_snoc]
      exact ⟨hsol, by rw [ItemOk, hu, hv]; exact hneqv⟩
    | @new N₁ Pe₁ Pa₁ τ x P₁ n hn hτ hfresh =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_new_of_inst hR
      have hx : (⟨τ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
        simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
          (Set.mem_insert _ _))
      refine ⟨_, .new hn hτ hfresh, θ, hsol, ?_, rfl⟩
      simp only [PreConfig.inst_mk, Multiset.map_cons, ← hrest, ← hP₀,
        Proc.inst_substVar hhist hx, nameTerm, Val.isubst_const]
    | @wait N₁ Pe₁ Pa₁ P₁ =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, rfl⟩ := hcfg
      obtain ⟨R, rest, rfl, hR, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
      obtain ⟨P₀, rfl, hP₀⟩ := Proc.exists_wait_of_inst hR
      exact ⟨_, .wait, θ, hsol, by simp [← hrest, hP₀], rfl⟩
    | @next N₁ Pe₁ Pa₁ hPa =>
      rw [PreConfig.mk.injEq] at hcfg
      obtain ⟨rfl, hPe, hPa'⟩ := hcfg
      simp only [PreConfig.inst] at hPa'
      refine ⟨_, .next (fun hc => hPa (by rw [hPa', hc, Multiset.map_zero])), θ, hsol, ?_, rfl⟩
      simp [PreConfig.inst, hPa']
  | @recv N₁ Pe₁ Pa₁ D₁ τ υ u₁ v x t P₁ ht hv huv =>
    rw [PreConfig.mk.injEq] at hcfg
    obtain ⟨rfl, hPe, rfl⟩ := hcfg
    obtain ⟨Pin, rest, rfl, hPin, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, P₀, rfl, hu, hP₀⟩ := Proc.exists_input_of_inst hPin
    obtain ⟨Mt, hMt, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp ht
    obtain ⟨Mv, hMv, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hv
    obtain ⟨y, hy, hyb, -⟩ :=
      exists_fresh_config (α := α) υ Γ ⟨N₁, Proc.input u x P₀ ::ₘ rest, Pa⟩ ∅
    obtain ⟨z, hz, hzb, hzy⟩ :=
      exists_fresh_config (α := α) τ Γ ⟨N₁, Proc.input u x P₀ ::ₘ rest, Pa⟩ {⟨υ, y⟩}
    have hyz : (⟨υ, y⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc => hzy (by simp [hc])
    have hx : (⟨υ, x⟩ : Sigma α) ∉ csBoundFinset Γ := by
      simpa using hwf.bound _ (PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
        (Set.mem_insert _ _))
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl hp)
    set θ' := updRecipe (updRecipe θ y Mt) z Mv with hθ'
    have hθz : θ' τ z = Mv := by rw [hθ', updRecipe_self]
    have hθy : θ' υ y = Mt := by
      rw [hθ', updRecipe_of_ne _ _ _ _ hyz, updRecipe_self]
    have hagree : ∀ (ν : S.Srt) (w : α ν), (⟨ν, w⟩ : Sigma α) ∈ csDed Γ → θ ν w = θ' ν w := by
      intro ν w hw
      have hwz : (⟨ν, w⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc => hz (hc ▸ csDed_subset_csBound Γ hw)
      have hwy : (⟨ν, w⟩ : Sigma α) ≠ ⟨υ, y⟩ := fun hc => hy (hc ▸ csDed_subset_csBound Γ hw)
      rw [hθ', updRecipe_of_ne _ _ _ _ hwz, updRecipe_of_ne _ _ _ _ hwy]
    have hfoΓ : fo θ' Γ = fo θ Γ := (fo_congr hagree).symm
    have hsolΓ' : Sol E Γ θ' := (Sol_congr hagree).mp hsol
    have hwfS : SysWF (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) :=
      sysWF_append_recv hwf.sys hy hz hyz huvars
    have hsolS : Sol E (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) θ' := by
      rw [sol_append_recv hy hz huvars (by rw [hθy]; exact hMt)
        (by rw [hθz]; exact hMv) hsolΓ', hfoΓ, hθz, hu]
      exact fun i => (huv i).symm
    have hbound : csBound (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) =
        csBound Γ ∪ csBound [Item.ded y, Item.ded z,
          Item.eq (fun _ => (Term.var z : Term S α τ)) u] := csBound_append _ _
    have hlam : ∀ (ν : S.Srt) (w : α ν), (⟨ν, w⟩ : Sigma α) ≠ ⟨υ, y⟩ →
        (⟨ν, w⟩ : Sigma α) ≠ ⟨τ, z⟩ →
        fo θ' (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) ν w =
          fo θ Γ ν w := by
      intro ν w h1 h2
      rw [fo_append_of_not_mem (θ := θ') (Γ := Γ) (not_mem_csBound_recv h1 h2), hfoΓ]
    have hlamy : fo θ' (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) υ y =
        dsubst (fo θ Γ) Mt := by
      have h1 : Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u]
          = (Γ ++ [Item.ded y, Item.ded z]) ++
            [Item.eq (fun _ => (Term.var z : Term S α τ)) u] := by simp
      rw [h1, fo_append_eq, fo_ded_ded_left hyz, hθy, hfoΓ]
    refine ⟨_, SymbTransition.recv hy hz hyz hyb hzb, θ', hsolS, ?_, ?_⟩
    · have hinstP : ∀ Q : Proc S α Bool, Q ∈ Proc.input u x P₀ ::ₘ rest →
          Q.inst (fo θ' (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u])) =
            Q.inst (fo θ Γ) := by
        intro Q hQ
        refine Proc.inst_congr fun p hp => hlam p.1 p.2 (fun hc => ?_) (fun hc => ?_)
        · rcases hp with hp | hp
          · exact hy (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
          · exact hyb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
        · rcases hp with hp | hp
          · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
          · exact hzb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
      have hxS : (⟨υ, x⟩ : Sigma α) ∉
          csBoundFinset (Γ ++ [Item.ded y, Item.ded z, Item.eq (fun _ => .var z) u]) := by
        simp only [mem_csBoundFinset, hbound, Set.mem_union, not_or]
        refine ⟨by simpa using hx, ?_⟩
        have hxb : (⟨υ, x⟩ : Sigma α) ∈
            PreConfig.boundVars ⟨N₁, Proc.input u x P₀ ::ₘ rest, Pa⟩ :=
          PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _) (Set.mem_insert _ _)
        exact not_mem_csBound_recv (fun hc => hyb (hc ▸ hxb)) (fun hc => hzb (hc ▸ hxb))
      have hPin : (Proc.input u x P₀).inst (fo θ Γ) = Proc.input u₁ x P₁ := by
        rw [Proc.inst_input, hu, hP₀]
      have hP₀' : P₀.inst (fo θ' (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => .var z) u])) = P₁ := by
        rw [Proc.inst_congr (ρ' := fo θ Γ) (fun p hp => hlam p.1 p.2 (fun hc => ?_)
          (fun hc => ?_)), hP₀]
        · rcases hp with hp | hp
          · refine hy (csDed_subset_csBound Γ (hc ▸ hwf.running _
              (Multiset.mem_cons_self _ _) ?_))
            by_cases hpx : p = (⟨υ, x⟩ : Sigma α)
            · exact absurd (hc ▸ hpx ▸ (PreConfig.mem_boundVars_running
                (Multiset.mem_cons_self _ _) (Set.mem_insert _ _))) hyb
            · exact Or.inr ⟨hp, hpx⟩
          · exact hyb (hc ▸ PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
              (Set.mem_insert_of_mem _ hp))
        · rcases hp with hp | hp
          · refine hz (csDed_subset_csBound Γ (hc ▸ hwf.running _
              (Multiset.mem_cons_self _ _) ?_))
            by_cases hpx : p = (⟨υ, x⟩ : Sigma α)
            · exact absurd (hc ▸ hpx ▸ (PreConfig.mem_boundVars_running
                (Multiset.mem_cons_self _ _) (Set.mem_insert _ _))) hzb
            · exact Or.inr ⟨hp, hpx⟩
          · exact hzb (hc ▸ PreConfig.mem_boundVars_running (Multiset.mem_cons_self _ _)
              (Set.mem_insert_of_mem _ hp))
      have hrestEq : Multiset.map (Proc.inst (fo θ' (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => .var z) u]))) rest = Multiset.map (Proc.inst (fo θ Γ)) rest :=
        Multiset.map_congr rfl fun Q hQ => hinstP Q (Multiset.mem_cons_of_mem hQ)
      have hPaEq : Multiset.map (Proc.inst (fo θ' (Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => .var z) u]))) Pa = Multiset.map (Proc.inst (fo θ Γ)) Pa :=
        Multiset.map_congr rfl fun Q hQ => Proc.inst_congr fun p hp =>
          hlam p.1 p.2
            (fun hc => by
              rcases hp with hp | hp
              · exact hy (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
              · exact hyb (hc ▸ Or.inr (Set.mem_biUnion hQ hp)))
            (fun hc => by
              rcases hp with hp | hp
              · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
              · exact hzb (hc ▸ Or.inr (Set.mem_biUnion hQ hp)))
      simp only [PreConfig.inst_mk, Multiset.map_cons, hrestEq, hPaEq, ← hrest,
        Proc.inst_substVar (hist_fo hwfS hsolS) hxS, hP₀', isubst_var, hlamy]
    · have hassoc : Γ ++ [Item.ded y, Item.ded z,
          Item.eq (fun _ => (Term.var z : Term S α τ)) u] =
            ((Γ ++ [Item.ded y]) ++ [Item.ded z]) ++
              [Item.eq (fun _ => (Term.var z : Term S α τ)) u] := by simp
      rw [hassoc, frameKnows_append_eq, frameKnows_append_ded, frameKnows_append_ded, ← hassoc]
      exact frameKnows_congr hwf.sys fun p hp => (hlam p.1 p.2
        (fun hc => hy (hc ▸ csDed_subset_csBound Γ hp))
        (fun hc => hz (hc ▸ csDed_subset_csBound Γ hp))).symm
  | @send N₁ Pe₁ Pa₁ D₁ τ υ u₁ v t P₁ hv huv =>
    rw [PreConfig.mk.injEq] at hcfg
    obtain ⟨rfl, hPe, rfl⟩ := hcfg
    obtain ⟨Pout, rest, rfl, hPout, hrest⟩ := exists_cons_of_map_eq_cons hPe.symm
    obtain ⟨u, t₀, Q₀, rfl, hu, ht₀, hQ₀⟩ := Proc.exists_output_of_inst hPout
    obtain ⟨Mv, hMv, rfl⟩ := (deducible_frameKnows_iff hwf.sys).mp hv
    obtain ⟨z, hz, hzb, -⟩ :=
      exists_fresh_config (α := α) τ Γ ⟨N₁, Proc.output u t₀ Q₀ ::ₘ rest, Pa⟩ ∅
    obtain ⟨w, hw, hwb, hwz⟩ :=
      exists_fresh_config (α := α) υ Γ ⟨N₁, Proc.output u t₀ Q₀ ::ₘ rest, Pa⟩ {⟨τ, z⟩}
    have hzw : (⟨τ, z⟩ : Sigma α) ≠ ⟨υ, w⟩ := fun hc => hwz (by simp [hc])
    have huvars : Val.vars u ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl (Or.inl hp))
    have htvars : Val.vars t₀ ⊆ csDed Γ := fun p hp =>
      hwf.running _ (Multiset.mem_cons_self _ _) (Or.inl (Or.inr hp))
    set θ' := updRecipe θ z Mv with hθ'
    have hθz : θ' τ z = Mv := by rw [hθ', updRecipe_self]
    have hagree : ∀ (ν : S.Srt) (x : α ν), (⟨ν, x⟩ : Sigma α) ∈ csDed Γ → θ ν x = θ' ν x := by
      intro ν x hx
      have hxz : (⟨ν, x⟩ : Sigma α) ≠ ⟨τ, z⟩ := fun hc => hz (hc ▸ csDed_subset_csBound Γ hx)
      rw [hθ', updRecipe_of_ne _ _ _ _ hxz]
    have hfoΓ : fo θ' Γ = fo θ Γ := (fo_congr hagree).symm
    have hsolΓ' : Sol E Γ θ' := (Sol_congr hagree).mp hsol
    have hwfS : SysWF (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t₀]) :=
      sysWF_append_send hwf.sys hz hw hzw huvars htvars
    have hsolS : Sol E (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t₀]) θ' := by
      rw [sol_append_send hz huvars (by rw [hθz]; exact hMv) hsolΓ', hfoΓ, hθz, hu]
      exact fun i => (huv i).symm
    have hlam : ∀ (ν : S.Srt) (x : α ν), (⟨ν, x⟩ : Sigma α) ≠ ⟨τ, z⟩ →
        (⟨ν, x⟩ : Sigma α) ≠ ⟨υ, w⟩ →
        fo θ' (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t₀]) ν x =
          fo θ Γ ν x := by
      intro ν x h1 h2
      rw [fo_append_of_not_mem (θ := θ') (Γ := Γ) (not_mem_csBound_send h1 h2), hfoΓ]
    have hinstP : ∀ Q : Proc S α Bool, Q ∈ Proc.output u t₀ Q₀ ::ₘ rest →
        Q.inst (fo θ' (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u, Item.pub w t₀])) =
          Q.inst (fo θ Γ) := by
      intro Q hQ
      refine Proc.inst_congr fun p hp => hlam p.1 p.2 (fun hc => ?_) (fun hc => ?_)
      · rcases hp with hp | hp
        · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
        · exact hzb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
      · rcases hp with hp | hp
        · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.running Q hQ hp))
        · exact hwb (hc ▸ PreConfig.mem_boundVars_running hQ hp)
    have hPaEq : Multiset.map (Proc.inst (fo θ' (Γ ++ [Item.ded z,
        Item.eq (fun _ => .var z) u, Item.pub w t₀]))) Pa =
          Multiset.map (Proc.inst (fo θ Γ)) Pa :=
      Multiset.map_congr rfl fun Q hQ => Proc.inst_congr fun p hp =>
        hlam p.1 p.2
          (fun hc => by
            rcases hp with hp | hp
            · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
            · exact hzb (hc ▸ Or.inr (Set.mem_biUnion hQ hp)))
          (fun hc => by
            rcases hp with hp | hp
            · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.waiting Q hQ hp))
            · exact hwb (hc ▸ Or.inr (Set.mem_biUnion hQ hp)))
    have htEq : Val.isubst (fo θ' (Γ ++ [Item.ded z, Item.eq (fun _ => .var z) u,
        Item.pub w t₀])) t₀ = Val.isubst (fo θ Γ) t₀ :=
      Val.isubst_congr fun p hp => hlam p.1 p.2
        (fun hc => hz (hc ▸ csDed_subset_csBound Γ (htvars hp)))
        (fun hc => hw (hc ▸ csDed_subset_csBound Γ (htvars hp)))
    refine ⟨_, SymbTransition.send hz hw hzw hzb hwb, θ', hsolS, ?_, ?_⟩
    · simp only [PreConfig.inst_mk, Multiset.map_cons, hPaEq, ← hrest, ← hQ₀,
        Multiset.map_congr rfl fun Q hQ => hinstP Q (Multiset.mem_cons_of_mem hQ)]
      refine congrArg (fun R => PreConfig.mk N₁ (R ::ₘ Multiset.map (Proc.inst (fo θ Γ)) rest)
        (Multiset.map (Proc.inst (fo θ Γ)) Pa)) ?_
      refine Proc.inst_congr (P := Q₀) fun p hp => (hlam p.1 p.2 (fun hc => ?_)
        (fun hc => ?_)).symm
      · rcases hp with hp | hp
        · exact hz (csDed_subset_csBound Γ (hc ▸ hwf.running _
            (Multiset.mem_cons_self _ _) (Or.inr hp)))
        · exact hzb (hc ▸ PreConfig.mem_boundVars_running (P := Proc.output u t₀ Q₀)
            (Multiset.mem_cons_self _ _) hp)
      · rcases hp with hp | hp
        · exact hw (csDed_subset_csBound Γ (hc ▸ hwf.running _
            (Multiset.mem_cons_self _ _) (Or.inr hp)))
        · exact hwb (hc ▸ PreConfig.mem_boundVars_running (P := Proc.output u t₀ Q₀)
            (Multiset.mem_cons_self _ _) hp)
    · have hassoc : Γ ++ [Item.ded z, Item.eq (fun _ => (Term.var z : Term S α τ)) u,
          Item.pub w t₀] = ((Γ ++ [Item.ded z]) ++
            [Item.eq (fun _ => (Term.var z : Term S α τ)) u]) ++ [Item.pub w t₀] := by simp
      dsimp only
      rw [hassoc, frameKnows_append_pub, frameKnows_append_eq, frameKnows_append_ded,
        ← hassoc, htEq, ht₀]
      exact congrArg _ (frameKnows_congr hwf.sys fun p hp => (hlam p.1 p.2
        (fun hc => hz (hc ▸ csDed_subset_csBound Γ hp))
        (fun hc => hw (hc ▸ csDed_subset_csBound Γ hp))).symm)

end Step

end Specification
