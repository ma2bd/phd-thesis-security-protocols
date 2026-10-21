import Specification.OpenShape
import Specification.Positive

/-!
# `th:dec_access`: the systems a reachability problem produces

`th:dec_access` specialises the decision procedure of `th:dec_sem_symb` to the reachability problems
of `lem:att_dict`: a simple configuration `𝒦` whose only occurrence of the free private constant
`bad` is a subprocess `out(bad)` is safe exactly when `𝒦{bad ↦ diff[c₀,c₁]}` has no divergence. Its
proof rests on a characterisation of the divergent symbolic configurations reachable from `𝒥(𝒦{bad ↦
diff[c₀,c₁]})`: by inspection of `tab:sem_symb`, in such a configuration the only double value is
`diff[c₀,c₁]`, which can only sit in a publication `w ▷ diff[c₀,c₁]` of the frame or in an equation
`u =ᴱ? diff[c₀,c₁]` of the constraints — `AccShape` below.

This file proves the characterisation for a system of that shape: the two projections fail to
be S-equivalent exactly when one of them is satisfiable and `diff[c₀,c₁]` does occur.

**The thesis asks for `diff[c₀,c₁]` in the frame only, and that is too strong.** In the
encoding of `lem:att_dict` the constant `bad` is an output *channel*, so by the rules (send) and
(comm) it never reaches the frame — it only ever appears in the equation the channel must satisfy.
With the thesis' condition no configuration of the encoding would ever diverge. The smallest
instance is the system `[X ▷? z, z =ᴱ? diff[c₀,c₁], w ▷ t]` that `out(bad)` produces: its first
projection is solved by the recipe `c₀` for `z`, its second projection asks that same recipe to be
`c₁`, so the two projections do not even have the same solutions, while the frame is simple. The
characterisation below therefore reads *in the frame or in an equation*.

The thesis also remarks that `fst(Σ)` is satisfiable exactly when `snd(Σ) = fst(Σ){c₀ ↦ c₁}`
is, which would let one state the criterion for `fst(Σ)` alone. That is a statement about
renaming two free public constants of the signature, which this file does not formalise; the
criterion below asks instead that *one of* the two projections be satisfiable.
-/

namespace Specification

open Preliminaires

variable {S : Signature} {α : S.Srt → Type} {ι ι' : Type}

/-! ## Simple values and simple first-order solutions -/

/-- A double value is *simple* when its two components agree: it is `diff[u,u]`. -/
def Val.IsSimple {τ : S.Srt} (u : Val S α Bool τ) : Prop := u true = u false

theorem Val.isSimple_const {τ : S.Srt} (t : Term S α τ) :
    Val.IsSimple (fun _ => t : Val S α Bool τ) := rfl

/-- A simple value is the one it becomes when its components are exchanged. -/
theorem Val.IsSimple.map_not {τ : S.Srt} {u : Val S α Bool τ} (h : u.IsSimple) :
    Val.map Bool.not u = u := by
  funext i
  cases i
  · exact h
  · exact h.symm

/-- A first-order solution all of whose values are simple. -/
def SimpleVals (ρ : ∀ τ : S.Srt, α τ → Val S α Bool τ) : Prop :=
  ∀ (τ : S.Srt) (x : α τ), (ρ τ x).IsSimple

theorem simpleVals_iff {ρ : ∀ τ : S.Srt, α τ → Val S α Bool τ} :
    SimpleVals ρ ↔ mapSubst Bool.not ρ = ρ := by
  constructor
  · intro h
    funext τ x
    exact (h τ x).map_not
  · intro h τ x
    exact congrFun (congrFun (congrFun h τ) x) false

/-- Instantiating a simple value by a simple solution leaves it simple. -/
theorem isubst_isSimple {ρ : ∀ τ : S.Srt, α τ → Val S α Bool τ} (hρ : SimpleVals ρ)
    {τ : S.Srt} {u : Val S α Bool τ} (hu : u.IsSimple) : (Val.isubst ρ u).IsSimple := by
  have hu' : u true = u false := hu
  have h : (fun (υ : S.Srt) (y : α υ) => ρ υ y true) = fun υ y => ρ υ y false :=
    funext fun υ => funext fun y => hρ υ y
  simp only [Val.IsSimple, Val.isubst, hu', h]

section Fo

variable [DecidableEq (Sigma α)]

/-- Exchanging the two components of a system leaves its first-order solution alone, as soon as
the frame publishes simple values: the components run the recipes through the same frame. -/
theorem fo_csMap_not {θ : Subst S α α} {Γ : CSystem S α Bool}
    (h : ∀ (τ : S.Srt) (w : α τ) (t : Val S α Bool τ), Item.pub w t ∈ Γ → t.IsSimple) :
    fo θ (csMap Bool.not Γ) = fo θ Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    have hΓ : ∀ (τ : S.Srt) (w : α τ) (t : Val S α Bool τ), Item.pub w t ∈ Γ → t.IsSimple :=
      fun τ w t hm => h τ w t (List.mem_append_left _ hm)
    cases it with
    | pub w t =>
      simp only [csMap_append, csMap_singleton, Item.map, fo_append_pub, ih hΓ,
        (h _ w t (by simp)).map_not]
    | ded x => simp only [csMap_append, csMap_singleton, Item.map, fo_append_ded, ih hΓ]
    | eq u v => simp only [csMap_append, csMap_singleton, Item.map, fo_append_eq, ih hΓ]
    | neq u v => simp only [csMap_append, csMap_singleton, Item.map, fo_append_neq, ih hΓ]

/-- The first-order solution of a system with a simple frame is simple. -/
theorem simpleVals_fo {θ : Subst S α α} {Γ : CSystem S α Bool}
    (h : ∀ (τ : S.Srt) (w : α τ) (t : Val S α Bool τ), Item.pub w t ∈ Γ → t.IsSimple) :
    SimpleVals (fo θ Γ) := by
  rw [simpleVals_iff, fo_map]
  exact fo_csMap_not h

end Fo

/-! ## Two general facts about systems -/

section Map

variable [DecidableEq (Sigma α)]

theorem Val.vars_map_subset (f : ι' → ι) {τ : S.Srt} (u : Val S α ι τ) :
    Val.vars (Val.map f u) ⊆ Val.vars u := by
  intro p hp
  rw [Val.vars, Set.mem_iUnion] at hp
  obtain ⟨i, hi⟩ := hp
  exact Set.mem_iUnion.mpr ⟨f i, hi⟩

theorem Item.varSet_map_subset (f : ι' → ι) (it : Item S α ι) :
    Item.varSet (Item.map f it) ⊆ Item.varSet it := by
  cases it with
  | pub w t => exact Val.vars_map_subset f t
  | ded x => exact Set.Subset.rfl
  | eq u v => exact Set.union_subset_union (Val.vars_map_subset f u) (Val.vars_map_subset f v)
  | neq u v => exact Set.union_subset_union (Val.vars_map_subset f u) (Val.vars_map_subset f v)

/-- Reindexing a system preserves the regularity conditions. -/
theorem SysWF.csMap (f : ι' → ι) {Γ : CSystem S α ι} (h : SysWF Γ) : SysWF (csMap f Γ) := by
  induction Γ using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton Γ it ih =>
    obtain ⟨hwf, hb, hv⟩ := h.snoc_inv
    rw [csMap_append, csMap_singleton]
    refine .snoc (ih hwf) (fun p hp => ?_) ?_
    · rw [Item.bound_map] at hp
      rw [csBound_csMap]
      exact hb p hp
    · rw [csDed_csMap]
      exact (Item.varSet_map_subset f it).trans hv

end Map

section General

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {θ : Subst S α α}

/-- A solution of a system solves each of its prefixes. -/
theorem Sol_of_append {Γ Δ : CSystem S α ι} (h : Sol E (Γ ++ Δ) θ) : Sol E Γ θ := by
  induction Δ using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton Δ it ih =>
    rw [← List.append_assoc] at h
    exact ih (Sol_snoc.mp h).1

end General

/-! ## The shape of a reachability system

`diffVal t₀ t₁` is the `diff[c₀,c₁]` of §3.1.4, defined in `Specification/OpenShape.lean`. -/

section Shape

variable {τ₀ : S.Srt}

/-- The shape of the constraint system of a symbolic configuration reachable from
`𝒥(𝒦{bad ↦ diff[c₀,c₁]})`: every item is *simple* — its two projections agree — unless it
publishes `diff[c₀,c₁]` or asks a simple value to be `diff[c₀,c₁]`. -/
def AccShape (t₀ t₁ : Term S α τ₀) (Γ : CSystem S α Bool) : Prop :=
  ∀ it ∈ Γ, Item.map (fun _ : Unit => true) it = Item.map (fun _ : Unit => false) it ∨
    (∃ w : α τ₀, it = Item.pub w (diffVal t₀ t₁)) ∨
    (∃ u : Val S α Bool τ₀, u.IsSimple ∧ it = Item.eq u (diffVal t₀ t₁))

/-- Without `diff[c₀,c₁]`, a system of that shape has equal projections. -/
theorem csFst_eq_csSnd_of_accShape {t₀ t₁ : Term S α τ₀} {Γ : CSystem S α Bool}
    (hshape : AccShape t₀ t₁ Γ) (hpub : ∀ w : α τ₀, Item.pub w (diffVal t₀ t₁) ∉ Γ)
    (heq : ∀ u : Val S α Bool τ₀, u.IsSimple → Item.eq u (diffVal t₀ t₁) ∉ Γ) :
    csFst Γ = csSnd Γ := by
  simp only [csFst, csSnd, csMap]
  refine List.map_congr_left fun it hit => ?_
  rcases hshape it hit with h | ⟨w, rfl⟩ | ⟨u, hu, rfl⟩
  · exact h
  · exact absurd hit (hpub w)
  · exact absurd hit (heq u hu)

/-- A publication of a system of that shape which is not one of `diff[c₀,c₁]` is simple. -/
theorem isSimple_of_accShape {t₀ t₁ : Term S α τ₀} {Γ : CSystem S α Bool}
    (hshape : AccShape t₀ t₁ Γ) (hpub : ∀ w : α τ₀, Item.pub w (diffVal t₀ t₁) ∉ Γ)
    {τ : S.Srt} {w : α τ} {t : Val S α Bool τ} (hmem : Item.pub w t ∈ Γ) : t.IsSimple := by
  rcases hshape _ hmem with h | ⟨w', hw'⟩ | ⟨u, -, hu⟩
  · simp only [Item.map, Item.pub.injEq, heq_eq_eq, true_and] at h
    exact congrFun h ()
  · exact absurd (hw' ▸ hmem) (hpub w')
  · simp at hu

end Shape

/-! ## The two ways the projections can be told apart -/

section Diverge

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α} {τ₀ : S.Srt}

/-- **The test that tells the two projections apart when the frame publishes `diff[c₀,c₁]`**:
the recipes `w` and `c₀` have the same value in the first component and not in the second. -/
theorem not_sEquiv_of_pub_diffVal [∀ τ : S.Srt, Infinite (α τ)] {t₀ t₁ : Term S α τ₀}
    (hne : ¬ Conv E t₀ t₁) (hp₀ : PubTerm t₀) (hcl₀ : t₀.varFinset = ∅) (hp₁ : PubTerm t₁)
    (hcl₁ : t₁.varFinset = ∅) {Γ : CSystem S α Bool} (hwf : SysWF Γ) {w : α τ₀}
    (hmem : Item.pub w (diffVal t₀ t₁) ∈ Γ)
    (hsat : Satisfiable E (csFst Γ) ∨ Satisfiable E (csSnd Γ)) :
    ¬ SEquiv E (csFst Γ) (csSnd Γ) := by
  intro hS
  have key := sEquivAt_iff.mp (hS τ₀)
  have hpar : (⟨τ₀, w⟩ : Sigma α) ∈ csPars Γ := List.mem_map.mpr ⟨_, hmem, rfl⟩
  have hrec : ∀ i : Bool, Recipe (csProj i Γ) (Term.var w : Term S α τ₀) := fun i =>
    ⟨pubTerm_var w, by
      simp only [csPars_csMap, Term.varFinset_var, Finset.coe_singleton,
        Set.singleton_subset_iff]
      exact hpar⟩
  have hclosed : ∀ (ρ : ∀ τ : S.Srt, α τ → Val S α Unit τ) {υ : S.Srt} (M : Term S α υ),
      M.varFinset = ∅ → dsubst ρ M = fun _ => M := fun ρ _ M hM =>
    funext fun _ => subst_eq_self_of_varFinset_empty hM _
  have hfoF : ∀ θ : Subst S α α, fo θ (csFst Γ) τ₀ w = fun _ => t₀ := by
    intro θ
    have hm : Item.pub w (fun _ : Unit => t₀) ∈ csFst Γ := List.mem_map_of_mem hmem
    rw [SysWF.fo_pub (hwf.csMap _) hm, Val.isubst_closed (fun _ => hcl₀)]
  have hfoS : ∀ θ : Subst S α α, fo θ (csSnd Γ) τ₀ w = fun _ => t₁ := by
    intro θ
    have hm : Item.pub w (fun _ : Unit => t₁) ∈ csSnd Γ := List.mem_map_of_mem hmem
    rw [SysWF.fo_pub (hwf.csMap _) hm, Val.isubst_closed (fun _ => hcl₁)]
  rcases hsat with ⟨θ, hθ⟩ | ⟨θ, hθ⟩
  · have hL := (key (Term.var w) t₀ θ).mp
      ⟨hθ, hrec true, ⟨hp₀, by simp [hcl₀]⟩, by
        rw [dsubst_var, hfoF θ, hclosed _ t₀ hcl₀]
        exact fun _ => .refl _⟩
    have hc := hL.2.2.2 ()
    rw [dsubst_var, hfoS θ, hclosed _ t₀ hcl₀] at hc
    exact hne (Relation.EqvGen.symm _ _ hc)
  · have hR := (key (Term.var w) t₁ θ).mpr
      ⟨hθ, hrec false, ⟨hp₁, by simp [hcl₁]⟩, by
        rw [dsubst_var, hfoS θ, hclosed _ t₁ hcl₁]
        exact fun _ => .refl _⟩
    have hc := hR.2.2.2 ()
    rw [dsubst_var, hfoF θ, hclosed _ t₁ hcl₁] at hc
    exact hne hc

/-- **A double system whose frame is simple and which asks a simple value to be `diff[c₀,c₁]` has no
solution at all**: its two components would make `c₀` and `c₁` convertible. This is the case the
encoding of `lem:att_dict` produces, `bad` being an output channel. -/
theorem not_sol_of_eq_diffVal {t₀ t₁ : Term S α τ₀} (hne : ¬ Conv E t₀ t₁)
    (hcl₀ : t₀.varFinset = ∅) (hcl₁ : t₁.varFinset = ∅) {Γ : CSystem S α Bool}
    (hframe : ∀ (τ : S.Srt) (w : α τ) (t : Val S α Bool τ), Item.pub w t ∈ Γ → t.IsSimple)
    {u : Val S α Bool τ₀} (hu : u.IsSimple) (hmem : Item.eq u (diffVal t₀ t₁) ∈ Γ)
    {θ : Subst S α α} : ¬ Sol E Γ θ := by
  intro hsol
  obtain ⟨Δ, Δ', rfl⟩ := List.append_of_mem hmem
  have hpre : Sol E (Δ ++ [Item.eq u (diffVal t₀ t₁)]) θ := by
    refine Sol_of_append (Δ := Δ') ?_
    rwa [List.append_assoc, List.singleton_append]
  have hitem := (Sol_snoc.mp hpre).2
  rw [ItemOk] at hitem
  have hsimple : SimpleVals (fo θ Δ) :=
    simpleVals_fo fun τ w t hm => hframe τ w t (List.mem_append_left _ hm)
  have hval : Val.isubst (fo θ Δ) u true = Val.isubst (fo θ Δ) u false :=
    isubst_isSimple hsimple hu
  have h0 : Conv E (Val.isubst (fo θ Δ) u true) t₀ := by
    have hi := hitem true
    rwa [show Val.isubst (fo θ Δ) (diffVal t₀ t₁) true = t₀ from
      subst_eq_self_of_varFinset_empty hcl₀ _] at hi
  have h1 : Conv E (Val.isubst (fo θ Δ) u false) t₁ := by
    have hi := hitem false
    rwa [show Val.isubst (fo θ Δ) (diffVal t₀ t₁) false = t₁ from
      subst_eq_self_of_varFinset_empty hcl₁ _] at hi
  rw [← hval] at h1
  exact hne (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h0) h1)

/-- S-equivalence is reflexive. -/
theorem SEquiv_refl (Γ : CSystem S α ι) : SEquiv E Γ Γ := fun _ _ _ _ _ _ _ _ _ => Iff.rfl

/-- **The characterisation inside the proof of `th:dec_access`**, corrected: the two projections of
a system of the reachability shape fail to be S-equivalent exactly when one of them is satisfiable
and `diff[c₀,c₁]` does occur in the system — in the frame, as the thesis says, or in an equation,
which is what the encoding of `lem:att_dict` actually produces. -/
theorem not_sEquiv_iff_of_accShape [∀ τ : S.Srt, Infinite (α τ)] (hinf : FreeConstsInfinite E)
    {t₀ t₁ : Term S α τ₀} (hne : ¬ Conv E t₀ t₁) (hp₀ : PubTerm t₀) (hcl₀ : t₀.varFinset = ∅)
    (hp₁ : PubTerm t₁) (hcl₁ : t₁.varFinset = ∅) {Γ : CSystem S α Bool} (hwf : SysWF Γ)
    (hshape : AccShape t₀ t₁ Γ) :
    ¬ SEquiv E (csFst Γ) (csSnd Γ) ↔
      (Satisfiable E (csFst Γ) ∨ Satisfiable E (csSnd Γ)) ∧
        ((∃ w : α τ₀, Item.pub w (diffVal t₀ t₁) ∈ Γ) ∨
          ∃ u : Val S α Bool τ₀, u.IsSimple ∧ Item.eq u (diffVal t₀ t₁) ∈ Γ) := by
  have : Nonempty S.Srt := ⟨τ₀⟩
  constructor
  · intro hdiv
    refine ⟨?_, ?_⟩
    · by_contra hc
      rw [not_or] at hc
      exact hdiv fun τ => sEquivAt_iff.mpr fun M N θ =>
        iff_of_false (fun h => hc.1 ⟨θ, h.1⟩) (fun h => hc.2 ⟨θ, h.1⟩)
    · by_contra hc
      rw [not_or] at hc
      refine hdiv ?_
      rw [csFst_eq_csSnd_of_accShape hshape (fun w hm => hc.1 ⟨w, hm⟩)
        fun u hu hm => hc.2 ⟨u, hu, hm⟩]
      exact SEquiv_refl _
  · rintro ⟨hsat, hdiff⟩
    by_cases hpubd : ∃ w : α τ₀, Item.pub w (diffVal t₀ t₁) ∈ Γ
    · obtain ⟨w, hw⟩ := hpubd
      exact not_sEquiv_of_pub_diffVal hne hp₀ hcl₀ hp₁ hcl₁ hwf hw hsat
    · obtain ⟨u, hu, hm⟩ := hdiff.resolve_left hpubd
      have hframe : ∀ (τ : S.Srt) (w : α τ) (t : Val S α Bool τ), Item.pub w t ∈ Γ →
          t.IsSimple := fun τ w t hm' =>
        isSimple_of_accShape hshape (fun w' hw' => hpubd ⟨w', hw'⟩) hm'
      have hnosol : ∀ θ, ¬ Sol E Γ θ := fun θ =>
        not_sol_of_eq_diffVal hne hcl₀ hcl₁ hframe hu hm
      intro hS
      have hC := hS.cEquiv hinf
      rcases hsat with ⟨θ, hθ⟩ | ⟨θ, hθ⟩
      · exact hnosol θ (Sol_iff_forall_proj.mpr fun i => by
          cases i
          · exact (hC θ).mp hθ
          · exact hθ)
      · exact hnosol θ (Sol_iff_forall_proj.mpr fun i => by
          cases i
          · exact hθ
          · exact (hC θ).mpr hθ)

end Diverge

/-! ## The system of an output on the channel `bad` -/

section Send

variable {τ₀ : S.Srt}

/-- The system the rule (send) produces for the output `out(bad)` of `lem:att_dict`'s encoding: the
attacker supplies the channel, and it has to be `diff[c₀,c₁]`. Its frame is empty. -/
def sendSystem (t₀ t₁ : Term S α τ₀) (z : α τ₀) : CSystem S α Bool :=
  [Item.ded z, Item.eq (fun _ => Term.var z) (diffVal t₀ t₁)]

theorem accShape_sendSystem (t₀ t₁ : Term S α τ₀) (z : α τ₀) :
    AccShape t₀ t₁ (sendSystem t₀ t₁ z) := by
  intro it hit
  rcases List.mem_cons.mp hit with rfl | hit
  · exact Or.inl rfl
  · rw [List.mem_singleton] at hit
    exact Or.inr (Or.inr ⟨fun _ => Term.var z, rfl, hit⟩)

theorem not_pub_sendSystem (t₀ t₁ : Term S α τ₀) (z : α τ₀) {τ : S.Srt} (w : α τ)
    (t : Val S α Bool τ) : Item.pub w t ∉ sendSystem t₀ t₁ z := by
  simp [sendSystem]

section WF

variable [DecidableEq (Sigma α)]

theorem sysWF_sendSystem {t₀ t₁ : Term S α τ₀} (hcl₀ : t₀.varFinset = ∅)
    (hcl₁ : t₁.varFinset = ∅) (z : α τ₀) : SysWF (sendSystem (α := α) t₀ t₁ z) := by
  have h1 : SysWF (([] : CSystem S α Bool) ++ [Item.ded z]) :=
    .snoc .nil (by simp) (by simp [Item.varSet])
  have h2 : SysWF (([Item.ded z] : CSystem S α Bool) ++
      [Item.eq (fun _ => Term.var z) (diffVal t₀ t₁)]) := by
    refine .snoc (by simpa using h1) (by simp [Item.bound]) ?_
    intro p hp
    simp only [Item.varSet, Val.vars, Set.mem_union, Set.mem_iUnion, Finset.mem_coe,
      Term.varFinset_var, Finset.mem_singleton] at hp
    rcases hp with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp [hi, csDed_ded]
    · exfalso
      cases i
      · rw [diffVal_false, hcl₁] at hi
        simp at hi
      · rw [diffVal_true, hcl₀] at hi
        simp at hi
  simpa [sendSystem] using h2

end WF

variable [Kinds S] [DecidableEq (Sigma α)] {E : Rules S α}

theorem satisfiable_csFst_sendSystem {t₀ t₁ : Term S α τ₀} (hp₀ : PubTerm t₀)
    (hcl₀ : t₀.varFinset = ∅) (z : α τ₀) :
    Satisfiable E (csFst (sendSystem (α := α) t₀ t₁ z)) := by
  classical
  set θ : Subst S α α :=
    updRecipe (fun (υ : S.Srt) (x : α υ) => (Term.var x : Term S α υ)) z t₀ with hθdef
  have hθ : θ τ₀ z = t₀ := by rw [hθdef, updRecipe_self]
  have hfo : fo θ (([] : CSystem S α Unit) ++ [Item.ded z]) τ₀ z = fun _ => t₀ := by
    rw [fo_append_ded, updSubst_self, hθ]
    exact funext fun _ => subst_eq_self_of_varFinset_empty hcl₀ _
  have hlist : csFst (sendSystem (α := α) t₀ t₁ z) =
      (([] : CSystem S α Unit) ++ [Item.ded z]) ++
        [Item.eq (fun _ => Term.var z) (fun _ => t₀)] := rfl
  refine ⟨θ, ?_⟩
  rw [hlist, Sol_snoc, Sol_snoc]
  refine ⟨⟨Sol_nil, ?_⟩, ?_⟩
  · rw [ItemOk, hθ]
    exact ⟨hp₀, by simp [hcl₀]⟩
  · rw [ItemOk, isubst_var, Val.isubst_closed (fun _ => hcl₀), hfo]
    exact fun _ => .refl _

/-- **The criterion the thesis states is not necessary.** The system above is of the shape
`th:dec_access`'s proof describes, its frame does not publish `diff[c₀,c₁]` — it is empty — and its
first projection is satisfiable, yet its two projections are not S-equivalent: the first one is
solved by the recipe `c₀` for the channel, which the second one asks to be `c₁`. -/
theorem not_sEquiv_sendSystem [∀ τ : S.Srt, Infinite (α τ)] (hinf : FreeConstsInfinite E)
    {t₀ t₁ : Term S α τ₀} (hne : ¬ Conv E t₀ t₁) (hp₀ : PubTerm t₀) (hcl₀ : t₀.varFinset = ∅)
    (hp₁ : PubTerm t₁) (hcl₁ : t₁.varFinset = ∅) (z : α τ₀) :
    ¬ SEquiv E (csFst (sendSystem (α := α) t₀ t₁ z)) (csSnd (sendSystem t₀ t₁ z)) :=
  (not_sEquiv_iff_of_accShape hinf hne hp₀ hcl₀ hp₁ hcl₁ (sysWF_sendSystem hcl₀ hcl₁ z)
      (accShape_sendSystem t₀ t₁ z)).mpr
    ⟨Or.inl (satisfiable_csFst_sendSystem hp₀ hcl₀ z),
      Or.inr ⟨fun _ => Term.var z, rfl, by simp [sendSystem]⟩⟩

end Send

/-! ## The shape is preserved: the thesis' "par analyse des règles"

`th:dec_access`'s proof asserts that the configurations reachable from `𝒥(𝒦{bad ↦ diff[c₀,c₁]})` all
have the shape `AccShape` above. That is an invariant of `tab:sem_symb`, and this section proves it:
every value of every process is simple except the channel `diff[c₀,c₁]` of an output, which is what
the encoding of `lem:att_dict` produces from `out(bad)`, and each rule preserves both halves of the
statement. The rules that substitute — (comm), (new), (recv) — substitute a *simple* value, and the
two constants being closed, a channel `diff[c₀,c₁]` survives a substitution
unchanged. -/

section Reachable

variable {τ₀ : S.Srt}

/-- A value of the shape these configurations carry: simple, or the double constant
`diff[c₀,c₁]` itself. -/
def AccVal (t₀ t₁ : Term S α τ₀) {τ : S.Srt} (u : Val S α Bool τ) : Prop :=
  u.IsSimple ∨ ∃ h : τ₀ = τ, u = h ▸ diffVal t₀ t₁

/-- A process of that shape: every value is simple, except that an output may use
`diff[c₀,c₁]` as its channel. -/
def Proc.AccOk (t₀ t₁ : Term S α τ₀) : Proc S α Bool → Prop
  | .nil => True
  | .par P Q => Proc.AccOk t₀ t₁ P ∧ Proc.AccOk t₀ t₁ Q
  | .repl P => Proc.AccOk t₀ t₁ P
  | .input u _ P => u.IsSimple ∧ Proc.AccOk t₀ t₁ P
  | .output u v P => AccVal t₀ t₁ u ∧ v.IsSimple ∧ Proc.AccOk t₀ t₁ P
  | .ite u v P Q => u.IsSimple ∧ v.IsSimple ∧ Proc.AccOk t₀ t₁ P ∧ Proc.AccOk t₀ t₁ Q
  | .new _ P => Proc.AccOk t₀ t₁ P
  | .wait P => Proc.AccOk t₀ t₁ P

/-- The invariant of `th:dec_access`'s proof, on a whole symbolic configuration. -/
structure SymbConfig.AccOk (t₀ t₁ : Term S α τ₀) (J : SymbConfig S α Bool) : Prop where
  /-- The running processes have the shape. -/
  running : ∀ P ∈ J.config.running, Proc.AccOk t₀ t₁ P
  /-- So do the waiting ones. -/
  waiting : ∀ P ∈ J.config.waiting, Proc.AccOk t₀ t₁ P
  /-- And the system has the shape `AccShape`. -/
  sys : AccShape t₀ t₁ J.sys

/-- A simple value is the same in both components. -/
theorem Val.IsSimple.map_eq {τ : S.Srt} {u : Val S α Bool τ} (h : u.IsSimple) :
    Val.map (fun _ : Unit => true) u = Val.map (fun _ : Unit => false) u := funext fun _ => h

theorem AccShape.append {t₀ t₁ : Term S α τ₀} {Γ Δ : CSystem S α Bool}
    (hΓ : AccShape t₀ t₁ Γ) (hΔ : AccShape t₀ t₁ Δ) : AccShape t₀ t₁ (Γ ++ Δ) := by
  intro it hit
  rcases List.mem_append.mp hit with h | h
  · exact hΓ it h
  · exact hΔ it h

/-- An equality between simple values is the same in both components. -/
theorem accShape_eq_simple {t₀ t₁ : Term S α τ₀} {τ : S.Srt} {u v : Val S α Bool τ}
    (hu : u.IsSimple) (hv : v.IsSimple) : AccShape t₀ t₁ [Item.eq u v] := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  exact Or.inl (by simp only [Item.map]; rw [hu.map_eq, hv.map_eq])

theorem accShape_neq_simple {t₀ t₁ : Term S α τ₀} {τ : S.Srt} {u v : Val S α Bool τ}
    (hu : u.IsSimple) (hv : v.IsSimple) : AccShape t₀ t₁ [Item.neq u v] := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  exact Or.inl (by simp only [Item.map]; rw [hu.map_eq, hv.map_eq])

theorem accShape_ded {t₀ t₁ : Term S α τ₀} {τ : S.Srt} (x : α τ) :
    AccShape t₀ t₁ [Item.ded (ι := Bool) x] := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  exact Or.inl rfl

theorem accShape_pub_simple {t₀ t₁ : Term S α τ₀} {τ : S.Srt} {w : α τ} {t : Val S α Bool τ}
    (ht : t.IsSimple) : AccShape t₀ t₁ [Item.pub w t] := by
  intro it hit
  rw [List.mem_singleton.mp hit]
  exact Or.inl (by simp only [Item.map]; rw [ht.map_eq])

/-- An equality whose right-hand side is a channel of the shape: either both values are simple,
or it is the equation `u =ᴱ? diff[c₀,c₁]` the shape allows. -/
theorem accShape_eq_accVal {t₀ t₁ : Term S α τ₀} {τ : S.Srt} {u v : Val S α Bool τ}
    (hu : u.IsSimple) (hv : AccVal t₀ t₁ v) : AccShape t₀ t₁ [Item.eq u v] := by
  rcases hv with h | ⟨rfl, rfl⟩
  · exact accShape_eq_simple hu h
  · intro it hit
    rw [List.mem_singleton.mp hit]
    exact Or.inr (Or.inr ⟨u, hu, rfl⟩)

section Subst

variable [DecidableEq (Sigma α)] {t₀ t₁ : Term S α τ₀}

theorem Val.IsSimple.substVar {υ₀ τ : S.Srt} {x : α υ₀} {u : Val S α Bool τ}
    {t : Val S α Bool υ₀} (hu : u.IsSimple) (ht : t.IsSimple) : (u.substVar x t).IsSimple := by
  change (u true).subst (Term.substVar x (t true)) = (u false).subst (Term.substVar x (t false))
  rw [hu, ht]

theorem AccVal.substVar (hcl₀ : t₀.varFinset = ∅) (hcl₁ : t₁.varFinset = ∅) {υ₀ τ : S.Srt}
    {x : α υ₀} {u : Val S α Bool τ} {t : Val S α Bool υ₀} (hu : AccVal t₀ t₁ u)
    (ht : t.IsSimple) : AccVal t₀ t₁ (u.substVar x t) := by
  rcases hu with h | ⟨rfl, rfl⟩
  · exact Or.inl (h.substVar ht)
  · refine Or.inr ⟨rfl, ?_⟩
    funext i
    cases i
    · exact subst_eq_self_of_varFinset_empty hcl₁ _
    · exact subst_eq_self_of_varFinset_empty hcl₀ _

theorem Proc.AccOk.substVar (hcl₀ : t₀.varFinset = ∅) (hcl₁ : t₁.varFinset = ∅) {υ₀ : S.Srt}
    {x : α υ₀} {t : Val S α Bool υ₀} (ht : t.IsSimple) :
    ∀ {P : Proc S α Bool}, Proc.AccOk t₀ t₁ P → Proc.AccOk t₀ t₁ (P.substVar x t) := by
  intro P
  induction P with
  | nil => exact fun _ => trivial
  | par P Q ihP ihQ => exact fun h => ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih
  | input u y P ih =>
    intro h
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy]
      exact ⟨h.1.substVar ht, h.2⟩
    · rw [Proc.substVar, ite_eq_right hy]
      exact ⟨h.1.substVar ht, ih h.2⟩
  | output u v P ih =>
    exact fun h => ⟨h.1.substVar hcl₀ hcl₁ ht, h.2.1.substVar ht, ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact fun h => ⟨h.1.substVar ht, h.2.1.substVar ht, ihP h.2.2.1, ihQ h.2.2.2⟩
  | new y P ih =>
    intro h
    by_cases hy : (⟨_, y⟩ : Sigma α) = (⟨υ₀, x⟩ : Sigma α)
    · rw [Proc.substVar, ite_eq_left hy]
      exact h
    · rw [Proc.substVar, ite_eq_right hy]
      exact ih h
  | wait P ih => exact ih

end Subst

section Step

variable [Kinds S] [DecidableEq (Sigma α)] [DecidableEq S.Op] {t₀ t₁ : Term S α τ₀}

/-- **The shape is an invariant of `tab:sem_symb`**, which is the thesis' "par analyse des règles".
The rules that substitute a value substitute a simple one — the payload of an output, a fresh
variable, a name — and the two constants being closed, a channel `diff[c₀,c₁]` survives. -/
theorem SymbTransition.accOk (hcl₀ : t₀.varFinset = ∅) (hcl₁ : t₁.varFinset = ∅)
    {J J' : SymbConfig S α Bool} (h : SymbTransition J J') (hJ : J.AccOk t₀ t₁) :
    J'.AccOk t₀ t₁ := by
  have hrun := hJ.running
  have hwait := hJ.waiting
  have hsys := hJ.sys
  cases h with
  | @nil N Pe Pa Γ => exact ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), hwait, hsys⟩
  | @par N Pe Pa P Q Γ =>
    have hPQ : Proc.AccOk t₀ t₁ (Proc.par P Q) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hPQ.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @repl N Pe Pa P Γ =>
    have hP : Proc.AccOk t₀ t₁ (Proc.repl P) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hP
      · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @comm N Pe Pa τ υ u v x t P Q Γ =>
    have hin : Proc.AccOk t₀ t₁ (Proc.input u x P) := hrun _ (Multiset.mem_cons_self _ _)
    have hout : Proc.AccOk t₀ t₁ (Proc.output v t Q) :=
      hrun _ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    refine ⟨fun R hR => ?_, hwait, hsys.append (accShape_eq_accVal hin.1 hout.1)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hin.2.substVar hcl₀ hcl₁ hout.2.1
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrun R (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hR))
  | @test_true N Pe Pa τ u v P Q Γ =>
    have hPQ : Proc.AccOk t₀ t₁ (Proc.ite u v P Q) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys.append (accShape_eq_simple hPQ.1 hPQ.2.1)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.2.2.1
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @test_false N Pe Pa τ u v P Q Γ =>
    have hPQ : Proc.AccOk t₀ t₁ (Proc.ite u v P Q) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys.append (accShape_neq_simple hPQ.1 hPQ.2.1)⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hPQ.2.2.2
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @new N Pe Pa τ x P Γ n hn hτ hfr =>
    have hP : Proc.AccOk t₀ t₁ (Proc.new x P) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact Proc.AccOk.substVar (P := P) hcl₀ hcl₁ (Val.isSimple_const (nameTerm hn hτ)) hP
    · exact hrun R (Multiset.mem_cons_of_mem hR)
  | @wait N Pe Pa P Γ =>
    have hP : Proc.AccOk t₀ t₁ (Proc.wait P) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => hrun R (Multiset.mem_cons_of_mem hR), fun R hR => ?_, hsys⟩
    rcases Multiset.mem_cons.mp hR with rfl | hR
    · exact hP
    · exact hwait R hR
  | @next N Pe Pa Γ hPa => exact ⟨hwait, fun R hR => absurd hR (by simp), hsys⟩
  | @recv N Pe Pa τ υ u x y z P Γ hy hz hyz hyb hzb =>
    have hin : Proc.AccOk t₀ t₁ (Proc.input u x P) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys.append ?_⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hin.2.substVar hcl₀ hcl₁ (Val.isSimple_const _)
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · have h1 : AccShape t₀ t₁ [Item.eq (fun _ => Term.var z) u] :=
          accShape_eq_simple (Val.isSimple_const _) hin.1
        exact h1 _ (by simp)
  | @send N Pe Pa τ υ u t z w Q Γ hz hw hzw hzb hwb =>
    have hout : Proc.AccOk t₀ t₁ (Proc.output u t Q) := hrun _ (Multiset.mem_cons_self _ _)
    refine ⟨fun R hR => ?_, hwait, hsys.append ?_⟩
    · rcases Multiset.mem_cons.mp hR with rfl | hR
      · exact hout.2.2
      · exact hrun R (Multiset.mem_cons_of_mem hR)
    · intro it hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
      rcases hit with rfl | rfl | rfl
      · exact Or.inl rfl
      · have h1 : AccShape t₀ t₁ [Item.eq (fun _ => Term.var z) u] :=
          accShape_eq_accVal (Val.isSimple_const _) hout.1
        exact h1 _ (by simp)
      · have h1 : AccShape t₀ t₁ [Item.pub w t] := accShape_pub_simple hout.2.1
        exact h1 _ (by simp)

theorem SymbTransitions.accOk (hcl₀ : t₀.varFinset = ∅) (hcl₁ : t₁.varFinset = ∅)
    {J J' : SymbConfig S α Bool} (h : SymbTransitions J J') (hJ : J.AccOk t₀ t₁) :
    J'.AccOk t₀ t₁ := by
  induction h with
  | refl => exact hJ
  | tail _ hlast ih => exact hlast.accOk hcl₀ hcl₁ ih

theorem SymbTransitions.wf {J J' : SymbConfig S α ι} (h : SymbTransitions J J') (hwf : J.WF) :
    J'.WF := by
  induction h with
  | refl => exact hwf
  | tail _ hlast ih => exact hlast.wf ih

/-- **`th:dec_access`'s characterisation for the configurations it is about**: the shape is no
longer assumed of the reachable configuration, but derived from the shape of the one the run starts
at. -/
theorem not_sEquiv_iff_of_reachable [∀ τ : S.Srt, Infinite (α τ)] (hinf : FreeConstsInfinite E)
    (hne : ¬ Conv E t₀ t₁) (hp₀ : PubTerm t₀) (hcl₀ : t₀.varFinset = ∅) (hp₁ : PubTerm t₁)
    (hcl₁ : t₁.varFinset = ∅) {J J' : SymbConfig S α Bool} (hwf : J.WF) (hJ : J.AccOk t₀ t₁)
    (hreach : SymbTransitions J J') :
    ¬ SEquiv E (csFst J'.sys) (csSnd J'.sys) ↔
      (Satisfiable E (csFst J'.sys) ∨ Satisfiable E (csSnd J'.sys)) ∧
        ((∃ w : α τ₀, Item.pub w (diffVal t₀ t₁) ∈ J'.sys) ∨
          ∃ u : Val S α Bool τ₀, u.IsSimple ∧ Item.eq u (diffVal t₀ t₁) ∈ J'.sys) :=
  not_sEquiv_iff_of_accShape hinf hne hp₀ hcl₀ hp₁ hcl₁ (hreach.wf hwf).sys
    (hreach.accOk hcl₀ hcl₁ hJ).sys

end Step

/-! ### The configuration the encoding starts from

Condition (*) of `lem:codage_surete` (`Split.SignalOnly`) says that `bad` occurs only as the
*channel* of the signal, its payload being `bad`-free: the replacement then puts `diff[c₀,c₁]` in
channel position only, which is the shape above. -/

section Split

variable [Kinds S] {E : Rules S α} (D : Split E)

variable [DecidableEq S.Op]

/-- The replacement of a `bad`-free value is simple: both components are the value itself. -/
theorem Split.isSimple_val {τ : S.Srt} {u : Val S α Unit τ} (hu : D.BadFree (u ())) :
    (D.val u).IsSimple := by
  rw [D.val_of_badFree hu]
  rfl

/-- And the replacement of a channel of the signal is `diff[c₀,c₁]` itself. -/
theorem Split.accVal_val {τ : S.Srt} {u : Val S α Unit τ}
    (hu : D.BadFree (u ()) ∨ D.IsBadConst (u ())) :
    AccVal (D.cTerm true) (D.cTerm false) (D.val u) := by
  rcases hu with h | ⟨hτ, hu'⟩
  · exact Or.inl (D.isSimple_val h)
  · subst hτ
    refine Or.inr ⟨rfl, ?_⟩
    funext b
    have h1 : D.val u b = replaceConsts (D.consts b) (u ()) := rfl
    rw [h1, hu', D.term_badConst rfl b]
    cases b <;> rfl

/-- **The encoded process has the shape**: what `th:dec_access`'s proof reads off "la forme de
`𝒦'`". -/
theorem Split.accOk_proc : ∀ {P : Proc S α Unit}, D.SignalOnly P →
    Proc.AccOk (D.cTerm true) (D.cTerm false) (D.proc P) := by
  intro P
  induction P with
  | nil => exact fun _ => trivial
  | par P Q ihP ihQ => exact fun h => ⟨ihP h.1, ihQ h.2⟩
  | repl P ih => exact ih
  | input u x P ih => exact fun h => ⟨D.isSimple_val h.1, ih h.2⟩
  | output u v P ih =>
    exact fun h => ⟨D.accVal_val h.1, D.isSimple_val h.2.1, ih h.2.2⟩
  | ite u v P Q ihP ihQ =>
    exact fun h => ⟨D.isSimple_val h.1, D.isSimple_val h.2.1, ihP h.2.2.1, ihQ h.2.2.2⟩
  | new x P ih => exact ih
  | wait P ih => exact ih

/-- **Hence so does the symbolic configuration the semantics starts from**, `𝒥(𝒦')`: its system
is empty, and its processes are the encoded ones. -/
theorem Split.accOk_symbConfig {K : PreConfig S α Unit} (hK : D.SignalOnlyConfig K) :
    SymbConfig.AccOk (D.cTerm true) (D.cTerm false)
      (⟨D.config K, []⟩ : SymbConfig S α Bool) where
  running := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact D.accOk_proc (hK.running Q hQ)
  waiting := by
    intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.mp hP
    exact D.accOk_proc (hK.waiting Q hQ)
  sys := by
    intro it hit
    exact absurd hit (by simp)

end Split

/-! ## The criterion for the first projection alone

The thesis states its criterion as "`fst(Φ;𝒞)` is satisfiable", with the parenthetical remark
that `fst(Φ;𝒞)` is satisfiable exactly when `snd(Φ;𝒞) = fst(Φ;𝒞){c₀ ↦ c₁}` is, "les deux
constantes étant libres et publiques". That remark is proved here: exchanging two free public
constants of the same sort is chapter 2's replacement of free constants, so it preserves `=ᴱ`
(`Preliminaires.conv_replaceConsts`), and a solution of a system is carried to a solution of the
exchanged system by exchanging them in its recipes too. It needs one more thing of the shape than
`AccShape` says, and one the thesis does say: apart from `diff[c₀,c₁]`, no value mentions either
constant. -/

section Swap

variable [Kinds S]

/-- Two free public constants of the same sort: the data of `th:dec_access`'s `c₀` and `c₁`. -/
structure TwoConsts (E : Rules S α) where
  /-- The first constant. -/
  c₀ : S.Op
  /-- The second. -/
  c₁ : S.Op
  /-- They are constants. -/
  arity₀ : S.arity c₀ = 0
  /-- Both of them. -/
  arity₁ : S.arity c₁ = 0
  /-- Of the same sort. -/
  sort : S.resSort c₁ = S.resSort c₀
  /-- They are public. -/
  pub₀ : Kinds.Pub c₀
  /-- Both of them. -/
  pub₁ : Kinds.Pub c₁
  /-- And free for `E`, which is what makes `=ᴱ` survive their exchange. -/
  free₀ : FreeSem E c₀
  /-- Both of them. -/
  free₁ : FreeSem E c₁
  /-- They are distinct, as `¬ c₀ =ᴱ c₁` already implies. -/
  ne : c₀ ≠ c₁

/-- The first constant, as a term of the sort at hand. -/
abbrev fstTerm {E : Rules S α} {τ₀ : S.Srt} (P : TwoConsts E) (hτ : S.resSort P.c₀ = τ₀) :
    Term S α τ₀ := constTerm P.arity₀ hτ

/-- And the second. -/
abbrev sndTerm {E : Rules S α} {τ₀ : S.Srt} (P : TwoConsts E) (hτ : S.resSort P.c₀ = τ₀) :
    Term S α τ₀ := constTerm P.arity₁ (P.sort.trans hτ)

theorem pubTerm_fstTerm {E : Rules S α} {τ₀ : S.Srt} (P : TwoConsts E)
    (hτ : S.resSort P.c₀ = τ₀) : PubTerm (fstTerm (α := α) P hτ) := fun f hf => by
  rw [eq_of_occurs_constTerm P.arity₀ hτ hf]
  exact P.pub₀

theorem pubTerm_sndTerm {E : Rules S α} {τ₀ : S.Srt} (P : TwoConsts E)
    (hτ : S.resSort P.c₀ = τ₀) : PubTerm (sndTerm (α := α) P hτ) := fun f hf => by
  rw [eq_of_occurs_constTerm P.arity₁ (P.sort.trans hτ) hf]
  exact P.pub₁

variable [DecidableEq S.Op]

namespace TwoConsts

variable {E : Rules S α} (P : TwoConsts E)

/-- The first constant, as a term of its sort. -/
def term₀ : Term S α (S.resSort P.c₀) := constTerm P.arity₀ rfl

/-- The second, as a term of the *same* sort. -/
def term₁ : Term S α (S.resSort P.c₀) := constTerm P.arity₁ P.sort

/-- The replacement that exchanges the two constants. -/
noncomputable def swap : ∀ f : S.Op, Option (Term S α (S.resSort f)) := fun f =>
  if h : f = P.c₀ then
    some (constTerm P.arity₁ (P.sort.trans (congrArg S.resSort h).symm))
  else if h' : f = P.c₁ then
    some (constTerm P.arity₀ (P.sort.symm.trans (congrArg S.resSort h').symm))
  else none

theorem swap_c₀ : P.swap P.c₀ = some (constTerm P.arity₁ P.sort) := by simp [swap]

theorem swap_c₁ : P.swap P.c₁ = some (constTerm P.arity₀ P.sort.symm) := by
  have h : P.c₁ ≠ P.c₀ := fun hc => P.ne hc.symm
  simp [swap, h]

theorem swap_of_ne {f : S.Op} (h₀ : f ≠ P.c₀) (h₁ : f ≠ P.c₁) : P.swap f = none := by
  simp [swap, h₀, h₁]

/-- The two constants are the only symbols the exchange replaces. -/
theorem replaced_swap {f : S.Op} (h : Replaced P.swap f) : f = P.c₀ ∨ f = P.c₁ := by
  by_cases h₀ : f = P.c₀
  · exact Or.inl h₀
  · by_cases h₁ : f = P.c₁
    · exact Or.inr h₁
    · rw [Replaced, P.swap_of_ne h₀ h₁] at h
      exact absurd h (by simp)

/-- It sends the first constant to the second. -/
theorem replaceConsts_swap_term₀ {τ : S.Srt} (hτ : S.resSort P.c₀ = τ) :
    replaceConsts P.swap (constTerm P.arity₀ hτ : Term S α τ)
      = constTerm P.arity₁ (P.sort.trans hτ) := by
  rw [constTerm, replaceConsts_app_some P.swap_c₀ hτ _]
  subst hτ
  rfl

/-- And the second to the first. -/
theorem replaceConsts_swap_term₁ {τ : S.Srt} (hτ : S.resSort P.c₁ = τ) :
    replaceConsts P.swap (constTerm P.arity₁ hτ : Term S α τ)
      = constTerm P.arity₀ (P.sort.symm.trans hτ) := by
  rw [constTerm, replaceConsts_app_some P.swap_c₁ hτ _]
  subst hτ
  rfl

/-- The images of the exchange are closed, so it commutes with substitution. -/
theorem swap_subst_eq_self : ∀ (f : S.Op) (u : Term S α (S.resSort f)), P.swap f = some u →
    ∀ σ : Subst S α α, u.subst σ = u := by
  intro f u hu σ
  have hr : Replaced P.swap f := by rw [Replaced, hu]; simp
  rcases P.replaced_swap hr with h | h
  · subst h
    rw [P.swap_c₀, Option.some.injEq] at hu
    rw [← hu]
    exact constTerm_subst _ _ _
  · subst h
    rw [P.swap_c₁, Option.some.injEq] at hu
    rw [← hu]
    exact constTerm_subst _ _ _

/-- The exchange is its own inverse. -/
theorem replaceConsts_swap_swap {τ : S.Srt} (t : Term S α τ) :
    replaceConsts P.swap (replaceConsts P.swap t) = t := by
  induction t with
  | var x => rfl
  | app f hf ts ih =>
    by_cases h₀ : f = P.c₀
    · subst h₀
      have h1 : Term.app P.c₀ hf ts = constTerm P.arity₀ hf :=
        app_eq_app_of_eq rfl P.arity₀ hf hf ts _
      rw [h1, P.replaceConsts_swap_term₀, P.replaceConsts_swap_term₁]
    · by_cases h₁ : f = P.c₁
      · subst h₁
        have h1 : Term.app P.c₁ hf ts = constTerm P.arity₁ hf :=
          app_eq_app_of_eq rfl P.arity₁ hf hf ts _
        rw [h1, P.replaceConsts_swap_term₁, P.replaceConsts_swap_term₀]
      · rw [replaceConsts_app_none (P.swap_of_ne h₀ h₁) hf ts,
          replaceConsts_app_none (P.swap_of_ne h₀ h₁) hf _]
        exact congrArg _ (funext fun i => ih i)

/-- A public term stays public. -/
theorem pubTerm_replaceConsts {τ : S.Srt} {t : Term S α τ} (ht : PubTerm t) :
    PubTerm (replaceConsts P.swap t) := by
  induction t with
  | var x => rw [replaceConsts_var]; exact pubTerm_var x
  | app f hf ts ih =>
    by_cases h₀ : f = P.c₀
    · subst h₀
      have h1 : Term.app P.c₀ hf ts = constTerm P.arity₀ hf :=
        app_eq_app_of_eq rfl P.arity₀ hf hf ts _
      rw [h1, P.replaceConsts_swap_term₀]
      intro g hg
      rw [eq_of_occurs_constTerm P.arity₁ (P.sort.trans hf) hg]
      exact P.pub₁
    · by_cases h₁ : f = P.c₁
      · subst h₁
        have h1 : Term.app P.c₁ hf ts = constTerm P.arity₁ hf :=
          app_eq_app_of_eq rfl P.arity₁ hf hf ts _
        rw [h1, P.replaceConsts_swap_term₁]
        intro g hg
        rw [eq_of_occurs_constTerm P.arity₀ (P.sort.symm.trans hf) hg]
        exact P.pub₀
      · rw [replaceConsts_app_none (P.swap_of_ne h₀ h₁) hf ts]
        intro g hg
        rcases hg.app_inv with rfl | ⟨i, hi⟩
        · exact ht _ (Occurs.head hf ts)
        · exact ih i (fun m hm => ht m (Occurs.arg ts i hm)) _ hi

/-- The exchange does not touch variables. -/
theorem varFinset_replaceConsts [DecidableEq (Sigma α)] {τ : S.Srt} (t : Term S α τ) :
    (replaceConsts P.swap t).varFinset ⊆ t.varFinset := by
  induction t with
  | var x => exact subset_rfl
  | app f hf ts ih =>
    by_cases h₀ : f = P.c₀
    · subst h₀
      have h1 : Term.app P.c₀ hf ts = constTerm P.arity₀ hf :=
        app_eq_app_of_eq rfl P.arity₀ hf hf ts _
      rw [h1, P.replaceConsts_swap_term₀, varFinset_constTerm]
      exact Finset.empty_subset _
    · by_cases h₁ : f = P.c₁
      · subst h₁
        have h1 : Term.app P.c₁ hf ts = constTerm P.arity₁ hf :=
          app_eq_app_of_eq rfl P.arity₁ hf hf ts _
        rw [h1, P.replaceConsts_swap_term₁, varFinset_constTerm]
        exact Finset.empty_subset _
      · rw [replaceConsts_app_none (P.swap_of_ne h₀ h₁) hf ts, Term.varFinset_app,
          Term.varFinset_app]
        exact Finset.biUnion_mono fun i _ => ih i

/-- And `=ᴱ` survives it, the two constants being free. -/
theorem conv_swap [∀ τ : S.Srt, Infinite (α τ)] {τ : S.Srt} {s t : Term S α τ}
    (h : Conv E s t) :
    Conv E (replaceConsts P.swap s) (replaceConsts P.swap t) := by
  refine conv_replaceConsts (fun f hf => ?_) h
  rcases P.replaced_swap hf with rfl | rfl
  · exact P.free₀
  · exact P.free₁

/-! ### The exchange on values, items and systems -/

/-- The exchange, on a value. -/
noncomputable def swapVal {τ : S.Srt} (u : Val S α ι τ) : Val S α ι τ :=
  fun i => replaceConsts P.swap (u i)

/-- On a substitution of recipes. -/
noncomputable def swapSubst (θ : Subst S α α) : Subst S α α :=
  fun υ y => replaceConsts P.swap (θ υ y)

/-- On an item. -/
noncomputable def swapItem : Item S α ι → Item S α ι
  | .pub w t => .pub w (P.swapVal t)
  | .ded x => .ded x
  | .eq u v => .eq (P.swapVal u) (P.swapVal v)
  | .neq u v => .neq (P.swapVal u) (P.swapVal v)

/-- And on a system. -/
noncomputable def swapSys (Γ : CSystem S α ι) : CSystem S α ι := Γ.map P.swapItem

@[simp] theorem swapSys_nil : P.swapSys ([] : CSystem S α ι) = [] := rfl

@[simp] theorem swapSys_append (Γ Δ : CSystem S α ι) :
    P.swapSys (Γ ++ Δ) = P.swapSys Γ ++ P.swapSys Δ := by simp [swapSys]

@[simp] theorem swapSys_singleton (it : Item S α ι) :
    P.swapSys [it] = [P.swapItem it] := rfl

@[simp] theorem swapVal_var {τ : S.Srt} (x : α τ) :
    P.swapVal (fun _ : ι => (Term.var x : Term S α τ)) = fun _ => Term.var x := rfl

theorem swapVal_swapVal {τ : S.Srt} (u : Val S α ι τ) : P.swapVal (P.swapVal u) = u :=
  funext fun i => P.replaceConsts_swap_swap (u i)

theorem eqv_swapVal [∀ τ : S.Srt, Infinite (α τ)] {τ : S.Srt} {u v : Val S α ι τ}
    (h : Val.Eqv E u v) : Val.Eqv E (P.swapVal u) (P.swapVal v) := fun i => P.conv_swap (h i)

theorem neqv_swapVal [∀ τ : S.Srt, Infinite (α τ)] {τ : S.Srt} {u v : Val S α ι τ}
    (h : Val.Neqv E u v) : Val.Neqv E (P.swapVal u) (P.swapVal v) := by
  intro i hc
  refine h i ?_
  have h1 : Conv E (replaceConsts P.swap (P.swapVal u i))
      (replaceConsts P.swap (P.swapVal v i)) := P.conv_swap hc
  have h2 : replaceConsts P.swap (P.swapVal u i) = u i := P.replaceConsts_swap_swap (u i)
  have h3 : replaceConsts P.swap (P.swapVal v i) = v i := P.replaceConsts_swap_swap (v i)
  rwa [h2, h3] at h1

@[simp] theorem csPars_swapSys (Γ : CSystem S α ι) : csPars (P.swapSys Γ) = csPars Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [swapSys_append, swapSys_singleton, csPars_append, csPars_append, ih]
    cases it <;> rfl

@[simp] theorem csBound_swapSys (Γ : CSystem S α ι) : csBound (P.swapSys Γ) = csBound Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [swapSys_append, swapSys_singleton, csBound_append, csBound_append, ih]
    cases it <;> rfl

@[simp] theorem csDed_swapSys (Γ : CSystem S α ι) : csDed (P.swapSys Γ) = csDed Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [swapSys_append, swapSys_singleton, csDed_append, csDed_append, ih]
    cases it <;> rfl

theorem recipe_swapSubst [DecidableEq (Sigma α)] {Γ : CSystem S α ι} {τ : S.Srt}
    {M : Term S α τ} (h : Recipe Γ M) : Recipe (P.swapSys Γ) (replaceConsts P.swap M) := by
  refine ⟨P.pubTerm_replaceConsts h.1, ?_⟩
  rw [csPars_swapSys]
  exact (Finset.coe_subset.mpr (P.varFinset_replaceConsts M)).trans h.2

theorem swapSys_swapSys (Γ : CSystem S α ι) : P.swapSys (P.swapSys Γ) = Γ := by
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [swapSys_append, swapSys_append, swapSys_singleton, swapSys_singleton, ih]
    refine congrArg (fun a => Γ ++ [a]) ?_
    cases it with
    | pub w t => rw [swapItem, swapItem, P.swapVal_swapVal]
    | ded x => rfl
    | eq u v => rw [swapItem, swapItem, P.swapVal_swapVal, P.swapVal_swapVal]
    | neq u v => rw [swapItem, swapItem, P.swapVal_swapVal, P.swapVal_swapVal]

/-- A value mentioning neither constant is fixed by the exchange. -/
theorem swapVal_eq_self {τ : S.Srt} {u : Val S α ι τ}
    (h : ∀ i, ¬ Occurs P.c₀ (u i) ∧ ¬ Occurs P.c₁ (u i)) : P.swapVal u = u := by
  funext i
  refine replaceConsts_eq_self fun f hf => ?_
  by_cases h₀ : f = P.c₀
  · exact absurd (h₀ ▸ hf) (h i).1
  · by_cases h₁ : f = P.c₁
    · exact absurd (h₁ ▸ hf) (h i).2
    · exact P.swap_of_ne h₀ h₁

/-- The exchange commutes with instantiation. -/
theorem isubst_swapVal (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (t : Val S α ι τ) :
    Val.isubst (fun υ y => P.swapVal (ρ υ y)) (P.swapVal t) = P.swapVal (Val.isubst ρ t) :=
  funext fun i => (replaceConsts_subst_of_closed P.swap_subst_eq_self (t i) _).symm

/-- And with applying a recipe to the frame. -/
theorem dsubst_swapSubst (ρ : ∀ τ : S.Srt, α τ → Val S α ι τ) {τ : S.Srt} (M : Term S α τ) :
    dsubst (fun υ y => P.swapVal (ρ υ y)) (replaceConsts P.swap M) = P.swapVal (dsubst ρ M) :=
  funext fun _ => (replaceConsts_subst_of_closed P.swap_subst_eq_self M _).symm

section Sol

variable [DecidableEq (Sigma α)]

/-- **The exchange commutes with the first-order solution.** -/
theorem fo_swapSys (θ : Subst S α α) : ∀ {Γ : CSystem S α ι},
    fo (P.swapSubst θ) (P.swapSys Γ) = fun τ x => P.swapVal (fo θ Γ τ x) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => rfl
  | append_singleton Γ it ih =>
    rw [swapSys_append, swapSys_singleton]
    cases it with
    | pub w t =>
      rw [swapItem, fo_append_pub, fo_append_pub, ih, P.isubst_swapVal]
      funext τ x
      by_cases hx : (⟨τ, x⟩ : Sigma α) = ⟨_, w⟩
      · obtain ⟨rfl, hx'⟩ := Sigma.ext_iff.mp hx
        obtain rfl := eq_of_heq hx'
        rw [updSubst_self, updSubst_self]
      · rw [updSubst_of_ne _ _ _ _ hx, updSubst_of_ne _ _ _ _ hx]
    | ded y =>
      rw [swapItem, fo_append_ded, fo_append_ded, ih]
      funext τ x
      by_cases hx : (⟨τ, x⟩ : Sigma α) = ⟨_, y⟩
      · obtain ⟨rfl, hx'⟩ := Sigma.ext_iff.mp hx
        obtain rfl := eq_of_heq hx'
        rw [updSubst_self, updSubst_self, swapSubst, P.dsubst_swapSubst]
      · rw [updSubst_of_ne _ _ _ _ hx, updSubst_of_ne _ _ _ _ hx]
    | eq u v => rw [swapItem, fo_append_eq, fo_append_eq, ih]
    | neq u v => rw [swapItem, fo_append_neq, fo_append_neq, ih]

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **A solution survives the exchange**: applied to the recipes, it solves the exchanged
system. -/
theorem sol_swapSys : ∀ {Γ : CSystem S α ι} {θ : Subst S α α}, Sol E Γ θ →
    Sol E (P.swapSys Γ) (P.swapSubst θ) := by
  intro Γ
  induction Γ using List.reverseRecOn with
  | nil => intro θ _; exact Sol_nil
  | append_singleton Γ it ih =>
    intro θ h
    obtain ⟨hΓ, hit⟩ := Sol_snoc.mp h
    rw [swapSys_append, swapSys_singleton]
    refine Sol_snoc.mpr ⟨ih hΓ, ?_⟩
    cases it with
    | pub w t => trivial
    | ded y =>
      rw [swapItem, ItemOk]
      exact P.recipe_swapSubst hit
    | eq u v =>
      rw [swapItem, ItemOk, P.fo_swapSys, P.isubst_swapVal, P.isubst_swapVal]
      exact P.eqv_swapVal hit
    | neq u v =>
      rw [swapItem, ItemOk, P.fo_swapSys, P.isubst_swapVal, P.isubst_swapVal]
      exact P.neqv_swapVal hit

end Sol

/-! ### The two projections of a system of the shape -/

/-- An item whose first projection the exchange turns into its second. -/
def SwapsTo (it : Item S α Bool) : Prop :=
  P.swapItem (Item.map (fun _ : Unit => true) it) = Item.map (fun _ : Unit => false) it

/-- An item with equal projections that mentions neither constant. -/
theorem swapsTo_of_fixed {it : Item S α Bool}
    (heq : Item.map (fun _ : Unit => true) it = Item.map (fun _ : Unit => false) it)
    (hfix : P.swapItem (Item.map (fun _ : Unit => true) it)
      = Item.map (fun _ : Unit => true) it) : P.SwapsTo it := by
  rw [SwapsTo, hfix, heq]

/-- A publication of `diff[c₀,c₁]`. -/
theorem swapsTo_pub_diff {τ : S.Srt} (w : α τ) (hτ : S.resSort P.c₀ = τ) :
    P.SwapsTo (Item.pub w (diffVal (constTerm P.arity₀ hτ)
      (constTerm P.arity₁ (P.sort.trans hτ)))) := by
  rw [SwapsTo, Item.map, Item.map, swapItem]
  refine congrArg (Item.pub w) ?_
  funext i
  exact P.replaceConsts_swap_term₀ hτ

/-- And an equation between a value mentioning neither constant and `diff[c₀,c₁]`. -/
theorem swapsTo_eq_diff {τ : S.Srt} {u : Val S α Bool τ} (hu : u.IsSimple)
    (havoid : ∀ i, ¬ Occurs P.c₀ (u i) ∧ ¬ Occurs P.c₁ (u i)) (hτ : S.resSort P.c₀ = τ) :
    P.SwapsTo (Item.eq u (diffVal (constTerm P.arity₀ hτ)
      (constTerm P.arity₁ (P.sort.trans hτ)))) := by
  rw [SwapsTo, Item.map, Item.map, swapItem]
  refine congrArg₂ Item.eq ?_ ?_
  · rw [show P.swapVal (Val.map (fun _ : Unit => true) u) = Val.map (fun _ : Unit => true) u from
      P.swapVal_eq_self fun _ => havoid true]
    funext i
    exact hu
  · funext i
    exact P.replaceConsts_swap_term₀ hτ

/-- **The second projection of a system of that shape is the first with the two constants
exchanged**, which is the thesis' `snd(Σ) = fst(Σ){c₀ ↦ c₁}`. -/
theorem swapSys_csFst {Γ : CSystem S α Bool} (h : ∀ it ∈ Γ, P.SwapsTo it) :
    P.swapSys (csFst Γ) = csSnd Γ := by
  rw [swapSys, csFst, csMap, csSnd, csMap, List.map_map]
  exact List.map_congr_left h

section Sat

variable [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)]

/-- **Hence the two projections are satisfiable together**, which is the thesis'
parenthetical remark. -/
theorem satisfiable_csFst_iff_csSnd {Γ : CSystem S α Bool} (h : ∀ it ∈ Γ, P.SwapsTo it) :
    Satisfiable E (csFst Γ) ↔ Satisfiable E (csSnd Γ) := by
  constructor
  · rintro ⟨θ, hθ⟩
    refine ⟨P.swapSubst θ, ?_⟩
    rw [← P.swapSys_csFst h]
    exact P.sol_swapSys hθ
  · rintro ⟨θ, hθ⟩
    refine ⟨P.swapSubst θ, ?_⟩
    have h1 : P.swapSys (csSnd Γ) = csFst Γ := by
      rw [← P.swapSys_csFst h, P.swapSys_swapSys]
    rw [← h1]
    exact P.sol_swapSys hθ

end Sat

end TwoConsts

section Fst

variable [DecidableEq (Sigma α)] [∀ τ : S.Srt, Infinite (α τ)] {E : Rules S α}
  {τ₀ : S.Srt} (P : TwoConsts E) (hτ : S.resSort P.c₀ = τ₀)

/-- **`th:dec_access`'s criterion for the first projection alone**, as the thesis states it: the two
projections of a system of the shape fail to be S-equivalent exactly when `fst(Σ)` is satisfiable
and `diff[c₀,c₁]` occurs in it — in the frame or in an equation. The disjunction of the general form
disappears because the two projections are satisfiable together, the two constants being free and
public. -/
theorem not_sEquiv_iff_of_accShape_fst (hinf : FreeConstsInfinite E)
    (hne : ¬ Conv E (fstTerm (α := α) P hτ) (sndTerm P hτ)) {Γ : CSystem S α Bool}
    (hwf : SysWF Γ) (hshape : AccShape (fstTerm (α := α) P hτ) (sndTerm P hτ) Γ)
    (hswap : ∀ it ∈ Γ, P.SwapsTo it) :
    ¬ SEquiv E (csFst Γ) (csSnd Γ) ↔
      Satisfiable E (csFst Γ) ∧
        ((∃ w : α τ₀, Item.pub w (diffVal (fstTerm (α := α) P hτ) (sndTerm P hτ)) ∈ Γ) ∨
          ∃ u : Val S α Bool τ₀, u.IsSimple ∧
            Item.eq u (diffVal (fstTerm (α := α) P hτ) (sndTerm P hτ)) ∈ Γ) := by
  have hsat := P.satisfiable_csFst_iff_csSnd (E := E) hswap
  rw [not_sEquiv_iff_of_accShape hinf hne (pubTerm_fstTerm P hτ) (varFinset_constTerm _ _)
    (pubTerm_sndTerm P hτ) (varFinset_constTerm _ _) hwf hshape]
  constructor
  · rintro ⟨hs, hocc⟩
    exact ⟨hs.elim id hsat.mpr, hocc⟩
  · rintro ⟨hs, hocc⟩
    exact ⟨Or.inl hs, hocc⟩

end Fst

end Swap

end Reachable

end Specification
