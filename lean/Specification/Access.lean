import Specification.OpenShape
import Specification.Positive

/-!
# Theorem 3.18: the systems a reachability problem produces

Theorem 3.18 specialises the decision procedure of Theorem 3.17 to the reachability problems
of Lemma 3.11: a simple configuration `𝒦` whose only occurrence of the free private constant
`bad` is a subprocess `out(bad)` is safe exactly when `𝒦{bad ↦ diff[c₀,c₁]}` has no
divergence. Its proof rests on a characterisation of the divergent symbolic configurations
reachable from `𝒥(𝒦{bad ↦ diff[c₀,c₁]})`: by inspection of Table 3.9, in such a configuration
the only double value is `diff[c₀,c₁]`, which can only sit in a publication `w ⊩ diff[c₀,c₁]`
of the frame or in an equation `u =ᴱ? diff[c₀,c₁]` of the constraints — `AccShape` below.

This file proves the characterisation for a system of that shape: the two projections fail to
be S-equivalent exactly when one of them is satisfiable and `diff[c₀,c₁]` does occur.

**The thesis asks for `diff[c₀,c₁]` in the frame only, and that is too strong.** In the
encoding of Lemma 3.11 the constant `bad` is an output *channel*, so by the rules (send) and
(comm) it never reaches the frame — it only ever appears in the equation the channel must
satisfy. With the thesis' condition no configuration of the encoding would ever diverge. The
smallest instance is the system `[X ⊩ z, z =ᴱ? diff[c₀,c₁], w ⊩ t]` that `out(bad)` produces:
its first projection is solved by the recipe `c₀` for `z`, its second projection asks that same
recipe to be `c₁`, so the two projections do not even have the same solutions, while the frame
is simple. The characterisation below therefore reads *in the frame or in an equation*.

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

/-- **A double system whose frame is simple and which asks a simple value to be `diff[c₀,c₁]`
has no solution at all**: its two components would make `c₀` and `c₁` convertible. This is the
case the encoding of Lemma 3.11 produces, `bad` being an output channel. -/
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

/-- **The characterisation inside the proof of Theorem 3.18**, corrected: the two projections
of a system of the reachability shape fail to be S-equivalent exactly when one of them is
satisfiable and `diff[c₀,c₁]` does occur in the system — in the frame, as the thesis says, or
in an equation, which is what the encoding of Lemma 3.11 actually produces. -/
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

/-- The system the rule (send) produces for the output `out(bad)` of Lemma 3.11's encoding:
the attacker supplies the channel, and it has to be `diff[c₀,c₁]`. Its frame is empty. -/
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
Theorem 3.18's proof describes, its frame does not publish `diff[c₀,c₁]` — it is empty — and
its first projection is satisfiable, yet its two projections are not S-equivalent: the first
one is solved by the recipe `c₀` for the channel, which the second one asks to be `c₁`. -/
theorem not_sEquiv_sendSystem [∀ τ : S.Srt, Infinite (α τ)] (hinf : FreeConstsInfinite E)
    {t₀ t₁ : Term S α τ₀} (hne : ¬ Conv E t₀ t₁) (hp₀ : PubTerm t₀) (hcl₀ : t₀.varFinset = ∅)
    (hp₁ : PubTerm t₁) (hcl₁ : t₁.varFinset = ∅) (z : α τ₀) :
    ¬ SEquiv E (csFst (sendSystem (α := α) t₀ t₁ z)) (csSnd (sendSystem t₀ t₁ z)) :=
  (not_sEquiv_iff_of_accShape hinf hne hp₀ hcl₀ hp₁ hcl₁ (sysWF_sendSystem hcl₀ hcl₁ z)
      (accShape_sendSystem t₀ t₁ z)).mpr
    ⟨Or.inl (satisfiable_csFst_sendSystem hp₀ hcl₀ z),
      Or.inr ⟨fun _ => Term.var z, rfl, by simp [sendSystem]⟩⟩

end Send

end Specification
