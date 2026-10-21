import Procedure.Correct
import Procedure.Progress
import Procedure.Survive
import Procedure.Pending

/-!
# A weak solution carried to a pruned twin

The equivalence search (`Compute/Leaves.lean`) prunes a phase whose pre-resolved end `Δ` the source
`Γ` subsumes with the renaming taken out (`XSubN Γ Δ`), and tests the equations `Δ` has and `Γ` has
not at every leaf below `Γ` as **pending** equations. Refuting the inclusion at a failing pending
equation (`Tool/Refute.lean`) asks that the equation be `Φ₀`-correct under the leaf's canonical
solution, which `prop:correction` gives at `Δ` for any weak solution of `Δ`. This file carries the
leaf's solution there in two steps, neither of which replays anything:

* **down to the source** — every weak solution of a system a derivation reaches is one of the system
  it started from, with the same assignment (`xStdStar_sound`, the `sound` half of `XReach.trans`
  on its own, since the invariant's other half is not available relative to an arbitrary start);
* **across the subsumption** — a weak solution of the poorer `Γ` is one of the richer `Δ` once the
  records `Δ` has and `Γ` has not are given the values they record (`exists_weak_of_subN`). The
  richer twin agrees with the source away from its slack, and its extra records bind variables
  fresh for the source, a well-formed system introducing each variable once
  (`not_mem_xVars_of_mem_xSolved_xExtras`); so the canonical assignment started from the given one
  and read along the extra records (`canonFrom` on `xExtras`) satisfies the twin, and changes the
  given assignment only at those fresh variables.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Soundness along a derivation, on its own -/

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}

/-- **Every weak solution of a step's target is one of its source**, with the same assignment, which
leaves the parameters alone there too. This is the `hsound`/`hrcOk` half of each case of
`XReach.trans`. -/
theorem xTrans_sound (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) {Γ Γ' : XSystem S α ι}
    (hstep : XTrans R Γ Γ') (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (hrc : RcOk rc Γ') (hsat : XSatBy E R true rc lv Γ') :
    RcOk rc Γ ∧ XSatBy E R true rc lv Γ := by
  classical
  cases hstep with
  | pre h =>
    cases h with
    | @coalesce Γ₁ Γ₂ Γ₃ τ X₁ X₂ t hne =>
      have hS0 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
          = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
      have hS1 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)
          = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.ded X₂ t :: Γ₃ := by simp
      refine ⟨RcOk.mono ?_ hrc, coalesce_sound hne hsat⟩
      rw [xPars_substSo, hS0, hS1]
      exact (xPars_eq_of_replace (it := XItem.ded X₂ t)
        (it' := XItem.solSo X₂ (Term.var X₁)) rfl).subset
    | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
      refine ⟨RcOk.mono ?_ hrc, imitate_sound hpub
        (fun i => ne_of_fresh_ded fun hc => hXs i (mem_xVars_of_mem_xIntro hc)) hsat⟩
      rw [xPars_substSo, xPars_eq_of_insert (xPars_ofFn_ded Xs ts),
        xPars_eq_of_replace (it := XItem.solSo X (.app f hf fun i => .var (Xs i)))
          (it' := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl]
    | @project Γ₁ Γ₂ τ X t M f hf ts μ xs hrule hleg hX hcovt hunif hμ hsupp hxs hnd hfresh =>
      have hrule' : XRule (Γ₁ ++ XItem.solSo X M :: Γ₂) M t := by
        rcases List.mem_append.mp hrule with h1 | h1
        · exact List.mem_append.mpr (Or.inl h1)
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact absurd h2 (by simp)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
      have hp : xPars (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)) ++
          xRecordsFo xs μ) =
          xPars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) := by
        rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_substSo,
          xPars_eq_of_replace (it := XItem.solSo X M)
            (it' := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) rfl]
      have hrc' : RcOk rc (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) :=
        RcOk.mono hp.symm.subset hrc
      exact ⟨hrc', project_sound_records hrule' hleg hX hunif hμ hrc' hsupp hsat⟩
  | main h =>
    cases h with
    | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm =>
      refine ⟨RcOk.mono (le_trans (xPars_subset_of_pub fun υ w hw =>
        forall₂_narrows_pub hnar υ w hw) ?_) hrc,
        narrowing_sound_records hRE hR hunif hnar hμ hsupp hsat⟩
      rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
        xPars_xNorms, Set.union_empty]
    | @constrain Γ₁ Γ₂ τ u v μ xs hunif hμ hsupp hxs =>
      have hp : xPars (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ)
          = xPars (Γ₁ ++ XItem.eq u v :: Γ₂) := by
        rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo, xPars_append,
          xPars_append, xPars_cons_of_par_none rfl, xPars_nil, Set.union_empty,
          xPars_append, xPars_cons_of_par_none rfl]
      exact ⟨RcOk.mono hp.symm.subset hrc, constrain_sound_records hunif hμ hsupp hsat⟩
    | relate X₀ hrule hX₀ =>
      exact ⟨RcOk.mono (by rw [xPars_append]; exact Set.subset_union_left) hrc,
        relate_sound hsat⟩
    | @discard Γ₁ Γ₂ τ M N t hded =>
      exact ⟨RcOk.mono (xPars_eq_of_replace (it := XItem.know M t)
        (it' := XItem.eqn [] N M) rfl).subset hrc, discard_sound hsat⟩
    | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc
        hzfix μ xs hunif hμ hsupp hxs =>
      have hpars : xPars (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ)
          = xPars (Γ₁ ++ Γ₂) := by
        rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo,
          xPars_eq_of_insert (d.xPars_block₁ Ys rcp rcp' r)]
      have hrc' : RcOk rc (Γ₁ ++ Γ₂) := RcOk.mono hpars.symm.subset hrc
      obtain ⟨p, hp, hsub, -⟩ := hr
      exact ⟨hrc', context₁_sound_records hRE hR hproper (d.varFinset_subset_lsVars ⟨p, hp, hsub⟩)
        hrules hfresh hsame (fun q hq => pubClosed_of_pubCst (hzpub q hq)) hzc hzfix hunif hrc'
        hμ hsupp hsat⟩
    | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
        hunif hμ hsupp hxs =>
      have hpars : xPars (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ)
          = xPars (Γ₁ ++ Γ₂) := by
        rw [xPars_append, xPars_xRecordsFo, Set.union_empty, xPars_substFo,
          xPars_eq_of_insert (d.xPars_block₂ Ys rcp ctx')]
      exact ⟨RcOk.mono hpars.symm.subset hrc, context₂_sound_records hμ hsupp hsat⟩

/-- **Along a derivation.** -/
theorem xTransStar_sound (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) {Γ Γ' : XSystem S α ι}
    (hder : XTransStar R Γ Γ') (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (hrc : RcOk rc Γ') (hsat : XSatBy E R true rc lv Γ') :
    RcOk rc Γ ∧ XSatBy E R true rc lv Γ := by
  induction hder with
  | refl => exact ⟨hrc, hsat⟩
  | tail _ hstep ih =>
    obtain ⟨hrc', hsat'⟩ := xTrans_sound hRE hstep rc lv hrc hsat
    exact ih hrc' hsat'

/-- **Along a standard derivation.** -/
theorem xStdStar_sound (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs) {Γ Γ' : XSystem S α ι}
    (hder : XStdStar R Γ Γ') (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ)
    (hrc : RcOk rc Γ') (hsat : XSatBy E R true rc lv Γ') :
    RcOk rc Γ ∧ XSatBy E R true rc lv Γ :=
  xTransStar_sound hRE hder.toTransStar rc lv hrc hsat

end Sound

/-! ## The items of the richer twin that the poorer one lacks -/

section Extras

attribute [local instance] Classical.propDecidable

/-- **The items of `Δ` that are not items of `Γ`**, in `Δ`'s order. -/
noncomputable def xExtras (Δ Γ : XSystem S α ι) : XSystem S α ι :=
  Δ.filter fun it => decide (it ∉ Γ)

theorem mem_xExtras {Δ Γ : XSystem S α ι} {it : XItem S α ι} :
    it ∈ xExtras Δ Γ ↔ it ∈ Δ ∧ it ∉ Γ := by
  rw [xExtras, List.mem_filter, decide_eq_true_iff]

theorem xExtras_append (Δ Γ : XSystem S α ι) (it : XItem S α ι) :
    xExtras (Δ ++ [it]) Γ = xExtras Δ Γ ++ (if it ∈ Γ then [] else [it]) := by
  rw [xExtras, xExtras, List.filter_append]
  congr 1
  by_cases h : it ∈ Γ <;> simp [h]

theorem xExtras_subset {Δ Γ : XSystem S α ι} : ∀ it ∈ xExtras Δ Γ, it ∈ Δ :=
  fun _ h => (mem_xExtras.mp h).1

/-- The variable a record of `σ` binds is one it introduces. -/
theorem XItem.mem_intro_of_solvedSo {it : XItem S α ι} {p : Sigma α}
    (h : XItem.solvedSo it = some p) : p ∈ XItem.intro it := by
  cases it <;> simp_all [XItem.solvedSo, XItem.intro, XItem.bound]

theorem XItem.mem_intro_of_solvedFo {it : XItem S α ι} {p : Sigma α}
    (h : XItem.solvedFo it = some p) : p ∈ XItem.intro it := by
  cases it <;> simp_all [XItem.solvedFo, XItem.intro, XItem.bound]

/-- A record of `σ` publishes nothing and constrains nothing. -/
theorem XItem.par_eq_none_of_solved {it : XItem S α ι} {p : Sigma α}
    (h : XItem.solvedSo it = some p ∨ XItem.solvedFo it = some p) : XItem.par it = none := by
  cases it <;> simp_all [XItem.solvedSo, XItem.solvedFo, XItem.par]

theorem XItem.dedVar_eq_none_of_solved {it : XItem S α ι} {p : Sigma α}
    (h : XItem.solvedSo it = some p ∨ XItem.solvedFo it = some p) : XItem.dedVar it = none := by
  cases it <;> simp_all [XItem.solvedSo, XItem.solvedFo, XItem.dedVar]

/-- A record of `σ` introduces the variable it binds, whichever way that variable is written. -/
theorem XItem.mem_intro_solSo_of_eq {τ : S.Srt} {X : α τ} {M : Term S α τ} {p : Sigma α}
    (h : (⟨p.1, p.2⟩ : Sigma α) = ⟨τ, X⟩) :
    p ∈ XItem.intro (XItem.solSo X M : XItem S α ι) := by
  change XItem.bound (XItem.solSo X M : XItem S α ι) = some p
  rw [XItem.bound, ← h]

theorem XItem.mem_intro_solFo_of_eq {τ : S.Srt} {x : α τ} {t : Val S α ι τ} {p : Sigma α}
    (h : (⟨p.1, p.2⟩ : Sigma α) = ⟨τ, x⟩) : p ∈ XItem.intro (XItem.solFo x t) := by
  change XItem.bound (XItem.solFo x t) = some p
  rw [XItem.bound, ← h]

/-- The variable an item publishes, or constrains, is the one it binds. -/
theorem XItem.bound_of_par_eq {it : XItem S α ι} {p : Sigma α} (h : XItem.par it = some p) :
    XItem.bound it = some p := by
  cases it <;> simp_all [XItem.par, XItem.bound]

theorem XItem.bound_of_dedVar_eq {it : XItem S α ι} {p : Sigma α}
    (h : XItem.dedVar it = some p) : XItem.bound it = some p := by
  cases it <;> simp_all [XItem.dedVar, XItem.bound]

variable [DecidableEq (Sigma α)]

/-- **Two distinct items of a well-formed system introduce nothing in common.** -/
theorem XSysWF.intro_ne_of_ne [Kinds S] {Γ : XSystem S α ι} (h : XSysWF Γ)
    {it it' : XItem S α ι} (hit : it ∈ Γ) (hit' : it' ∈ Γ) (hne : it ≠ it') {p : Sigma α}
    (hp : p ∈ XItem.intro it) (hp' : p ∈ XItem.intro it') : False := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hit
  rcases List.mem_append.mp hit' with hA | hB
  · obtain ⟨C, D, rfl⟩ := List.append_of_mem hA
    exact h.intro_ne (Γ₁ := C) (Γ₂ := D) (Γ₃ := B) (by simp) hp' hp
  · rcases List.mem_cons.mp hB with rfl | hB
    · exact hne rfl
    · obtain ⟨C, D, rfl⟩ := List.append_of_mem hB
      exact h.intro_ne (Γ₁ := A) (Γ₂ := C) (Γ₃ := D) rfl hp hp'

variable [Kinds S]

/-- **A variable in a recipe of a well-formed system is introduced by it**: as a parameter or a
constraint's variable before the recipe, or as a binder of the equation the recipe belongs to. -/
theorem exists_intro_of_mem_recipeVars {Γ : XSystem S α ι} (hwf : XSysWF Γ) {jt : XItem S α ι}
    (hjt : jt ∈ Γ) {p : Sigma α} (hp : p ∈ XItem.recipeVars jt) :
    ∃ it ∈ Γ, p ∈ XItem.intro it ∧
      (XItem.par it = some p ∨ XItem.dedVar it = some p ∨ it = jt) := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hjt
  have hok := hwf.recipesOk_of_eq (Γ₁ := A) (Γ₂ := B) (it := jt) rfl
  have hpar : ∀ q ∈ xPars A, ∃ it ∈ A ++ jt :: B, q ∈ XItem.intro it ∧
      (XItem.par it = some q ∨ XItem.dedVar it = some q ∨ it = jt) := by
    intro q hq
    obtain ⟨it, hit, hq'⟩ := List.mem_map.mp hq
    exact ⟨it, List.mem_append_left _ hit,
      XItem.mem_intro_of_bound (XItem.bound_of_par_eq hq'), Or.inl hq'⟩
  have hded : ∀ q ∈ xDed A, ∃ it ∈ A ++ jt :: B, q ∈ XItem.intro it ∧
      (XItem.par it = some q ∨ XItem.dedVar it = some q ∨ it = jt) := by
    intro q hq
    obtain ⟨it, hit, hq'⟩ := List.mem_map.mp hq
    exact ⟨it, List.mem_append_left _ hit,
      XItem.mem_intro_of_bound (XItem.bound_of_dedVar_eq hq'), Or.inr (Or.inl hq')⟩
  cases jt with
  | know M t =>
    rcases (hok : XRecipeOpen A M).2 (by simpa [XItem.recipeVars] using hp) with h | h
    · exact hpar p h
    · exact hded p h
  | solSo X M =>
    rcases (hok : XRecipeOpen A M).2 (by simpa [XItem.recipeVars] using hp) with h | h
    · exact hpar p h
    · exact hded p h
  | eqn Zs M N =>
    obtain ⟨hM, hN⟩ := (hok : RecipeIn _ M ∧ RecipeIn _ N)
    have hin : p ∈ xPars A ∪ xDed A ∪ {q | q ∈ Zs} := by
      rcases hp with hp | hp
      · exact hM.2 (by simpa using hp)
      · exact hN.2 (by simpa using hp)
    rcases hin with (h | h) | h
    · exact hpar p h
    · exact hded p h
    · exact ⟨XItem.eqn Zs M N, List.mem_append_right _ (List.mem_cons_self ..), h,
        Or.inr (Or.inr rfl)⟩
  | _ => simp [XItem.recipeVars] at hp

/-- **A variable an extra record of the richer twin binds is introduced by the twin and is no
variable of the poorer one**: the poorer system's items are the twin's, and a well-formed system
introduces each variable once and mentions no variable it introduces in a value. -/
theorem not_mem_xVars_of_mem_xSolved_xExtras {Γ Δ : XSystem S α ι} (hwf : XSysWF Δ)
    (hsep : ∀ p ∈ xValVars Δ, p ∉ xIntro Δ) (hsub : ∀ it ∈ Γ, it ∈ Δ) {p : Sigma α}
    (hp : p ∈ xSolvedSo (xExtras Δ Γ) ∨ p ∈ xSolvedFo (xExtras Δ Γ)) :
    p ∈ xIntro Δ ∧ p ∉ xVars Γ := by
  -- the record, an item of the twin that the poorer system has not
  obtain ⟨it₀, hit₀, hp₀, hsol⟩ : ∃ it₀ ∈ xExtras Δ Γ, p ∈ XItem.intro it₀ ∧
      (XItem.solvedSo it₀ = some p ∨ XItem.solvedFo it₀ = some p) := by
    rcases hp with hp | hp
    · obtain ⟨it₀, hit₀, h⟩ := List.mem_map.mp hp
      exact ⟨it₀, hit₀, XItem.mem_intro_of_solvedSo h, Or.inl h⟩
    · obtain ⟨it₀, hit₀, h⟩ := List.mem_map.mp hp
      exact ⟨it₀, hit₀, XItem.mem_intro_of_solvedFo h, Or.inr h⟩
  obtain ⟨hit₀Δ, hit₀Γ⟩ := mem_xExtras.mp hit₀
  refine ⟨Set.mem_iUnion₂.mpr ⟨it₀, hit₀Δ, hp₀⟩, fun hpΓ => ?_⟩
  rcases hpΓ with (hval | hrec) | hintro
  · -- a value of the poorer system is a value of the twin
    obtain ⟨jt, hjt, hpj⟩ := Set.mem_iUnion₂.mp hval
    exact hsep p (Set.mem_iUnion₂.mpr ⟨jt, hsub jt hjt, hpj⟩)
      (Set.mem_iUnion₂.mpr ⟨it₀, hit₀Δ, hp₀⟩)
  · -- a recipe of the poorer system is a recipe of the twin, whose variables the twin introduces
    obtain ⟨jt, hjt, hpj⟩ := Set.mem_iUnion₂.mp hrec
    obtain ⟨it₁, hit₁, hp₁, hcase⟩ := exists_intro_of_mem_recipeVars hwf (hsub jt hjt) hpj
    refine hwf.intro_ne_of_ne hit₀Δ hit₁ (fun heq => ?_) hp₀ hp₁
    subst heq
    rcases hcase with h | h | h
    · rw [XItem.par_eq_none_of_solved hsol] at h
      cases h
    · rw [XItem.dedVar_eq_none_of_solved hsol] at h
      cases h
    · exact hit₀Γ (h ▸ hjt)
  · -- an item of the poorer system introducing it is another item of the twin doing so
    obtain ⟨jt, hjt, hpj⟩ := Set.mem_iUnion₂.mp hintro
    exact hwf.intro_ne_of_ne hit₀Δ (hsub jt hjt) (fun heq => hit₀Γ (heq ▸ hjt)) hp₀ hpj

end Extras

/-! ## The canonical assignment read along the extra records -/

section Canon

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The recipe of a record of a well-formed system mentions only variables the system introduces
before the record.** -/
theorem varFinset_solSo_subset_xIntro {Δ : XSystem S α ι} (hwf : XSysWF Δ) {τ : S.Srt}
    {X : α τ} {M : Term S α τ} (hit : XItem.solSo X M ∈ Δ) :
    ∀ q ∈ M.varFinset, q ∈ xIntro Δ ∧ q ≠ ⟨τ, X⟩ := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hit
  have hok : XRecipeOpen A M := hwf.recipesOk_of_eq (Γ₁ := A) (Γ₂ := B) rfl
  have hb := (hwf.at_pos (Γ₁ := A) (Γ₂ := B) rfl).1
  intro q hq
  have hqA : q ∈ xIntro A := by
    rcases hok.2 (Finset.mem_coe.mpr hq) with h | h
    · exact xBound_subset_xIntro _ (xPars_subset_xBound _ h)
    · exact xBound_subset_xIntro _ (xDed_subset_xBound _ h)
  refine ⟨xIntro_mono (fun _ h => List.mem_append_left _ h) hqA, fun hqX => ?_⟩
  exact hb q (by rw [hqX]; simp [XItem.intro, XItem.bound]) hqA

omit [Kinds S] in
/-- **And the value of a first-order record mentions no variable the system introduces.** -/
theorem vars_solFo_not_mem_xIntro {Δ : XSystem S α ι}
    (hsep : ∀ p ∈ xValVars Δ, p ∉ xIntro Δ) {τ : S.Srt} {x : α τ} {t : Val S α ι τ}
    (hit : XItem.solFo x t ∈ Δ) : ∀ q ∈ Val.vars t, q ∉ xIntro Δ :=
  fun q hq => hsep q (Set.mem_iUnion₂.mpr ⟨_, hit, by rw [XItem.valVars]; exact hq⟩)

/-- **The canonical assignment read along the extra records satisfies them**: each extra record
gives the variable it binds the value it records, the records that follow binding other variables
and mentioning none it binds. -/
theorem canonFrom_xExtras_records {Γ : XSystem S α ι} :
    ∀ {Δ : XSystem S α ι}, XSysWF Δ → (∀ p ∈ xValVars Δ, p ∉ xIntro Δ) →
      ∀ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      (∀ {τ : S.Srt} {X : α τ} {M : Term S α τ}, XItem.solSo X M ∈ xExtras Δ Γ →
        (canonFrom rc lv (xExtras Δ Γ)).1 τ X = M.subst (canonFrom rc lv (xExtras Δ Γ)).1) ∧
      (∀ {τ : S.Srt} {x : α τ} {t : Val S α ι τ}, XItem.solFo x t ∈ xExtras Δ Γ →
        (canonFrom rc lv (xExtras Δ Γ)).2 τ x =
          Val.isubst (canonFrom rc lv (xExtras Δ Γ)).2 t) := by
  intro Δ
  induction Δ using List.reverseRecOn with
  | nil => intro _ _ rc lv; exact ⟨fun h => by simp [xExtras] at h, fun h => by simp [xExtras] at h⟩
  | append_singleton Δ it ih =>
    intro hwf hsep rc lv
    obtain ⟨hwfΔ, hb, -, hr⟩ := hwf.snoc_inv
    have hsepΔ : ∀ p ∈ xValVars Δ, p ∉ xIntro Δ := fun p hp hc =>
      hsep p (xValVars_mono_of_subset (fun _ h => List.mem_append_left _ h) hp)
        (xIntro_mono (fun _ h => List.mem_append_left _ h) hc)
    have hsubΔ : ∀ jt ∈ Δ, jt ∈ Δ ++ [it] := fun _ h => List.mem_append_left _ h
    obtain ⟨ihSo, ihFo⟩ := ih hwfΔ hsepΔ rc lv
    rw [xExtras_append]
    by_cases hitΓ : it ∈ Γ
    · simp only [hitΓ, ↓reduceIte, List.append_nil]
      exact ⟨fun h => ihSo h, fun h => ihFo h⟩
    simp only [hitΓ, ↓reduceIte]
    rw [canonFrom_append]
    set q := canonFrom rc lv (xExtras Δ Γ) with hq
    -- what an earlier extra record binds is bound in `Δ`, so `it` does not bind it
    have hboundSo : ∀ {τ : S.Srt} {X : α τ} {M : Term S α τ}, XItem.solSo X M ∈ xExtras Δ Γ →
        (⟨τ, X⟩ : Sigma α) ∈ xIntro Δ := fun h =>
      Set.mem_iUnion₂.mpr ⟨_, xExtras_subset _ h, by simp [XItem.intro, XItem.bound]⟩
    have hboundFo : ∀ {τ : S.Srt} {x : α τ} {t : Val S α ι τ}, XItem.solFo x t ∈ xExtras Δ Γ →
        (⟨τ, x⟩ : Sigma α) ∈ xIntro Δ := fun h =>
      Set.mem_iUnion₂.mpr ⟨_, xExtras_subset _ h, by simp [XItem.intro, XItem.bound]⟩
    refine ⟨fun {τ X M} hmem => ?_, fun {τ x t} hmem => ?_⟩
    · rcases List.mem_append.mp hmem with hmem' | hmem'
      · -- an earlier record
        have hXΔ := hboundSo hmem'
        have hMΔ : ∀ r ∈ M.varFinset, r ∈ xIntro Δ := fun r hr =>
          (varFinset_solSo_subset_xIntro hwfΔ (xExtras_subset _ hmem') r hr).1
        have hih := ihSo hmem'
        clear hmem
        cases it with
        | solSo Y N =>
          have hne : ∀ r ∈ xIntro Δ, r ≠ ⟨_, Y⟩ := fun r hr heq =>
            hb _ (by rw [heq]; simp [XItem.intro, XItem.bound]) hr
          rw [canonStep_solSo_fst, updT_of_ne _ _ _ _ (hne _ hXΔ), hih]
          exact Term.subst_congr fun r hr => (updT_of_ne _ _ _ _ (hne r (hMΔ r hr))).symm
        | _ => exact hih
      · -- the record is `it` itself
        rw [List.mem_singleton] at hmem'
        clear hmem
        subst hmem'
        rw [canonStep_solSo_fst, updT_self]
        have hN : XRecipeOpen Δ M := hr
        refine Term.subst_congr fun r hr => ?_
        have hrΔ : r ∈ xIntro Δ := by
          rcases hN.2 (Finset.mem_coe.mpr hr) with h | h
          · exact xBound_subset_xIntro _ (xPars_subset_xBound _ h)
          · exact xBound_subset_xIntro _ (xDed_subset_xBound _ h)
        exact (updT_of_ne _ _ _ _ fun heq => hb _ (XItem.mem_intro_solSo_of_eq heq) hrΔ).symm
    · rcases List.mem_append.mp hmem with hmem' | hmem'
      · have hxΔ := hboundFo hmem'
        have htΔ : ∀ r ∈ Val.vars t, r ∉ xIntro (Δ ++ [it]) :=
          vars_solFo_not_mem_xIntro hsep (hsubΔ _ (xExtras_subset _ hmem'))
        have hih := ihFo hmem'
        clear hmem
        cases it with
        | solFo y s =>
          have hne : (⟨_, x⟩ : Sigma α) ≠ ⟨_, y⟩ := fun heq =>
            hb _ (XItem.mem_intro_solFo_of_eq heq) hxΔ
          rw [canonStep_solFo_snd, updSubst_of_ne _ _ _ _ hne, hih]
          refine isubst_congr_of_vars fun r hr => ?_
          refine (updSubst_of_ne _ _ _ _ fun heq => htΔ r hr ?_).symm
          rw [xIntro_append]
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.mem_singleton_self _,
            XItem.mem_intro_solFo_of_eq heq⟩)
        | _ => exact hih
      · rw [List.mem_singleton] at hmem'
        clear hmem
        subst hmem'
        rw [canonStep_solFo_snd, updSubst_self]
        have hs : ∀ r ∈ Val.vars t, r ∉ xIntro (Δ ++ [XItem.solFo x t]) :=
          vars_solFo_not_mem_xIntro hsep (List.mem_append_right _ (List.mem_singleton_self _))
        refine isubst_congr_of_vars fun r hr => ?_
        refine (updSubst_of_ne _ _ _ _ fun heq => hs r hr ?_).symm
        rw [xIntro_append]
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨_, List.mem_singleton_self _,
          XItem.mem_intro_solFo_of_eq heq⟩)

end Canon

/-! ## The transfer -/

section Transfer

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α}

/-- **A weak solution of the poorer twin is one of the richer, once the extra records are read**:
the canonical assignment started from it and read along the records the richer twin has and the
poorer has not satisfies the richer twin and leaves the parameters alone. It changes the given
assignment only at the variables those records bind (`canonFrom_rc_of_not_mem`,
`canonFrom_lv_of_not_mem`), which are fresh for the poorer twin
(`not_mem_xVars_of_mem_xSolved_xExtras`). -/
theorem exists_weak_of_subN {Γ Δ : XSystem S α ι} (hwf : XSysWF Δ)
    (hsep : ∀ p ∈ xValVars Δ, p ∉ xIntro Δ) (hsub : XSubN Γ Δ) {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hrc : RcOk rc Γ) (hsat : XSatBy E R true rc lv Γ) :
    RcOk (canonFrom rc lv (xExtras Δ Γ)).1 Δ ∧
      XSatBy E R true (canonFrom rc lv (xExtras Δ Γ)).1 (canonFrom rc lv (xExtras Δ Γ)).2 Δ := by
  set q := canonFrom rc lv (xExtras Δ Γ) with hq
  have hfreshSo : ∀ p ∈ xVars Γ, p ∉ xSolvedSo (xExtras Δ Γ) := fun p hp hc =>
    (not_mem_xVars_of_mem_xSolved_xExtras hwf hsep hsub.subset (Or.inl hc)).2 hp
  have hfreshFo : ∀ p ∈ xVars Γ, p ∉ xSolvedFo (xExtras Δ Γ) := fun p hp hc =>
    (not_mem_xVars_of_mem_xSolved_xExtras hwf hsep hsub.subset (Or.inr hc)).2 hp
  have hrcΓ : ∀ p ∈ xVars Γ, q.1 p.1 p.2 = rc p.1 p.2 := fun p hp =>
    canonFrom_rc_of_not_mem (hfreshSo p hp)
  have hlvΓ : ∀ p ∈ xVars Γ, q.2 p.1 p.2 = lv p.1 p.2 := fun p hp =>
    canonFrom_lv_of_not_mem (hfreshFo p hp)
  -- the poorer twin is still satisfied, the assignment unchanged where it reads it
  have hsatΓ : XSatBy E R true q.1 q.2 Γ := XSatBy.congr_lv hlvΓ (XSatBy.congr_rc hrcΓ hsat)
  have hfacts : xFacts q.1 q.2 Δ = xFacts q.1 q.2 Γ := by
    rw [← xFacts_xDropSlack q.1 q.2 Δ, ← xFacts_xDropSlack q.1 q.2 Γ, hsub.1]
  obtain ⟨hrecSo, hrecFo⟩ := canonFrom_xExtras_records (Γ := Γ) hwf hsep rc lv
  refine ⟨fun p hp => ?_, ?_⟩
  · have hpΓ : p ∈ xPars Γ := by rwa [xPars_congr hsub.1]
    rw [hrcΓ p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hpΓ)))]
    exact hrc p hpΓ
  · refine xRunsFrom_dropSlack hfacts Δ Γ [] [] hsub.1.symm rfl (fun it hit hslack => ?_) hsatΓ
    by_cases hitΓ : it ∈ Γ
    · obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem hsatΓ it hitΓ
      exact xItemOk_slack_congr_pre hslack (xItemOk_congr_facts hfacts.symm hok)
    · have hmem : it ∈ xExtras Δ Γ := mem_xExtras.mpr ⟨hit, hitΓ⟩
      cases it with
      | norm t => trivial
      | eqn Zs M N => trivial
      | solSo X M => exact hrecSo hmem
      | solFo x t =>
        change Val.Eqv E (q.2 _ x) (Val.isubst q.2 t)
        rw [hrecFo hmem]
        exact Val.Eqv.refl _
      | _ => simp [XItem.isSlack] at hslack

end Transfer

end Procedure
