import Procedure.Marking
import Procedure.Vnps

/-!
# The rules keep a system marked (§4.3)

`Procedure/Marking.lean` says what it is for a system to respect §4.1's three kinds of unknown; this
file is the invariant: a rule of the procedure hands the system it produces a marking the system
respects.

For the rules that invent nothing the marking is the one they started from. `Imitate` is the rule
that invents second-order variables — the constraints `X₁ ⊩ t₁, …, Xₙ ⊩ tₙ` it inserts ask for fresh
ones — and the thesis' typing discipline says which kind they are: second-order, since the recipe
the step records, `X ↦ f(X₁,…,Xₙ)`, is a recipe over them. So the marking of the new system is the
old one *extended* at them (`updSo`), and nothing else moves: the values are untouched, and the
recipes have only the resolved variable replaced.

What makes this work is that the fresh variables are fresh for **every** variable the system
mentions, values included (`xVars`), which is what §4.1's "variable fraîche" means — freshness for
the variables the system *binds* would let a step's new second-order variable be a first-order
variable of some value, and the three kinds would mix.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

section MarkInv

/-- **The marking with a set of variables made second-order**: what a rule that invents fresh
second-order variables hands to the system it produces. -/
noncomputable def updSo (mk : Marking S α) (Ys : Set (Sigma α)) : Marking S α := fun p =>
  haveI : Decidable (p ∈ Ys) := Classical.propDecidable _
  if p ∈ Ys then VKind.so else mk p

theorem isSo_updSo {mk : Marking S α} {Ys : Set (Sigma α)} {p : Sigma α} (h : p ∈ Ys) :
    IsSo (updSo mk Ys) p := by
  classical
  simp [updSo, IsSo, h]

theorem updSo_of_not_mem {mk : Marking S α} {Ys : Set (Sigma α)} {p : Sigma α} (h : p ∉ Ys) :
    updSo mk Ys p = mk p := by
  classical
  simp [updSo, h]

/-- The three kinds read only the marking's value at the variable, so they travel along an
agreement. -/
theorem isFo_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsFo mk p) :
    IsFo mk' p := by
  rw [IsFo, h]
  exact hp

theorem isSo_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsSo mk p) :
    IsSo mk' p := by
  rw [IsSo, h]
  exact hp

theorem isPar_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsPar mk p) :
    IsPar mk' p := by
  rw [IsPar, h]
  exact hp

variable [DecidableEq (Sigma α)]

/-- **Imitate keeps a system marked**, the fresh constraints it inserts asking for second-order
variables: they are fresh for every variable the system mentions, so no condition of the old marking
speaks of them, and the marking extended at them is the one the new system respects. -/
theorem xMarked_imitate {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {f : S.Op} {hf : S.resSort f = τ} {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂))
    (hmk : XMarked mk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XMarked (updSo mk {p : Sigma α | ∃ i, p = ⟨S.argSort f i, Xs i⟩})
      (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ₂)) := by
  classical
  set Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  set M : Term S α τ := Term.app f hf fun i => Term.var (Xs i) with hM
  set Ys : Set (Sigma α) := {p : Sigma α | ∃ i, p = ⟨S.argSort f i, Xs i⟩} with hYs
  set mk' : Marking S α := updSo mk Ys with hmk'
  -- the marking has not moved at any variable the old system mentions
  have hagree : ∀ p ∈ xVars Γ, mk' p = mk p := by
    intro p hp
    refine updSo_of_not_mem fun hc => ?_
    obtain ⟨i, rfl⟩ := hc
    exact hXs i hp
  have hXso : ∀ i, IsSo mk' (⟨S.argSort f i, Xs i⟩ : Sigma α) :=
    fun i => isSo_updSo ⟨i, rfl⟩
  have hMso : ∀ p ∈ M.varFinset, IsSo mk' p := by
    intro p hp
    rw [hM, Term.varFinset_app, Finset.mem_biUnion] at hp
    obtain ⟨i, -, hp⟩ := hp
    rw [Term.varFinset_var, Finset.mem_singleton] at hp
    rw [hp]
    exact hXso i
  -- the resolved constraint, and the item the step puts in its place
  have hXded : XItem.ded X (fun j => Term.app f hf fun i => ts i j) ∈ Γ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- where an item of the new system comes from
  have hfrom : ∀ it' ∈ xSubstSo (oneSubst X M)
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++ XItem.solSo X M :: Γ₂),
      ∃ jt, it' = XItem.substSo (oneSubst X M) jt ∧
        (jt ∈ Γ ∨ (∃ i, jt = XItem.ded (Xs i) (ts i)) ∨ jt = XItem.solSo X M) := by
    intro it' hit'
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
    refine ⟨jt, rfl, ?_⟩
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        exact Or.inr (Or.inl ⟨i, rfl⟩)
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
  refine ⟨fun it' hit' p hp => ?_, fun it' hit' p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun Zs hZs p hp => ?_⟩
  · -- the values are the old ones, and the new constraints' are parts of the resolved one's
    obtain ⟨jt, rfl, hcase⟩ := hfrom _ hit'
    rw [XItem.valVars_substSo] at hp
    rcases hcase with hj | ⟨i, rfl⟩ | rfl
    · exact isFo_of_eq (hagree p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hj hp)))
        (hmk.vals jt hj p hp)
    · have hpv : p ∈ XItem.valVars (XItem.ded X (fun j => Term.app f hf fun i => ts i j)) := by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        rw [Finset.mem_coe] at hj ⊢
        rw [Term.varFinset_app, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, hj⟩
      exact isFo_of_eq (hagree p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hXded hpv)))
        (hmk.vals _ hXded p hpv)
    · exact absurd hp (by simp [XItem.valVars])
  · -- the recipes are the old ones with the resolved variable replaced
    obtain ⟨jt, rfl, hcase⟩ := hfrom _ hit'
    have hsrc : ∃ q ∈ XItem.recipeVars jt, p ∈ (oneSubst X M q.1 q.2).varFinset := by
      cases jt with
      | know N t =>
        rw [XItem.substSo, XItem.recipeVars, Finset.mem_coe, Term.varFinset_subst,
          Finset.mem_biUnion] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        exact ⟨q, Finset.mem_coe.mpr hq, hpq⟩
      | eqn Zs' N₁ N₂ =>
        rw [XItem.substSo, XItem.recipeVars, Set.mem_union] at hp
        rcases hp with hp | hp
        · rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hp
          obtain ⟨q, hq, hpq⟩ := hp
          exact ⟨q, Or.inl (Finset.mem_coe.mpr hq), hpq⟩
        · rw [Finset.mem_coe, Term.varFinset_subst, Finset.mem_biUnion] at hp
          obtain ⟨q, hq, hpq⟩ := hp
          exact ⟨q, Or.inr (Finset.mem_coe.mpr hq), hpq⟩
      | solSo Y N =>
        rw [XItem.substSo, XItem.recipeVars, Finset.mem_coe, Term.varFinset_subst,
          Finset.mem_biUnion] at hp
        obtain ⟨q, hq, hpq⟩ := hp
        exact ⟨q, Finset.mem_coe.mpr hq, hpq⟩
      | _ => exact absurd hp (by simp [XItem.substSo, XItem.recipeVars])
    obtain ⟨q, hq, hpq⟩ := hsrc
    by_cases hqX : q = (⟨τ, X⟩ : Sigma α)
    · -- the resolved variable receives the recipe over the fresh ones
      subst hqX
      rw [oneSubst_self] at hpq
      exact Or.inl (hMso p hpq)
    · rw [oneSubst_of_ne X M q.2 hqX, Term.varFinset_var, Finset.mem_singleton] at hpq
      have hpq' : p = q := hpq
      subst hpq'
      rcases hcase with hj | ⟨i, rfl⟩ | rfl
      · have hag := hagree p (mem_xVars_of_mem_recipeVars hj hq)
        exact (hmk.recipes jt hj p hq).imp (isSo_of_eq hag) (isPar_of_eq hag)
      · exact absurd hq (by simp [XItem.recipeVars])
      · refine Or.inl (hMso p ?_)
        rw [XItem.recipeVars] at hq
        exact Finset.mem_coe.mp hq
  · -- nothing new is published
    obtain ⟨jt, hjt, hpar⟩ := List.mem_map.mp hp
    obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.par_substSo] at hpar
    have hkΓ : kt ∈ Γ := by
      rcases List.mem_append.mp hkt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact List.mem_append_left _ hj
        · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
          exact absurd hpar (by simp [XItem.par])
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact absurd hpar (by simp [XItem.par])
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    have hpΓ : p ∈ xPars Γ := List.mem_map.mpr ⟨kt, hkΓ, hpar⟩
    exact isPar_of_eq
      (hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xPars_subset_xBound _ hpΓ))))
      (hmk.pars p hpΓ)
  · -- and the constraints are the old ones, minus the resolved one, plus the fresh ones
    obtain ⟨jt, hjt, hded⟩ := List.mem_map.mp hp
    obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
    rw [XItem.dedVar_substSo] at hded
    rcases List.mem_append.mp hkt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · have hpΓ : p ∈ xDed Γ := List.mem_map.mpr ⟨kt, List.mem_append_left _ hj, hded⟩
        exact isSo_of_eq
          (hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))))
          (hmk.deds p hpΓ)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        obtain rfl : p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := (Option.some.inj hded).symm
        exact hXso i
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd hded (by simp [XItem.dedVar])
      · have hpΓ : p ∈ xDed Γ :=
          List.mem_map.mpr ⟨kt, List.mem_append_right _ (List.mem_cons_of_mem _ hj), hded⟩
        exact isSo_of_eq
          (hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))))
          (hmk.deds p hpΓ)
  · -- the equations keep their binders
    obtain ⟨υ, N₁, N₂, hmem⟩ := hZs
    obtain ⟨kt, hkt, heq⟩ := List.mem_map.mp hmem
    have hkeqn : ∃ (N₁' N₂' : Term S α υ), kt = XItem.eqn Zs N₁' N₂' := by
      cases kt with
      | eqn Zs' M₁ M₂ =>
        have heq' : XItem.eqn Zs' (M₁.subst (oneSubst X M)) (M₂.subst (oneSubst X M))
            = XItem.eqn Zs N₁ N₂ := heq
        rw [XItem.eqn.injEq] at heq'
        obtain ⟨rfl, rfl, -, -⟩ := heq'
        exact ⟨M₁, M₂, rfl⟩
      | _ => exact absurd heq (by simp [XItem.substSo])
    obtain ⟨N₁', N₂', rfl⟩ := hkeqn
    have hkΓ : XItem.eqn Zs N₁' N₂' ∈ Γ := by
      rcases List.mem_append.mp hkt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact List.mem_append_left _ hj
        · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hj
          exact absurd hi (by simp)
      · rcases List.mem_cons.mp hj with heq' | hj
        · exact absurd heq' (by simp)
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
    have hZsΓ : Zs ∈ xBinders Γ := ⟨υ, N₁', N₂', hkΓ⟩
    refine isSo_of_eq (hagree p (mem_xVars_of_mem_xIntro (Set.mem_biUnion hkΓ ?_)))
      (hmk.binders Zs hZsΓ p hp)
    rw [XItem.intro]
    exact hp

end MarkInv

end Procedure
