import Procedure.Marking
import Procedure.Vnps

/-!
# The rules keep a system marked (§4.3)

`Procedure/Marking.lean` says what it is for a system to respect §4.1's kinds of unknown; this file
is the invariant: a rule of the procedure hands the system it produces a marking the system
respects, and an initial system has one to start with.

For the rules that invent nothing — `Coalesce`, `Project`, `Constrain`, `Discard` — the marking is
the one they started from. The others extend it, and in exactly two ways:

* **at the variables they invent**, which are second-order (`updSo`): the constraints
  `X₁ ▷? t₁, …, Xₙ ▷? tₙ` of `Imitate`, the constraint `X₀ ▷? t₀` of `Relate`, and the `Yᵢ`, `Z_j`
  the `Context` rules open at their decomposition's variable holes. The thesis' typing discipline
  says which kind they are: the recipes the steps record — `X ↦ f(X₁,…,Xₙ)`, `X₀ ⋈ M₀`, `D[M,Y,Z]` —
  are recipes over them;
* **at the variables of the rewrite rule they use**, which are first-order (`updFo`): `Narrowing`
  puts the rule's right-hand side inside the values and records its arguments as reduced, and the
  `Context` rules put the terms their holes hold into the constraints they insert, the normalisation
  conditions they record and — for `Context-1` — the value of the rule they derive.

What makes this work is that those variables are fresh for **every** variable the system mentions,
values included (`xVars`), which is what §4.1's "variable fraîche" means: freshness for the
variables the system *binds* would let a step's new second-order variable be a first-order variable
of some value, and the kinds would mix. The same freshness keeps the two extensions apart.

Along a derivation the invariant reads as an existential — a reachable system has *a* marking, not
the one it started from (`exists_xMarked_of_reachable`). `xVars` does not grow monotonically: a
`Narrowing` step can erase a variable from every value, so a later step may pick that name again for
a variable of another kind, and no single marking need fit every system of a derivation.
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
theorem isVal_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsVal mk p) :
    IsVal mk' p := by
  rw [IsVal, h]
  exact hp

theorem isRcp_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsRcp mk p) :
    IsRcp mk' p := by
  rw [IsRcp, h]
  exact hp

theorem isSo_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsSo mk p) :
    IsSo mk' p := by
  rw [IsSo, h]
  exact hp

theorem isPar_of_eq {mk mk' : Marking S α} {p : Sigma α} (h : mk' p = mk p) (hp : IsPar mk p) :
    IsPar mk' p := by
  rw [IsPar, h]
  exact hp

/-- **The marking with a set of variables made first-order**: what a rule that brings in a rewrite
rule's own variables hands to the system it produces. -/
noncomputable def updFo (mk : Marking S α) (Ys : Set (Sigma α)) : Marking S α := fun p =>
  haveI : Decidable (p ∈ Ys) := Classical.propDecidable _
  if p ∈ Ys then VKind.fo else mk p

theorem isVal_updFo {mk : Marking S α} {Ys : Set (Sigma α)} {p : Sigma α} (h : p ∈ Ys) :
    IsVal (updFo mk Ys) p := by
  classical
  simp [updFo, IsVal, h]

theorem updFo_of_not_mem {mk : Marking S α} {Ys : Set (Sigma α)} {p : Sigma α} (h : p ∉ Ys) :
    updFo mk Ys p = mk p := by
  classical
  simp [updFo, h]

/-- An equation of a system whose recipes are substituted binds what an equation of the system
binds. -/
theorem exists_eqn_substSo {ρ : Subst S α α} {jt : XItem S α ι} {Zs : List (Sigma α)} {υ : S.Srt}
    {M N : Term S α υ} (h : XItem.substSo ρ jt = XItem.eqn Zs M N) :
    ∃ M' N' : Term S α υ, jt = XItem.eqn Zs M' N' := by
  cases jt with
  | eqn Zs' M₁ M₂ =>
    have h' : XItem.eqn Zs' (M₁.subst ρ) (M₂.subst ρ) = XItem.eqn Zs M N := h
    rw [XItem.eqn.injEq] at h'
    obtain ⟨rfl, rfl, -, -⟩ := h'
    exact ⟨M₁, M₂, rfl⟩
  | _ => exact absurd h (by simp [XItem.substSo])

/-- And a first-order substitution leaves the equations alone. -/
theorem eq_eqn_substFo {μ : Subst S α α} {jt : XItem S α ι} {Zs : List (Sigma α)} {υ : S.Srt}
    {M N : Term S α υ} (h : XItem.substFo μ jt = XItem.eqn Zs M N) : jt = XItem.eqn Zs M N := by
  cases jt with
  | eqn Zs' M₁ M₂ =>
    have h' : XItem.eqn Zs' M₁ M₂ = XItem.eqn Zs M N := h
    exact h'
  | _ => exact absurd h (by simp [XItem.substFo])

/-- And an equation is left alone. -/
theorem XItem.eqn_narrows {ρ₀ : ElemRepl S α} {it : XItem S α ι} {Zs : List (Sigma α)}
    {υ : S.Srt} {M N : Term S α υ} (h : XItem.Narrows ρ₀ it (XItem.eqn Zs M N)) :
    it = XItem.eqn Zs M N := by
  cases h with
  | eqn Zs' M' N' => rfl

variable [DecidableEq (Sigma α)]

/-- **The marking read item by item**, which is how each rule checks it: the three conditions on the
variables a single item mentions, and the two on what it introduces. -/
theorem xMarked_of_items {mk : Marking S α} {Γ : XSystem S α ι}
    (h : ∀ it ∈ Γ, (∀ p ∈ XItem.valVars it, IsVal mk p) ∧
      (∀ p ∈ XItem.recipeVars it, IsRcp mk p ∨ IsPar mk p) ∧
      (∀ p : Sigma α, XItem.par it = some p → IsPar mk p) ∧
      (∀ p : Sigma α, XItem.dedVar it = some p → IsRcp mk p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), it = XItem.eqn Zs M N →
        ∀ p ∈ Zs, IsSo mk p) :
    XMarked mk Γ where
  vals := fun it hit => (h it hit).1
  recipes := fun it hit => (h it hit).2.1
  pars := fun p hp => by
    obtain ⟨it, hit, hpar⟩ := List.mem_map.mp hp
    exact (h it hit).2.2.1 p hpar
  deds := fun p hp => by
    obtain ⟨it, hit, hded⟩ := List.mem_map.mp hp
    exact (h it hit).2.2.2.1 p hded
  binders := fun Zs hZs p hp => by
    obtain ⟨υ, M, N, hmem⟩ := hZs
    exact (h _ hmem).2.2.2.2 Zs υ M N rfl p hp

/-- The variables an item of a system mentions are variables the system mentions. -/
theorem mem_xVars_of_valVars {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : p ∈ XItem.valVars it) : p ∈ xVars Γ :=
  mem_xVars_of_mem_xValVars (Set.mem_biUnion hit hp)

theorem mem_xVars_of_par {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : XItem.par it = some p) : p ∈ xVars Γ :=
  mem_xVars_of_mem_xIntro
    (xBound_subset_xIntro _ (xPars_subset_xBound _ (List.mem_map.mpr ⟨it, hit, hp⟩)))

theorem mem_xVars_of_dedVar {Γ : XSystem S α ι} {it : XItem S α ι} (hit : it ∈ Γ) {p : Sigma α}
    (hp : XItem.dedVar it = some p) : p ∈ xVars Γ :=
  mem_xVars_of_mem_xIntro
    (xBound_subset_xIntro _ (xDed_subset_xBound _ (List.mem_map.mpr ⟨it, hit, hp⟩)))

/-- **A marking extended twice agrees with the old one** wherever both extensions are fresh: this
is what the `Context` rules hand the system they produce. -/
theorem agree_updSo_updFo {mk : Marking S α} {Γ : XSystem S α ι} {L Yset : Set (Sigma α)}
    (hY : ∀ p ∈ Yset, p ∉ xVars Γ) (hL : ∀ p ∈ L, p ∉ xVars Γ) :
    ∀ p ∈ xVars Γ, updSo (updFo mk L) Yset p = mk p := fun p hp => by
  rw [updSo_of_not_mem fun hc => hY p hc hp, updFo_of_not_mem fun hc => hL p hc hp]

/-- **Where the variables of a substituted recipe come from.** -/
theorem exists_recipeVars_substSo {ρ : Subst S α α} {it : XItem S α ι} {p : Sigma α}
    (hp : p ∈ XItem.recipeVars (XItem.substSo ρ it)) :
    ∃ q ∈ XItem.recipeVars it, p ∈ (ρ q.1 q.2).varFinset := by
  cases it with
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


/-- **An item of the old system, its recipes substituted, still respects the marking** — as soon as
the record's images at its recipe variables do, and the marking has not moved at the variables the
system mentions. This is the core every rule reuses. -/
theorem xMarkedItem_substSo {mk mk' : Marking S α} {Γ : XSystem S α ι} {ρ : Subst S α α}
    (hmk : XMarked mk Γ) (hagree : ∀ p ∈ xVars Γ, mk' p = mk p) {jt : XItem S α ι} (hj : jt ∈ Γ)
    (hρ : ∀ q ∈ XItem.recipeVars jt, ∀ p ∈ (ρ q.1 q.2).varFinset, IsRcp mk' p ∨ IsPar mk' p) :
    (∀ p ∈ XItem.valVars (XItem.substSo ρ jt), IsVal mk' p) ∧
      (∀ p ∈ XItem.recipeVars (XItem.substSo ρ jt), IsRcp mk' p ∨ IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.par (XItem.substSo ρ jt) = some p → IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.dedVar (XItem.substSo ρ jt) = some p → IsRcp mk' p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.substSo ρ jt = XItem.eqn Zs M N → ∀ p ∈ Zs, IsSo mk' p := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hpar => ?_, fun p hded => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · rw [XItem.valVars_substSo] at hp
    exact isVal_of_eq (hagree p (mem_xVars_of_valVars hj hp)) (hmk.vals jt hj p hp)
  · obtain ⟨q, hq, hpq⟩ := exists_recipeVars_substSo hp
    exact hρ q hq p hpq
  · rw [XItem.par_substSo] at hpar
    exact isPar_of_eq (hagree p (mem_xVars_of_par hj hpar))
      (hmk.pars p (List.mem_map.mpr ⟨jt, hj, hpar⟩))
  · rw [XItem.dedVar_substSo] at hded
    exact isRcp_of_eq (hagree p (mem_xVars_of_dedVar hj hded))
      (hmk.deds p (List.mem_map.mpr ⟨jt, hj, hded⟩))
  · obtain ⟨M', N', rfl⟩ := exists_eqn_substSo heq
    refine isSo_of_eq (hagree p (mem_xVars_of_mem_xIntro (Set.mem_biUnion hj ?_)))
      (hmk.binders Zs ⟨υ, M', N', hj⟩ p hp)
    rw [XItem.intro]
    exact hp

/-- **And the same when the values are substituted too**, as soon as the unifier's images at its
value variables are first-order. -/
theorem xMarkedItem_substFoSo {mk mk' : Marking S α} {Γ : XSystem S α ι} {ρ μ : Subst S α α}
    (hmk : XMarked mk Γ) (hagree : ∀ p ∈ xVars Γ, mk' p = mk p) {jt : XItem S α ι} (hj : jt ∈ Γ)
    (hρ : ∀ q ∈ XItem.recipeVars jt, ∀ p ∈ (ρ q.1 q.2).varFinset, IsRcp mk' p ∨ IsPar mk' p)
    (hμ : ∀ q ∈ XItem.valVars jt, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk' p) :
    (∀ p ∈ XItem.valVars (XItem.substFo μ (XItem.substSo ρ jt)), IsVal mk' p) ∧
      (∀ p ∈ XItem.recipeVars (XItem.substFo μ (XItem.substSo ρ jt)), IsRcp mk' p ∨ IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.par (XItem.substFo μ (XItem.substSo ρ jt)) = some p → IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.dedVar (XItem.substFo μ (XItem.substSo ρ jt)) = some p →
        IsRcp mk' p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.substFo μ (XItem.substSo ρ jt) = XItem.eqn Zs M N → ∀ p ∈ Zs, IsSo mk' p := by
  obtain ⟨hv, hr, hpa, hde, hbi⟩ := xMarkedItem_substSo hmk hagree hj hρ
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hpar => ?_, fun p hded => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    rw [XItem.valVars_substSo] at hq
    exact hμ q hq p (Finset.mem_coe.mp hpq)
  · refine hr p ?_
    cases jt <;>
      first
        | (exfalso; simp only [XItem.substSo, XItem.substFo, XItem.recipeVars] at hp; exact hp)
        | simpa [XItem.substSo, XItem.substFo, XItem.recipeVars] using hp
  · rw [XItem.par_substFo] at hpar
    exact hpa p hpar
  · rw [XItem.dedVar_substFo] at hded
    exact hde p hded
  · exact hbi Zs υ M N (eq_eqn_substFo heq) p hp

/-- **An item of the old system, unchanged, still respects the marking.** -/
theorem xMarkedItem_of_mem {mk mk' : Marking S α} {Γ : XSystem S α ι} (hmk : XMarked mk Γ)
    (hagree : ∀ p ∈ xVars Γ, mk' p = mk p) {it : XItem S α ι} (hit : it ∈ Γ) :
    (∀ p ∈ XItem.valVars it, IsVal mk' p) ∧
      (∀ p ∈ XItem.recipeVars it, IsRcp mk' p ∨ IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.par it = some p → IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.dedVar it = some p → IsRcp mk' p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), it = XItem.eqn Zs M N →
        ∀ p ∈ Zs, IsSo mk' p := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hpar => ?_, fun p hded => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · exact isVal_of_eq (hagree p (mem_xVars_of_valVars hit hp)) (hmk.vals it hit p hp)
  · have hag := hagree p (mem_xVars_of_mem_recipeVars hit hp)
    exact (hmk.recipes it hit p hp).imp (isRcp_of_eq hag) (isPar_of_eq hag)
  · exact isPar_of_eq (hagree p (mem_xVars_of_par hit hpar))
      (hmk.pars p (List.mem_map.mpr ⟨it, hit, hpar⟩))
  · exact isRcp_of_eq (hagree p (mem_xVars_of_dedVar hit hded))
      (hmk.deds p (List.mem_map.mpr ⟨it, hit, hded⟩))
  · subst heq
    refine isSo_of_eq (hagree p (mem_xVars_of_mem_xIntro (Set.mem_biUnion hit ?_)))
      (hmk.binders Zs ⟨υ, M, N, hit⟩ p hp)
    rw [XItem.intro]
    exact hp

/-- **And with its values substituted**, as soon as the unifier's images at them are
first-order. -/
theorem xMarkedItem_substFo {mk mk' : Marking S α} {Γ : XSystem S α ι} {μ : Subst S α α}
    (hmk : XMarked mk Γ) (hagree : ∀ p ∈ xVars Γ, mk' p = mk p) {jt : XItem S α ι} (hj : jt ∈ Γ)
    (hμ : ∀ q ∈ XItem.valVars jt, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk' p) :
    (∀ p ∈ XItem.valVars (XItem.substFo μ jt), IsVal mk' p) ∧
      (∀ p ∈ XItem.recipeVars (XItem.substFo μ jt), IsRcp mk' p ∨ IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.par (XItem.substFo μ jt) = some p → IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.dedVar (XItem.substFo μ jt) = some p → IsRcp mk' p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.substFo μ jt = XItem.eqn Zs M N → ∀ p ∈ Zs, IsSo mk' p := by
  obtain ⟨hv, hr, hpa, hde, hbi⟩ := xMarkedItem_of_mem hmk hagree hj
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hpar => ?_, fun p hded => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact hμ q hq p (Finset.mem_coe.mp hpq)
  · refine hr p ?_
    cases jt <;>
      first
        | (exfalso; simp only [XItem.substFo, XItem.recipeVars] at hp; exact hp)
        | simpa [XItem.substFo, XItem.recipeVars] using hp
  · rw [XItem.par_substFo] at hpar
    exact hpa p hpar
  · rw [XItem.dedVar_substFo] at hded
    exact hde p hded
  · exact hbi Zs υ M N (eq_eqn_substFo heq) p hp

/-- **And a new item's conditions survive the substitution of its values**, as soon as the
unifier's images at first-order variables are first-order. This is the half of
`xMarkedItem_substFo` that does not read the item off the old system, which is what the rules that
insert a block of new items need. -/
theorem xMarkedItem_substFo_of_item {mk : Marking S α} {μ : Subst S α α} {jt : XItem S α ι}
    (hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk q → IsVal mk p)
    (hv : ∀ p ∈ XItem.valVars jt, IsVal mk p)
    (hr : ∀ p ∈ XItem.recipeVars jt, IsRcp mk p ∨ IsPar mk p)
    (hpa : ∀ p : Sigma α, XItem.par jt = some p → IsPar mk p)
    (hde : ∀ p : Sigma α, XItem.dedVar jt = some p → IsRcp mk p)
    (hbi : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), jt = XItem.eqn Zs M N →
      ∀ p ∈ Zs, IsSo mk p) :
    (∀ p ∈ XItem.valVars (XItem.substFo μ jt), IsVal mk p) ∧
      (∀ p ∈ XItem.recipeVars (XItem.substFo μ jt), IsRcp mk p ∨ IsPar mk p) ∧
      (∀ p : Sigma α, XItem.par (XItem.substFo μ jt) = some p → IsPar mk p) ∧
      (∀ p : Sigma α, XItem.dedVar (XItem.substFo μ jt) = some p → IsRcp mk p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ),
        XItem.substFo μ jt = XItem.eqn Zs M N → ∀ p ∈ Zs, IsSo mk p := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hpar => ?_, fun p hded => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · rw [XItem.valVars_substFo] at hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact hvalOf q p (Finset.mem_coe.mp hpq) (hv q hq)
  · refine hr p ?_
    cases jt <;>
      first
        | (exfalso; simp only [XItem.substFo, XItem.recipeVars] at hp; exact hp)
        | simpa [XItem.substFo, XItem.recipeVars] using hp
  · rw [XItem.par_substFo] at hpar
    exact hpa p hpar
  · rw [XItem.dedVar_substFo] at hded
    exact hde p hded
  · exact hbi Zs υ M N (eq_eqn_substFo heq) p hp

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
  have hXso : ∀ i, IsRcp mk' (⟨S.argSort f i, Xs i⟩ : Sigma α) :=
    fun i => isRcp_of_isSo (isSo_updSo ⟨i, rfl⟩)
  have hMso : ∀ p ∈ M.varFinset, IsRcp mk' p := by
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
    · exact isVal_of_eq (hagree p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hj hp)))
        (hmk.vals jt hj p hp)
    · have hpv : p ∈ XItem.valVars (XItem.ded X (fun j => Term.app f hf fun i => ts i j)) := by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        rw [Finset.mem_coe] at hj ⊢
        rw [Term.varFinset_app, Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ i, hj⟩
      exact isVal_of_eq (hagree p (mem_xVars_of_mem_xValVars (Set.mem_biUnion hXded hpv)))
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
        exact (hmk.recipes jt hj p hq).imp (isRcp_of_eq hag) (isPar_of_eq hag)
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
        exact isRcp_of_eq
          (hagree p (mem_xVars_of_mem_xIntro (xBound_subset_xIntro _ (xDed_subset_xBound _ hpΓ))))
          (hmk.deds p hpΓ)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        obtain rfl : p = (⟨S.argSort f i, Xs i⟩ : Sigma α) := (Option.some.inj hded).symm
        exact hXso i
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact absurd hded (by simp [XItem.dedVar])
      · have hpΓ : p ∈ xDed Γ :=
          List.mem_map.mpr ⟨kt, List.mem_append_right _ (List.mem_cons_of_mem _ hj), hded⟩
        exact isRcp_of_eq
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

/-- **Coalesce keeps a system marked.** It invents nothing: the recipe it records is the constraint
that stays, a second-order variable of the system. -/
theorem xMarked_coalesce {mk : Marking S α} {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ}
    {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (hmk : XMarked mk (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃))) :
    XMarked mk (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃))) := by
  classical
  set Γ := Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃) with hΓ
  have hX₁so : IsRcp mk (⟨τ, X₁⟩ : Sigma α) :=
    hmk.deds _ (List.mem_map.mpr ⟨XItem.ded X₁ t, List.mem_append_right _ (List.mem_cons_self ..),
      rfl⟩)
  -- the record's image is that constraint, so every recipe stays over second-order variables
  have hρ : ∀ (q : Sigma α), ∀ p ∈ (oneSubst X₂ (Term.var X₁) q.1 q.2).varFinset,
      IsRcp mk p ∨ IsPar mk p → IsRcp mk p ∨ IsPar mk p := fun _ _ _ h => h
  have hrecOf : ∀ jt ∈ Γ, ∀ q ∈ XItem.recipeVars jt,
      ∀ p ∈ (oneSubst X₂ (Term.var X₁) q.1 q.2).varFinset, IsRcp mk p ∨ IsPar mk p := by
    intro jt hj q hq p hp
    by_cases hqX : q = (⟨τ, X₂⟩ : Sigma α)
    · subst hqX
      rw [oneSubst_self, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = (⟨τ, X₁⟩ : Sigma α) := hp
      subst hp'
      exact Or.inl hX₁so
    · rw [oneSubst_of_ne _ _ _ hqX, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      subst hp'
      exact hmk.recipes jt hj p hq
  refine xMarked_of_items fun it' hit' => ?_
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
  -- where the item comes from: the old system, or the record the step leaves behind
  have hfrom : jt ∈ Γ ∨ jt = XItem.solSo X₂ (Term.var X₁) := by
    rcases List.mem_append.mp hjt with hj | hj
    · exact Or.inl (List.mem_append_left _ hj)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
    rcases List.mem_append.mp hj with hj | hj
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hj)))
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inr rfl
    · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ hj))))
  rcases hfrom with hj | rfl
  · exact xMarkedItem_substSo hmk (fun _ _ => rfl) hj (hrecOf jt hj)
  · refine ⟨by simp [XItem.substSo, XItem.valVars], fun p hp => ?_,
      by simp [XItem.substSo, XItem.par], by simp [XItem.substSo, XItem.dedVar],
      fun Zs υ M N heq p hp => absurd heq (by simp [XItem.substSo])⟩
    rw [XItem.substSo, XItem.recipeVars, Finset.mem_coe] at hp
    rw [Term.subst_var, oneSubst_of_ne X₂ (Term.var X₁) X₁ hne, Term.varFinset_var,
      Finset.mem_singleton] at hp
    have hp' : p = (⟨τ, X₁⟩ : Sigma α) := hp
    subst hp'
    exact Or.inl hX₁so

/-- **Relate keeps a system marked**, the marking extended at the second-order variable it opens:
the constraint it appends asks for that variable, and the equation it records is between it and the
recipe of the rule it matched. -/
theorem xMarked_relate {mk : Marking S α} {Γ : XSystem S α ι} {τ : S.Srt} {X₀ : α τ}
    {M₀ : Term S α τ} {t₀ : Val S α ι τ} (hrule : XRule Γ M₀ t₀)
    (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ) (hmk : XMarked mk Γ) :
    XMarked (updSo mk {(⟨τ, X₀⟩ : Sigma α)})
      (Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  classical
  set mk' : Marking S α := updSo mk {(⟨τ, X₀⟩ : Sigma α)} with hmk'
  have hagree : ∀ p ∈ xVars Γ, mk' p = mk p := by
    intro p hp
    refine updSo_of_not_mem fun hc => ?_
    rw [Set.mem_singleton_iff] at hc
    exact hX₀ (hc ▸ hp)
  have hX₀so : IsSo mk' (⟨τ, X₀⟩ : Sigma α) := isSo_updSo rfl
  -- the rule the step matched: its recipe and its value
  have hM₀ : ∀ p ∈ M₀.varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro p hp
    have hprec : p ∈ XItem.recipeVars (XItem.know M₀ t₀) := Finset.mem_coe.mpr hp
    have hag := hagree p (mem_xVars_of_mem_recipeVars hrule hprec)
    exact (hmk.recipes _ hrule p hprec).imp (isRcp_of_eq hag) (isPar_of_eq hag)
  have ht₀ : ∀ p ∈ Val.vars t₀, IsVal mk' p := by
    intro p hp
    exact isVal_of_eq (hagree p (mem_xVars_of_valVars hrule hp)) (hmk.vals _ hrule p hp)
  refine xMarked_of_items fun it hit => ?_
  rcases List.mem_append.mp hit with hj | hj
  · exact xMarkedItem_of_mem hmk hagree hj
  rcases List.mem_cons.mp hj with rfl | hj
  · -- the constraint it opens
    refine ⟨ht₀, by simp [XItem.recipeVars], by simp [XItem.par], fun p hded => ?_,
      fun Zs υ M N heq p hp => absurd heq (by simp)⟩
    obtain rfl : p = (⟨τ, X₀⟩ : Sigma α) := (Option.some.inj hded).symm
    exact isRcp_of_isSo hX₀so
  rcases List.mem_cons.mp hj with rfl | hj
  · -- the equation it records
    refine ⟨by simp [XItem.valVars], fun p hp => ?_, by simp [XItem.par], by simp [XItem.dedVar],
      fun Zs υ M N heq p hp => ?_⟩
    · rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
      · rw [Finset.mem_coe, Term.varFinset_var, Finset.mem_singleton] at hp
        have hp' : p = (⟨τ, X₀⟩ : Sigma α) := hp
        subst hp'
        exact Or.inl (isRcp_of_isSo hX₀so)
      · exact hM₀ p (Finset.mem_coe.mp hp)
    · cases heq
      exact absurd hp (by simp)
  rcases List.mem_cons.mp hj with rfl | hj
  · -- and the normalisation condition
    exact ⟨ht₀, by simp [XItem.recipeVars], by simp [XItem.par], by simp [XItem.dedVar],
      fun Zs υ M N heq p hp => absurd heq (by simp)⟩
  · exact absurd hj (by simp)

/-- **Constrain keeps a system marked.** It invents nothing: the unifier it applies to the values
creates no variable — its support and its images stay inside the two values of the equation it
solves. -/
theorem xMarked_constrain {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmk : XMarked mk (Γ₁ ++ XItem.eq u v :: Γ₂)) :
    XMarked mk (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  classical
  set Γ := Γ₁ ++ XItem.eq u v :: Γ₂ with hΓ
  have heq : XItem.eq u v ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have huvFo : ∀ p ∈ Val.vars u ∪ Val.vars v, IsVal mk p := fun p hp => hmk.vals _ heq p hp
  have hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk q → IsVal mk p := by
    intro q p hp hq
    by_cases hqxs : q ∈ xs
    · exact huvFo p (hμvars q hqxs p hp)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      subst hp'
      exact hq
  refine xMarked_of_items fun it' hit' => ?_
  rcases List.mem_append.mp hit' with hit' | hit'
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
    have hfrom : jt ∈ Γ ∨ jt = XItem.norm u := by
      rcases List.mem_append.mp hjt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact Or.inl (List.mem_append_left _ hj)
        · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
      · exact Or.inr (by simpa using hj)
    rcases hfrom with hj | rfl
    · exact xMarkedItem_substFo hmk (fun _ _ => rfl) hj
        (fun q hq p hp => hvalOf q p hp (hmk.vals jt hj q hq))
    · refine ⟨fun p hp => ?_, by simp [XItem.substFo, XItem.recipeVars],
        by simp [XItem.substFo, XItem.par], by simp [XItem.substFo, XItem.dedVar],
        fun Zs υ M N heq' p hp => absurd heq' (by simp [XItem.substFo])⟩
      rw [XItem.substFo, XItem.valVars, Val.vars_isubst_diag] at hp
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      exact hvalOf q p (Finset.mem_coe.mp hpq) (huvFo q (Or.inl hq))
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit'
    refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
      by simp [XItem.dedVar], fun Zs υ M N heq' p hp => absurd heq' (by simp)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    exact hvalOf q p (Finset.mem_coe.mp hj) (huvFo q (hxs q hq))

/-- A narrowed item keeps its recipes. -/
theorem XItem.recipeVars_narrows {ρ₀ : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows ρ₀ it jt) : XItem.recipeVars jt = XItem.recipeVars it := by
  cases h <;> rfl

/-- **Narrowing keeps a system marked**, the marking extended at the rewrite rule's own variables,
which are first-order: the replacement puts the rule's right-hand side inside the values, the
normalisation conditions it records are the redex's arguments — a subterm of the values — and the
unifier's images stay inside the redex and the rule's left-hand side. -/
theorem xMarked_narrowing {mk : Marking S α} {Γ Γ'' : XSystem S α ι} {ρ₀ : ElemRepl S α}
    {l : Term S α (S.resSort ρ₀.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hrvars : ρ₀.target.varFinset ⊆ l.varFinset)
    (hnar : List.Forall₂ (XItem.Narrows ρ₀) Γ Γ'')
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset ∪ l.varFinset)
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ)
    (ht₀vars : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset, p ∈ xValVars Γ)
    (hmk : XMarked mk Γ) :
    XMarked (updFo mk ↑l.varFinset) (xSubstFo μ (Γ'' ++ xNorms ρ₀) ++ xRecordsFo xs μ) := by
  classical
  set mk' : Marking S α := updFo mk ↑l.varFinset with hmk'
  have hagree : ∀ p ∈ xVars Γ, mk' p = mk p := fun p hp =>
    updFo_of_not_mem fun hc => hlfresh p (Finset.mem_coe.mp hc) hp
  have hlFo : ∀ p ∈ l.varFinset, IsVal mk' p := fun p hp => isVal_updFo (Finset.mem_coe.mpr hp)
  -- an old value's variable keeps its kind
  have holdFo : ∀ (jt : XItem S α ι), jt ∈ Γ → ∀ p ∈ XItem.valVars jt, IsVal mk' p :=
    fun jt hjt p hp =>
      isVal_of_eq (hagree p (mem_xVars_of_valVars hjt hp)) (hmk.vals jt hjt p hp)
  -- the redex is a subterm of the values, so its variables are first-order
  have ht₀Fo : ∀ p ∈ (Term.app ρ₀.head rfl ρ₀.args).varFinset, IsVal mk' p := by
    intro p hp
    obtain ⟨it, hit, hp'⟩ := Set.mem_iUnion₂.mp (ht₀vars p hp)
    exact holdFo it hit p hp'
  -- and what the unifier puts anywhere is first-order too
  have hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk' q → IsVal mk' p := by
    intro q p hp hq
    by_cases hqxs : q ∈ xs
    · rcases Finset.mem_union.mp (hμvars q hqxs p hp) with hpt | hpl
      · exact ht₀Fo p hpt
      · exact hlFo p hpl
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      subst hp'
      exact hq
  -- a narrowed item's values mention the old variables and the rule's own
  have hnarFo : ∀ jt ∈ Γ'', ∀ p ∈ XItem.valVars jt, IsVal mk' p := by
    intro jt hjt p hp
    obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hjt
    have hval : ∀ {υ : S.Srt} {u u' : Val S α ι υ}, (∀ i, SynReplaces ρ₀ (u i) (u' i)) →
        (∀ q ∈ Val.vars u, q ∈ XItem.valVars it) → p ∈ Val.vars u' → IsVal mk' p := by
      intro υ u u' hrep hsub hpu
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpu
      rcases varFinset_synReplaces (hrep i) (Finset.mem_coe.mp hi) with hold | ⟨hp', -⟩
      · exact holdFo it hit p (hsub p (Set.mem_iUnion.mpr ⟨i, Finset.mem_coe.mpr hold⟩))
      · exact hlFo p (hrvars hp')
    cases hnarrow with
    | pub w => exact absurd hp (by simp [XItem.valVars])
    | ded X h => exact hval h (fun _ hq => hq) hp
    | know M h => exact hval h (fun _ hq => hq) hp
    | eq hu hv =>
      rcases hp with hp | hp
      · exact hval hu (fun _ hq => Or.inl hq) hp
      · exact hval hv (fun _ hq => Or.inr hq) hp
    | neq hu hv =>
      rcases hp with hp | hp
      · exact hval hu (fun _ hq => Or.inl hq) hp
      · exact hval hv (fun _ hq => Or.inr hq) hp
    | norm u => exact holdFo _ hit p hp
    | solFo x u => exact holdFo _ hit p hp
    | eqn Zs M N => exact absurd hp (by simp [XItem.valVars])
    | solSo X M => exact absurd hp (by simp [XItem.valVars])
  -- and the rest of an item is what it was
  have hnarItem : ∀ jt ∈ Γ'', (∀ p ∈ XItem.recipeVars jt, IsRcp mk' p ∨ IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.par jt = some p → IsPar mk' p) ∧
      (∀ p : Sigma α, XItem.dedVar jt = some p → IsRcp mk' p) ∧
      ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), jt = XItem.eqn Zs M N →
        ∀ p ∈ Zs, IsSo mk' p := by
    intro jt hjt
    obtain ⟨it, hit, hnarrow⟩ := exists_mem_of_forall₂_right hnar hjt
    obtain ⟨-, hr, hpa, hde, hbi⟩ := xMarkedItem_of_mem hmk hagree hit
    refine ⟨fun p hp => hr p ?_, fun p hpar => hpa p ?_, fun p hded => hde p ?_,
      fun Zs υ M N heq p hp => hbi Zs υ M N ?_ p hp⟩
    · rw [XItem.recipeVars_narrows hnarrow] at hp
      exact hp
    · rw [← XItem.par_narrows hnarrow]
      exact hpar
    · rw [← XItem.dedVar_narrows hnarrow]
      exact hded
    · subst heq
      exact XItem.eqn_narrows hnarrow
  refine xMarked_of_items fun it' hit' => ?_
  rcases List.mem_append.mp hit' with hit' | hit'
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
    rcases List.mem_append.mp hjt with hj | hj
    · obtain ⟨hr, hpa, hde, hbi⟩ := hnarItem jt hj
      refine ⟨fun p hp => ?_, fun p hp => hr p ?_, fun p hpar => hpa p ?_,
        fun p hded => hde p ?_, fun Zs υ M N heq p hp => hbi Zs υ M N (eq_eqn_substFo heq) p hp⟩
      · rw [XItem.valVars_substFo] at hp
        obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
        exact hvalOf q p (Finset.mem_coe.mp hpq) (hnarFo jt hj q hq)
      · cases jt <;>
          first
            | (exfalso; simp only [XItem.substFo, XItem.recipeVars] at hp; exact hp)
            | simpa [XItem.substFo, XItem.recipeVars] using hp
      · rw [XItem.par_substFo] at hpar
        exact hpar
      · rw [XItem.dedVar_substFo] at hded
        exact hded
    · -- one of the normalisation conditions the step records
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
      refine ⟨fun p hp => ?_, by simp [XItem.substFo, XItem.recipeVars],
        by simp [XItem.substFo, XItem.par], by simp [XItem.substFo, XItem.dedVar],
        fun Zs υ M N heq p hp => absurd heq (by simp [XItem.substFo])⟩
      rw [XItem.substFo, XItem.valVars, Val.vars_isubst_diag] at hp
      obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      refine hvalOf q p (Finset.mem_coe.mp hpq) (ht₀Fo q ?_)
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hq
      rw [Term.varFinset_app, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, Finset.mem_coe.mp hj'⟩
  · -- or one of the records the step keeps
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit'
    refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
      by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine hvalOf q p (Finset.mem_coe.mp hj) ?_
    rcases Finset.mem_union.mp (hxs q hq) with hqt | hql
    · exact ht₀Fo q hqt
    · exact hlFo q hql

/-! ## The initial system

A derivation starts at `ofCSystem Γ₀`, and that system is where the fourth kind earns its place:
`ofItem` writes the thesis' constraint `Xᵏ ▷? xᵏ` as `XItem.ded x (fun _ => .var x)`, one variable
on both sides. So the marking of an initial system sends its parameters to `par`, the variables its
constraints ask for to `both`, and everything else to `fo` — and what makes it a marking is
well-formedness: every variable a value mentions is one a constraint asks for, and a parameter is
never one of those.
-/

/-- **The marking of an initial system.** -/
noncomputable def ofCSystemMarking (Γ₀ : CSystem S α ι) : Marking S α := fun p =>
  haveI : Decidable (p ∈ csPars Γ₀) := Classical.propDecidable _
  haveI : Decidable (p ∈ csDed Γ₀) := Classical.propDecidable _
  if p ∈ csPars Γ₀ then VKind.par else if p ∈ csDed Γ₀ then VKind.both else VKind.fo

/-- The variables of an initial system's values are the ones its constraints ask for. -/
theorem mem_csDed_of_mem_valVars {Γ₀ : CSystem S α ι} (hwf : SysWF Γ₀) :
    ∀ jt ∈ Γ₀, ∀ it ∈ ofItem (ι := ι) jt, ∀ p ∈ XItem.valVars it, p ∈ csDed Γ₀ := by
  intro jt hjt it hit p hp
  have key : p ∈ Item.varSet jt → p ∈ csDed Γ₀ := fun h => hwf.varSet_subset _ hjt h
  cases jt with
  | pub w t =>
    simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl
    · exact absurd hp (by simp [XItem.valVars])
    · exact key (by simpa [XItem.valVars, Item.varSet] using hp)
  | ded x =>
    obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
      simpa [ofItem] using hit
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    obtain rfl : p = ⟨_, x⟩ := by simpa using hi
    exact List.mem_map.mpr ⟨Item.ded x, hjt, rfl⟩
  | eq u v =>
    obtain rfl : it = XItem.eq u v := by simpa [ofItem] using hit
    exact key (by simpa [XItem.valVars, Item.varSet] using hp)
  | neq u v =>
    obtain rfl : it = XItem.neq u v := by simpa [ofItem] using hit
    exact key (by simpa [XItem.valVars, Item.varSet] using hp)

/-- **An initial system is marked** — the base case §4.1's discipline needs. -/
theorem xMarked_ofCSystem {Γ₀ : CSystem S α ι} (hwf : SysWF Γ₀) :
    XMarked (ofCSystemMarking (ι := ι) Γ₀) (ofCSystem Γ₀) := by
  classical
  set mk : Marking S α := ofCSystemMarking (ι := ι) Γ₀ with hmk
  have hpar : ∀ p ∈ csPars Γ₀, IsPar mk p := by
    intro p hp
    simp [hmk, ofCSystemMarking, IsPar, hp]
  have hnotPar : ∀ p ∈ csDed Γ₀, p ∉ csPars Γ₀ := fun p hp hc => hwf.csPars_disjoint p hc hp
  have hboth : ∀ p ∈ csDed Γ₀, mk p = VKind.both := by
    intro p hp
    simp [hmk, ofCSystemMarking, hp, hnotPar p hp]
  refine xMarked_of_items fun it hit => ?_
  obtain ⟨jt, hjt, hmem⟩ := List.mem_flatMap.mp hit
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun Zs υ M N heq p hp => ?_⟩
  · exact Or.inr (hboth p (mem_csDed_of_mem_valVars hwf jt hjt it hmem p hp))
  · -- the only recipe an initial system carries is a parameter
    cases jt with
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact absurd hp (by simp [XItem.recipeVars])
      · refine Or.inr (hpar p ?_)
        simp only [XItem.recipeVars, Term.varFinset_var, Finset.coe_singleton,
          Set.mem_singleton_iff] at hp
        exact hp ▸ List.mem_map.mpr ⟨Item.pub w t, hjt, rfl⟩
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      exact absurd hp (by simp [XItem.recipeVars])
  · refine hpar p ?_
    cases jt with
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact List.mem_map.mpr ⟨Item.pub w t, hjt, by simpa [XItem.par, Item.par] using hp⟩
      · exact absurd hp (by simp [XItem.par])
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      exact absurd hp (by simp [XItem.par])
  · refine Or.inr (hboth p ?_)
    cases jt with
    | ded x =>
      obtain rfl : it = XItem.ded x (fun _ => (Term.var x : Term S α _)) := by
        simpa [ofItem] using hmem
      exact List.mem_map.mpr ⟨Item.ded x, hjt, by simpa [XItem.dedVar, Item.dedVar] using hp⟩
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact absurd hp (by simp [XItem.dedVar])
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      exact absurd hp (by simp [XItem.dedVar])
  · exfalso
    cases jt with
    | pub w t =>
      simp only [ofItem, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl <;> exact absurd heq (by simp)
    | _ =>
      simp only [ofItem, List.mem_singleton] at hmem
      subst hmem
      exact absurd heq (by simp)

variable [Kinds S]

/-- **Project keeps a system marked.** It invents nothing either: the recipe it records is the one
of the environment rule it used, legal at the constraint's position and so over parameters and
second-order variables, and the unifier it applies to the values creates no variable — its support
and its images stay inside the two values it unified, which are first-order. -/
theorem xMarked_project {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} {hf : S.resSort f = τ}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)} {μ : Subst S α α}
    {xs : List (Sigma α)}
    (hrule : XRule (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪
      Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hmk : XMarked mk (Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂)) :
    XMarked mk (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂))
      ++ xRecordsFo xs μ) := by
  classical
  set Γ := Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂ with hΓ
  have hXv : XItem.ded X (fun j => Term.app f hf fun i => ts i j : Val S α ι τ) ∈ Γ :=
    List.mem_append_right _ (List.mem_cons_self ..)
  -- the two values the unifier works on are over first-order variables
  have htFo : ∀ p ∈ Val.vars t, IsVal mk p := by
    exact fun p hp => hmk.vals _ hrule p hp
  have hvFo : ∀ p ∈ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ),
      IsVal mk p := fun p hp => hmk.vals _ hXv p hp
  -- the recipe the step records is legal, so its variables are parameters or second-order
  have hMso : ∀ p ∈ M.varFinset, IsRcp mk p ∨ IsPar mk p := by
    intro p hp
    rcases Set.mem_union _ _ _ |>.mp (hleg.2 (Finset.mem_coe.mpr hp)) with hpar | hded
    · refine Or.inr (hmk.pars p ?_)
      rw [hΓ, show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
          = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
        xPars_append, xPars_append]
      exact Or.inl (Or.inl hpar)
    · refine Or.inl (hmk.deds p ?_)
      rw [hΓ, show Γ₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ₂
          = Γ₁ ++ [XItem.ded X (fun j => Term.app f hf fun i => ts i j)] ++ Γ₂ by simp,
        xDed_append, xDed_append]
      exact Or.inl (Or.inl hded)
  have hrecOf : ∀ jt ∈ Γ, ∀ q ∈ XItem.recipeVars jt,
      ∀ p ∈ (oneSubst X M q.1 q.2).varFinset, IsRcp mk p ∨ IsPar mk p := by
    intro jt hj q hq p hp
    by_cases hqX : q = (⟨τ, X⟩ : Sigma α)
    · subst hqX
      rw [oneSubst_self] at hp
      exact hMso p hp
    · rw [oneSubst_of_ne _ _ _ hqX, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      subst hp'
      exact hmk.recipes jt hj p hq
  -- and what the unifier puts at a first-order variable stays first-order
  have hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk q → IsVal mk p := by
    intro q p hp hq
    by_cases hqxs : q ∈ xs
    · rcases hμvars q hqxs p (Finset.mem_coe.mp (Finset.mem_coe.mpr hp)) with hpt | hpv
      · exact htFo p hpt
      · exact hvFo p hpv
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      subst hp'
      exact hq
  refine xMarked_of_items fun it' hit' => ?_
  rcases List.mem_append.mp hit' with hit' | hit'
  · -- an item of the old system, its recipes and its values substituted
    obtain ⟨jt', hjt', rfl⟩ := List.mem_map.mp hit'
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hjt'
    have hfrom : jt ∈ Γ ∨ jt = XItem.solSo X M := by
      rcases List.mem_append.mp hjt with hj | hj
      · exact Or.inl (List.mem_append_left _ hj)
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inr rfl
      · exact Or.inl (List.mem_append_right _ (List.mem_cons_of_mem _ hj))
    rcases hfrom with hj | rfl
    · exact xMarkedItem_substFoSo hmk (fun _ _ => rfl) hj (hrecOf jt hj)
        (fun q hq p hp => hvalOf q p hp (hmk.vals jt hj q hq))
    · refine ⟨by simp [XItem.substSo, XItem.substFo, XItem.valVars], fun p hp => ?_,
        by simp [XItem.substSo, XItem.substFo, XItem.par],
        by simp [XItem.substSo, XItem.substFo, XItem.dedVar],
        fun Zs υ M' N' heq p hp => absurd heq (by simp [XItem.substSo, XItem.substFo])⟩
      rw [XItem.substSo, XItem.substFo, XItem.recipeVars, Finset.mem_coe,
        Term.varFinset_subst, Finset.mem_biUnion] at hp
      obtain ⟨q, hq, hpq⟩ := hp
      have hqX : q ≠ (⟨τ, X⟩ : Sigma α) := fun hc => hX (hc ▸ hq)
      rw [oneSubst_of_ne _ _ _ hqX, Term.varFinset_var, Finset.mem_singleton] at hpq
      have hp' : p = q := hpq
      subst hp'
      exact hMso p hq
  · -- or one of the records the step keeps, which resolves a variable of the values
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit'
    refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
      by simp [XItem.dedVar], fun Zs υ M' N' heq p hp => absurd heq (by simp)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    have hqFo : IsVal mk q := by
      rcases hxs q hq with hqt | hqv
      · exact htFo q hqt
      · exact hvFo q hqv
    exact hvalOf q p (Finset.mem_coe.mp hj) hqFo

/-- **A pre-resolution step keeps a system marked**, the marking extended at the second-order
variables `Imitate` invents — `Coalesce` and `Project` invent none. -/
theorem exists_xMarked_of_step {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hstep : XStep Γ (some Γ')) (hmk : XMarked mk Γ) :
    ∃ mk' : Marking S α, (∀ p ∈ xVars Γ, mk' p = mk p) ∧ XMarked mk' Γ' := by
  cases hstep with
  | coalesce hne => exact ⟨mk, fun _ _ => rfl, xMarked_coalesce hne hmk⟩
  | @imitate Γ₁ Γ₂ τ X f hf hpub Xs ts hXs hXsnd =>
    refine ⟨updSo mk {p : Sigma α | ∃ i, p = ⟨S.argSort f i, Xs i⟩}, fun p hp => ?_,
      xMarked_imitate hXs hmk⟩
    refine updSo_of_not_mem fun hc => ?_
    obtain ⟨i, rfl⟩ := hc
    exact hXs i hp
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact ⟨mk, fun _ _ => rfl, xMarked_project hrule hleg hX hsupp hxs hμvars hmk⟩

/-! ### The main rules -/

/-- **Discard keeps a system marked.** It invents nothing: the equation it records is between the
recipe of the rule it drops and one legal where that rule sat, so both are over parameters and
second-order variables, and it binds nothing. -/
theorem xMarked_discard {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} (hN : XRecipeOpen Γ₁ N)
    (hmk : XMarked mk (Γ₁ ++ XItem.know M t :: Γ₂)) :
    XMarked mk (Γ₁ ++ XItem.eqn [] N M :: Γ₂) := by
  classical
  set Γ := Γ₁ ++ XItem.know M t :: Γ₂ with hΓ
  have hknow : XItem.know M t ∈ Γ := List.mem_append_right _ (List.mem_cons_self ..)
  have hNso : ∀ p ∈ N.varFinset, IsRcp mk p ∨ IsPar mk p := by
    intro p hp
    rcases Set.mem_union _ _ _ |>.mp (hN.2 (Finset.mem_coe.mpr hp)) with hpar | hded
    · refine Or.inr (hmk.pars p ?_)
      rw [hΓ, show Γ₁ ++ XItem.know M t :: Γ₂ = Γ₁ ++ [XItem.know M t] ++ Γ₂ by simp,
        xPars_append, xPars_append]
      exact Or.inl (Or.inl hpar)
    · refine Or.inl (hmk.deds p ?_)
      rw [hΓ, show Γ₁ ++ XItem.know M t :: Γ₂ = Γ₁ ++ [XItem.know M t] ++ Γ₂ by simp,
        xDed_append, xDed_append]
      exact Or.inl (Or.inl hded)
  refine xMarked_of_items fun it hit => ?_
  rcases List.mem_append.mp hit with hj | hj
  · exact xMarkedItem_of_mem hmk (fun _ _ => rfl) (List.mem_append_left _ hj)
  rcases List.mem_cons.mp hj with rfl | hj
  · -- the equation the step records
    refine ⟨by simp [XItem.valVars], fun p hp => ?_, by simp [XItem.par], by simp [XItem.dedVar],
      fun Zs υ M' N' heq p hp => ?_⟩
    · rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
      · exact hNso p (Finset.mem_coe.mp hp)
      · exact hmk.recipes _ hknow p hp
    · cases heq
      exact absurd hp (by simp)
  · exact xMarkedItem_of_mem hmk (fun _ _ => rfl)
      (List.mem_append_right _ (List.mem_cons_of_mem _ hj))

/-- **Context-1 keeps a system marked**, the marking extended twice. The fresh variables the step
opens at the decomposition's variable holes are second-order: the recipes it builds are recipes over
them, and the constraints it inserts ask for them. The rewrite rule's own variables are first-order:
what the holes hold are subterms of the rule's left-hand side, and they enter the system as
values — the constraints' terms, the normalisation conditions, and the value of the rule the step
derives. §4.1's freshness for `var(Σ)` is what keeps the two extensions apart, and both apart from
the old marking. -/
theorem xMarked_context₁ {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (d : Decomp l) {rcp rcp' : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hrvars : ↑r.varFinset ⊆ d.lsVars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, (rcp' q.1 q.2).varFinset = ∅)
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hmk : XMarked mk (Γ₁ ++ Γ₂)) :
    XMarked (updSo (updFo mk (⋃ q ∈ d.pars, ↑(q.2).varFinset))
        {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩})
      (xSubstFo μ (Γ₁ ++ d.block₁ Ys rcp rcp' r ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  set L : Set (Sigma α) := ⋃ q ∈ d.pars, ↑(q.2).varFinset with hLdef
  set Yset : Set (Sigma α) := {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩} with hYdef
  set mk' : Marking S α := updSo (updFo mk L) Yset with hmk'
  -- the two extensions are disjoint, and both fresh for the system
  have hYL : ∀ p ∈ Yset, p ∉ L := by
    intro p hp hc
    obtain ⟨q, hq, rfl⟩ := hp
    exact hYnew q hq (Or.inr hc)
  have hYfresh : ∀ p ∈ Yset, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp hc
    obtain ⟨q, hq, rfl⟩ := hp
    exact hYnew q hq (Or.inl (Or.inl hc))
  have hLfresh : ∀ p ∈ L, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact hqfresh q hq p (Finset.mem_coe.mp hpq)
  have hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), mk' p = mk p := agree_updSo_updFo hYfresh hLfresh
  have hLfo : ∀ p ∈ L, IsVal mk' p := fun p hp =>
    isVal_of_eq (updSo_of_not_mem fun hc => hYL p hc hp) (isVal_updFo hp)
  have hYso : ∀ q ∈ d.ys ++ d.zs, IsSo mk' (⟨q.1, Ys q⟩ : Sigma α) :=
    fun q hq => isSo_updSo ⟨q, hq, rfl⟩
  -- the terms the holes hold are the rule's own, hence first-order
  have hlsPars : ∀ q ∈ d.ls, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
  have hysPars : ∀ q ∈ d.ys, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)
  have hparsFo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, IsVal mk' p := fun q hq p hp =>
    hLfo p (Set.mem_biUnion hq (Finset.mem_coe.mpr hp))
  have hlsVarsFo : ∀ p ∈ d.lsVars, IsVal mk' p := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact hparsFo q (hlsPars q hq) p (Finset.mem_coe.mp hpq)
  -- the rules the step reuses: their values are first-order, their recipes are not
  have htvFo : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), IsVal mk' p := by
    intro q hq p hp
    exact isVal_of_eq (hagree p (mem_xVars_of_valVars (hrules q hq) hp))
      (hmk.vals _ (hrules q hq) p hp)
  have hrcpSo : ∀ q ∈ d.ls, ∀ p ∈ (rcp q.1 q.2).varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro q hq p hp
    have hprec : p ∈ XItem.recipeVars (XItem.know (rcp q.1 q.2) (tv q.1 q.2)) :=
      Finset.mem_coe.mpr hp
    have hag := hagree p (mem_xVars_of_mem_recipeVars (hrules q hq) hprec)
    exact (hmk.recipes _ (hrules q hq) p hprec).imp (isRcp_of_eq hag) (isPar_of_eq hag)
  have hysRcp : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rcp q.1 q.2).varFinset, IsRcp mk' p := by
    intro q hq p hp
    rw [hfresh q hq, Term.varFinset_var, Finset.mem_singleton] at hp
    have hp' : p = (⟨q.1, Ys q⟩ : Sigma α) := hp
    rw [hp']
    exact isRcp_of_isSo (hYso q hq)
  have hsplit : ∀ q ∈ d.pars, q ∈ d.ls ∨ q ∈ d.ys ++ d.zs := by
    intro q hq
    rw [Decomp.pars] at hq
    rcases List.mem_append.mp hq with hq' | hq'
    · rcases List.mem_append.mp hq' with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_right _ hq')
  -- the two recipes the step builds are over parameters and second-order variables
  have hctxRcp : ∀ p ∈ (d.ctx.subst rcp).varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases hsplit q (d.mem_pars_of_holeIn hq) with hq' | hq'
    · exact hrcpSo q hq' p hpq
    · exact Or.inl (hysRcp q hq' p hpq)
  have hctxRcp' : ∀ p ∈ (d.ctx.subst rcp').varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset d.ctx hp
    rcases hsplit q (d.mem_pars_of_holeIn hq) with hq' | hq'
    · rw [hsame q (List.mem_append_left _ hq')] at hpq
      exact hrcpSo q hq' p hpq
    rcases List.mem_append.mp hq' with hy | hz
    · rw [hsame q (List.mem_append_right _ hy)] at hpq
      exact Or.inl (hysRcp q hq' p hpq)
    · rw [hzpub q hz] at hpq
      exact absurd hpq (by simp)
  -- and what the unifier puts at a first-order variable stays first-order
  have hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk' q → IsVal mk' p := by
    intro q p hp hq
    by_cases hqxs : q ∈ xs
    · obtain ⟨q', hq', hpq⟩ := hμvars q hqxs p hp
      rcases Set.mem_union _ _ _ |>.mp hpq with h | h
      · exact htvFo q' hq' p h
      · exact hparsFo q' (hlsPars q' hq') p (Finset.mem_coe.mp h)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      rw [hp']
      exact hq
  -- the block the step inserts
  have hblock : ∀ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r,
      (∀ p ∈ XItem.valVars jt, IsVal mk' p) ∧
        (∀ p ∈ XItem.recipeVars jt, IsRcp mk' p ∨ IsPar mk' p) ∧
        (∀ p : Sigma α, XItem.par jt = some p → IsPar mk' p) ∧
        (∀ p : Sigma α, XItem.dedVar jt = some p → IsRcp mk' p) ∧
        ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), jt = XItem.eqn Zs M N →
          ∀ p ∈ Zs, IsSo mk' p := by
    intro jt hjt
    rw [Decomp.block₁] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · -- a constraint `Yᵢ ▷? yᵢ`
        rw [Decomp.constraints] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par], fun p hded => ?_,
          fun Zs υ M N heq p hp => absurd heq (by simp)⟩
        · obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
          exact hparsFo q (hysPars q hq) p (Finset.mem_coe.mp hj')
        · obtain rfl : p = (⟨q.1, Ys q⟩ : Sigma α) := (Option.some.inj hded).symm
          exact isRcp_of_isSo (hYso q (List.mem_append_left _ hq))
      · -- a normalisation condition
        rw [Decomp.norms] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
          by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
        obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
        exact hparsFo q (hlsPars q hq) p (Finset.mem_coe.mp hj')
    rcases List.mem_cons.mp hj with rfl | hj
    · -- the rule the step derives
      refine ⟨fun p hp => ?_, fun p hp => hctxRcp' p hp, by simp [XItem.par],
        by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
      obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
      exact hlsVarsFo p (hrvars hj')
    · -- and the equation between the two readings
      obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (d.ctx.subst rcp') := by
        simpa using hj
      refine ⟨by simp [XItem.valVars], fun p hp => ?_, by simp [XItem.par], by simp [XItem.dedVar],
        fun Zs υ M N heq p hp => ?_⟩
      · rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
        · exact hctxRcp p (Finset.mem_coe.mp hp)
        · exact hctxRcp' p (Finset.mem_coe.mp hp)
      · cases heq
        rw [Decomp.binders] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hYso q (List.mem_append_right _ hq)
  refine xMarked_of_items fun it' hit' => ?_
  rcases List.mem_append.mp hit' with hit' | hit'
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
    have hfrom : jt ∈ Γ₁ ++ Γ₂ ∨ jt ∈ d.block₁ (ι := ι) Ys rcp rcp' r := by
      rcases List.mem_append.mp hjt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact Or.inl (List.mem_append_left _ hj)
        · exact Or.inr hj
      · exact Or.inl (List.mem_append_right _ hj)
    rcases hfrom with hj | hj
    · exact xMarkedItem_substFo hmk hagree hj fun q hq p hp =>
        hvalOf q p hp (isVal_of_eq (hagree q (mem_xVars_of_valVars hj hq)) (hmk.vals jt hj q hq))
    · obtain ⟨hv, hr, hpa, hde, hbi⟩ := hblock jt hj
      exact xMarkedItem_substFo_of_item hvalOf hv hr hpa hde hbi
  · -- one of the records the step keeps
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit'
    refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
      by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine hvalOf q p (Finset.mem_coe.mp hj) ?_
    obtain ⟨q', hq', hqq⟩ := hxs q hq
    rcases Set.mem_union _ _ _ |>.mp hqq with h | h
    · exact htvFo q' hq' q h
    · exact hparsFo q' (hlsPars q' hq') q (Finset.mem_coe.mp h)

/-- **Context-2 keeps a system marked**, the same way: it inserts the same constraints and
normalisation conditions, and records the equation between the recipe for `l` and the recipe for
`r` — both read at the same holes, so both over the same second-order variables. It derives no
rule, so the rewrite rule's right-hand side never enters the values. -/
theorem xMarked_context₂ {mk : Marking S α} {Γ₁ Γ₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l : Term S α τ₀} (d : Decomp l) {ctx' : Term S (Hole S α) τ₀} {rcp : Subst S (Hole S α) α}
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ} {Ys : (q : Sigma (Hole S α)) → α q.1}
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (hrules : ∀ q ∈ d.ls, XRule (Γ₁ ++ Γ₂) (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hμvars : ∀ p ∈ xs, ∀ p' ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, p' ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars (Γ₁ ++ Γ₂) ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars (Γ₁ ++ Γ₂))
    (hmk : XMarked mk (Γ₁ ++ Γ₂)) :
    XMarked (updSo (updFo mk (⋃ q ∈ d.pars, ↑(q.2).varFinset))
        {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩})
      (xSubstFo μ (Γ₁ ++ d.block₂ Ys rcp ctx' ++ Γ₂) ++ xRecordsFo xs μ) := by
  classical
  set L : Set (Sigma α) := ⋃ q ∈ d.pars, ↑(q.2).varFinset with hLdef
  set Yset : Set (Sigma α) := {p : Sigma α | ∃ q ∈ d.ys ++ d.zs, p = ⟨q.1, Ys q⟩} with hYdef
  set mk' : Marking S α := updSo (updFo mk L) Yset with hmk'
  have hYL : ∀ p ∈ Yset, p ∉ L := by
    intro p hp hc
    obtain ⟨q, hq, rfl⟩ := hp
    exact hYnew q hq (Or.inr hc)
  have hYfresh : ∀ p ∈ Yset, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp hc
    obtain ⟨q, hq, rfl⟩ := hp
    exact hYnew q hq (Or.inl (Or.inl hc))
  have hLfresh : ∀ p ∈ L, p ∉ xVars (Γ₁ ++ Γ₂) := by
    intro p hp
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
    exact hqfresh q hq p (Finset.mem_coe.mp hpq)
  have hagree : ∀ p ∈ xVars (Γ₁ ++ Γ₂), mk' p = mk p := agree_updSo_updFo hYfresh hLfresh
  have hLfo : ∀ p ∈ L, IsVal mk' p := fun p hp =>
    isVal_of_eq (updSo_of_not_mem fun hc => hYL p hc hp) (isVal_updFo hp)
  have hYso : ∀ q ∈ d.ys ++ d.zs, IsSo mk' (⟨q.1, Ys q⟩ : Sigma α) :=
    fun q hq => isSo_updSo ⟨q, hq, rfl⟩
  have hlsPars : ∀ q ∈ d.ls, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_left _ hq)
  have hysPars : ∀ q ∈ d.ys, q ∈ d.pars :=
    fun q hq => List.mem_append_left _ (List.mem_append_right _ hq)
  have hparsFo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, IsVal mk' p := fun q hq p hp =>
    hLfo p (Set.mem_biUnion hq (Finset.mem_coe.mpr hp))
  have htvFo : ∀ q ∈ d.ls, ∀ p ∈ Val.vars (tv q.1 q.2), IsVal mk' p := by
    intro q hq p hp
    exact isVal_of_eq (hagree p (mem_xVars_of_valVars (hrules q hq) hp))
      (hmk.vals _ (hrules q hq) p hp)
  have hrcpSo : ∀ q ∈ d.ls, ∀ p ∈ (rcp q.1 q.2).varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro q hq p hp
    have hprec : p ∈ XItem.recipeVars (XItem.know (rcp q.1 q.2) (tv q.1 q.2)) :=
      Finset.mem_coe.mpr hp
    have hag := hagree p (mem_xVars_of_mem_recipeVars (hrules q hq) hprec)
    exact (hmk.recipes _ (hrules q hq) p hprec).imp (isRcp_of_eq hag) (isPar_of_eq hag)
  have hysRcp : ∀ q ∈ d.ys ++ d.zs, ∀ p ∈ (rcp q.1 q.2).varFinset, IsRcp mk' p := by
    intro q hq p hp
    rw [hfresh q hq, Term.varFinset_var, Finset.mem_singleton] at hp
    have hp' : p = (⟨q.1, Ys q⟩ : Sigma α) := hp
    rw [hp']
    exact isRcp_of_isSo (hYso q hq)
  have hsplit : ∀ q ∈ d.pars, q ∈ d.ls ∨ q ∈ d.ys ++ d.zs := by
    intro q hq
    rw [Decomp.pars] at hq
    rcases List.mem_append.mp hq with hq' | hq'
    · rcases List.mem_append.mp hq' with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_append_left _ h)
    · exact Or.inr (List.mem_append_right _ hq')
  -- both readings are recipes over the same holes
  have hofHoles : ∀ (M : Term S (Hole S α) τ₀),
      (∀ q : Sigma (Hole S α), HoleIn q M → q ∈ d.pars) →
      ∀ p ∈ (M.subst rcp).varFinset, IsRcp mk' p ∨ IsPar mk' p := by
    intro M hM p hp
    obtain ⟨q, hq, hpq⟩ := exists_holeIn_of_mem_varFinset M hp
    rcases hsplit q (hM q hq) with hq' | hq'
    · exact hrcpSo q hq' p hpq
    · exact Or.inl (hysRcp q hq' p hpq)
  have hvalOf : ∀ q : Sigma α, ∀ p ∈ (μ q.1 q.2).varFinset, IsVal mk' q → IsVal mk' p := by
    intro q p hp hq
    by_cases hqxs : q ∈ xs
    · obtain ⟨q', hq', hpq⟩ := hμvars q hqxs p hp
      rcases Set.mem_union _ _ _ |>.mp hpq with h | h
      · exact htvFo q' hq' p h
      · exact hparsFo q' (hlsPars q' hq') p (Finset.mem_coe.mp h)
    · rw [hsupp q hqxs, Term.varFinset_var, Finset.mem_singleton] at hp
      have hp' : p = q := hp
      rw [hp']
      exact hq
  have hblock : ∀ jt ∈ d.block₂ (ι := ι) Ys rcp ctx',
      (∀ p ∈ XItem.valVars jt, IsVal mk' p) ∧
        (∀ p ∈ XItem.recipeVars jt, IsRcp mk' p ∨ IsPar mk' p) ∧
        (∀ p : Sigma α, XItem.par jt = some p → IsPar mk' p) ∧
        (∀ p : Sigma α, XItem.dedVar jt = some p → IsRcp mk' p) ∧
        ∀ (Zs : List (Sigma α)) (υ : S.Srt) (M N : Term S α υ), jt = XItem.eqn Zs M N →
          ∀ p ∈ Zs, IsSo mk' p := by
    intro jt hjt
    rw [Decomp.block₂] at hjt
    rcases List.mem_append.mp hjt with hj | hj
    · rcases List.mem_append.mp hj with hj | hj
      · rw [Decomp.constraints] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par], fun p hded => ?_,
          fun Zs υ M N heq p hp => absurd heq (by simp)⟩
        · obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
          exact hparsFo q (hysPars q hq) p (Finset.mem_coe.mp hj')
        · obtain rfl : p = (⟨q.1, Ys q⟩ : Sigma α) := (Option.some.inj hded).symm
          exact isRcp_of_isSo (hYso q (List.mem_append_left _ hq))
      · rw [Decomp.norms] at hj
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hj
        refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
          by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
        obtain ⟨j, hj'⟩ := Set.mem_iUnion.mp hp
        exact hparsFo q (hlsPars q hq) p (Finset.mem_coe.mp hj')
    · obtain rfl : jt = XItem.eqn (d.binders Ys) (d.ctx.subst rcp) (ctx'.subst rcp) := by
        simpa using hj
      refine ⟨by simp [XItem.valVars], fun p hp => ?_, by simp [XItem.par], by simp [XItem.dedVar],
        fun Zs υ M N heq p hp => ?_⟩
      · rcases Set.mem_union _ _ _ |>.mp hp with hp | hp
        · exact hofHoles d.ctx (fun q hq => d.mem_pars_of_holeIn hq) p (Finset.mem_coe.mp hp)
        · exact hofHoles ctx' hvars' p (Finset.mem_coe.mp hp)
      · cases heq
        rw [Decomp.binders] at hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        exact hYso q (List.mem_append_right _ hq)
  refine xMarked_of_items fun it' hit' => ?_
  rcases List.mem_append.mp hit' with hit' | hit'
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit'
    have hfrom : jt ∈ Γ₁ ++ Γ₂ ∨ jt ∈ d.block₂ (ι := ι) Ys rcp ctx' := by
      rcases List.mem_append.mp hjt with hj | hj
      · rcases List.mem_append.mp hj with hj | hj
        · exact Or.inl (List.mem_append_left _ hj)
        · exact Or.inr hj
      · exact Or.inl (List.mem_append_right _ hj)
    rcases hfrom with hj | hj
    · exact xMarkedItem_substFo hmk hagree hj fun q hq p hp =>
        hvalOf q p hp (isVal_of_eq (hagree q (mem_xVars_of_valVars hj hq)) (hmk.vals jt hj q hq))
    · obtain ⟨hv, hr, hpa, hde, hbi⟩ := hblock jt hj
      exact xMarkedItem_substFo_of_item hvalOf hv hr hpa hde hbi
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hit'
    refine ⟨fun p hp => ?_, by simp [XItem.recipeVars], by simp [XItem.par],
      by simp [XItem.dedVar], fun Zs υ M N heq p hp => absurd heq (by simp)⟩
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hp
    refine hvalOf q p (Finset.mem_coe.mp hj) ?_
    obtain ⟨q', hq', hqq⟩ := hxs q hq
    rcases Set.mem_union _ _ _ |>.mp hqq with h | h
    · exact htvFo q' hq' q h
    · exact hparsFo q' (hlsPars q' hq') q (Finset.mem_coe.mp h)

/-- **A main rule keeps a system marked** as well, the marking extended at what the rule invents:
the second-order variable `Relate` opens, the second-order variables the `Context` rules open at the
decomposition's variable holes, and the first-order variables a `Narrowing` or a `Context` step
brings in with the rewrite rule it uses. `Constrain` and `Discard` invent nothing. -/
theorem exists_xMarked_of_mainStep {R : Rules S α} {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hstep : XMainStep R Γ Γ') (hmk : XMarked mk Γ) :
    ∃ mk' : Marking S α, (∀ p ∈ xVars Γ, mk' p = mk p) ∧ XMarked mk' Γ' := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars =>
    exact ⟨_, fun p hp => updFo_of_not_mem fun hc => hlfresh p (Finset.mem_coe.mp hc) hp,
      xMarked_narrowing hrvars hnar hsupp hxs hμvars hlfresh
        (fun p hp => xPhiVars_subset_xValVars _ (ht₀vars p hp)) hmk⟩
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars =>
    exact ⟨mk, fun _ _ => rfl, xMarked_constrain hsupp hxs hμvars hmk⟩
  | @context₁ Γ₁ Γ₂ τ₀ l r hR d hproper hr rcp rcp' zc tv Ys hrules hfresh hsame hzpub hzc hzfix
      μ xs hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    have hrvars : ↑r.varFinset ⊆ d.lsVars := by
      rcases hr with ⟨q, hq, hsub, -⟩ | ⟨hcl, -⟩
      · exact fun p hp => Set.mem_biUnion hq (Finset.mem_coe.mpr
          (Term.varFinset_subset_of_mem_subterms hsub (Finset.mem_coe.mp hp)))
      · intro p hp
        rw [Finset.mem_coe, hcl] at hp
        exact absurd hp (by simp)
    refine ⟨_, ?_, xMarked_context₁ d hrvars hrules hfresh hsame
      (fun q hq => varFinset_eq_empty_of_eq_cstTerm (hzpub q hq).2)
      hsupp hxs hμvars hYnew hqfresh hmk⟩
    refine agree_updSo_updFo (fun p hp hc => ?_) (fun p hp hc => ?_)
    · obtain ⟨q, hq, rfl⟩ := hp
      exact hYnew q hq (Or.inl (Or.inl hc))
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      exact hqfresh q hq p (Finset.mem_coe.mp hpq) hc
  | @context₂ Γ₁ Γ₂ τ₀ l r hR d hproper ctx' hpub' hinst' hvars' rcp tv Ys hrules hfresh μ xs
      hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars =>
    refine ⟨_, ?_, xMarked_context₂ d hvars' hrules hfresh hsupp hxs hμvars hYnew hqfresh hmk⟩
    refine agree_updSo_updFo (fun p hp hc => ?_) (fun p hp hc => ?_)
    · obtain ⟨q, hq, rfl⟩ := hp
      exact hYnew q hq (Or.inl (Or.inl hc))
    · obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp hp
      exact hqfresh q hq p (Finset.mem_coe.mp hpq) hc
  | @relate Δ τ X₀ M₀ t₀ hrule hX₀ =>
    refine ⟨_, fun p hp => ?_, xMarked_relate hrule hX₀ hmk⟩
    refine updSo_of_not_mem fun hc => ?_
    rw [Set.mem_singleton_iff] at hc
    exact hX₀ (hc ▸ hp)
  | discard hded hN hprec => exact ⟨mk, fun _ _ => rfl, xMarked_discard hN hmk⟩

/-! ## Along a derivation

Each rule hands the system it produces a marking of its own, so the invariant travels along a
derivation as an *existential*: a reachable system has a marking, not the one it started from. That
is the right reading, and the only one available — a variable may disappear from a system and a
later rule may pick the same name for a variable of another kind, so no single marking can be asked
to fit every system of a derivation. §4.1's discipline is about each system in turn, which is what
the statements below say.
-/

/-- **One rule of the procedure keeps a system marked.** -/
theorem exists_xMarked_of_trans {R : Rules S α} {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hstep : XTrans R Γ Γ') (hmk : XMarked mk Γ) : ∃ mk' : Marking S α, XMarked mk' Γ' := by
  cases hstep with
  | pre h =>
    obtain ⟨mk', -, h'⟩ := exists_xMarked_of_step h hmk
    exact ⟨mk', h'⟩
  | main h =>
    obtain ⟨mk', -, h'⟩ := exists_xMarked_of_mainStep h hmk
    exact ⟨mk', h'⟩

/-- **And so does a run of pre-resolution rules.** -/
theorem exists_xMarked_of_preStar {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hrun : XPreStar Γ Γ') (hmk : XMarked mk Γ) : ∃ mk' : Marking S α, XMarked mk' Γ' := by
  induction hrun with
  | refl => exact ⟨mk, hmk⟩
  | tail _ hstep ih =>
    obtain ⟨mk₁, h₁⟩ := ih
    obtain ⟨mk₂, -, h₂⟩ := exists_xMarked_of_step hstep h₁
    exact ⟨mk₂, h₂⟩

/-- **A system a derivation reaches is marked.** -/
theorem exists_xMarked_of_transStar {R : Rules S α} {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hrun : XTransStar R Γ Γ') (hmk : XMarked mk Γ) : ∃ mk' : Marking S α, XMarked mk' Γ' := by
  induction hrun with
  | refl => exact ⟨mk, hmk⟩
  | tail _ hstep ih =>
    obtain ⟨mk₁, h₁⟩ := ih
    exact exists_xMarked_of_trans hstep h₁

/-- **And so is one a run of `Discard` steps reaches.** -/
theorem exists_xMarked_of_discardStar {R : Rules S α} {mk : Marking S α}
    {Γ Γ' : XSystem S α ι} (hrun : XDiscardStar Γ Γ') (hmk : XMarked mk Γ) :
    ∃ mk' : Marking S α, XMarked mk' Γ' := by
  induction hrun with
  | refl => exact ⟨mk, hmk⟩
  | tail _ hstep ih =>
    obtain ⟨mk₁, h₁⟩ := ih
    obtain ⟨mk₂, -, h₂⟩ := exists_xMarked_of_mainStep (R := R) hstep.toMainStep h₁
    exact ⟨mk₂, h₂⟩

/-- **And so is one a standard derivation reaches**, at the end of a phase or inside the run of the
phase it is in. -/
theorem exists_xMarked_of_stdStar {R : Rules S α} {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hstd : XStdStar R Γ Γ') (hmk : XMarked mk Γ) : ∃ mk' : Marking S α, XMarked mk' Γ' := by
  induction hstd with
  | start hdisc => exact exists_xMarked_of_discardStar (R := R) hdisc hmk
  | phase _ _ hstep hrun _ hdisc ih =>
    obtain ⟨mk₁, h₁⟩ := ih
    obtain ⟨mk₂, -, h₂⟩ := exists_xMarked_of_mainStep hstep h₁
    obtain ⟨mk₃, h₃⟩ := exists_xMarked_of_preStar hrun h₂
    exact exists_xMarked_of_discardStar (R := R) hdisc h₃

theorem exists_xMarked_of_stdReach {R : Rules S α} {mk : Marking S α} {Γ Γ' : XSystem S α ι}
    (hreach : XStdReach R Γ Γ') (hmk : XMarked mk Γ) : ∃ mk' : Marking S α, XMarked mk' Γ' := by
  cases hreach with
  | phases h => exact exists_xMarked_of_stdStar h hmk
  | inside h _ hstep hrun =>
    obtain ⟨mk₁, h₁⟩ := exists_xMarked_of_stdStar h hmk
    obtain ⟨mk₂, -, h₂⟩ := exists_xMarked_of_mainStep hstep h₁
    exact exists_xMarked_of_preStar hrun h₂
  | discarding h _ hstep hrun hdisc =>
    obtain ⟨mk₁, h₁⟩ := exists_xMarked_of_stdStar h hmk
    obtain ⟨mk₂, -, h₂⟩ := exists_xMarked_of_mainStep hstep h₁
    obtain ⟨mk₃, h₃⟩ := exists_xMarked_of_preStar hrun h₂
    exact exists_xMarked_of_discardStar (R := R) hdisc h₃

/-- **Every system a derivation reaches is marked**, starting from an initial one: §4.1's typing
discipline is not a convention one has to carry by hand but a property of the procedure. -/
theorem exists_xMarked_of_reachable {R : Rules S α} {Γ₀ : CSystem S α ι} (hwf : SysWF Γ₀)
    {Λ : XSystem S α ι} (hder : XTransStar R (ofCSystem Γ₀) Λ) :
    ∃ mk : Marking S α, XMarked mk Λ :=
  exists_xMarked_of_transStar hder (xMarked_ofCSystem hwf)

/-- And so is every system a **standard** derivation reaches. -/
theorem exists_xMarked_of_stdReachable {R : Rules S α} {Γ₀ : CSystem S α ι} (hwf : SysWF Γ₀)
    {Λ : XSystem S α ι} (hreach : XStdReach R (ofCSystem Γ₀) Λ) :
    ∃ mk : Marking S α, XMarked mk Λ :=
  exists_xMarked_of_stdReach hreach (xMarked_ofCSystem hwf)

end MarkInv

end Procedure
