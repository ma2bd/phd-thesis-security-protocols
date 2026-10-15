import Compute.Leaves

/-!
# Completeness walked through the pruned search, the solution carried

`exists_ne_unsat_of_lit` (`Compute/Prune.lean`) walks a literal chain through the decision: a
pruned phase is replayed from an end of the pruning node's `Discard` run, and the rest descends. The
inclusion verdict (`PLAN-TOOL.md`, layer 7, fact 3) needs the same walk to **carry the input's
solution** — Definition 4.3's `θ ⊨ Σ`, clause (vi) included — to the leaf it ends at, read together
with that leaf's pending equations. The predicate `CarryAt` is what it carries: an assignment
solving the leaf and avoiding its binders, and α-variants of the pending equations, binders avoided
too, through which `θ` is linked.

Two lemmas move it. Across a replay (`CarryAt.repl`): the assignment is read through the renaming
(`xSatBy_of_subN_ren`), the richer leaf's equations are the poorer's or read as pruned equations —
which are pending, so their variants are at hand (`XEqnTrack`, `XEqv.of_alpha`) — and the
congruence renames (`XEqv.ren`). Across a descent (`CarryAt.extend`): the new pending equations get
fresh variants, and the assignment is patched to the identity on their binders (`rcPatch`). The
walk itself is `exists_leaf_of_lit`, and `exists_leaf_carry` reads it from the input.

The walk needs one fact `exists_ne_unsat_of_lit` did not: a node of the chain the search makes a
leaf of must be the chain's end, since the solution is carried to the end only. The chain records
it (`XOpen` at every phase: completeness stops at the first resolved system, and the record travels
to the pruned twins by `XOpen.of_subsumes`), and `resolved_of_test` reads the contradiction.
-/

namespace Compute

open Preliminaires Specification Procedure

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Binder avoidance under a renaming -/

section AvoidRen

variable [DecidableEq (Sigma α)]

/-- **An assignment avoiding the renamed binders avoids them, read through the renaming.** -/
theorem soAvoids_rcRen {ρ σ : Ren S α} (hinv : RenInv ρ σ) {rc : Subst S α α}
    {Zs : List (Sigma α)}
    (h : SoAvoids rc (Zs.map fun q : Sigma α => (⟨q.1, ρ q.1 q.2⟩ : Sigma α))) :
    SoAvoids (rcRen σ ρ rc) Zs := by
  refine ⟨fun p hp => ?_, fun υ y hy q hq => ?_⟩
  · simp only [rcRen, h.1 _ (List.mem_map.mpr ⟨p, hp, rfl⟩), Term.subst_var, Ren.toSubst_apply,
      hinv.left]
  · simp only [rcRen, Term.varFinset_ren', Finset.mem_image] at hq
    obtain ⟨⟨τ', x'⟩, hq', rfl⟩ := hq
    have hyZ : (⟨υ, ρ υ y⟩ : Sigma α) ∉ Zs.map fun q : Sigma α => (⟨q.1, ρ q.1 q.2⟩ : Sigma α) := by
      intro hc
      obtain ⟨z, hz, hze⟩ := List.mem_map.mp hc
      have hz' : z = ⟨υ, y⟩ := Ren.sigma_injective hinv.injective hze
      exact hy (hz' ▸ hz)
    intro hc
    refine h.2 υ (ρ υ y) hyZ ⟨τ', x'⟩ hq' (List.mem_map.mpr ⟨⟨τ', σ τ' x'⟩, hc, ?_⟩)
    simp only [hinv.right]

/-- **An assignment avoiding an equation avoids its renaming**, read through the renaming, when the
renaming fixes the equation's free variables. -/
theorem avoidsEqn_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {rc : Subst S α α} {e : XItem S α ι}
    (heqn : XItem.IsEqn e) (hfix : ∀ p ∈ e.eqnFreeOf, σ p.1 p.2 = p.2) (h : AvoidsEqn rc e) :
    AvoidsEqn (rcRen σ ρ rc) (XItem.ren σ e) := by
  obtain ⟨Zs, τ, M, N, rfl⟩ := heqn.exists
  have hav : SoAvoidsOn rc Zs (eqnFree Zs M N) := h Zs rfl
  have hfix' : ∀ p ∈ eqnFree Zs M N, σ p.1 p.2 = p.2 := hfix
  have hinj : Ren.Injective σ := hinv.symm.injective
  intro Zs' hZs'
  simp only [XItem.ren, XItem.binderList, Option.some.injEq] at hZs'
  subst hZs'
  rw [show (XItem.ren σ (XItem.eqn Zs M N : XItem S α ι)).eqnFreeOf = eqnFree Zs M N from
    eqnFree_ren hfix' hinj]
  refine ⟨fun p hp => ?_, fun p hp _ q hq => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    simp only [rcRen, hinv.right, hav.1 z hz, Term.subst_var, Ren.toSubst_apply]
  · have hρp : ρ p.1 p.2 = p.2 := by
      conv_lhs => rw [← hfix' p hp]
      exact hinv.right _ _
    simp only [rcRen, hρp, Term.varFinset_ren', Finset.mem_image] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    intro hc
    obtain ⟨z, hz, hze⟩ := List.mem_map.mp hc
    have hq'z : q' = z := Ren.sigma_injective hinj hze.symm
    exact hav.2 p hp hp.2 q' hq' (hq'z ▸ hz)

end AvoidRen

/-! ## Binder avoidance under the patch -/

section Patch

variable [DecidableEq (Sigma α)]

/-- **Avoiding a binder list survives the patch**: a patched variable becomes itself. -/
theorem soAvoids_rcPatch {rc : Subst S α α} {B : Finset (Sigma α)} {Zs : List (Sigma α)}
    (h : SoAvoids rc Zs) : SoAvoids (rcPatch rc B) Zs := by
  refine ⟨fun p hp => ?_, fun υ y hy q hq => ?_⟩
  · by_cases hpB : p ∈ B
    · exact rcPatch_of_mem hpB
    · rw [rcPatch_of_not_mem hpB]
      exact h.1 p hp
  · by_cases hyB : (⟨υ, y⟩ : Sigma α) ∈ B
    · simp only [rcPatch, hyB, ↓reduceIte, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact hy
    · simp only [rcPatch, hyB, ↓reduceIte] at hq
      exact h.2 υ y hy q hq

theorem soAvoidsOn_rcPatch {rc : Subst S α α} {B : Finset (Sigma α)} {Zs : List (Sigma α)}
    {W : Set (Sigma α)} (h : SoAvoidsOn rc Zs W) : SoAvoidsOn (rcPatch rc B) Zs W := by
  refine ⟨fun p hp => ?_, fun p hp hpZ q hq => ?_⟩
  · by_cases hpB : p ∈ B
    · exact rcPatch_of_mem hpB
    · rw [rcPatch_of_not_mem hpB]
      exact h.1 p hp
  · by_cases hpB : p ∈ B
    · rw [rcPatch_of_mem hpB, Term.varFinset_var, Finset.mem_singleton] at hq
      subst hq
      exact hpZ
    · rw [rcPatch_of_not_mem hpB] at hq
      exact h.2 p hp hpZ q hq

theorem avoidsEqn_rcPatch {rc : Subst S α α} {B : Finset (Sigma α)} {e : XItem S α ι}
    (h : AvoidsEqn rc e) : AvoidsEqn (rcPatch rc B) e :=
  fun Zs hZs => soAvoidsOn_rcPatch (h Zs hZs)

/-- **The binders of a system's equations**, as a finite set. -/
def bindersFinset (Γ : XSystem S α ι) : Finset (Sigma α) :=
  Γ.foldr (fun e acc => (e.binderList.getD []).toFinset ∪ acc) ∅

theorem mem_bindersFinset_of {Γ : XSystem S α ι} {e : XItem S α ι} (he : e ∈ Γ)
    {Zs : List (Sigma α)} (hZs : e.binderList = some Zs) {p : Sigma α} (hp : p ∈ Zs) :
    p ∈ bindersFinset Γ := by
  induction Γ with
  | nil => exact absurd he List.not_mem_nil
  | cons e' Γ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Finset.mem_union_left _ (by rw [hZs]; exact List.mem_toFinset.mpr hp)
    · exact Finset.mem_union_right _ (ih he)

theorem exists_of_mem_bindersFinset {Γ : XSystem S α ι} {p : Sigma α} (h : p ∈ bindersFinset Γ) :
    ∃ e ∈ Γ, ∃ Zs : List (Sigma α), e.binderList = some Zs ∧ p ∈ Zs := by
  induction Γ with
  | nil => simp [bindersFinset] at h
  | cons e Γ ih =>
    rcases Finset.mem_union.mp h with h | h
    · rw [List.mem_toFinset] at h
      cases hb : e.binderList with
      | none =>
        rw [hb, Option.getD_none] at h
        exact absurd h List.not_mem_nil
      | some Zs =>
        rw [hb, Option.getD_some] at h
        exact ⟨e, List.mem_cons_self .., Zs, hb, h⟩
    · obtain ⟨e', he', Zs, hZs, hp⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', Zs, hZs, hp⟩

theorem forall₂_append {β γ : Type} {Rel : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ} {m₁ : List β} {m₂ : List γ},
      List.Forall₂ Rel l₁ l₂ → List.Forall₂ Rel m₁ m₂ → List.Forall₂ Rel (l₁ ++ m₁) (l₂ ++ m₂)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hab htl, h => .cons hab (forall₂_append htl h)

end Patch

/-! ## What the walk carries -/

section Carry

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **`θ` solves the leaf with its pending equations** (Definition 4.3): an assignment `rc`
satisfying the leaf, leaving its parameters alone, needing at each constraint no more parameters
than the constraint's arity (Definition 4.3's well-formed `λ`, `XPhaseOk.levels`) and avoiding its
equations' binders, and α-variants `P'` of the pending equations `P`, whose binders `rc` avoids
too, such that `θ` and `rc` are identified on `V` by the equations of the leaf and the variants. -/
def CarryAt (E R : Rules S α) (V : Set (Sigma α)) (θ : Subst S α α) (Λ P : XSystem S α ι) : Prop :=
  ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (P' : XSystem S α ι),
    XSatBy E R false rc lv Λ ∧ RcOk rc Λ ∧
    (∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p) ∧
    (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs) ∧
    List.Forall₂ AlphaEqn P P' ∧ (∀ e ∈ P', AvoidsEqn rc e) ∧ XLinked V θ rc (Λ ++ P')

variable {E R : Rules S α} {V : Set (Sigma α)} {θ : Subst S α α}

/-- **From the input's solution**, no pending equation yet. -/
theorem CarryAt.of_sol {Λ : XSystem S α ι} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hsat : XSatBy E R false rc lv Λ) (hrc : RcOk rc Λ)
    (hlev : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    (hlink : XLinked V θ rc Λ) : CarryAt E R V θ Λ [] :=
  ⟨rc, lv, [], hsat, hrc, hlev, havoid, .nil, fun _ h => absurd h List.not_mem_nil,
    by rw [List.append_nil]; exact hlink⟩

theorem forall₂_imp_mem {β γ : Type} {Rel Rel' : β → γ → Prop} :
    ∀ {l₁ : List β} {l₂ : List γ}, List.Forall₂ Rel l₁ l₂ →
      (∀ a ∈ l₁, ∀ b ∈ l₂, Rel a b → Rel' a b) → List.Forall₂ Rel' l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons hab htl, h =>
    .cons (h _ (List.mem_cons_self ..) _ (List.mem_cons_self ..) hab)
      (forall₂_imp_mem htl fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb))

/-- **Across a replay.** The poorer leaf `Λ'` replays the richer `Λ` through `ρ` fixing `V'`, every
equation of `Λ` being one of `ρΛ'` or reading, under `rc`, as a pruned equation — one of the pending
`P` (`hE`), whose free variables lie in `V'` (`hfree`). -/
theorem CarryAt.repl {Λ Λ' P : XSystem S α ι} (h : CarryAt E R V θ Λ P) {V' : Set (Sigma α)}
    {ρ σ : Ren S α} (hrepl : XRepl V' ρ σ Λ' Λ) (hVV' : V ⊆ V')
    (hθ : ∀ p ∈ V, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ V')
    {Γ' Δ₁ : XSystem S α ι} (htrack : XEqnTrack Γ' Δ₁ (xRen ρ Λ') Λ)
    (hE : ∀ e ∈ Δ₁, XItem.IsEqn e → e ∉ Γ' → e ∈ P)
    (hfree : ∀ e ∈ P, XItem.IsEqn e ∧ ∀ p ∈ e.eqnFreeOf, p ∈ V') :
    CarryAt E R V θ Λ' P := by
  obtain ⟨rc, lv, P', hsat, hrc, hlev, havoid, halpha, havoidP, hlink⟩ := h
  have hfixσ : ∀ p ∈ V', σ p.1 p.2 = p.2 := hrepl.inv.fix_symm hrepl.fix
  refine ⟨rcRen σ ρ rc, lvRen σ ρ lv, xRen σ P', xSatBy_of_subN_ren hrepl.inv hrepl.sub hsat,
    rcOk_of_subN_ren hrepl.inv hrepl.sub hrc, ?_, ?_, ?_, ?_, ?_⟩
  · -- the arities, read through the renaming: the twins' constraints and parameters coincide
    intro p hp
    have hpΛ : (⟨p.1, ρ p.1 p.2⟩ : Sigma α) ∈ xDed Λ := by
      rw [← xDed_congr hrepl.sub.1, xDed_xRen]
      exact ⟨p, hp, rfl⟩
    have h1 := hlev _ hpΛ
    rw [← maxpar_congr hrepl.sub.1, ← dedLevel_congr hrepl.sub.1,
      dedLevel_xRen hrepl.inv.injective] at h1
    have h2 : maxpar Λ' (rcRen σ ρ rc p.1 p.2) = maxpar (xRen ρ Λ') (rc p.1 (ρ p.1 p.2)) := by
      rw [← maxpar_ren hrepl.inv.injective Λ' (rcRen σ ρ rc p.1 p.2)]
      congr 1
      simp only [rcRen, Term.subst_subst]
      exact Term.subst_eq_self_of_eq_var fun q _ => by
        simp only [Ren.toSubst_apply, Term.subst_var, hrepl.inv.right]
    rw [h2]
    exact h1
  · -- the poorer leaf's binders are the richer's, renamed
    intro Zs υ A B hit
    refine soAvoids_rcRen hrepl.inv (havoid _ υ (A.subst ρ.toSubst) (B.subst ρ.toSubst) ?_)
    exact hrepl.sub.subset _ (List.mem_map.mpr ⟨XItem.eqn Zs A B, hit, rfl⟩)
  · -- the renamed variants are variants, the renaming fixing the free variables
    rw [xRen, List.forall₂_map_right_iff]
    refine forall₂_imp_mem halpha fun e he e' _ hee' => hee'.ren hrepl.inv.symm ?_
    rintro Zs τ M N rfl p hp
    exact hfixσ p ((hfree _ he).2 p hp)
  · -- and the renamed assignment avoids them
    intro e'' he''
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he''
    obtain ⟨e, he, hee'⟩ := exists_of_forall₂_mem' halpha he'
    refine avoidsEqn_ren hrepl.inv hee'.isEqn' (fun p hp => hfixσ p ?_) (havoidP e' he')
    rw [hee'.eqnFreeOf_eq] at hp
    exact (hfree e he).2 p hp
  · -- the link: the richer equations are the poorer's or pending variants, then renamed
    intro p hp
    have h₁ : XEqv (xSubstSo rc (xRen ρ Λ' ++ P')) (θ p.1 p.2) (rc p.1 p.2) := by
      refine XEqv.of_alpha (fun it hit hEqn => ?_) (hlink p hp)
      rw [xSubstSo, List.map_append] at hit ⊢
      rcases List.mem_append.mp hit with hit | hit
      · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hit
        have heEqn : XItem.IsEqn e := XItem.IsEqn.of_substSo hEqn
        rcases htrack rc (fun _ _ _ hit' => eq_subst_of_solSo_mem hsat hit') e he heEqn with
          hmem | ⟨e₀, he₀, he₀Eqn, he₀Γ, heq⟩
        · exact Or.inl (List.mem_append_left _ (List.mem_map.mpr ⟨e, hmem, rfl⟩))
        · obtain ⟨e₀', he₀', hα⟩ := exists_of_forall₂_mem halpha (hE e₀ he₀ he₀Eqn he₀Γ)
          refine Or.inr ⟨XItem.substSo rc e₀',
            List.mem_append_right _ (List.mem_map.mpr ⟨e₀', he₀', rfl⟩), ?_⟩
          rw [heq]
          refine (alphaEqn_substSo hα ?_ (havoidP e₀' he₀')).symm
          -- `e₀`'s binders are `e`'s, which `rc` avoids
          refine avoidsEqn_of_soAvoids fun Zs hZs => ?_
          obtain ⟨Zs₀, τ₀, M₀, N₀, rfl⟩ := he₀Eqn.exists
          obtain ⟨Zs₁, τ₁, M₁, N₁, rfl⟩ := heEqn.exists
          have hb : Zs₁ = Zs := by
            have h₁ := congrArg XItem.binderList heq
            simp only [XItem.substSo, XItem.binderList, Option.some.injEq] at h₁ hZs
            exact h₁.trans hZs
          exact hb ▸ havoid _ _ _ _ he
      · exact Or.inl (List.mem_append_right _ hit)
    have h₂ := XEqv.ren hrepl.inv.symm h₁
    rw [← xSubstSo_ren hrepl.inv.right, xRen_append, xRen_xRen hrepl.inv.left] at h₂
    have hθp : (θ p.1 p.2).subst σ.toSubst = θ p.1 p.2 :=
      Term.subst_eq_self_of_eq_var fun q hq => by
        rw [Ren.toSubst_apply, hfixσ q (hθ p hp q hq)]
    have hrcp : (rc p.1 p.2).subst σ.toSubst = rcRen σ ρ rc p.1 p.2 := by
      simp only [rcRen, hrepl.fix p (hVV' hp)]
    rw [hθp, hrcp] at h₂
    exact h₂

/-- **Across a descent.** New pending equations `Q`, free over the leaf's variables, get fresh
α-variants, and the assignment is patched to the identity on their binders: the leaf, the old
variants and the link do not see the patch, and the new variants are avoided. -/
theorem CarryAt.extend [Finite ι] [∀ τ : S.Srt, Infinite (α τ)] {Λ P Q : XSystem S α ι}
    (h : CarryAt E R V θ Λ P) (hV : V ⊆ xVars Λ)
    (hQ : ∀ e ∈ Q, XItem.IsEqn e ∧ ∀ p ∈ e.eqnFreeOf, p ∈ xVars Λ) :
    CarryAt E R V θ Λ (P ++ Q) := by
  have := Fintype.ofFinite ι
  obtain ⟨rc, lv, P', hsat, hrc, hlev, havoid, halpha, havoidP, hlink⟩ := h
  -- what the fresh binders must avoid: the leaf, the old variants, and the leaf's recipes
  obtain ⟨Q', hQ', hfresh⟩ := exists_alpha_list Q (fun e he => (hQ e he).1)
    (xVarsFinset Λ ∪ xVarsFinset P' ∪ (xVarsFinset Λ).biUnion fun p => (rc p.1 p.2).varFinset)
  have hBF : ∀ p ∈ bindersFinset Q',
      p ∉ xVarsFinset Λ ∪ xVarsFinset P' ∪
        (xVarsFinset Λ).biUnion fun p => (rc p.1 p.2).varFinset := by
    intro p hp hpF
    obtain ⟨e', he', Zs, hZs, hpZ⟩ := exists_of_mem_bindersFinset hp
    exact hfresh e' he' Zs hZs p hpZ hpF
  have hBΛ : ∀ p ∈ bindersFinset Q', p ∉ xVars Λ := fun p hp hc =>
    hBF p hp (Finset.mem_union_left _ (Finset.mem_union_left _ (mem_xVarsFinset.mpr hc)))
  refine ⟨rcPatch rc (bindersFinset Q'), lv, P' ++ Q', xSatBy_rcPatch hBΛ hsat, rcOk_rcPatch hrc,
    fun p hp => ?_, fun Zs υ A B hit => soAvoids_rcPatch (havoid Zs υ A B hit),
    forall₂_append halpha hQ', ?_, ?_⟩
  · -- the patch moves no constrained variable's recipe
    rw [rcPatch_of_not_mem fun hc =>
      hBΛ p hc (Or.inr (xBound_subset_xIntro Λ (xDed_subset_xBound Λ hp)))]
    exact hlev p hp
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact avoidsEqn_rcPatch (havoidP e he)
    · -- a fresh variant: its binders are patched, and the recipes of its free variables avoid them
      obtain ⟨e₀, he₀, hα⟩ := exists_of_forall₂_mem' hQ' he
      intro Zs hZs
      have hZB : ∀ z ∈ Zs, z ∈ bindersFinset Q' := fun z hz => mem_bindersFinset_of he hZs hz
      refine ⟨fun p hp => rcPatch_of_mem (hZB p hp), fun p hp hpZ q hq => ?_⟩
      have hpΛ : p ∈ xVars Λ := (hQ e₀ he₀).2 p (by rw [← hα.eqnFreeOf_eq]; exact hp)
      by_cases hpB : p ∈ bindersFinset Q'
      · rw [rcPatch_of_mem hpB, Term.varFinset_var, Finset.mem_singleton] at hq
        subst hq
        exact hpZ
      · rw [rcPatch_of_not_mem hpB] at hq
        intro hqZ
        exact hBF q (hZB q hqZ) (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, mem_xVarsFinset.mpr hpΛ, hq⟩))
  · -- the link does not see the patch, and the new variants only enlarge the congruence
    have hB : ∀ it ∈ Λ ++ P', ∀ p ∈ XItem.recipeVars it, p ∉ bindersFinset Q' := by
      intro it hit p hp hpB
      refine hBF p hpB (Finset.mem_union_left _ ?_)
      rcases List.mem_append.mp hit with hit | hit
      · exact Finset.mem_union_left _ (mem_xVarsFinset.mpr (mem_xVars_of_mem_recipeVars hit hp))
      · exact Finset.mem_union_right _ (mem_xVarsFinset.mpr (mem_xVars_of_mem_recipeVars hit hp))
    have hlink' := xLinked_rcPatch hB (fun p hp hpB => hBΛ p hpB (hV hp)) hlink
    intro p hp
    refine XEqv.mono ?_ (hlink' p hp)
    rw [xSubstSo, xSubstSo]
    exact List.map_subset _ (by rw [← List.append_assoc]; exact List.subset_append_left _ _)

end Carry

/-! ## The walk -/

section Free

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **The free variables of a legal pending equation are variables the system keeps.** -/
theorem PendOk.eqnFreeOf_subset {Γ : XSystem S α ι} {e : XItem S α ι} (h : PendOk Γ e) :
    e.eqnFreeOf ⊆ xKeep Γ := by
  obtain ⟨Zs, τ, M, N, rfl, hM, hN⟩ := h
  intro p hp
  obtain ⟨hp, hpZ⟩ := hp
  rcases hp with hp | hp
  · exact (hM.2 hp).resolve_right hpZ
  · exact (hN.2 hp).resolve_right hpZ

end Free

section Walk

variable [Kinds S] [DecidablePred (Kinds.Pub (S := S))] [DecidableEq S.Srt] [DecidableEq S.Op]
  [DecidableEq (Sigma α)] [Fresh S α] [Inhabited ι] [Fintype ι] [Nonempty ι] [Subsingleton ι]
  {E R₀ : RuleList S α} {fuel : Nat} {F : Set (Sigma α)}

/-- **A literal chain keeps the parameters and the resolved variables.** -/
theorem Lit.xKeep_mono : ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E fuel R₀ n Γ Λ →
    xKeep Γ ⊆ xKeep Λ
  | _, _, _, .zero _ => subset_rfl
  | _, _, _, .phase _ hΘ hΔ hΔ' hrest =>
    (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ))).trans
      ((xKeep_mono_of_xPreStar (preSat_sound hΔ).1).trans
        ((xKeep_mono_of_xDiscardStar (discardAll_sound hΔ')).trans (Lit.xKeep_mono hrest)))
  | _, _, _, .phase₁ _ hΘ hΔ hΔ' hrest =>
    (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_context₁
      (mem_stepContext₁_of_data hΘ)))).trans
      ((xKeep_mono_of_xPreStar (preSat_sound hΔ).1).trans
        ((xKeep_mono_of_xDiscardStar (policyAll_sound hΔ').toStar).trans (Lit.xKeep_mono hrest)))

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **The walk**: a literal chain from a member of a `Discard`-run list `L` to a resolved system
the carried solution solves — with the pending equations `P` legal at every member and containing
what the phases pruned at any of them would have added — ends, in the search from some member of
`L` with `P`, at a leaf the solution solves with that leaf's pending equations. A pruned phase is
replayed from an end of the source's `Discard` run (`discardAll_repl`, `Lit.repl`) and the solution
carried across (`CarryAt.repl`); a phase the search explores descends into the run's ends, the
solution extended by their pending equations (`CarryAt.extend`); and a node of the chain the
search would stop at is not a phase's start (`XOpen.notRes`). -/
theorem exists_leaf_of_lit (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules)
    {V : Set (Sigma α)} {θ : Subst S α α}
    (hθ : ∀ p ∈ V, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ V) :
    ∀ (n : Nat) (L : List (XSystem S α ι)) (P : XSystem S α ι),
      (∀ {Γ' Γ'' : XSystem S α ι}, Γ' ∈ L → Γ'' ∈ discardAll Γ' → Γ'' ∈ L) →
      (∀ Γ' ∈ L, SearchInv R₀ F Γ') → (∀ Γ' ∈ L, ∀ e ∈ P, PendOk Γ' e) →
      (∀ e ∈ pendingOf fuel R₀ L, e ∈ P) →
      ∀ {Γ' Λ : XSystem S α ι}, Γ' ∈ L → Lit E fuel R₀ n Γ' Λ →
        XResolved E.toRules (renClosureInj R₀.toRules) Λ → V ⊆ xKeep Γ' →
        CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ P →
        ∃ Γ'' ∈ L, ∀ (hinv : SearchInv R₀ F Γ'') (hP' : ∀ e ∈ P, PendOk Γ'' e)
          (ls : Leaves E R₀ fuel Γ''), leavesFrom D E fuel Γ'' hinv P hP' = some ls →
          ∃ x ∈ ls, CarryAt E.toRules (renClosureInj R₀.toRules) V θ x.1.1 x.1.2 := by
  intro n
  induction n with
  | zero =>
    intro L P _ _ _ _ Γ' Λ hΓ'L hlit hres _ hcarry
    cases hlit
    refine ⟨Γ', hΓ'L, fun hinv hP' ls hls => ?_⟩
    rw [leavesFrom] at hls
    split at hls
    case h_1 =>
      rw [Option.some.injEq] at hls
      subst hls
      exact ⟨_, List.mem_singleton_self _, hcarry⟩
    case h_2 => exact absurd hls (by simp)
    case h_3 hres' => exact absurd hres' (resolvedTest?_ne_some_false hconf hres)
  | succ n ih =>
    intro L P hLc hL hP hPL Γ' Λ hΓ'L hlit hres hV hcarry
    have hfree : ∀ e ∈ P, XItem.IsEqn e ∧ ∀ p ∈ e.eqnFreeOf, p ∈ xKeep Γ' := fun e he =>
      ⟨(hP Γ' hΓ'L e he).isEqn, fun p hp => (hP Γ' hΓ'L e he).eqnFreeOf_subset hp⟩
    have hθ' : ∀ p ∈ V, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ xKeep Γ' := fun p hp q hq =>
      hV (hθ p hp q hq)
    cases hlit with
    | @phase _ _ Θ Δ₁ Δ₁' _ hopen hΘ hΔ₁ hΔ₁' hrest =>
      by_cases hsub : subNTest Γ' Δ₁ = true
      · -- pruned: the rest of the chain replays from an end of the source's `Discard` run
        obtain ⟨Γ'', hΓ'', hrepl'', htrackD⟩ :=
          discardAll_repl hΔ₁' (xRepl_of_subN (V := xKeep Γ') (subNTest_iff.mp hsub))
        have hkeep : xKeep Γ' ⊆ xKeep Γ'' := xKeep_mono_of_xDiscardStar (discardAll_sound hΓ'')
        obtain ⟨Λ', ρ', σ', hlit', hreplΛ, htrackL⟩ := Lit.repl hvarsR hrest hrepl'' hkeep
        have htrack : XEqnTrack Γ' Δ₁ (xRen ρ' Λ') Λ := by
          have h := htrackD.trans htrackL fun _ hrc => hrest.absorbs hrc
          simpa only [xRen_id] using h
        have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' P :=
          hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hPL e
            (mem_pendingOf_of_pruned₄ hΓ'L hΘ hΔ₁ hsub (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩)))
            hfree
        exact ih L P hLc hL hP hPL (hLc hΓ'L hΓ'') hlit'
          (hreplΛ.toSubsumesV.toSubsumes.resolved hres) (hV.trans hkeep) hcarry'
      · -- explored: the leaf is below an end of the phase's `Discard` run
        have hΘm : Θ ∈ mainSteps fuel R₀ Γ' := mem_mainSteps_of_mainSteps₄ hΘ
        have hkeep : ∀ z ∈ discardAll Δ₁, xKeep Γ' ⊆ xKeep z := fun z hz =>
          (xKeep_mono_of_xMainStep (mainSteps_sound hΘm)).trans
            ((xKeep_mono_of_xPreStar (preSat_sound hΔ₁).1).trans
              (xKeep_mono_of_xDiscardStar (discardAll_sound hz)))
        have hP'' : ∀ z ∈ discardAll Δ₁, ∀ e ∈ P ++ pendingOf fuel R₀ (discardAll Δ₁),
            PendOk z e := fun z hz e he =>
          (List.mem_append.mp he).elim (fun he => (hP Γ' hΓ'L e he).mono (hkeep z hz))
            (fun he => pendOk_pendingOf_discardAll D (hL Γ' hΓ'L) hΘm hΔ₁ hz e he)
        have hkeepΛ : xKeep Δ₁' ⊆ xKeep Λ := hrest.xKeep_mono
        have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ
            (P ++ pendingOf fuel R₀ (discardAll Δ₁)) :=
          hcarry.extend (hV.trans ((hkeep _ hΔ₁').trans (hkeepΛ.trans (xKeep_subset_xVars Λ))))
            fun e he => ⟨(hP'' _ hΔ₁' e (List.mem_append_right _ he)).isEqn, fun p hp =>
              xKeep_subset_xVars Λ (hkeepΛ
                ((hP'' _ hΔ₁' e (List.mem_append_right _ he)).eqnFreeOf_subset hp))⟩
        obtain ⟨Γ₂, hΓ₂, hleaf⟩ := ih (discardAll Δ₁) (P ++ pendingOf fuel R₀ (discardAll Δ₁))
          (fun h h' => discardAll_trans h h') (fun z hz => (hL Γ' hΓ'L).phase D hΘm hΔ₁ hz) hP''
          (fun e he => List.mem_append_right _ he) hΔ₁' hrest hres (hV.trans (hkeep _ hΔ₁'))
          hcarry'
        refine ⟨Γ', hΓ'L, fun hinv hP' ls hls => ?_⟩
        rw [leavesFrom] at hls
        split at hls
        case h_1 hres' =>
          exact absurd (xResolved_renClosureInj (resolved_of_test hconf hres')) hopen.notRes
        case h_2 => exact absurd hls (by simp)
        case h_3 =>
          split at hls
          case h_2 => exact absurd hls (by simp)
          case h_1 l₁ l₂ hl₁ _ =>
            rw [Option.some.injEq] at hls
            subst hls
            unfold leavesFour at hl₁
            obtain ⟨lx, hlx, hsubx⟩ := optFlatMap_eq_some hl₁ hΘ
            dsimp only at hlx
            obtain ⟨ly, hly, hsuby⟩ := optFlatMap_eq_some hlx hΔ₁
            simp only [hsub] at hly
            obtain ⟨lz, hlz, hsubz⟩ := optFlatMap_eq_some hly hΓ₂
            dsimp only at hlz
            rw [Option.map_eq_some_iff] at hlz
            obtain ⟨l, hl, rfl⟩ := hlz
            obtain ⟨x, hx, hcx⟩ := hleaf _ _ l hl
            obtain ⟨hgood, hmem⟩ := Leaves.mem_ofPhase ⟨x.2, hx⟩
            exact ⟨⟨x.1, hgood⟩, List.mem_append_left _ (hsubx _ (hsuby _ (hsubz _ hmem))), hcx⟩
    | @phase₁ _ _ c₁ Θ Δ₁ Δ₁' _ it hopen hΘ hΔ₁ hΔ₁' hrest =>
      have hΘm : Θ ∈ mainSteps fuel R₀ Γ' :=
        mem_mainSteps_of_context₁ (mem_stepContext₁_of_data hΘ)
      by_cases hsub : subNTest Γ' Δ₁ = true
      · -- pruned at the pre-resolved system
        obtain ⟨Γ'', hΓ'', hrepl'', htrackD⟩ := discardAll_repl (mem_discardAll_of_policyAll hΔ₁')
          (xRepl_of_subN (V := xKeep Γ') (subNTest_iff.mp hsub))
        have hkeep : xKeep Γ' ⊆ xKeep Γ'' := xKeep_mono_of_xDiscardStar (discardAll_sound hΓ'')
        obtain ⟨Λ', ρ', σ', hlit', hreplΛ, htrackL⟩ := Lit.repl hvarsR hrest hrepl'' hkeep
        have htrack : XEqnTrack Γ' Δ₁ (xRen ρ' Λ') Λ := by
          have h := htrackD.trans htrackL fun _ hrc => hrest.absorbs hrc
          simpa only [xRen_id] using h
        have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' P :=
          hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hPL e
            (mem_pendingOf_of_pruned₁ hΓ'L hΘ hΔ₁ hsub (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩)))
            hfree
        exact ih L P hLc hL hP hPL (hLc hΓ'L hΓ'') hlit'
          (hreplΛ.toSubsumesV.toSubsumes.resolved hres) (hV.trans hkeep) hcarry'
      · by_cases hpol : policyPruneN Γ' (xFrameList c₁).length Δ₁ = true
        · -- pruned at the cut: the clause's first `Discard` leaves a system the source subsumes
          obtain ⟨Λ₁, Λ₂, jt, hpc, hcut⟩ := policyPruneN_eq_true hpol
          obtain ⟨τ, M, t, rfl, -, -, -, -⟩ := policyCut_eq_some hpc
          have hmem := hΔ₁'
          unfold policyAll at hmem
          rw [hpc, List.mem_flatMap] at hmem
          obtain ⟨Δ₂, hΔ₂, hmem⟩ := hmem
          have hΔ₂' := hΔ₂
          obtain ⟨N, -, rfl⟩ := mem_discardAt_know_iff.mp hΔ₂'
          obtain ⟨Γ'', hΓ'', hrepl'', htrackD⟩ := discardAll_repl hmem
            (xRepl_of_subN (V := xKeep Γ') (XSubN.cons_slack_mid (subNTest_iff.mp hcut) rfl))
          have hkeep : xKeep Γ' ⊆ xKeep Γ'' :=
            xKeep_mono_of_xDiscardStar (discardAll_sound hΓ'')
          obtain ⟨Λ', ρ', σ', hlit', hreplΛ, htrackL⟩ := Lit.repl hvarsR hrest hrepl'' hkeep
          have htrack : XEqnTrack Γ' (Λ₁ ++ XItem.eqn [] N M :: Λ₂) (xRen ρ' Λ') Λ := by
            have h := htrackD.trans htrackL fun _ hrc => hrest.absorbs hrc
            simpa only [xRen_id] using h
          have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' P :=
            hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hPL e
              (mem_pendingOf_of_cut hΓ'L hΘ hΔ₁ hpc hcut hΔ₂
                (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩))) hfree
          exact ih L P hLc hL hP hPL (hLc hΓ'L hΓ'') hlit'
            (hreplΛ.toSubsumesV.toSubsumes.resolved hres) (hV.trans hkeep) hcarry'
        · -- explored
          have hkeep : ∀ z ∈ policyAll (xFrameList c₁).length Δ₁, xKeep Γ' ⊆ xKeep z :=
            fun z hz => (xKeep_mono_of_xMainStep (mainSteps_sound hΘm)).trans
              ((xKeep_mono_of_xPreStar (preSat_sound hΔ₁).1).trans
                (xKeep_mono_of_xDiscardStar (policyAll_sound hz).toStar))
          have hP'' : ∀ z ∈ policyAll (xFrameList c₁).length Δ₁,
              ∀ e ∈ P ++ pendingOf fuel R₀ (policyAll (xFrameList c₁).length Δ₁), PendOk z e :=
            fun z hz e he => (List.mem_append.mp he).elim
              (fun he => (hP Γ' hΓ'L e he).mono (hkeep z hz))
              (fun he => pendOk_pendingOf_policyAll D (hL Γ' hΓ'L) hΘm hΔ₁ hz e he)
          have hkeepΛ : xKeep Δ₁' ⊆ xKeep Λ := hrest.xKeep_mono
          have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ
              (P ++ pendingOf fuel R₀ (policyAll (xFrameList c₁).length Δ₁)) :=
            hcarry.extend (hV.trans ((hkeep _ hΔ₁').trans (hkeepΛ.trans (xKeep_subset_xVars Λ))))
              fun e he => ⟨(hP'' _ hΔ₁' e (List.mem_append_right _ he)).isEqn, fun p hp =>
                xKeep_subset_xVars Λ (hkeepΛ
                  ((hP'' _ hΔ₁' e (List.mem_append_right _ he)).eqnFreeOf_subset hp))⟩
          obtain ⟨Γ₂, hΓ₂, hleaf⟩ := ih (policyAll (xFrameList c₁).length Δ₁)
            (P ++ pendingOf fuel R₀ (policyAll (xFrameList c₁).length Δ₁))
            (fun h h' => mem_policyAll_trans h h')
            (fun z hz => (hL Γ' hΓ'L).phase D hΘm hΔ₁ (mem_discardAll_of_policyAll hz)) hP''
            (fun e he => List.mem_append_right _ he) hΔ₁' hrest hres (hV.trans (hkeep _ hΔ₁'))
            hcarry'
          refine ⟨Γ', hΓ'L, fun hinv hP' ls hls => ?_⟩
          rw [leavesFrom] at hls
          split at hls
          case h_1 hres' =>
            exact absurd (xResolved_renClosureInj (resolved_of_test hconf hres')) hopen.notRes
          case h_2 => exact absurd hls (by simp)
          case h_3 =>
            split at hls
            case h_2 => exact absurd hls (by simp)
            case h_1 l₁ l₂ _ hl₂ =>
              rw [Option.some.injEq] at hls
              subst hls
              unfold leavesCtx₁ at hl₂
              obtain ⟨lx, hlx, hsubx⟩ := optFlatMap_eq_some hl₂ hΘ
              dsimp only at hlx
              obtain ⟨ly, hly, hsuby⟩ := optFlatMap_eq_some hlx hΔ₁
              simp only [hsub, hpol] at hly
              obtain ⟨lz, hlz, hsubz⟩ := optFlatMap_eq_some hly hΓ₂
              dsimp only at hlz
              rw [Option.map_eq_some_iff] at hlz
              obtain ⟨l, hl, rfl⟩ := hlz
              obtain ⟨x, hx, hcx⟩ := hleaf _ _ l hl
              obtain ⟨hgood, hmem⟩ := Leaves.mem_ofPhase ⟨x.2, hx⟩
              exact ⟨⟨x.1, hgood⟩, List.mem_append_right _ (hsubx _ (hsuby _ (hsubz _ hmem))),
                hcx⟩

/-- **Completeness of the leaf search, the solution carried**: a derivation the enumerators make
from the input to a resolved system that an assignment solves, linked to `θ` on the variables the
input keeps, ends — walked through the pruned search — at a leaf of `leavesSys` that `θ` solves
with the leaf's pending equations. The literal chain is read off the derivation
(`exists_lit_of_xStdEnum`) and the solution carried along the renaming of its end
(`CarryAt.repl` at an invertible renaming), then extended by the opening run's pending equations
(`CarryAt.extend`) before the walk. -/
theorem exists_leaf_carry (D : TermData R₀ F)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset) (hconf : Confluent E.toRules)
    {Γ₀ : XSystem S α ι} (hok : XSysOk Γ₀) (hav : XAvoids F Γ₀) (hpre : XPreResolved Γ₀)
    (htot : XTotStratSys Γ₀) (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    (hpend : ∀ z ∈ discardAll Γ₀, ∀ e ∈ pendingOf fuel R₀ (discardAll Γ₀), PendOk z e)
    {Λ : XSystem S α ι} (hstd : XStdEnum E.toRules fuel R₀ Γ₀ Λ)
    (hres : XResolved E.toRules (renClosureInj R₀.toRules) Λ) {θ rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hθ : ∀ p ∈ xKeep Γ₀, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ xKeep Γ₀)
    (hsat : XSatBy E.toRules (renClosureInj R₀.toRules) false rc lv Λ) (hrc : RcOk rc Λ)
    (hlev : ∀ p ∈ xDed Λ, maxpar Λ (rc p.1 p.2) ≤ dedLevel Λ p)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    (hlink : XLinked (xKeep Γ₀) θ rc Λ) {ls : Leaves E R₀ fuel Γ₀}
    (hls : leavesSys D E fuel Γ₀ hok hav hpre htot hpf hpend = some ls) :
    ∃ x ∈ ls, CarryAt E.toRules (renClosureInj R₀.toRules) (xKeep Γ₀) θ x.1.1 x.1.2 := by
  obtain ⟨Γ₁, hΓ₁, n, Λ', hlit, hren⟩ :=
    exists_lit_of_xStdEnum hstd subset_rfl (XRenEq.refl (xKeep Γ₀) Γ₀)
  have hres' : XResolved E.toRules (renClosureInj R₀.toRules) Λ' :=
    (xSubsumes_of_renEq_subN (hren.mono (Set.empty_subset _)) (XSubN.refl Λ)).resolved hres
  -- the solution travels along the renaming of the chain's end
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  have hrepl : XRepl (xKeep Γ₀) σ ρ (xRen ρ Λ) Λ :=
    ⟨hinv.symm, hinv.fix_symm hfix, by rw [xRen_xRen hinv.left]; exact XSubN.refl Λ⟩
  have hcarry₁ : CarryAt E.toRules (renClosureInj R₀.toRules) (xKeep Γ₀) θ (xRen ρ Λ) [] :=
    (CarryAt.of_sol hsat hrc hlev havoid hlink).repl hrepl subset_rfl hθ (Γ' := Λ) (Δ₁ := Λ)
      (by rw [xRen_xRen hinv.left]; exact XEqnTrack.refl Λ Λ) (fun e he _ hnot => absurd he hnot)
      (fun e he => absurd he List.not_mem_nil)
  -- then the opening run's pending equations join it
  have hkeep₁ : xKeep Γ₀ ⊆ xKeep Γ₁ := xKeep_mono_of_xDiscardStar (discardAll_sound hΓ₁)
  have hkeepΛ : xKeep Γ₁ ⊆ xKeep (xRen ρ Λ) := hlit.xKeep_mono
  have hcarry₂ := hcarry₁.extend (Q := pendingOf fuel R₀ (discardAll Γ₀))
    (hkeep₁.trans (hkeepΛ.trans (xKeep_subset_xVars _))) fun e he =>
      ⟨(hpend Γ₁ hΓ₁ e he).isEqn, fun p hp =>
        xKeep_subset_xVars _ (hkeepΛ ((hpend Γ₁ hΓ₁ e he).eqnFreeOf_subset hp))⟩
  rw [List.nil_append] at hcarry₂
  have hL : ∀ z ∈ discardAll Γ₀, SearchInv R₀ F z := fun z hz =>
    ⟨hok.discardStar (discardAll_sound hz), xPreResolved_of_discardStar (discardAll_sound hz) hpre,
      discardAll_avoids hz hav, xTotStratSys_of_discardStar hok.wf (discardAll_sound hz) htot,
      hpf.discardStar (discardAll_sound hz)⟩
  obtain ⟨Γ'', hΓ'', hleaf⟩ := exists_leaf_of_lit D hvarsR hconf hθ n (discardAll Γ₀)
    (pendingOf fuel R₀ (discardAll Γ₀)) (fun h h' => discardAll_trans h h') hL hpend
    (fun _ he => he) hΓ₁ hlit hres' hkeep₁ hcarry₂
  -- and the search's answer at that end holds the leaf
  unfold leavesSys at hls
  obtain ⟨lx, hlx, hsubx⟩ := optFlatMap_eq_some hls hΓ''
  dsimp only at hlx
  rw [Option.map_eq_some_iff] at hlx
  obtain ⟨l, hl, rfl⟩ := hlx
  obtain ⟨x, hx, hcx⟩ := hleaf _ _ l hl
  exact ⟨⟨x.1, _⟩, hsubx _ (List.mem_map.mpr ⟨x, hx, rfl⟩), hcx⟩

end Walk

end Compute
