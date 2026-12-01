import Compute.Leaves

/-!
# Completeness walked through the pruned search, the solution carried

`exists_ne_unsat_of_lit` (`Compute/Prune.lean`) walks a literal chain through the decision: a pruned
phase is replayed from an end of the pruning node's `Discard` run, and the rest descends. The
inclusion verdict (`PLAN-TOOL.md`, layer 7, fact 3) needs the same walk to **carry the input's
solution** — `def:solutions_sce`'s `θ ⊨ Σ`, clause (vi) included — to the leaf it ends at, read
together with that leaf's pending equations. The predicate `CarryAt` is what it carries: an
assignment solving the leaf and avoiding its binders, and α-variants of the pending equations,
binders avoided too, through which `θ` is linked.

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

/-- **`θ` solves the leaf with its pending equations** (`def:solutions_sce`): an assignment `rc`
satisfying the leaf — its recipe at each constraint legal at the constraint's position, which is
`def:solutions_sce`'s well-formed `λ`, being part of `XSatBy` — leaving its parameters alone and
avoiding its equations' binders, and α-variants `P'` of the pending equations `P`, whose binders
`rc` avoids too, such that `θ` and `rc` are identified on `V` by the equations of the leaf and the
variants. -/
def CarryAt (E R : Rules S α) (V : Set (Sigma α)) (θ : Subst S α α) (Λ P : XSystem S α ι) : Prop :=
  ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) (P' : XSystem S α ι),
    XSatBy E R false rc lv Λ ∧ RcOk rc Λ ∧
    (∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs) ∧
    List.Forall₂ AlphaEqn P P' ∧ (∀ e ∈ P', AvoidsEqn rc e) ∧ XLinked V θ rc (Λ ++ P')

variable {E R : Rules S α} {V : Set (Sigma α)} {θ : Subst S α α}

/-- **From the input's solution**, no pending equation yet. -/
theorem CarryAt.of_sol {Λ : XSystem S α ι} {rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ} (hsat : XSatBy E R false rc lv Λ) (hrc : RcOk rc Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    (hlink : XLinked V θ rc Λ) : CarryAt E R V θ Λ [] :=
  ⟨rc, lv, [], hsat, hrc, havoid, .nil, fun _ h => absurd h List.not_mem_nil,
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
  obtain ⟨rc, lv, P', hsat, hrc, havoid, halpha, havoidP, hlink⟩ := h
  have hfixσ : ∀ p ∈ V', σ p.1 p.2 = p.2 := hrepl.inv.fix_symm hrepl.fix
  refine ⟨rcRen σ ρ rc, lvRen σ ρ lv, xRen σ P', xSatBy_of_subN_ren hrepl.inv hrepl.sub hsat,
    rcOk_of_subN_ren hrepl.inv hrepl.sub hrc, ?_, ?_, ?_, ?_⟩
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
  obtain ⟨rc, lv, P', hsat, hrc, havoid, halpha, havoidP, hlink⟩ := h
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
    fun Zs υ A B hit => soAvoids_rcPatch (havoid Zs υ A B hit), forall₂_append halpha hQ', ?_, ?_⟩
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
  {E R₀ : RuleList S α} {hsubE : SubtermProperty E.toRules} {F : Set (Sigma α)}

/-- **A literal chain keeps the parameters and the resolved variables.** -/
theorem Lit.xKeep_mono : ∀ {n : Nat} {Γ Λ : XSystem S α ι}, Lit E R₀ n Γ Λ →
    xKeep Γ ⊆ xKeep Λ
  | _, _, _, .zero _ => subset_rfl
  | _, _, _, .phase _ hΘ hΔ hΔ' hrest =>
    (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_mainSteps₄ hΘ))).trans
      ((xKeep_mono_of_xPreStar (pendSat_sound hΔ).1).trans
        ((xKeep_mono_of_xDiscardStar (discardAll_sound hΔ')).trans (Lit.xKeep_mono hrest)))
  | _, _, _, .phase₁ _ hΘ hΔ hΔ' hrest =>
    (xKeep_mono_of_xMainStep (mainSteps_sound (mem_mainSteps_of_context₁
      (mem_stepContext₁_of_data hΘ)))).trans
      ((xKeep_mono_of_xPreStar (pendSat_sound hΔ).1).trans
        ((xKeep_mono_of_xDiscardStar (policyAll_sound hΔ').toStar).trans (Lit.xKeep_mono hrest)))

/-- **What the walk asks of a tree of nodes** — a `Discard` run's systems with their pending
equations (`discardTree`, `policyTree`): below a node, every system its `Discard` runs reach is a
node whose list extends the node's; every node carries the search invariant, its pending equations
legal at it; and every node's list holds what the phases pruned at it would have added. -/
def TreeOk (R₀ : RuleList S α) (F : Set (Sigma α))
    (T : List (XSystem S α ι × XSystem S α ι)) : Prop :=
  (∀ x ∈ T, ∀ {z'' : XSystem S α ι}, z'' ∈ discardAll x.1 →
    ∃ R : XSystem S α ι, (z'', x.2 ++ R) ∈ T) ∧
  (∀ x ∈ T, SearchInv R₀ F x.1) ∧ (∀ x ∈ T, ∀ e ∈ x.2, PendOk x.1 e) ∧
  ∀ x ∈ T, ∀ e ∈ prunedExtras R₀ x.1, e ∈ x.2

/-- **A phase's `Discard` tree is one**, the phase starting at a system carrying the invariant with
pending equations legal there. -/
theorem treeOk_discardTree (D : TermData R₀ F) {Γ Θ Δ : XSystem S α ι} (hΓ : SearchInv R₀ F Γ)
    (hΘ : Θ ∈ mainSteps R₀ Γ) (hΔ : Δ ∈ pendSat Θ) {P : XSystem S α ι}
    (hP : ∀ e ∈ P, PendOk Δ e) : TreeOk R₀ F (discardTree R₀ P Δ) :=
  have hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z' := fun _ hz' => hΓ.phase D hΘ hΔ hz'
  ⟨fun _ hx _ hz'' => exists_mem_discardTree_below hx hz'',
    fun _ hx => hall _ (mem_discardAll_of_mem_discardTree hx),
    fun _ hx => pendOk_of_mem_discardTree hall hP hx,
    fun _ hx => (mem_of_mem_discardTree hx).2.1⟩

theorem treeOk_policyTree (D : TermData R₀ F) {Γ Θ Δ : XSystem S α ι} {k : Nat}
    (hΓ : SearchInv R₀ F Γ) (hΘ : Θ ∈ mainSteps R₀ Γ) (hΔ : Δ ∈ pendSat Θ)
    {P : XSystem S α ι} (hP : ∀ e ∈ P, PendOk Δ e) :
    TreeOk R₀ F (policyTree R₀ k P Δ) :=
  have hall : ∀ z' ∈ discardAll Δ, SearchInv R₀ F z' := fun _ hz' => hΓ.phase D hΘ hΔ hz'
  ⟨fun _ hx _ hz'' => exists_mem_policyTree_below hx hz'',
    fun _ hx => hall _ (mem_discardAll_of_policyAll (mem_policyAll_of_mem_policyTree hx)),
    fun _ hx => pendOk_of_mem_policyTree hall hP hx,
    fun _ hx => (mem_of_mem_policyTree hx).2.1⟩

/-- **And the opening run's.** -/
theorem treeOk_root {Γ₀ : XSystem S α ι} (hall : ∀ z' ∈ discardAll Γ₀, SearchInv R₀ F z') :
    TreeOk R₀ F (discardTree R₀ [] Γ₀) :=
  ⟨fun _ hx _ hz'' => exists_mem_discardTree_below hx hz'',
    fun _ hx => hall _ (mem_discardAll_of_mem_discardTree hx),
    fun _ hx => pendOk_of_mem_discardTree hall (fun _ h => absurd h List.not_mem_nil) hx,
    fun _ hx => (mem_of_mem_discardTree hx).2.1⟩

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **The solution carried to a node below**: the pending equations a node's list extends another's
by are legal at the node, hence free over the variables a system below keeps. -/
theorem CarryAt.extendBelow {T : List (XSystem S α ι × XSystem S α ι)} (hT : TreeOk R₀ F T)
    {z : XSystem S α ι} {Q R : XSystem S α ι} (hz : (z, Q ++ R) ∈ T) {V : Set (Sigma α)}
    {θ : Subst S α α} {Λ : XSystem S α ι} (hkeep : xKeep z ⊆ xKeep Λ) (hV : V ⊆ xKeep Λ)
    (h : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ Q) :
    CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ (Q ++ R) :=
  h.extend (hV.trans (xKeep_subset_xVars Λ)) fun e he =>
    ⟨(hT.2.2.1 _ hz e (List.mem_append_right _ he)).isEqn, fun _ hp =>
      xKeep_subset_xVars Λ (hkeep ((hT.2.2.1 _ hz e (List.mem_append_right _ he)).eqnFreeOf_subset
        hp))⟩

/-- **The walk**: a literal chain from a node of a tree to a resolved system the carried solution
solves — with the node's pending equations — ends, in the search from some node of the tree with
that node's pending equations, at a leaf the solution solves with the leaf's pending equations. A
pruned phase is replayed from an end of the source's `Discard` run (`discardAll_repl`, `Lit.repl`),
which is a node below the source carrying the equations the pruning dropped, and the solution
carried across (`CarryAt.repl`) and down (`CarryAt.extendBelow`); a phase the search explores
descends into its own tree, the solution extended likewise; and a node of the chain the search
would stop at is not a phase's start (`XOpen.notRes`). -/
theorem exists_leaf_of_lit (D : TermData R₀ F)
    (trigger : XSystem S α ι → XSystem S α ι → Bool)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsubR : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E.toRules p.lhs p.rhs)
    (hER : ∀ p ∈ E.toRules, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent E.toRules) (hconfR : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    {V : Set (Sigma α)} {θ : Subst S α α}
    (hθ : ∀ p ∈ V, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ V) :
    ∀ (n : Nat) (T : List (XSystem S α ι × XSystem S α ι)),
      TreeOk R₀ F T → (∀ z ∈ T, XValsOk z.1) →
      ∀ {Γ' Q Λ : XSystem S α ι}, (Γ', Q) ∈ T → Lit E R₀ n Γ' Λ →
        XResolved E.toRules (renClosureInj R₀.toRules) Λ → V ⊆ xKeep Γ' →
        CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ Q →
        ∃ x ∈ T, ∀ (hinv : SearchInv R₀ F x.1) (hP' : ∀ e ∈ x.2, PendOk x.1 e),
          ∃ y ∈ leavesFrom D E hsubE trigger x.1 hinv x.2 hP',
            CarryAt E.toRules (renClosureInj R₀.toRules) V θ y.1.1 y.1.2 := by
  intro n
  induction n with
  | zero =>
    intro T _ _ Γ' Q Λ hT hlit hres _ hcarry
    cases hlit
    refine ⟨(Γ', Q), hT, fun hinv hP' => ?_⟩
    rw [leavesFrom]
    split
    case isTrue => exact ⟨_, List.mem_singleton_self _, hcarry⟩
    case isFalse hres' => exact absurd (test_of_resolved hconf hres.of_renClosureInj) hres'
  | succ n ih =>
    intro T hT hTvals Γ' Q Λ hΓ'T hlit hres hV hcarry
    have hinvΓ' : SearchInv R₀ F Γ' := hT.2.1 _ hΓ'T
    have hfree : ∀ e ∈ Q, XItem.IsEqn e ∧ ∀ p ∈ e.eqnFreeOf, p ∈ xKeep Γ' := fun e he =>
      ⟨(hT.2.2.1 _ hΓ'T e he).isEqn, fun p hp => (hT.2.2.1 _ hΓ'T e he).eqnFreeOf_subset hp⟩
    have hθ' : ∀ p ∈ V, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ xKeep Γ' := fun p hp q hq =>
      hV (hθ p hp q hq)
    -- a pruned phase: the rest of the chain replays from an end of the source's `Discard` run,
    -- a node below the source, and the solution follows
    have pruned : ∀ {Δ₁ Δ₁' Λ' : XSystem S α ι} {ρ' σ' : Ren S α} {m : Nat},
        Δ₁' ∈ discardAll Δ₁ → XSubN Γ' Δ₁ → Lit E R₀ m Δ₁' Λ →
        (∀ e ∈ Δ₁, XItem.IsEqn e → e ∉ Γ' → e ∈ Q) →
        (∀ {Γ'' : XSystem S α ι}, Γ'' ∈ discardAll Γ' → ∀ {Λ'' : XSystem S α ι} {ρ'' σ'' : Ren S α},
          Lit E R₀ m Γ'' Λ'' → XRepl (xKeep Γ') ρ'' σ'' Λ'' Λ →
          XEqnTrack Γ' Δ₁ (xRen ρ'' Λ'') Λ →
          ∃ x ∈ T, ∀ (hinv : SearchInv R₀ F x.1) (hP' : ∀ e ∈ x.2, PendOk x.1 e),
            ∃ y ∈ leavesFrom D E hsubE trigger x.1 hinv x.2 hP',
              CarryAt E.toRules (renClosureInj R₀.toRules) V θ y.1.1 y.1.2) → True :=
      fun _ _ _ _ _ => trivial
    clear pruned
    cases hlit with
    | @phase _ _ Θ Δ₁ Δ₁' _ hopen hΘ hΔ₁ hΔ₁' hrest =>
      by_cases hsub : subNTest Γ' Δ₁ = true
      · obtain ⟨Γ'', hΓ'', hrepl'', htrackD⟩ :=
          discardAll_repl hΔ₁' (xRepl_of_subN (V := xKeep Γ') (subNTest_iff.mp hsub))
        have hkeep : xKeep Γ' ⊆ xKeep Γ'' := xKeep_mono_of_xDiscardStar (discardAll_sound hΓ'')
        obtain ⟨Λ', ρ', σ', hlit', hreplΛ, htrackL⟩ := Lit.repl hvarsR hrest hrepl'' hkeep
        have htrack : XEqnTrack Γ' Δ₁ (xRen ρ' Λ') Λ := by
          have h := htrackD.trans htrackL fun _ hrc => hrest.absorbs hrc
          simpa only [xRen_id] using h
        have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' Q :=
          hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hT.2.2.2 _ hΓ'T e
            (mem_prunedExtras_of_pruned₄ hΘ hΔ₁ hsub (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩)))
            hfree
        obtain ⟨R, hR⟩ := hT.1 _ hΓ'T hΓ''
        have hkeepΛ' : xKeep Γ'' ⊆ xKeep Λ' := hlit'.xKeep_mono
        exact ih T hT hTvals hR hlit' (hreplΛ.toSubsumesV.toSubsumes.resolved hres) (hV.trans hkeep)
          (hcarry'.extendBelow hT hR hkeepΛ' ((hV.trans hkeep).trans hkeepΛ'))
      · -- explored: the leaf is below a node of the phase's `Discard` tree
        have hΘm : Θ ∈ mainSteps R₀ Γ' := mem_mainSteps_of_mainSteps₄ hΘ
        have hstep : XMainStep (renClosureInj R₀.toRules) Γ' Θ := mainSteps_sound hΘm
        have hrun : XPreStar Θ Δ₁ ∧ XPreResolved Δ₁ := pendSat_sound hΔ₁
        have hkeepΔ₁ : xKeep Γ' ⊆ xKeep Δ₁ :=
          (xKeep_mono_of_xMainStep hstep).trans (xKeep_mono_of_xPreStar hrun.1)
        have hT' : TreeOk R₀ F (discardTree R₀ Q Δ₁) :=
          treeOk_discardTree D hinvΓ' hΘm hΔ₁ fun e he => (hT.2.2.1 _ hΓ'T e he).mono hkeepΔ₁
        have hT'vals : ∀ z ∈ discardTree R₀ Q Δ₁, XValsOk z.1 := fun z hz =>
          xValsOk_of_derivation' (hTvals _ hΓ'T) (XStdStar.phase (.refl _) hinvΓ'.pre hstep
            hrun.1 hrun.2 (discardAll_sound (mem_discardAll_of_mem_discardTree hz))).toTransStar
        obtain ⟨R, hR⟩ := exists_mem_discardTree_of_mem_discardAll (R₀ := R₀) hΔ₁' Q
        rw [List.append_assoc] at hR
        have hkeepΔ₁' : xKeep Γ' ⊆ xKeep Δ₁' :=
          hkeepΔ₁.trans (xKeep_mono_of_xDiscardStar (discardAll_sound hΔ₁'))
        have hkeepΛ : xKeep Δ₁' ⊆ xKeep Λ := hrest.xKeep_mono
        obtain ⟨x₂, hx₂, hleaf⟩ := ih _ hT' hT'vals hR hrest hres (hV.trans hkeepΔ₁')
          (hcarry.extendBelow hT' hR hkeepΛ ((hV.trans hkeepΔ₁').trans hkeepΛ))
        refine ⟨(Γ', Q), hΓ'T, fun hinv hP' => ?_⟩
        have hnorm : normTest R₀ Γ' = true :=
          normTest_of_norm fun _ _ hit i u hu =>
            hopen.norm hit i u (step_renClosureInj_iff.mpr hu)
        have hneq : neqTest E hsubE Γ' = true :=
          neqTest_of_neqv hconf fun _ _ _ hit => hopen.neq hit
        have heqt : eqTest E hsubE Γ' = true := by
          obtain ⟨lv, hlveq, hlvneq⟩ := hopen.eqSat
          exact eqTest_of_eqSat hconf hlveq hlvneq
        obtain ⟨rc₀, lv₀, hrc₀, hsat₀⟩ := hopen.sat
        have hfound :
            (decideSys D E hsubE Γ' hinv.ok hinv.avoid hinv.pre hinv.tot hinv.pf).isFound = true :=
          decideSys_ne_unsat_of_satBy D hvarsR hsubR hRE hER hconf hconfR hRvar hcst hinv
            (hTvals _ hΓ'T) hrc₀ hsat₀
        rw [leavesFrom]
        split
        case isTrue hres' =>
          exact absurd (xResolved_renClosureInj (resolved_of_test hconf hres')) hopen.notRes
        case isFalse =>
          simp only [aliveTest, hnorm, hneq, heqt, hfound, Bool.and_self, Bool.and_false,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨y, hy, hcy⟩ := hleaf _ _
          obtain ⟨hgood, hmem⟩ := Leaves.mem_ofPhase ⟨y.2, hy⟩
          refine ⟨⟨y.1, hgood⟩, List.mem_append_left _ ?_, hcy⟩
          unfold leavesFour
          refine mem_depFlatMap_of_mem hΘ ?_
          dsimp only
          refine mem_depFlatMap_of_mem hΔ₁ ?_
          simp only [hsub]
          exact mem_depFlatMap_of_mem hx₂ hmem
    | @phase₁ _ _ c₁ Θ Δ₁ Δ₁' _ it hopen hΘ hΔ₁ hΔ₁' hrest =>
      have hΘm : Θ ∈ mainSteps R₀ Γ' :=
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
        have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' Q :=
          hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hT.2.2.2 _ hΓ'T e
            (mem_prunedExtras_of_pruned₁ hΘ hΔ₁ hsub (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩)))
            hfree
        obtain ⟨R, hR⟩ := hT.1 _ hΓ'T hΓ''
        have hkeepΛ' : xKeep Γ'' ⊆ xKeep Λ' := hlit'.xKeep_mono
        exact ih T hT hTvals hR hlit' (hreplΛ.toSubsumesV.toSubsumes.resolved hres) (hV.trans hkeep)
          (hcarry'.extendBelow hT hR hkeepΛ' ((hV.trans hkeep).trans hkeepΛ'))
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
          have hcarry' : CarryAt E.toRules (renClosureInj R₀.toRules) V θ Λ' Q :=
            hcarry.repl hreplΛ hV hθ' htrack (fun e he heqn hnot => hT.2.2.2 _ hΓ'T e
              (mem_prunedExtras_of_cut hΘ hΔ₁ hpc hcut hΔ₂
                (mem_eqnsNotIn_iff.mpr ⟨he, heqn, hnot⟩))) hfree
          obtain ⟨R, hR⟩ := hT.1 _ hΓ'T hΓ''
          have hkeepΛ' : xKeep Γ'' ⊆ xKeep Λ' := hlit'.xKeep_mono
          exact ih T hT hTvals hR hlit' (hreplΛ.toSubsumesV.toSubsumes.resolved hres)
            (hV.trans hkeep)
            (hcarry'.extendBelow hT hR hkeepΛ' ((hV.trans hkeep).trans hkeepΛ'))
        · -- explored
          have hstep : XMainStep (renClosureInj R₀.toRules) Γ' Θ := mainSteps_sound hΘm
          have hrun : XPreStar Θ Δ₁ ∧ XPreResolved Δ₁ := pendSat_sound hΔ₁
          have hkeepΔ₁ : xKeep Γ' ⊆ xKeep Δ₁ :=
            (xKeep_mono_of_xMainStep hstep).trans (xKeep_mono_of_xPreStar hrun.1)
          have hT' : TreeOk R₀ F (policyTree R₀ (xFrameList c₁).length Q Δ₁) :=
            treeOk_policyTree D hinvΓ' hΘm hΔ₁ fun e he => (hT.2.2.1 _ hΓ'T e he).mono hkeepΔ₁
          have hT'vals : ∀ z ∈ policyTree R₀ (xFrameList c₁).length Q Δ₁, XValsOk z.1 :=
            fun z hz => xValsOk_of_derivation' (hTvals _ hΓ'T)
              (XStdStar.phase (.refl _) hinvΓ'.pre hstep hrun.1 hrun.2
                (discardAll_sound (mem_discardAll_of_policyAll
                  (mem_policyAll_of_mem_policyTree hz)))).toTransStar
          obtain ⟨R, hR⟩ := exists_mem_policyTree_of_mem_policyAll (R₀ := R₀) hΔ₁' Q
          have hkeepΔ₁' : xKeep Γ' ⊆ xKeep Δ₁' :=
            hkeepΔ₁.trans (xKeep_mono_of_xDiscardStar (policyAll_sound hΔ₁').toStar)
          have hkeepΛ : xKeep Δ₁' ⊆ xKeep Λ := hrest.xKeep_mono
          obtain ⟨x₂, hx₂, hleaf⟩ := ih _ hT' hT'vals hR hrest hres (hV.trans hkeepΔ₁')
            (hcarry.extendBelow hT' hR hkeepΛ ((hV.trans hkeepΔ₁').trans hkeepΛ))
          refine ⟨(Γ', Q), hΓ'T, fun hinv hP' => ?_⟩
          have hnorm : normTest R₀ Γ' = true :=
            normTest_of_norm fun _ _ hit i u hu =>
              hopen.norm hit i u (step_renClosureInj_iff.mpr hu)
          have hneq : neqTest E hsubE Γ' = true :=
            neqTest_of_neqv hconf fun _ _ _ hit => hopen.neq hit
          have heqt : eqTest E hsubE Γ' = true := by
            obtain ⟨lv, hlveq, hlvneq⟩ := hopen.eqSat
            exact eqTest_of_eqSat hconf hlveq hlvneq
          obtain ⟨rc₀, lv₀, hrc₀, hsat₀⟩ := hopen.sat
          have hfound : (decideSys D E hsubE Γ' hinv.ok hinv.avoid hinv.pre hinv.tot
              hinv.pf).isFound = true :=
            decideSys_ne_unsat_of_satBy D hvarsR hsubR hRE hER hconf hconfR hRvar hcst hinv
              (hTvals _ hΓ'T) hrc₀ hsat₀
          rw [leavesFrom]
          split
          case isTrue hres' =>
            exact absurd (xResolved_renClosureInj (resolved_of_test hconf hres')) hopen.notRes
          case isFalse =>
            simp only [aliveTest, hnorm, hneq, heqt, hfound, Bool.and_self, Bool.and_false,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨y, hy, hcy⟩ := hleaf _ _
            obtain ⟨hgood, hmem⟩ := Leaves.mem_ofPhase ⟨y.2, hy⟩
            refine ⟨⟨y.1, hgood⟩, List.mem_append_right _ ?_, hcy⟩
            unfold leavesCtx₁
            refine mem_depFlatMap_of_mem hΘ ?_
            dsimp only
            refine mem_depFlatMap_of_mem hΔ₁ ?_
            simp only [hsub, hpol]
            exact mem_depFlatMap_of_mem hx₂ hmem

/-- **Completeness of the leaf search, the solution carried**: a derivation the enumerators make
from the input to a resolved system that an assignment solves, linked to `θ` on the variables the
input keeps, ends — walked through the pruned search — at a leaf of `leavesSys` that `θ` solves
with the leaf's pending equations. The literal chain is read off the derivation
(`exists_lit_of_xStdEnum`) and the solution carried along the renaming of its end
(`CarryAt.repl` at an invertible renaming), then extended by the pending equations of the node of
the opening run the chain starts at (`CarryAt.extendBelow`) before the walk. -/
theorem exists_leaf_carry (D : TermData R₀ F)
    (trigger : XSystem S α ι → XSystem S α ι → Bool)
    (hvarsR : ∀ p ∈ R₀, p.rhs.varFinset ⊆ p.lhs.varFinset)
    (hsubR : SubtermProperty R₀.toRules)
    (hRE : ∀ p ∈ R₀.toRules, Conv E.toRules p.lhs p.rhs)
    (hER : ∀ p ∈ E.toRules, Conv R₀.toRules p.lhs p.rhs)
    (hconf : Confluent E.toRules) (hconfR : Confluent R₀.toRules)
    (hRvar : ∀ (υ : S.Srt) (l' r' : Term S α υ), (⟨υ, l', r'⟩ : Rule S α) ∈ R₀.toRules →
      ∀ y : α υ, l' ≠ Term.var y)
    (hcst : ∀ υ : S.Srt, PubTerm (cstTerm S α υ))
    {Γ₀ : XSystem S α ι} (hok : XSysOk Γ₀) (hvals : XValsOk Γ₀) (hav : XAvoids F Γ₀)
    (hpre : XPreResolved Γ₀) (htot : XTotStratSys Γ₀)
    (hpf : XParFreePub (renClosureInj R₀.toRules) Γ₀)
    {Λ : XSystem S α ι} (hstd : XStdEnum E.toRules R₀ Γ₀ Λ)
    (hres : XResolved E.toRules (renClosureInj R₀.toRules) Λ) {θ rc : Subst S α α}
    {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hθ : ∀ p ∈ xKeep Γ₀, ∀ q ∈ (θ p.1 p.2).varFinset, q ∈ xKeep Γ₀)
    (hsat : XSatBy E.toRules (renClosureInj R₀.toRules) false rc lv Λ) (hrc : RcOk rc Λ)
    (havoid : ∀ (Zs : List (Sigma α)) (υ : S.Srt) (A B : Term S α υ),
      (XItem.eqn Zs A B : XItem S α ι) ∈ Λ → SoAvoids rc Zs)
    (hlink : XLinked (xKeep Γ₀) θ rc Λ) :
    ∃ x ∈ leavesSys D E hsubE trigger Γ₀ hok hav hpre htot hpf,
      CarryAt E.toRules (renClosureInj R₀.toRules) (xKeep Γ₀) θ x.1.1 x.1.2 := by
  obtain ⟨Γ₁, hΓ₁, n, Λ', hlit, hren⟩ :=
    exists_lit_of_xStdEnum hstd subset_rfl (XRenEq.refl (xKeep Γ₀) Γ₀)
  have hres' : XResolved E.toRules (renClosureInj R₀.toRules) Λ' :=
    (xSubsumes_of_renEq_subN (hren.mono (Set.empty_subset _)) (XSubN.refl Λ)).resolved hres
  -- the solution travels along the renaming of the chain's end
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  have hrepl : XRepl (xKeep Γ₀) σ ρ (xRen ρ Λ) Λ :=
    ⟨hinv.symm, hinv.fix_symm hfix, by rw [xRen_xRen hinv.left]; exact XSubN.refl Λ⟩
  have hcarry₁ : CarryAt E.toRules (renClosureInj R₀.toRules) (xKeep Γ₀) θ (xRen ρ Λ) [] :=
    (CarryAt.of_sol hsat hrc havoid hlink).repl hrepl subset_rfl hθ (Γ' := Λ) (Δ₁ := Λ)
      (by rw [xRen_xRen hinv.left]; exact XEqnTrack.refl Λ Λ) (fun e he _ hnot => absurd he hnot)
      (fun e he => absurd he List.not_mem_nil)
  -- then the pending equations of the node the chain starts at join it
  have hall : ∀ z ∈ discardAll Γ₀, SearchInv R₀ F z := fun z hz =>
    ⟨hok.discardStar (discardAll_sound hz), xPreResolved_of_discardStar (discardAll_sound hz) hpre,
      discardAll_avoids hz hav, xTotStratSys_of_discardStar hok.wf (discardAll_sound hz) htot,
      hpf.discardStar (discardAll_sound hz)⟩
  have hT : TreeOk R₀ F (discardTree R₀ [] Γ₀) := treeOk_root hall
  have hTvals : ∀ z ∈ discardTree R₀ [] Γ₀, XValsOk z.1 := fun z hz =>
    xValsOk_of_derivation' hvals
      (XStdStar.start (R := renClosureInj R₀.toRules)
        (discardAll_sound (mem_discardAll_of_mem_discardTree hz))).toTransStar
  obtain ⟨R, hR⟩ := exists_mem_discardTree_of_mem_discardAll (R₀ := R₀) hΓ₁ []
  rw [List.append_assoc] at hR
  have hkeep₁ : xKeep Γ₀ ⊆ xKeep Γ₁ := xKeep_mono_of_xDiscardStar (discardAll_sound hΓ₁)
  have hkeepΛ : xKeep Γ₁ ⊆ xKeep (xRen ρ Λ) := hlit.xKeep_mono
  have hcarry₂ : CarryAt E.toRules (renClosureInj R₀.toRules) (xKeep Γ₀) θ (xRen ρ Λ)
      ([] ++ (prunedExtras R₀ Γ₀ ++ R)) :=
    hcarry₁.extendBelow hT hR hkeepΛ (hkeep₁.trans hkeepΛ)
  rw [List.nil_append] at hcarry₂
  obtain ⟨x₂, hx₂, hleaf⟩ :=
    exists_leaf_of_lit D trigger hvarsR hsubR hRE hER hconf hconfR hRvar hcst hθ n _ hT hTvals hR
      hlit hres' hkeep₁ hcarry₂
  -- and the search's answer at that node holds the leaf
  obtain ⟨y, hy, hcy⟩ := hleaf _ _
  obtain ⟨hgood, hmem⟩ := Leaves.mem_ofRoot ⟨y.2, hy⟩
  refine ⟨⟨y.1, hgood⟩, ?_, hcy⟩
  unfold leavesSys
  exact mem_depFlatMap_of_mem hx₂ hmem

end Walk

end Compute
