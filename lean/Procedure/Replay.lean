import Procedure.Rename

/-!
# The rules replay modulo normality conditions

`prop:syst_equiv_sub` (6) asks: if `Σ' ⟹ Σ₁'` and `Σ ≥ Σ'`, then `Σ ⟹ Σ₁` for some `Σ₁ ≥ Σ₁'`.
Subsumption is two things at once (procedure.tex:1653–1659): a renaming carrying `Φ, Ψ, 𝒞, σ` onto
`Φ', Ψ', 𝒞', σ'`, and the slack `𝒩ρ ⊆ 𝒩'` — together with the slack on the **first-order records**
that this encoding adds besides, for the same reasons and read the same way. `Procedure/Rename.lean`
does the renaming half; this file does the other, and then the two compose.

The second half is the statement that a step replays **at a system with fewer of those items** —
`XSubN`, which is `≥` with the renaming taken out. It is not a formality, because `𝒩` is a *set* in
the thesis and a stretch of the list here: the extra items sit anywhere, so each rule's split
`Γ₁ ++ it :: Γ₂` has to be transported, and the output's own slack items have to be matched back up.

What makes it go through is that the extra items are invisible to every premise. Two reasons, and
each rule uses both:

* neither a normality condition nor a record contributes to any *positional* reading — `xPars`,
  `xCovered`, the facts `Φλ, 𝒞λ`, the levels `parLevel` and `dedLevel` — so all of those are read
  off `xDropSlack Σ` and are literally equal on the two systems;
* every item of the poorer system is an item of the richer one, so the readings that *do* see them,
  `var(Σ)` through the values and — for a record — `supp(σ)` and `intro(Σ)`, only grow. Every
  premise that reads `var(Σ)`, `intro(Σ)` or `supp(σ)` is a **freshness** premise, and freshness
  for the richer system is freshness for the poorer: `xSolved_mono` and `xIntro_mono` are where the
  records are spent, the other readings staying equalities.

`Narrowing`'s side condition on `𝒩` is the one that reads the conditions positively, and it reads
them negatively: the replaced term must not already be marked normal. Fewer conditions, fewer
things to avoid, so that premise too survives.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## Subsumption with the renaming taken out -/

section Drop

/-- **`Σ ≥ Σ'` with the renaming taken out**: the two systems agree away from their normality
conditions and first-order records, and every such item of the first is one of the second. -/
def XSubN (Γ Γ' : XSystem S α ι) : Prop :=
  xDropSlack Γ = xDropSlack Γ' ∧ ∀ it ∈ Γ, XItem.isSlack it → it ∈ Γ'

theorem mem_xDropSlack_iff {Γ : XSystem S α ι} {it : XItem S α ι} :
    it ∈ xDropSlack Γ ↔ it ∈ Γ ∧ XItem.isSlack it = false := by
  rw [xDropSlack, List.mem_filter]
  exact and_congr_right fun _ => by simp

theorem xDropSlack_eq_nil_of_all_slack {A : XSystem S α ι}
    (h : ∀ it ∈ A, XItem.isSlack it = true) : xDropSlack A = [] := by
  rw [xDropSlack, List.filter_eq_nil_iff]
  intro it hit
  simp [h it hit]

theorem xDropSlack_idem (Γ : XSystem S α ι) : xDropSlack (xDropSlack Γ) = xDropSlack Γ := by
  refine List.filter_eq_self.mpr fun it hit => ?_
  simp [(mem_xDropSlack_iff.mp hit).2]

/-- **The poorer system's items are the richer one's.** -/
theorem XSubN.subset {Γ Γ' : XSystem S α ι} (h : XSubN Γ Γ') : ∀ it ∈ Γ, it ∈ Γ' := by
  intro it hit
  by_cases hn : XItem.isSlack it = true
  · exact h.2 it hit hn
  · have hmem : it ∈ xDropSlack Γ' := by
      rw [← h.1]
      exact mem_xDropSlack_iff.mpr ⟨hit, by simpa using hn⟩
    exact (mem_xDropSlack_iff.mp hmem).1

/-- **The identity-renaming subsumption is a subsumption.** -/
theorem xSubsumes_of_subN {Γ Γ' : XSystem S α ι} (h : XSubN Γ Γ') : XSubsumes Γ Γ' :=
  ⟨fun _ x => x, fun _ x => x, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by rw [xRen_id]; exact h.1,
    fun it hit hs => h.2 it (by rwa [xRen_id] at hit) hs⟩

/-- **And it is what `xSubsumes_of_dropSlack` builds**: a record that is the identity on the
system's variables does not change its non-slack part. -/
theorem xSubN_of_dropSlack [DecidableEq (Sigma α)] {Γ₀ Δ : XSystem S α ι}
    {ρ : Subst S α α} (heq : xDropSlack Δ = xSubstSo ρ (xDropSlack Γ₀))
    (hfix : ∀ p ∈ xVars Γ₀, ρ p.1 p.2 = Term.var p.2)
    (hslack : ∀ it ∈ Γ₀, XItem.isSlack it = true → it ∈ Δ) : XSubN Γ₀ Δ :=
  ⟨by
    rw [heq, xSubstSo_eq_self_of_fix (Γ := xDropSlack Γ₀) fun p hp =>
      hfix p (xVars_mono xDropSlack_subset hp)], hslack⟩

/-- **A slack item inserted anywhere keeps it.** -/
theorem XSubN.cons_slack_mid {Γ A B : XSystem S α ι} (h : XSubN Γ (A ++ B))
    {it : XItem S α ι} (hit : it.isSlack = true) : XSubN Γ (A ++ it :: B) := by
  obtain ⟨hdrop, hslack⟩ := h
  refine ⟨?_, fun jt hjt hs => ?_⟩
  · rw [xDropSlack_append, xDropSlack_cons_slack hit, ← xDropSlack_append]
    exact hdrop
  · rcases List.mem_append.mp (hslack jt hjt hs) with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)

theorem XSubN.refl (Γ : XSystem S α ι) : XSubN Γ Γ := ⟨rfl, fun _ hit _ => hit⟩

/-! ### Transporting a split

A rule applies at a position of the richer system; the poorer one has the same items in the same
order, with some normality conditions missing, so it has a matching position. Where the missing
conditions sit next to the split point the choice is not unique, and any choice does.
-/

theorem exists_split_of_dropSlack : ∀ (L₁ : XSystem S α ι) (Γ L₂ : XSystem S α ι),
    xDropSlack Γ = L₁ ++ L₂ →
    ∃ A B : XSystem S α ι, Γ = A ++ B ∧ xDropSlack A = L₁ ∧ xDropSlack B = L₂ := by
  intro L₁
  induction L₁ with
  | nil => exact fun Γ L₂ h => ⟨[], Γ, rfl, rfl, h⟩
  | cons it L₁' ih =>
    intro Γ L₂ h
    rw [List.cons_append] at h
    have hit : XItem.isSlack it = false := by
      have hmem : it ∈ xDropSlack Γ := by
        rw [h]
        exact List.mem_cons_self ..
      exact (mem_xDropSlack_iff.mp hmem).2
    obtain ⟨A₀, rest, hdec₀, hA₀, hrest⟩ := exists_dropSlack_cons Γ it (L₁' ++ L₂) h
    obtain ⟨A₁, B, hdec, hA₁, hB⟩ := ih rest L₂ hrest
    refine ⟨A₀ ++ it :: A₁, B, ?_, ?_, hB⟩
    · rw [hdec₀, hdec, List.append_assoc, List.cons_append]
    · rw [xDropSlack_append, xDropSlack_eq_nil_of_all_slack hA₀, List.nil_append,
        xDropSlack_cons_not_slack hit, hA₁]

theorem exists_split_cons_of_dropSlack {Γ A' B' : XSystem S α ι} {it : XItem S α ι}
    (h : xDropSlack Γ = xDropSlack (A' ++ it :: B')) (hit : XItem.isSlack it = false) :
    ∃ A B : XSystem S α ι, Γ = A ++ it :: B ∧ xDropSlack A = xDropSlack A' ∧
      xDropSlack B = xDropSlack B' := by
  rw [xDropSlack_append, xDropSlack_cons_not_slack hit] at h
  obtain ⟨A, B₀, hdec, hA, hB₀⟩ := exists_split_of_dropSlack _ _ _ h
  obtain ⟨A₂, B, hdec₂, hA₂, hB⟩ := exists_dropSlack_cons B₀ it (xDropSlack B') hB₀
  refine ⟨A ++ A₂, B, ?_, ?_, hB⟩
  · rw [hdec, hdec₂, List.append_assoc]
  · rw [xDropSlack_append, xDropSlack_eq_nil_of_all_slack hA₂, List.append_nil, hA]

theorem exists_split_append_of_dropSlack {Γ A' B' : XSystem S α ι}
    (h : xDropSlack Γ = xDropSlack (A' ++ B')) :
    ∃ A B : XSystem S α ι, Γ = A ++ B ∧ xDropSlack A = xDropSlack A' ∧
      xDropSlack B = xDropSlack B' := by
  rw [xDropSlack_append] at h
  exact exists_split_of_dropSlack _ _ _ h

/-- **A normality condition sits in a list of the shape the rules build only in its two ends.** -/
theorem norm_mem_append_cons_iff {it₀ : XItem S α ι} (h : XItem.isSlack it₀ = false)
    {A B : XSystem S α ι} {jt : XItem S α ι} (hn : XItem.isSlack jt = true) :
    jt ∈ A ++ it₀ :: B ↔ jt ∈ A ∨ jt ∈ B := by
  rw [List.mem_append, List.mem_cons]
  constructor
  · rintro (hc | rfl | hc)
    · exact Or.inl hc
    · rw [h] at hn
      exact absurd hn (by simp)
    · exact Or.inr hc
  · rintro (hc | hc)
    · exact Or.inl hc
    · exact Or.inr (Or.inr hc)

/-! ### The readings that do not see a normality condition -/

theorem mem_mapOpt_dropSlack {β : Type} {g : XItem S α ι → Option β}
    (hg : ∀ it : XItem S α ι, XItem.isSlack it = true → g it = none) (Γ : XSystem S α ι)
    (b : β) : some b ∈ Γ.map g ↔ some b ∈ (xDropSlack Γ).map g := by
  constructor
  · intro hb
    obtain ⟨it, hit, hitb⟩ := List.mem_map.mp hb
    refine List.mem_map.mpr ⟨it, mem_xDropSlack_iff.mpr ⟨hit, ?_⟩, hitb⟩
    by_contra hc
    rw [hg it (by simpa using hc)] at hitb
    exact absurd hitb (by simp)
  · intro hb
    obtain ⟨it, hit, hitb⟩ := List.mem_map.mp hb
    exact List.mem_map.mpr ⟨it, (mem_xDropSlack_iff.mp hit).1, hitb⟩

theorem biUnion_dropSlack {γ : Type} {f : XItem S α ι → Set γ}
    (hf : ∀ it : XItem S α ι, XItem.isSlack it = true → f it = ∅) (Γ : XSystem S α ι) :
    (⋃ it ∈ Γ, f it) = ⋃ it ∈ xDropSlack Γ, f it := by
  ext x
  simp only [Set.mem_iUnion₂]
  constructor
  · rintro ⟨it, hit, hx⟩
    refine ⟨it, mem_xDropSlack_iff.mpr ⟨hit, ?_⟩, hx⟩
    by_contra hc
    rw [hf it (by simpa using hc)] at hx
    exact absurd hx (by simp)
  · rintro ⟨it, hit, hx⟩
    exact ⟨it, (mem_xDropSlack_iff.mp hit).1, hx⟩

theorem biUnion_mono {γ : Type} {f : XItem S α ι → Set γ} {Γ Γ' : XSystem S α ι}
    (h : ∀ it ∈ Γ, it ∈ Γ') : (⋃ it ∈ Γ, f it) ⊆ ⋃ it ∈ Γ', f it := by
  intro x hx
  simp only [Set.mem_iUnion₂] at hx ⊢
  obtain ⟨it, hit, hx⟩ := hx
  exact ⟨it, h it hit, hx⟩

theorem XItem.par_of_isSlack {it : XItem S α ι} (h : XItem.isSlack it = true) :
    XItem.par it = none := by
  cases it <;> simp_all [XItem.isSlack, XItem.par]

theorem XItem.dedVar_of_isSlack {it : XItem S α ι} (h : XItem.isSlack it = true) :
    XItem.dedVar it = none := by
  cases it <;> simp_all [XItem.isSlack, XItem.dedVar]

/-- **The support of `σ` only grows.** This is the one reading, with `xIntro` below, that a record
*is* visible to — and a record is one of the items the order lets the poorer system be missing, so
what holds here is an inclusion and not an equality. It points the right way: every premise that
reads `supp(σ)` reads it **negatively**, asking a variable to be unresolved, and being unresolved in
the richer system implies it in the poorer. -/
theorem xSolved_mono {Γ Γ' : XSystem S α ι} (h : ∀ it ∈ Γ, it ∈ Γ') :
    xSolved Γ ⊆ xSolved Γ' := by
  intro p hp
  obtain ⟨it, hit, hp'⟩ := List.mem_map.mp hp
  exact List.mem_map.mpr ⟨it, h it hit, hp'⟩

/-- **And so are the parameters.** -/
theorem xPars_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') :
    xPars Γ = xPars Γ' := by
  ext p
  change some p ∈ Γ.map XItem.par ↔ some p ∈ Γ'.map XItem.par
  rw [mem_mapOpt_dropSlack (fun _ => XItem.par_of_isSlack) Γ,
    mem_mapOpt_dropSlack (fun _ => XItem.par_of_isSlack) Γ', h]

/-- **And the constraints' variables.** -/
theorem xDed_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') :
    xDed Γ = xDed Γ' := by
  ext p
  change some p ∈ Γ.map XItem.dedVar ↔ some p ∈ Γ'.map XItem.dedVar
  rw [mem_mapOpt_dropSlack (fun _ => XItem.dedVar_of_isSlack) Γ,
    mem_mapOpt_dropSlack (fun _ => XItem.dedVar_of_isSlack) Γ', h]

/-- **And the variables of the values of `Φ` and `𝒞`** — the reading `Narrowing`'s redex premise
asks for, which is exactly why it has to be that reading and not `var*(Σ)`. -/
theorem xPhiVars_congr [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}
    (h : xDropSlack Γ = xDropSlack Γ') : xPhiVars Γ = xPhiVars Γ' := by
  rw [xPhiVars, xPhiVars,
    biUnion_dropSlack (fun it hit => by cases it <;> simp_all [XItem.isSlack, XItem.phiVars]) Γ,
    biUnion_dropSlack (fun it hit => by cases it <;> simp_all [XItem.isSlack, XItem.phiVars]) Γ', h]

/-- **And the variables the system introduces**, for the same reason and read the same way: every
premise that reads `intro(Σ)` is a freshness premise. -/
theorem xIntro_mono {Γ Γ' : XSystem S α ι} (h : ∀ it ∈ Γ, it ∈ Γ') :
    xIntro Γ ⊆ xIntro Γ' := biUnion_mono h

/-- **A non-normality item is in one system exactly when it is in the other.** -/
theorem mem_congr_of_dropSlack {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ')
    {it : XItem S α ι} (hit : XItem.isSlack it = false) : it ∈ Γ ↔ it ∈ Γ' := by
  constructor
  · intro hm
    have : it ∈ xDropSlack Γ' := by rw [← h]; exact mem_xDropSlack_iff.mpr ⟨hm, hit⟩
    exact (mem_xDropSlack_iff.mp this).1
  · intro hm
    have : it ∈ xDropSlack Γ := by rw [h]; exact mem_xDropSlack_iff.mpr ⟨hm, hit⟩
    exact (mem_xDropSlack_iff.mp this).1

/-- **So the environment rules are the same.** -/
theorem xRule_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') {τ : S.Srt}
    {M : Term S α τ} {t : Val S α ι τ} : XRule Γ M t ↔ XRule Γ' M t :=
  mem_congr_of_dropSlack h rfl

/-- **And a recipe is legal at the same positions.** -/
theorem xRecipeOpen_congr [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}
    (h : xDropSlack Γ = xDropSlack Γ') {τ : S.Srt} {M : Term S α τ}
    (hM : XRecipeOpen Γ M) : XRecipeOpen Γ' M := by
  have he : xPars Γ ∪ xDed Γ = xPars Γ' ∪ xDed Γ' := by rw [xPars_congr h, xDed_congr h]
  exact RecipeIn.mono he.subset hM

/-- **And a unifier well formed for the richer system is well formed for the poorer** — `FoOk`
asking a variable *not* to be resolved, which is the negative reading `xSolved_mono` serves. -/
theorem foOk_mono {Γ Γ' : XSystem S α ι} (h : ∀ it ∈ Γ', it ∈ Γ) {μ : Subst S α α}
    (hμ : FoOk μ Γ) : FoOk μ Γ' := fun p hp => hμ p (xSolved_mono h hp)

section Dec

variable [DecidableEq (Sigma α)]

/-- **And what the system covers.** -/
theorem xCovered_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') :
    xCovered Γ = xCovered Γ' := by
  rw [xCovered, xCovered,
    biUnion_dropSlack (fun _ => XItem.covered_eq_empty_of_isSlack) Γ,
    biUnion_dropSlack (fun _ => XItem.covered_eq_empty_of_isSlack) Γ', h]

/-- **A normality condition is still a variable of the system**, so `var(Σ)` only grows — which is
the direction every freshness premise needs. -/
theorem xValVars_mono_of_subset {Γ Γ' : XSystem S α ι} (h : ∀ it ∈ Γ, it ∈ Γ') :
    xValVars Γ ⊆ xValVars Γ' := biUnion_mono h

theorem xVars_mono_of_subset {Γ Γ' : XSystem S α ι} (h : ∀ it ∈ Γ, it ∈ Γ') :
    xVars Γ ⊆ xVars Γ' := by
  rw [xVars, xVars]
  exact Set.union_subset_union
    (Set.union_subset_union (xValVars_mono_of_subset h) (biUnion_mono h)) (biUnion_mono h)

/-- **The levels are read off the system without its normality conditions.** -/
theorem parLevel_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') (p : Sigma α) :
    parLevel Γ p = parLevel Γ' p := by
  rw [← parLevel_xDropSlack, h, parLevel_xDropSlack]

theorem dedLevel_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') (p : Sigma α) :
    dedLevel Γ p = dedLevel Γ' p := by
  rw [← dedLevel_xDropSlack, h, dedLevel_xDropSlack]

theorem maxpar_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') {τ : S.Srt}
    (M : Term S α τ) : maxpar Γ M = maxpar Γ' M := by
  rw [maxpar, maxpar]
  exact Finset.sup_congr rfl fun p _ => parLevel_congr h p

/-- **So Definition 4.6's order is too** — `Discard`'s premise. -/
theorem xPrec_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ') {τ τ' : S.Srt}
    {M : Term S α τ} {N : Term S α τ'} (hp : XPrec Γ M N) : XPrec Γ' M N := by
  refine ⟨by rw [← maxpar_congr h, ← maxpar_congr h]; exact hp.1, fun p hp' => ?_⟩
  rcases hp.2 p hp' with hc | hc
  · exact Or.inl hc
  · exact Or.inr (by rw [← dedLevel_congr h, ← maxpar_congr h]; exact hc)

end Dec

/-- **And the facts the system carries**, which is what `Discard`'s deducibility premise reads. -/
theorem xFactsC_congr {Γ Γ' : XSystem S α ι} (h : xDropSlack Γ = xDropSlack Γ')
    (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ) :
    xFactsC rc lv Γ = xFactsC rc lv Γ' := by
  ext F
  change some F ∈ Γ.map (XItem.factC rc lv) ↔ some F ∈ Γ'.map (XItem.factC rc lv)
  rw [mem_mapOpt_dropSlack
      (fun it hit => by cases it <;> simp_all [XItem.isSlack, XItem.factC, XItem.fact]) Γ,
    mem_mapOpt_dropSlack
      (fun it hit => by cases it <;> simp_all [XItem.isSlack, XItem.factC, XItem.fact]) Γ', h]

/-- **So do `Discard`'s premises at a position**, all three reading the non-slack items only. -/
theorem xDiscardable_congr [Kinds S] [DecidableEq (Sigma α)] {A B Γ₁ Γ₂ : XSystem S α ι}
    (hA : xDropSlack A = xDropSlack Γ₁) (hB : xDropSlack B = xDropSlack Γ₂) {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} (h : XDiscardable Γ₁ M t Γ₂ N) :
    XDiscardable A M t B N := by
  have hfacts : xFactsSyn (A ++ B) = xFactsSyn (Γ₁ ++ Γ₂) :=
    xFactsC_congr (by rw [xDropSlack_append, xDropSlack_append, hA, hB]) Term.idSubst
      (dsubstVars S α ι)
  refine ⟨by rw [hfacts]; exact h.1, xRecipeOpen_congr hA.symm h.2.1, xPrec_congr ?_ h.2.2⟩
  rw [xDropSlack_append, xDropSlack_append, xDropSlack_cons_not_slack rfl,
    xDropSlack_cons_not_slack rfl, hA, hB]

/-! ### What the rules do to the list

Every rule's output is built by mapping a substitution over a list and appending; neither changes
which items are normality conditions.
-/

theorem xDropSlack_map {f : XItem S α ι → XItem S α ι}
    (hf : ∀ it : XItem S α ι, XItem.isSlack (f it) = XItem.isSlack it) (Γ : XSystem S α ι) :
    xDropSlack (Γ.map f) = (xDropSlack Γ).map f := by
  rw [xDropSlack, xDropSlack, List.filter_map]
  congr 1
  exact (List.filter_congr fun it _ => by rw [Function.comp_apply, hf it]).symm

theorem xDropSlack_xSubstFo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xDropSlack (xSubstFo μ Γ) = xSubstFo μ (xDropSlack Γ) :=
  xDropSlack_map (XItem.isSlack_substFo μ) Γ

theorem xDropSlack_xSubstSo (μ : Subst S α α) (Γ : XSystem S α ι) :
    xDropSlack (xSubstSo μ Γ) = xSubstSo μ (xDropSlack Γ) :=
  xDropSlack_map (XItem.isSlack_substSo μ) Γ

/-! ### Tracing the output's normality conditions back

Each rule removes one item and inserts a block; the normality conditions of what comes out are the
images of those of what went in, so they are traced back through the split and then forward through
the richer system's own split.
-/

theorem mem_split_of_norm {Γ Γ' A B A' B' : XSystem S α ι} {it₀ : XItem S α ι}
    (h : XSubN Γ Γ') (hΓ : Γ = A ++ it₀ :: B) (hΓ' : Γ' = A' ++ it₀ :: B')
    (hit₀ : XItem.isSlack it₀ = false) {jt : XItem S α ι} (hjt : jt ∈ A ∨ jt ∈ B)
    (hn : XItem.isSlack jt = true) : jt ∈ A' ∨ jt ∈ B' := by
  have h1 : jt ∈ Γ := by
    rw [hΓ]
    rcases hjt with hc | hc
    · exact List.mem_append_left _ hc
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
  have h2 := h.2 jt h1 hn
  rw [hΓ'] at h2
  rcases List.mem_append.mp h2 with hc | hc
  · exact Or.inl hc
  · rcases List.mem_cons.mp hc with rfl | hc'
    · exact absurd hn (by simp [hit₀])
    · exact Or.inr hc'

/-- **The output of a rule, built by mapping a substitution over a list and appending a block the
two systems share.** -/
theorem XSubN.of_map_append {f : XItem S α ι → XItem S α ι}
    (hf : ∀ it : XItem S α ι, XItem.isSlack (f it) = XItem.isSlack it)
    {L L' E : XSystem S α ι} (hd : xDropSlack L = xDropSlack L')
    (hn : ∀ jt ∈ L, XItem.isSlack jt = true → jt ∈ L') :
    XSubN (L.map f ++ E) (L'.map f ++ E) := by
  refine ⟨by rw [xDropSlack_append, xDropSlack_append, xDropSlack_map hf, xDropSlack_map hf, hd],
    fun it hit hnit => ?_⟩
  rcases List.mem_append.mp hit with hc | hc
  · obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hc
    rw [hf jt] at hnit
    exact List.mem_append_left _ (List.mem_map_of_mem (hn jt hjt hnit))
  · exact List.mem_append_right _ hc

theorem XSubN.of_map {f : XItem S α ι → XItem S α ι}
    (hf : ∀ it : XItem S α ι, XItem.isSlack (f it) = XItem.isSlack it)
    {L L' : XSystem S α ι} (hd : xDropSlack L = xDropSlack L')
    (hn : ∀ jt ∈ L, XItem.isSlack jt = true → jt ∈ L') :
    XSubN (L.map f) (L'.map f) := by
  refine ⟨by rw [xDropSlack_map hf, xDropSlack_map hf, hd], fun it hit hnit => ?_⟩
  obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
  rw [hf jt] at hnit
  exact List.mem_map_of_mem (hn jt hjt hnit)

end Drop

/-! ## The pre-resolution rules replay

Each of the three works the same way: transport the split, re-read the premises at the poorer
system — every one of them is either equal or a freshness condition — and match the output back up
through `XSubN.of_map` or `XSubN.of_map_append`.
-/

section Pre

variable [Kinds S] [DecidableEq (Sigma α)] {Γ Γ' : XSystem S α ι}

/-- **`Coalesce` replays.** It is the one rule with two positions to transport. -/
theorem xStep_coalesce_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ Γ'₃ : XSystem S α ι} {τ : S.Srt}
    {X₁ X₂ : α τ} {t : Val S α ι τ} (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (heq : Γ' = Γ'₁ ++ XItem.ded X₁ t :: (Γ'₂ ++ XItem.ded X₂ t :: Γ'₃)) :
    ∃ Δ : XSystem S α ι, XStep Γ (some Δ) ∧ XSubN Δ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ'₁ ++ XItem.ded X₁ t :: (Γ'₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ'₃))) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₁) (B' := Γ'₂ ++ XItem.ded X₂ t :: Γ'₃)
      (it := XItem.ded X₁ t) (by rw [h.1, heq]) rfl
  obtain ⟨C, D, hdecB, hC, hD⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₂) (B' := Γ'₃) (it := XItem.ded X₂ t) hB rfl
  refine ⟨_, by rw [hdec, hdecB]; exact XStep.coalesce hne, ?_⟩
  refine XSubN.of_map (XItem.isSlack_substSo _) ?_ ?_
  · simp only [xDropSlack_append,
      xDropSlack_cons_not_slack (rfl : XItem.isSlack (XItem.ded X₁ t) = false),
      xDropSlack_cons_slack
        (rfl : XItem.isSlack (XItem.solSo X₂ (Term.var X₁)) = true), hA, hC, hD]
  · intro jt hjt hnjt
    -- the record the step writes is in both systems
    by_cases hrec : jt = XItem.solSo X₂ (Term.var X₁)
    · subst hrec
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hΓ : jt ∈ Γ := by
      rw [hdec, hdecB]
      simp only [List.mem_append, List.mem_cons] at hjt ⊢
      rcases hjt with hc | rfl | hc | rfl | hc
      · tauto
      · exact absurd hnjt (by simp [XItem.isSlack])
      · tauto
      · exact absurd rfl hrec
      · tauto
    have hΓ' := h.2 jt hΓ hnjt
    rw [heq] at hΓ'
    simp only [List.mem_append, List.mem_cons] at hΓ' ⊢
    rcases hΓ' with hc | rfl | hc | rfl | hc
    · tauto
    · exact absurd hnjt (by simp [XItem.isSlack])
    · tauto
    · exact absurd hnjt (by simp [XItem.isSlack])
    · tauto

/-- **`Imitate` replays.** Its fresh variables are fresh for the poorer system because `var(Σ)`
only grows with the normality conditions. -/
theorem xStep_imitate_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {f : S.Op} (hf : S.resSort f = τ) (hpub : Kinds.Pub f)
    (Xs : (i : Fin (S.arity f)) → α (S.argSort f i))
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i))
    (heq : Γ' = Γ'₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ'₂)
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉ xVars Γ')
    (hXsnd : ∀ i j, (⟨S.argSort f i, Xs i⟩ : Sigma α) = ⟨S.argSort f j, Xs j⟩ → i = j) :
    ∃ Δ : XSystem S α ι, XStep Γ (some Δ) ∧
      XSubN Δ (xSubstSo (oneSubst X (Term.app f hf fun i => Term.var (Xs i)))
        (Γ'₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
          XItem.solSo X (Term.app f hf fun i => Term.var (Xs i)) :: Γ'₂)) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₁) (B' := Γ'₂)
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) (by rw [h.1, heq]) rfl
  have hfresh : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ∉
      xVars (A ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: B) := by
    intro i hc
    exact hXs i (xVars_mono_of_subset h.subset (by rwa [← hdec] at hc))
  refine ⟨_, by rw [hdec]; exact XStep.imitate hf hpub Xs ts hfresh hXsnd, ?_⟩
  refine XSubN.of_map (XItem.isSlack_substSo _) ?_ ?_
  · simp only [xDropSlack_append,
      xDropSlack_cons_slack
        (rfl : XItem.isSlack (XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))) = true),
      hA, hB]
  · intro jt hjt hnjt
    -- the record the step writes is in both systems
    by_cases hrec : jt = XItem.solSo X (Term.app f hf fun i => Term.var (Xs i))
    · subst hrec
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hmid : ∀ i, XItem.ded (Xs i) (ts i) ≠ jt := by
      intro i hc
      rw [← hc] at hnjt
      exact absurd hnjt (by simp [XItem.isSlack])
    have hsplit : jt ∈ A ∨ jt ∈ B := by
      simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hjt
      rcases hjt with (hc | ⟨i, hc⟩) | rfl | hc
      · exact Or.inl hc
      · exact absurd hc (hmid i)
      · exact absurd rfl hrec
      · exact Or.inr hc
    have hΓ : jt ∈ Γ := by
      rw [hdec]
      rcases hsplit with hc | hc
      · exact List.mem_append_left _ hc
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)
    have hΓ' := h.2 jt hΓ hnjt
    rw [heq] at hΓ'
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn] at hΓ' ⊢
    rcases hΓ' with hc | rfl | hc
    · tauto
    · exact absurd hnjt (by simp [XItem.isSlack])
    · tauto

/-- **`Project` replays.** Twelve premises: the rule of the frame and its legality are read off the
system without its normality conditions, the coverage and freshness conditions likewise, and the
unifier's well-formedness is `FoOk` at the two structures, which agree there. -/
theorem xStep_project_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ : S.Srt} {X : α τ}
    {t : Val S α ι τ} {M : Term S α τ} {f : S.Op} (hf : S.resSort f = τ)
    (ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)) {μ : Subst S α α}
    {xs : List (Sigma α)}
    (heq : Γ' = Γ'₁ ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: Γ'₂)
    (hrule : XRule Γ' M t) (hleg : XRecipeOpen Γ'₁ M) (hX : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hcovt : Val.vars t ⊆ xCovered Γ'₁)
    (hunif : Val.isubst (diag μ) t
      = Val.isubst (diag μ) (fun j => Term.app f hf fun i => ts i j))
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ'₁ ++ XItem.solSo X M :: Γ'₂)))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j))
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ')
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ')
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ Val.vars t ∪ Val.vars (fun j => Term.app f hf fun i => ts i j : Val S α ι τ))
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, t i, Term.app f hf fun k => ts k i⟩ : Rule S α)]) :
    ∃ Δ : XSystem S α ι, XStep Γ (some Δ) ∧
      XSubN Δ (xSubstFo μ (xSubstSo (oneSubst X M) (Γ'₁ ++ XItem.solSo X M :: Γ'₂)) ++
        xRecordsFo xs μ) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₁) (B' := Γ'₂)
      (it := XItem.ded X (fun j => Term.app f hf fun i => ts i j)) (by rw [h.1, heq]) rfl
  have hdΓ : xDropSlack (A ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: B)
      = xDropSlack Γ' := by rw [← hdec, h.1]
  have hdnew : xDropSlack (A ++ XItem.solSo X M :: B)
      = xDropSlack (Γ'₁ ++ XItem.solSo X M :: Γ'₂) := by
    simp only [xDropSlack_append,
      xDropSlack_cons_slack (rfl : XItem.isSlack (XItem.solSo X M) = true), hA, hB]
  have hnorms : ∀ jt ∈ A ++ XItem.solSo X M :: B, XItem.isSlack jt = true →
      jt ∈ Γ'₁ ++ XItem.solSo X M :: Γ'₂ := by
    intro jt hjt hnjt
    -- the record the step writes is in both systems
    by_cases hrec : jt = XItem.solSo X M
    · subst hrec
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hΓ : jt ∈ Γ := by
      rw [hdec]
      simp only [List.mem_append, List.mem_cons] at hjt ⊢
      rcases hjt with hc | rfl | hc
      · tauto
      · exact absurd rfl hrec
      · tauto
    have hΓ' := h.2 jt hΓ hnjt
    rw [heq] at hΓ'
    simp only [List.mem_append, List.mem_cons] at hΓ' ⊢
    rcases hΓ' with hc | rfl | hc
    · tauto
    · exact absurd hnjt (by simp [XItem.isSlack])
    · tauto
  have hμ' : FoOk μ (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: B)) :=
    foOk_mono (fun it hit => by
      obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hit
      exact List.mem_map_of_mem (XSubN.subset ⟨hdnew, hnorms⟩ kt hkt)) hμ
  have hsubΓ : ∀ it ∈ A ++ XItem.ded X (fun j => Term.app f hf fun i => ts i j) :: B,
      it ∈ Γ' := fun it hit => XSubN.subset h it (by rw [hdec]; exact hit)
  refine ⟨xSubstFo μ (xSubstSo (oneSubst X M) (A ++ XItem.solSo X M :: B)) ++ xRecordsFo xs μ,
    ?_, ?_⟩
  · rw [hdec]
    refine XStep.project hf ts ((xRule_congr hdΓ).mpr hrule)
      (xRecipeOpen_congr hA.symm hleg) hX ?_ hunif hμ' hsupp hxs hxsnd ?_ ?_ hμvars hmgu
    · rw [xCovered_congr hA]
      exact hcovt
    · exact fun p hp hc => hxsfresh p hp (xIntro_mono hsubΓ hc)
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := hμimg p hp q hq
      exact ⟨h1, fun hc => h2 (xSolved_mono hsubΓ hc)⟩
  · refine XSubN.of_map_append (XItem.isSlack_substFo μ) ?_ ?_
    · rw [xDropSlack_xSubstSo, xDropSlack_xSubstSo, hdnew]
    · intro jt hjt hnjt
      obtain ⟨kt, hkt, rfl⟩ := List.mem_map.mp hjt
      rw [XItem.isSlack_substSo] at hnjt
      exact List.mem_map_of_mem (hnorms kt hkt hnjt)

/-- **So a pre-resolution step replays.** -/
theorem xStep_subN (h : XSubN Γ Γ') {Δ' : XSystem S α ι} (hstep : XStep Γ' (some Δ')) :
    ∃ Δ : XSystem S α ι, XStep Γ (some Δ) ∧ XSubN Δ Δ' := by
  cases hstep with
  | coalesce hne => exact xStep_coalesce_subN h hne rfl
  | imitate hf hpub Xs ts hXs hXsnd =>
    exact xStep_imitate_subN h hf hpub Xs ts rfl (fun i => hXs i) hXsnd
  | project hf ts hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xStep_project_subN h hf ts rfl hrule hleg hX hcovt hunif hμ hsupp hxs hxsnd
      hxsfresh hμimg hμvars hmgu

end Pre

/-! ## Table 4.2's rules replay

`Constrain`, `Relate` and `Discard` first: the three that read the system only through its facts,
its levels and its freshness conditions.
-/

/-! ## Narrowing a system with fewer normality conditions

`Narrowing` is the one rule whose premise relates the *whole* system to the *whole* narrowed
system. Replaying it means narrowing the poorer system too — `Narrows` is total, so that is
possible — and then knowing that what comes out is the richer narrowed system minus the same
normality conditions. That is where `Narrows` being **functional** comes in: the two narrowings
agree because they are narrowings of the same list.
-/

section Narrows

theorem XItem.Narrows.isSlack {e : ElemRepl S α} {it jt : XItem S α ι}
    (h : XItem.Narrows e it jt) : XItem.isSlack jt = XItem.isSlack it := by
  cases h <;> rfl

/-- **Narrowing commutes with dropping the normality conditions**, since it leaves them alone. -/
theorem forall₂_narrows_dropSlack {e : ElemRepl S α} : ∀ {L L' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows e) L L' →
    List.Forall₂ (XItem.Narrows e) (xDropSlack L) (xDropSlack L') := by
  intro L L' h
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons a b l l' hhd htl ih =>
    by_cases hn : XItem.isSlack a = true
    · rw [xDropSlack_cons_slack hn, xDropSlack_cons_slack (by rw [hhd.isSlack]; exact hn)]
      exact ih
    · rw [xDropSlack_cons_not_slack (by simpa using hn),
        xDropSlack_cons_not_slack (by rw [hhd.isSlack]; simpa using hn)]
      exact List.Forall₂.cons hhd ih

theorem mem_of_forall₂_narrows {e : ElemRepl S α} : ∀ {L L' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows e) L L' → ∀ {it jt : XItem S α ι}, it ∈ L →
      XItem.Narrows e it jt → jt ∈ L' := by
  intro L L' h
  induction h with
  | nil =>
    intro it jt hit _
    cases hit
  | cons hhd htl ih =>
    intro it jt hit hR
    rcases List.mem_cons.mp hit with rfl | hit'
    · rw [hR.unique hhd]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hit' hR)

end Narrows

section Main

variable [Kinds S] [DecidableEq (Sigma α)] {R : Rules S α} {Γ Γ' : XSystem S α ι}

/-- **`Constrain` replays.** -/
theorem xMainStep_constrain_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ : S.Srt}
    {u v : Val S α ι τ} {μ : Subst S α α} {xs : List (Sigma α)}
    (heq : Γ' = Γ'₁ ++ XItem.eq u v :: Γ'₂)
    (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ'₁ ++ Γ'₂ ++ [XItem.norm u]))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ Val.vars u ∪ Val.vars v) (hxsnd : xs.Nodup)
    (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ')
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ')
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∈ Val.vars u ∪ Val.vars v)
    (hmgu : ∀ i : ι, Mgu μ [(⟨τ, u i, v i⟩ : Rule S α)]) :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (xSubstFo μ (Γ'₁ ++ Γ'₂ ++ [XItem.norm u]) ++ xRecordsFo xs μ) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₁) (B' := Γ'₂) (it := XItem.eq u v)
      (by rw [h.1, heq]) rfl
  have hdΓ : xDropSlack (A ++ XItem.eq u v :: B) = xDropSlack Γ' := by rw [← hdec, h.1]
  have hdnew : xDropSlack (A ++ B ++ [XItem.norm u])
      = xDropSlack (Γ'₁ ++ Γ'₂ ++ [XItem.norm u]) := by
    simp only [xDropSlack_append, hA, hB]
  have hnorms : ∀ jt ∈ A ++ B ++ [XItem.norm u], XItem.isSlack jt = true →
      jt ∈ Γ'₁ ++ Γ'₂ ++ [XItem.norm u] := by
    intro jt hjt hnjt
    simp only [List.mem_append, List.mem_singleton] at hjt ⊢
    rcases hjt with hc | rfl
    · refine Or.inl ?_
      have hΓ : jt ∈ Γ := by
        rw [hdec]
        simp only [List.mem_append, List.mem_cons]
        tauto
      have hΓ' := h.2 jt hΓ hnjt
      rw [heq] at hΓ'
      simp only [List.mem_append, List.mem_cons] at hΓ'
      rcases hΓ' with hc' | rfl | hc'
      · tauto
      · exact absurd hnjt (by simp [XItem.isSlack])
      · tauto
    · exact Or.inr rfl
  have hsubΓ : ∀ it ∈ A ++ XItem.eq u v :: B, it ∈ Γ' :=
    fun it hit => XSubN.subset h it (by rw [hdec]; exact hit)
  refine ⟨xSubstFo μ (A ++ B ++ [XItem.norm u]) ++ xRecordsFo xs μ, ?_, ?_⟩
  · rw [hdec]
    refine XMainStep.constrain hunif
      (foOk_mono (XSubN.subset ⟨hdnew, hnorms⟩) hμ) hsupp hxs hxsnd ?_ ?_ hμvars hmgu
    · exact fun p hp hc => hxsfresh p hp (xIntro_mono hsubΓ hc)
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := hμimg p hp q hq
      exact ⟨h1, fun hc => h2 (xSolved_mono hsubΓ hc)⟩
  · exact XSubN.of_map_append (XItem.isSlack_substFo μ) hdnew hnorms

/-- **`Relate` replays.** Its one freshness premise is the only thing to transport. -/
theorem xMainStep_relate_subN (h : XSubN Γ Γ') {τ : S.Srt} (X₀ : α τ) {M₀ : Term S α τ}
    {t₀ : Val S α ι τ} (hrule : XRule Γ' M₀ t₀) (hX₀ : (⟨τ, X₀⟩ : Sigma α) ∉ xVars Γ') :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (Γ' ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀]) := by
  refine ⟨Γ ++ [XItem.ded X₀ t₀, XItem.eqn [] (Term.var X₀) M₀, XItem.norm t₀],
    XMainStep.relate X₀ ((xRule_congr h.1).mpr hrule)
      (fun hc => hX₀ (xVars_mono_of_subset h.subset hc)), ?_, ?_⟩
  · simp only [xDropSlack_append, h.1]
  · intro jt hjt hnjt
    rcases List.mem_append.mp hjt with hc | hc
    · exact List.mem_append_left _ (h.2 jt hc hnjt)
    · exact List.mem_append_right _ hc

/-- **`Discard` replays.** Its deducibility premise reads the facts, its legality the parameters
and its order premise the levels: all three are read off the system without its normality
conditions. -/
theorem xMainStep_discard_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} {t : Val S α ι τ} (heq : Γ' = Γ'₁ ++ XItem.know M t :: Γ'₂)
    (hded : XDed (xFactsSyn (Γ'₁ ++ Γ'₂)) N t) (hN : XRecipeOpen Γ'₁ N)
    (hprec : XPrec Γ' N M) :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (Γ'₁ ++ XItem.eqn [] N M :: Γ'₂) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_cons_of_dropSlack (A' := Γ'₁) (B' := Γ'₂) (it := XItem.know M t)
      (by rw [h.1, heq]) rfl
  have hdΓ : xDropSlack (A ++ XItem.know M t :: B) = xDropSlack Γ' := by rw [← hdec, h.1]
  have hdAB : xDropSlack (A ++ B) = xDropSlack (Γ'₁ ++ Γ'₂) := by
    simp only [xDropSlack_append, hA, hB]
  have hfacts : xFactsSyn (A ++ B) = xFactsSyn (Γ'₁ ++ Γ'₂) :=
    xFactsC_congr hdAB Term.idSubst (dsubstVars S α ι)
  have hded' : XDed (xFactsSyn (A ++ B)) N t := by
    rw [hfacts]
    exact hded
  refine ⟨A ++ XItem.eqn [] N M :: B, ?_, ?_, ?_⟩
  · rw [hdec]
    exact XMainStep.discard hded' (xRecipeOpen_congr hA.symm hN) (xPrec_congr hdΓ.symm hprec)
  · simp only [xDropSlack_append,
      xDropSlack_cons_slack (rfl : XItem.isSlack (XItem.eqn [] N M) = true), hA, hB]
  · intro jt hjt hnjt
    -- the equation the step writes is in both systems
    by_cases hrec : jt = XItem.eqn [] N M
    · subst hrec
      simp only [List.mem_append, List.mem_cons]
      tauto
    have hΓ : jt ∈ Γ := by
      rw [hdec]
      simp only [List.mem_append, List.mem_cons] at hjt ⊢
      rcases hjt with hc | rfl | hc
      · tauto
      · exact absurd rfl hrec
      · tauto
    have hΓ' := h.2 jt hΓ hnjt
    rw [heq] at hΓ'
    simp only [List.mem_append, List.mem_cons] at hΓ' ⊢
    rcases hΓ' with hc | rfl | hc
    · tauto
    · exact absurd hnjt (by simp [XItem.isSlack])
    · tauto

/-! ### `Narrowing` -/

/-- **`Narrowing` replays.** Its side condition on `𝒩` is the one premise that reads the
normality conditions, and it reads them negatively: fewer conditions, fewer subterms to avoid. -/
theorem xMainStep_narrowing_subN (h : XSubN Γ Γ') {Γ'nar : XSystem S α ι} {e : ElemRepl S α}
    {l : Term S α (S.resSort e.head)} {μ : Subst S α α} {xs : List (Sigma α)}
    (hR : (⟨S.resSort e.head, l, e.target⟩ : Rule S α) ∈ R)
    (hl : ∀ y : α (S.resSort e.head), l ≠ Term.var y)
    (hrvars : e.target.varFinset ⊆ l.varFinset)
    (hunif : (Term.app e.head rfl e.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows e) Γ' Γ'nar) (hμ : FoOk μ (Γ'nar ++ xNorms e))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset)
    (hnorm : ∀ (υ : S.Srt) (t : Val S α ι υ), XItem.norm t ∈ Γ' → ∀ i : ι,
      (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : (τ' : S.Srt) × Term S α τ')
        ∉ (t i).subterms)
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ')
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ')
    (hvfo : ∀ p ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset, p ∉ xSolved Γ')
    (hlfresh : ∀ p ∈ l.varFinset, p ∉ xVars Γ')
    (ht₀vars : ∀ p ∈ (Term.app e.head rfl e.args).varFinset, p ∈ xPhiVars Γ')
    (hμvars : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset,
      q ∈ (Term.app e.head rfl e.args).varFinset ∪ l.varFinset)
    (hmgu : Mgu μ [(⟨S.resSort e.head, Term.app e.head rfl e.args, l⟩ : Rule S α)])
    (ht₀st : ∃ i : ι, (⟨S.resSort e.head, Term.app e.head rfl e.args⟩ : STerm S α) ∈ xSt Γ' i) :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (xSubstFo μ (Γ'nar ++ xNorms e) ++ xRecordsFo xs μ) := by
  obtain ⟨Γnar, hnarΓ⟩ := exists_narrows_system (ρ := e) Γ
  have hd1 : List.Forall₂ (XItem.Narrows e) (xDropSlack Γ') (xDropSlack Γnar) := by
    rw [← h.1]
    exact forall₂_narrows_dropSlack hnarΓ
  have hdnar : xDropSlack Γnar = xDropSlack Γ'nar :=
    forall₂_narrows_unique hd1 (forall₂_narrows_dropSlack hnar)
  have hd : xDropSlack (Γnar ++ xNorms (ι := ι) e)
      = xDropSlack (Γ'nar ++ xNorms (ι := ι) e) := by
    rw [xDropSlack_append, xDropSlack_append, hdnar]
  have hnorms : ∀ jt ∈ Γnar ++ xNorms (ι := ι) e, XItem.isSlack jt = true →
      jt ∈ Γ'nar ++ xNorms (ι := ι) e := by
    intro jt hjt hnjt
    rcases List.mem_append.mp hjt with hc | hc
    · refine List.mem_append_left _ ?_
      obtain ⟨it, hit, hrel⟩ := exists_mem_of_forall₂_right hnarΓ hc
      exact mem_of_forall₂_narrows hnar (h.2 it hit (by rw [← hrel.isSlack]; exact hnjt)) hrel
    · exact List.mem_append_right _ hc
  refine ⟨xSubstFo μ (Γnar ++ xNorms e) ++ xRecordsFo xs μ, ?_, ?_⟩
  · refine XMainStep.narrowing hR hl hrvars hunif hnarΓ
      (foOk_mono (XSubN.subset ⟨hd, hnorms⟩) hμ) hsupp hxs
      ?_ hxsnd ?_ ?_ ?_ ?_ ?_ hμvars hmgu ?_
    · intro υ t ht i
      exact hnorm υ t (h.2 _ ht rfl) i
    · exact fun p hp hc => hxsfresh p hp (xIntro_mono h.subset hc)
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := hμimg p hp q hq
      exact ⟨h1, fun hc => h2 (xSolved_mono h.subset hc)⟩
    · exact fun p hp hc => hvfo p hp (xSolved_mono h.subset hc)
    · intro p hp hc
      exact hlfresh p hp (xVars_mono_of_subset h.subset hc)
    · intro p hp
      rw [xPhiVars_congr h.1]
      exact ht₀vars p hp
    · obtain ⟨i, hi⟩ := ht₀st
      refine ⟨i, ?_⟩
      rw [← xSt_xDropSlack Γ, h.1, xSt_xDropSlack]
      exact hi
  · exact XSubN.of_map_append (XItem.isSlack_substFo μ) hd hnorms

/-! ### The `Context` rules

Both insert their block at a split `Γ₁ ++ Γ₂` of their own choosing, so what has to be transported
is an append rather than a position. Everything else is the frame's rules and the decomposition's
holes, and neither reads the normality conditions.
-/

/-- **`Context-1` replays.** -/
theorem xMainStep_context₁_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (heq : Γ' = Γ'₁ ++ Γ'₂)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
    (hr : (∃ q ∈ d.ls, (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ∈ (q.2).subterms ∧
        (⟨τ₀, r⟩ : (υ : S.Srt) × Term S α υ) ≠ ⟨q.1, q.2⟩) ∨
      (r.varFinset = ∅ ∧ Normal R r))
    (rcp rcp' : Subst S (Hole S α) α) (zc : Subst S α α)
    {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule Γ' (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    (hsame : ∀ q ∈ d.ls ++ d.ys, rcp' q.1 q.2 = rcp q.1 q.2)
    (hzpub : ∀ q ∈ d.zs, PubTerm (rcp' q.1 q.2) ∧ rcp' q.1 q.2 = cstTerm S α q.1)
    (hzc : ∀ q ∈ d.zs, (q.2).subst zc = rcp' q.1 q.2)
    (hzfix : ∀ q ∈ d.ls ++ d.ys, (q.2).subst zc = q.2)
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ'₁ ++ d.block₁ Ys rcp rcp' r ++ Γ'₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ'₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ'₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars Γ' ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ')
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ')
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved Γ')
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ')
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars Γ', μ p.1 p.2 = Term.var p.2) :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (xSubstFo μ (Γ'₁ ++ d.block₁ Ys rcp rcp' r ++ Γ'₂) ++ xRecordsFo xs μ) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_append_of_dropSlack (A' := Γ'₁) (B' := Γ'₂) (by rw [h.1, heq])
  have hsub : ∀ it ∈ A ++ B, it ∈ Γ' := by
    intro it hit
    exact h.subset it (by rw [hdec]; exact hit)
  have hdAB : xDropSlack (A ++ B) = xDropSlack Γ' := by rw [← hdec, h.1]
  have hd : xDropSlack (A ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ B)
      = xDropSlack (Γ'₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ'₂) := by
    simp only [xDropSlack_append, hA, hB]
  have hnorms : ∀ jt ∈ A ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ B, XItem.isSlack jt = true →
      jt ∈ Γ'₁ ++ d.block₁ (ι := ι) Ys rcp rcp' r ++ Γ'₂ := by
    intro jt hjt hnjt
    simp only [List.mem_append] at hjt ⊢
    rcases hjt with hc | hc
    · rcases hc with hc | hc
      · have hmem := h.2 jt (by rw [hdec]; exact List.mem_append_left _ hc) hnjt
        rw [heq] at hmem
        rcases List.mem_append.mp hmem with hc' | hc'
        · tauto
        · tauto
      · tauto
    · have hmem := h.2 jt (by rw [hdec]; exact List.mem_append_right _ hc) hnjt
      rw [heq] at hmem
      rcases List.mem_append.mp hmem with hc' | hc'
      · tauto
      · tauto
  refine ⟨xSubstFo μ (A ++ d.block₁ Ys rcp rcp' r ++ B) ++ xRecordsFo xs μ, ?_, ?_⟩
  · rw [hdec]
    refine XMainStep.context₁ hR d hproper hr rcp rcp' zc Ys
      (fun q hq => (xRule_congr hdAB).mpr (hrules q hq)) hfresh hsame hzpub hzc hzfix hunif
      (foOk_mono (XSubN.subset ⟨hd, hnorms⟩) hμ) hsupp hxs
      (fun q hq => xRecipeOpen_congr hA.symm (hleg q hq)) ?_ ?_ hYinj hxsnd ?_ ?_ ?_ ?_
      hμvars hmgu (fun i hcm p hp => hμfix i hcm p (xVars_mono_of_subset hsub hp))
    · intro q hq
      rw [xCovered_congr hA]
      exact hcovls q hq
    · intro q hq hc
      refine hYnew q hq ?_
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · exact Or.inl (Or.inl (xVars_mono_of_subset hsub hc))
        · exact Or.inl (Or.inr hc)
      · exact Or.inr hc
    · exact fun p hp hc => hxsfresh p hp (xIntro_mono hsub hc)
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := hμimg p hp q hq
      exact ⟨h1, fun hc => h2 (xSolved_mono hsub hc)⟩
    · exact fun q hq p hp hc => hqfo q hq p hp (xSolved_mono hsub hc)
    · intro q hq p hp hc
      exact hqfresh q hq p hp (xVars_mono_of_subset hsub hc)
  · exact XSubN.of_map_append (XItem.isSlack_substFo μ) hd hnorms

/-- **`Context-2` replays**, by the same blocks. -/
theorem xMainStep_context₂_subN (h : XSubN Γ Γ') {Γ'₁ Γ'₂ : XSystem S α ι} {τ₀ : S.Srt}
    {l r : Term S α τ₀} (heq : Γ' = Γ'₁ ++ Γ'₂)
    (hR : (⟨τ₀, l, r⟩ : Rule S α) ∈ R) (d : Decomp l) (hproper : d.Proper)
    (ctx' : Term S (Hole S α) τ₀) (hpub' : PubTerm ctx')
    (hinst' : ctx'.subst (fun _ m => m) = r)
    (hvars' : ∀ q : Sigma (Hole S α), HoleIn q ctx' → q ∈ d.pars)
    (rcp : Subst S (Hole S α) α) {tv : ∀ τ : S.Srt, Term S α τ → Val S α ι τ}
    (Ys : (q : Sigma (Hole S α)) → α q.1)
    (hrules : ∀ q ∈ d.ls, XRule Γ' (rcp q.1 q.2) (tv q.1 q.2))
    (hfresh : ∀ q ∈ d.ys ++ d.zs, rcp q.1 q.2 = Term.var (Ys q))
    {μ : Subst S α α} {xs : List (Sigma α)}
    (hunif : ∀ q ∈ d.ls, Val.isubst (diag μ) (tv q.1 q.2)
      = Val.isubst (diag μ) (fun _ => q.2))
    (hμ : FoOk μ (Γ'₁ ++ d.block₂ Ys rcp ctx' ++ Γ'₂))
    (hsupp : ∀ p : Sigma α, p ∉ xs → μ p.1 p.2 = Term.var p.2)
    (hxs : ∀ p ∈ xs, ∃ q ∈ d.ls, p ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hleg : ∀ q ∈ d.ls, XRecipeOpen Γ'₁ (rcp q.1 q.2))
    (hcovls : ∀ q ∈ d.ls, Val.vars (tv q.1 q.2) ⊆ xCovered Γ'₁)
    (hYnew : ∀ q ∈ d.ys ++ d.zs, (⟨q.1, Ys q⟩ : Sigma α) ∉
      xVars Γ' ∪ {p : Sigma α | p ∈ xs} ∪ ⋃ q' ∈ d.pars, ↑(q'.2).varFinset)
    (hYinj : ∀ q ∈ d.ys ++ d.zs, ∀ q' ∈ d.ys ++ d.zs,
      (⟨q.1, Ys q⟩ : Sigma α) = ⟨q'.1, Ys q'⟩ → q = q')
    (hxsnd : xs.Nodup) (hxsfresh : ∀ p ∈ xs, p ∉ xIntro Γ')
    (hμimg : ∀ p ∈ xs, ∀ q ∈ (μ p.1 p.2).varFinset, q ∉ xs ∧ q ∉ xSolved Γ')
    (hqfo : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xSolved Γ')
    (hqfresh : ∀ q ∈ d.pars, ∀ p ∈ (q.2).varFinset, p ∉ xVars Γ')
    (hμvars : ∀ p ∈ xs, ∀ w ∈ (μ p.1 p.2).varFinset,
      ∃ q ∈ d.ls, w ∈ Val.vars (tv q.1 q.2) ∪ ↑(q.2).varFinset)
    (hmgu : ∀ i : ι, Mgu μ (d.ls.map fun q => (⟨q.1, tv q.1 q.2 i, q.2⟩ : Rule S α)))
    (hμfix : ∀ i : ι, (∃ ν : Subst S α α, ∀ q ∈ d.ls, (q.2).subst ν = tv q.1 q.2 i) →
      ∀ p ∈ xVars Γ', μ p.1 p.2 = Term.var p.2) :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧
      XSubN Δ (xSubstFo μ (Γ'₁ ++ d.block₂ Ys rcp ctx' ++ Γ'₂) ++ xRecordsFo xs μ) := by
  obtain ⟨A, B, hdec, hA, hB⟩ :=
    exists_split_append_of_dropSlack (A' := Γ'₁) (B' := Γ'₂) (by rw [h.1, heq])
  have hsub : ∀ it ∈ A ++ B, it ∈ Γ' := by
    intro it hit
    exact h.subset it (by rw [hdec]; exact hit)
  have hdAB : xDropSlack (A ++ B) = xDropSlack Γ' := by rw [← hdec, h.1]
  have hd : xDropSlack (A ++ d.block₂ (ι := ι) Ys rcp ctx' ++ B)
      = xDropSlack (Γ'₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ'₂) := by
    simp only [xDropSlack_append, hA, hB]
  have hnorms : ∀ jt ∈ A ++ d.block₂ (ι := ι) Ys rcp ctx' ++ B, XItem.isSlack jt = true →
      jt ∈ Γ'₁ ++ d.block₂ (ι := ι) Ys rcp ctx' ++ Γ'₂ := by
    intro jt hjt hnjt
    simp only [List.mem_append] at hjt ⊢
    rcases hjt with hc | hc
    · rcases hc with hc | hc
      · have hmem := h.2 jt (by rw [hdec]; exact List.mem_append_left _ hc) hnjt
        rw [heq] at hmem
        rcases List.mem_append.mp hmem with hc' | hc'
        · tauto
        · tauto
      · tauto
    · have hmem := h.2 jt (by rw [hdec]; exact List.mem_append_right _ hc) hnjt
      rw [heq] at hmem
      rcases List.mem_append.mp hmem with hc' | hc'
      · tauto
      · tauto
  refine ⟨xSubstFo μ (A ++ d.block₂ Ys rcp ctx' ++ B) ++ xRecordsFo xs μ, ?_, ?_⟩
  · rw [hdec]
    refine XMainStep.context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys
      (fun q hq => (xRule_congr hdAB).mpr (hrules q hq)) hfresh hunif
      (foOk_mono (XSubN.subset ⟨hd, hnorms⟩) hμ) hsupp hxs
      (fun q hq => xRecipeOpen_congr hA.symm (hleg q hq)) ?_ ?_ hYinj hxsnd ?_ ?_ ?_ ?_
      hμvars hmgu (fun i hcm p hp => hμfix i hcm p (xVars_mono_of_subset hsub hp))
    · intro q hq
      rw [xCovered_congr hA]
      exact hcovls q hq
    · intro q hq hc
      refine hYnew q hq ?_
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · exact Or.inl (Or.inl (xVars_mono_of_subset hsub hc))
        · exact Or.inl (Or.inr hc)
      · exact Or.inr hc
    · exact fun p hp hc => hxsfresh p hp (xIntro_mono hsub hc)
    · intro p hp q hq
      obtain ⟨h1, h2⟩ := hμimg p hp q hq
      exact ⟨h1, fun hc => h2 (xSolved_mono hsub hc)⟩
    · exact fun q hq p hp hc => hqfo q hq p hp (xSolved_mono hsub hc)
    · intro q hq p hp hc
      exact hqfresh q hq p hp (xVars_mono_of_subset hsub hc)
  · exact XSubN.of_map_append (XItem.isSlack_substFo μ) hd hnorms

/-! ### Every rule replays -/

/-- **The six rules of Table 4.2 replay at a system with fewer normality conditions.** -/
theorem xMainStep_subN (h : XSubN Γ Γ') {Δ' : XSystem S α ι} (hstep : XMainStep R Γ' Δ') :
    ∃ Δ : XSystem S α ι, XMainStep R Γ Δ ∧ XSubN Δ Δ' := by
  cases hstep with
  | narrowing hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh hμimg hvfo hlfresh
      ht₀vars hμvars hmgu ht₀st =>
    exact xMainStep_narrowing_subN h hR hl hrvars hunif hnar hμ hsupp hxs hnorm hxsnd hxsfresh
      hμimg hvfo hlfresh ht₀vars hμvars hmgu ht₀st
  | constrain hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu =>
    exact xMainStep_constrain_subN h rfl hunif hμ hsupp hxs hxsnd hxsfresh hμimg hμvars hmgu
  | context₁ hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame hzpub hzc hzfix hunif hμ hsupp
      hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₁_subN h rfl hR d hproper hr rcp rcp' zc Ys hrules hfresh hsame
      hzpub hzc hzfix hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo
      hqfresh hμvars hmgu hμfix
  | context₂ hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules hfresh hunif hμ hsupp hxs hleg
      hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh hμvars hmgu hμfix =>
    exact xMainStep_context₂_subN h rfl hR d hproper ctx' hpub' hinst' hvars' rcp Ys hrules
      hfresh hunif hμ hsupp hxs hleg hcovls hYnew hYinj hxsnd hxsfresh hμimg hqfo hqfresh
      hμvars hmgu hμfix
  | relate X₀ hrule hX₀ => exact xMainStep_relate_subN h X₀ hrule hX₀
  | discard hded hN hprec => exact xMainStep_discard_subN h rfl hded hN hprec

/-- **So a step of the procedure replays.** -/
theorem xTrans_subN (h : XSubN Γ Γ') {Δ' : XSystem S α ι} (hstep : XTrans R Γ' Δ') :
    ∃ Δ : XSystem S α ι, XTrans R Γ Δ ∧ XSubN Δ Δ' := by
  cases hstep with
  | pre hs =>
    obtain ⟨Δ, hstep', hsub⟩ := xStep_subN h hs
    exact ⟨Δ, XTrans.pre hstep', hsub⟩
  | main hs =>
    obtain ⟨Δ, hstep', hsub⟩ := xMainStep_subN h hs
    exact ⟨Δ, XTrans.main hstep', hsub⟩

end Main

/-! ## `prop:syst_equiv_sub` (6)

Subsumption is a renaming followed by a system with more normality conditions, so the two halves
compose: replay the step at the renamed system, which is what `XSubN` covers, and then carry the
replay back along the inverse renaming.
-/

/-- **Subsumption is `XSubN` after a renaming**, which is the definition read in two steps. -/
theorem xSubsumes_iff_subN {Γ Γ' : XSystem S α ι} :
    XSubsumes Γ Γ' ↔ ∃ ρ σ : Ren S α, RenInv ρ σ ∧ XSubN (xRen ρ Γ) Γ' := Iff.rfl

/-- **`Σ ≥ Σ'` with the renaming fixing a set of variables** — the input's own second-order
variables, which a solution of Definition 4.3 is read at and which a replay must therefore not
move. At `V = ∅` it is `XSubsumes`. -/
def XSubsumesV (V : Set (Sigma α)) (Γ Γ' : XSystem S α ι) : Prop :=
  ∃ ρ σ : Ren S α, RenInv ρ σ ∧ (∀ p ∈ V, ρ p.1 p.2 = p.2) ∧ XSubN (xRen ρ Γ) Γ'

theorem XSubsumesV.toSubsumes {V : Set (Sigma α)} {Γ Γ' : XSystem S α ι}
    (h : XSubsumesV V Γ Γ') : XSubsumes Γ Γ' :=
  let ⟨ρ, σ, hinv, _, hsub⟩ := h
  xSubsumes_iff_subN.mpr ⟨ρ, σ, hinv, hsub⟩

theorem xSubsumesV_empty_of_subsumes {Γ Γ' : XSystem S α ι} (h : XSubsumes Γ Γ') :
    XSubsumesV ∅ Γ Γ' :=
  let ⟨ρ, σ, hinv, hsub⟩ := xSubsumes_iff_subN.mp h
  ⟨ρ, σ, hinv, fun _ hp => absurd hp (Set.notMem_empty _), hsub⟩

theorem xSubsumesV_of_subN {V : Set (Sigma α)} {Γ Γ' : XSystem S α ι} (h : XSubN Γ Γ') :
    XSubsumesV V Γ Γ' :=
  ⟨fun _ x => x, fun _ x => x, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl,
    by rw [xRen_id]; exact h⟩

theorem XSubsumesV.mono {V V' : Set (Sigma α)} (hV : V' ⊆ V) {Γ Γ' : XSystem S α ι}
    (h : XSubsumesV V Γ Γ') : XSubsumesV V' Γ Γ' :=
  let ⟨ρ, σ, hinv, hfix, hsub⟩ := h
  ⟨ρ, σ, hinv, fun p hp => hfix p (hV hp), hsub⟩

/-- **The inverse of a renaming fixing a set fixes it.** -/
theorem RenInv.fix_symm {ρ σ : Ren S α} (hinv : RenInv ρ σ) {V : Set (Sigma α)}
    (hfix : ∀ p ∈ V, ρ p.1 p.2 = p.2) : ∀ p ∈ V, σ p.1 p.2 = p.2 := fun p hp => by
  conv_lhs => rw [← hfix p hp]
  exact hinv.left _ _

/-- **Subsumption, from a renaming of a system with fewer normality conditions**: the renaming is
undone and what is left is `XSubN`; the fixed set is kept. -/
theorem xSubsumesV_of_renEq_subN {V : Set (Sigma α)} {A B C : XSystem S α ι}
    (hren : XRenEq V A B) (hsub : XSubN A C) : XSubsumesV V B C := by
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  exact ⟨σ, ρ, hinv.symm, hinv.fix_symm hfix, by rw [xRen_xRen hinv.left]; exact hsub⟩

/-- **Subsumption survives a renaming of the subsuming side**, the fixed set kept. -/
theorem xSubsumesV_of_renEq {V : Set (Sigma α)} {A B C : XSystem S α ι} (hren : XRenEq V A B)
    (h : XSubsumesV V A C) : XSubsumesV V B C := by
  obtain ⟨ρ, σ, hinv, hfix, rfl⟩ := hren
  obtain ⟨ρ', σ', hinv', hfix', hsub⟩ := h
  refine ⟨fun τ x => ρ' τ (σ τ x), fun τ x => ρ τ (σ' τ x),
    ⟨fun τ x => ?_, fun τ x => ?_⟩, fun p hp => ?_, ?_⟩
  · simp only [hinv'.left, hinv.right]
  · simp only [hinv.left, hinv'.right]
  · change ρ' p.1 (σ p.1 p.2) = p.2
    rw [hinv.fix_symm hfix p hp, hfix' p hp]
  · have hcomp := xRen_comp σ ρ' (xRen ρ A)
    rw [← hcomp, xRen_xRen hinv.left]
    exact hsub

section Replays

variable [Kinds S] [DecidableEq (Sigma α)]

/-- **`prop:syst_equiv_sub` (6)**: if `Σ ≥ Σ'` and `Σ' ⟹ Σ₁'` by a rule **R**, then `Σ ⟹ Σ₁` by the
same rule, with `Σ₁ ≥ Σ₁'`. Over a rule set closed under renaming its rules, which `renClosure R`
is.

This is the hypothesis `lem:comp_std` takes as `hlift`, so with it the stopping condition of a
standard derivation is a theorem at the concrete order rather than an assumption. -/
theorem xReplays_xSubsumes {R : Rules S α} (hRren : RulesRenClosed R) :
    XReplays (XTrans R (ι := ι)) (XSubsumes (S := S) (α := α) (ι := ι)) := by
  intro Γ Γ' Δ' hsub hstep
  obtain ⟨ρ, σ, hinv, hsubN⟩ := hsub
  obtain ⟨Δ₀, hstep₀, hsubN'⟩ := xTrans_subN hsubN hstep
  refine ⟨xRen σ Δ₀, ?_, ρ, σ, hinv, ?_⟩
  · have ht := xTrans_ren hinv.symm hRren hstep₀
    rwa [xRen_xRen hinv.left] at ht
  · rwa [xRen_xRen hinv.right]

/-- **`lem:comp_std`, at the concrete order.** Every derivation can be replaced by one of the same
endpoints that satisfies the stopping condition of a standard derivation: no system of it subsumes
a later one. The abstract form (`Procedure/Subsume.lean`) took the order's two properties as
hypotheses; `XSubsumes.good` is the first — (4) and (5) — and `xReplays_xSubsumes` the second,
which is (6). So for `renClosure R` the lemma is a theorem with nothing left open. -/
theorem exists_noLoop_xSubsumes {E R : Rules S α} {weak : Bool} (hRren : RulesRenClosed R)
    {Γ Δ : XSystem S α ι} (hder : XTransStar R Γ Δ)
    (hgood : XResolved E R Δ ∧ ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
      XSatBy E R weak rc lv Δ) :
    ∃ (L : List (XSystem S α ι)) (Δ' : XSystem S α ι), List.IsChain (XTrans R) L ∧
      L.head? = some Γ ∧ L.getLast? = some Δ' ∧ NoLoop XSubsumes L ∧
      (XResolved E R Δ' ∧ ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
        XSatBy E R weak rc lv Δ') ∧ XTransStar R Γ Δ' :=
  exists_noLoop_of_transStar (fun _ _ hs hg => hs.good hg) (xReplays_xSubsumes hRren) hder hgood

end Replays

end Procedure
