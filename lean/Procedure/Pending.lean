import Procedure.Discard
import Procedure.Replay

/-!
# Carrying a solution across a pruned phase (layer 7's pending equations)

The decision prunes a phase whose pre-resolved end the source subsumes with the renaming taken
out (`XSubN`), and the pruned end may carry equations the source has not. The inclusion verdict
(`PLAN-TOOL.md`, layer 7, fact 3) keeps those as **pending equations** and tests them at every leaf
below, so what completeness has to deliver is a solution of Definition 4.3 at the leaf the search
explores *together with* the pending equations — read as items, with binders fresh for the leaf.

This file has the transport that needs: the congruence `⋈_Ψ` under a renaming (`XEqv.ren`), a
solution carried to the poorer twin a replay produces (`xSatBy_of_subN_ren`, `rcOk_of_subN_ren`),
the free variables of a well-formed system's equations among the variables every rule keeps
(`eqnFree_subset_xKeep`), and **α-variants** of an equation — the same equation with its binders
renamed by an invertible renaming fixing its free variables — whose instances the original already
identifies (`xEqv_of_alpha`), and which exist with binders fresh for any finite set
(`exists_alpha_fresh`).
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The congruence under a renaming -/

section EqvRen

/-- **`⋈_Ψ` renames**: an identification in `Ψ` is one in `Ψρ`, between the renamed terms. The
instance of a renamed equation that the step needs is the renamed instance, read back through the
inverse. -/
theorem XEqv.ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ : XSystem S α ι} {τ : S.Srt}
    {M N : Term S α τ} (h : XEqv Γ M N) :
    XEqv (xRen ρ Γ) (M.subst ρ.toSubst) (N.subst ρ.toSubst) := by
  classical
  induction h with
  | @step Zs τ A B hit μ hμ =>
    have hit' : XItem.eqn (Zs.map fun p : Sigma α => (⟨p.1, ρ p.1 p.2⟩ : Sigma α))
        (A.subst ρ.toSubst) (B.subst ρ.toSubst) ∈ xRen ρ Γ :=
      List.mem_map.mpr ⟨_, hit, rfl⟩
    have key : ∀ T : Term S α τ,
        (T.subst ρ.toSubst).subst (fun υ y => (μ υ (σ υ y)).subst ρ.toSubst)
          = (T.subst μ).subst ρ.toSubst := by
      intro T
      rw [Term.subst_subst, Term.subst_subst]
      refine Specification.subst_congr_of_vars fun υ y _ => ?_
      simp only [Ren.toSubst_apply, Term.subst_var, hinv.left]
    rw [← key A, ← key B]
    refine XEqv.step hit' _ fun υ y hy => ?_
    have hσ : (⟨υ, σ υ y⟩ : Sigma α) ∉ Zs := by
      intro hc
      refine hy (List.mem_map.mpr ⟨⟨υ, σ υ y⟩, hc, ?_⟩)
      simp only [hinv.right]
    rw [hμ υ (σ υ y) hσ, Term.subst_var, Ren.toSubst_apply, hinv.right]
  | refl M => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih =>
    rw [Term.subst_app, Term.subst_app]
    exact .app hf _ _ ih

end EqvRen

/-! ## A solution carried to the poorer twin -/

section Transport

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}

/-- **A solution of the richer system is one of the poorer twin**, read through the renaming: the
slack dropped first (`xRunsFrom_dropSlack`), the renaming undone second (`xSatBy_ren`). This is
`XSubsumes.satBy` with the assignment named. -/
theorem xSatBy_of_subN_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ' Γ : XSystem S α ι}
    (hsub : XSubN (xRen ρ Γ') Γ) {rc : Subst S α α} {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}
    (hsat : XSatBy E R weak rc lv Γ) :
    XSatBy E R weak (rcRen σ ρ rc) (lvRen σ ρ lv) Γ' := by
  have hfacts : xFacts rc lv (xRen ρ Γ') = xFacts rc lv Γ := by
    rw [← xFacts_xDropSlack rc lv (xRen ρ Γ'), ← xFacts_xDropSlack rc lv Γ, hsub.1]
  have hsat₁ : XSatBy E R weak rc lv (xRen ρ Γ') := by
    refine xRunsFrom_dropSlack hfacts (xRen ρ Γ') Γ [] [] hsub.1 rfl ?_ hsat
    intro it hit hin
    obtain ⟨pre', -, hok⟩ := XRunsFrom.exists_ok_of_mem hsat it (hsub.2 it hit hin)
    exact xItemOk_slack_congr_pre hin (xItemOk_congr_facts hfacts.symm hok)
  have hsat₂ := xSatBy_ren hinv.right hsat₁
  rwa [xRen_xRen hinv.left] at hsat₂

end Transport

/-- **And it leaves the parameters alone**, the poorer twin's parameters being the richer system's
renamed. -/
theorem rcOk_of_subN_ren {ρ σ : Ren S α} (hinv : RenInv ρ σ) {Γ' Γ : XSystem S α ι}
    (hsub : XSubN (xRen ρ Γ') Γ) {rc : Subst S α α} (hrc : RcOk rc Γ) :
    RcOk (rcRen σ ρ rc) Γ' := by
  rintro ⟨τ, w⟩ hp
  rw [mem_xPars_iff] at hp
  have hp' : (⟨τ, ρ τ w⟩ : Sigma α) ∈ xPars Γ := by
    rw [← xPars_congr hsub.1, mem_xPars_iff]
    exact List.mem_map.mpr ⟨XItem.pub w, hp, rfl⟩
  have h := hrc _ hp'
  simp only at h
  rw [rcRen, h, Term.subst_var, Ren.toSubst_apply, hinv.left]

/-! ## The free variables of an equation -/

section Free

variable [DecidableEq (Sigma α)]

/-- **The free variables of `∀Zs. M ⋈ N`**: those of the two recipes that are not bound. -/
def eqnFree (Zs : List (Sigma α)) {τ : S.Srt} (M N : Term S α τ) : Set (Sigma α) :=
  (↑M.varFinset ∪ ↑N.varFinset) \ {p | p ∈ Zs}

/-- **An item's recipes are legal at its own position in a well-formed system.** -/
theorem XSysWF.recipesOk_of_eq [Kinds S] :
    ∀ {Γ : XSystem S α ι}, XSysWF Γ → ∀ {Γ₁ Γ₂ : XSystem S α ι} {it : XItem S α ι},
      Γ = Γ₁ ++ it :: Γ₂ → XItem.RecipesOk Γ₁ it := by
  intro Γ h
  induction h with
  | nil => intro Γ₁ Γ₂ it h; simp at h
  | @snoc Δ it' _ _ _ hr ih =>
    intro Γ₁ Γ₂ it heq
    rcases List.eq_nil_or_concat Γ₂ with rfl | ⟨Γ₂', z, rfl⟩
    · obtain ⟨rfl, hit⟩ := List.append_inj' heq rfl
      rw [List.cons.injEq] at hit
      obtain ⟨rfl, -⟩ := hit
      exact hr
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at heq
      obtain ⟨rfl, -⟩ := List.append_inj' heq rfl
      exact ih rfl

/-- **The free variables of a well-formed system's equations are among the variables every rule
keeps**: its parameters and its constrained variables, read at the equation's position. -/
theorem eqnFree_subset_xKeep [Kinds S] {Γ : XSystem S α ι}
    (hwf : XSysWF Γ) {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ}
    (hit : XItem.eqn Zs M N ∈ Γ) : eqnFree Zs M N ⊆ xPars Γ ∪ xDed Γ := by
  obtain ⟨Γ₁, Γ₂, rfl⟩ := List.append_of_mem hit
  have hok := hwf.recipesOk_of_eq rfl
  rintro p ⟨hp, hpZ⟩
  have hsub : xPars Γ₁ ∪ xDed Γ₁ ⊆ xPars (Γ₁ ++ XItem.eqn Zs M N :: Γ₂) ∪
      xDed (Γ₁ ++ XItem.eqn Zs M N :: Γ₂) := by
    rw [xPars_append, xDed_append]
    rintro q (hq | hq)
    · exact Or.inl (Or.inl hq)
    · exact Or.inr (Or.inl hq)
  refine hsub ?_
  rcases hp with hp | hp
  · rcases hok.1.2 hp with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hpZ
  · rcases hok.2.2 hp with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hpZ

end Free

/-! ## α-variants of an equation

A pending equation is read at a leaf whose fresh names were minted without knowing it, so its
binders may clash with the leaf's. The leaf test and the completeness argument therefore read it
with its binders renamed — an **α-variant**: the item renamed by an invertible renaming fixing its
free variables. Its instances are instances of the original (`xEqv_of_alpha`), the recipe
substitution commutes with the renaming once the assignment avoids both binder lists
(`substSo_ren_eqn`), and a variant with binders outside any finite set exists
(`exists_alpha_fresh`). -/

section Alpha

variable [DecidableEq (Sigma α)]

/-- **An α-variant of an equation.** -/
def AlphaEqn (e e' : XItem S α ι) : Prop :=
  ∃ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ) (ζ ζ' : Ren S α),
    e = XItem.eqn Zs M N ∧ RenInv ζ ζ' ∧ (∀ p ∈ eqnFree Zs M N, ζ p.1 p.2 = p.2) ∧
    e' = XItem.ren ζ e

theorem AlphaEqn.isEqn {e e' : XItem S α ι} (h : AlphaEqn e e') : XItem.IsEqn e := by
  obtain ⟨Zs, τ, M, N, ζ, ζ', rfl, -, -, -⟩ := h
  trivial

theorem AlphaEqn.isEqn' {e e' : XItem S α ι} (h : AlphaEqn e e') : XItem.IsEqn e' := by
  obtain ⟨Zs, τ, M, N, ζ, ζ', rfl, -, -, rfl⟩ := h
  trivial

theorem AlphaEqn.refl {e : XItem S α ι} (h : XItem.IsEqn e) : AlphaEqn e e := by
  obtain ⟨Zs, τ, M, N, rfl⟩ := h.exists
  exact ⟨Zs, τ, M, N, fun _ x => x, fun _ x => x, rfl, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun _ _ => rfl, (XItem.ren_id _).symm⟩

/-- **The free variables of a renamed equation are the original's**, the renaming fixing them. -/
theorem eqnFree_ren {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ} {ζ : Ren S α}
    (hfix : ∀ p ∈ eqnFree Zs M N, ζ p.1 p.2 = p.2) (hinj : Ren.Injective ζ) :
    eqnFree (Zs.map fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α)) (M.subst ζ.toSubst)
      (N.subst ζ.toSubst) = eqnFree Zs M N := by
  ext p
  constructor
  · rintro ⟨hp, hpZ⟩
    have hex : ∃ q ∈ (↑M.varFinset ∪ ↑N.varFinset : Set (Sigma α)),
        (⟨q.1, ζ q.1 q.2⟩ : Sigma α) = p := by
      rcases hp with hp | hp
      · rw [Finset.mem_coe, Term.varFinset_ren', Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨q, Or.inl hq, rfl⟩
      · rw [Finset.mem_coe, Term.varFinset_ren', Finset.mem_image] at hp
        obtain ⟨q, hq, rfl⟩ := hp
        exact ⟨q, Or.inr hq, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hex
    have hqZ : q ∉ Zs := fun hc => hpZ (List.mem_map.mpr ⟨q, hc, rfl⟩)
    have hqfree : q ∈ eqnFree Zs M N := ⟨hq, hqZ⟩
    have hqe : (⟨q.1, ζ q.1 q.2⟩ : Sigma α) = q := by
      obtain ⟨τ', x⟩ := q
      simp only [hfix _ hqfree]
    rw [hqe]
    exact hqfree
  · rintro ⟨hp, hpZ⟩
    have hpe : (⟨p.1, ζ p.1 p.2⟩ : Sigma α) = p := by
      obtain ⟨τ', x⟩ := p
      simp only [hfix _ ⟨hp, hpZ⟩]
    refine ⟨?_, fun hc => ?_⟩
    · rcases hp with hp | hp
      · left
        rw [Finset.mem_coe, Term.varFinset_ren', Finset.mem_image]
        exact ⟨p, hp, hpe⟩
      · right
        rw [Finset.mem_coe, Term.varFinset_ren', Finset.mem_image]
        exact ⟨p, hp, hpe⟩
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hc
      have hqp : q = p := Ren.sigma_injective hinj (hqe.trans hpe.symm)
      exact hpZ (hqp ▸ hq)

theorem AlphaEqn.symm {e e' : XItem S α ι} (h : AlphaEqn e e') : AlphaEqn e' e := by
  obtain ⟨Zs, τ, M, N, ζ, ζ', rfl, hinv, hfix, rfl⟩ := h
  refine ⟨_, τ, _, _, ζ', ζ, rfl, hinv.symm, ?_, ?_⟩
  · intro p hp
    have hp' := (eqnFree_ren hfix hinv.injective).subst (motive := fun s => p ∈ s) hp
    have h1 := hfix p hp'
    conv_lhs => rw [← h1]
    exact hinv.left _ _
  · exact (XItem.ren_ren hinv.left _).symm

/-- **An α-variant renamed by a renaming fixing the free variables is an α-variant.** -/
theorem AlphaEqn.ren {e e' : XItem S α ι} (h : AlphaEqn e e') {σ σ' : Ren S α}
    (hinv : RenInv σ σ')
    (hfix : ∀ (Zs : List (Sigma α)) (τ : S.Srt) (M N : Term S α τ), e = XItem.eqn Zs M N →
      ∀ p ∈ eqnFree Zs M N, σ p.1 p.2 = p.2) :
    AlphaEqn e (XItem.ren σ e') := by
  obtain ⟨Zs, τ, M, N, ζ, ζ', rfl, hinvζ, hfixζ, rfl⟩ := h
  refine ⟨Zs, τ, M, N, fun υ x => σ υ (ζ υ x), fun υ x => ζ' υ (σ' υ x), rfl,
    ⟨fun υ x => by simp only [hinv.left, hinvζ.left],
      fun υ x => by simp only [hinvζ.right, hinv.right]⟩,
    fun p hp => ?_, ?_⟩
  · change σ p.1 (ζ p.1 p.2) = p.2
    rw [hfixζ p hp, hfix Zs τ M N rfl p hp]
  · rw [XItem.ren_comp]

/-- **Instances of an α-variant are identified by the original**: the instance of the renamed
equation is the instance of the equation at the pulled-back substitution. -/
theorem xEqv_of_alpha_step {Γ : XSystem S α ι} {Zs : List (Sigma α)} {τ : S.Srt}
    {M N : Term S α τ} (hit : XItem.eqn Zs M N ∈ Γ) {ζ ζ' : Ren S α} (hinv : RenInv ζ ζ')
    (hfix : ∀ p ∈ eqnFree Zs M N, ζ p.1 p.2 = p.2) (μ : Subst S α α)
    (hμ : ∀ (υ : S.Srt) (y : α υ),
      (⟨υ, y⟩ : Sigma α) ∉ Zs.map (fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α)) →
        μ υ y = .var y) :
    XEqv Γ ((M.subst ζ.toSubst).subst μ) ((N.subst ζ.toSubst).subst μ) := by
  have key : ∀ T : Term S α τ, (↑T.varFinset ⊆ (↑M.varFinset ∪ ↑N.varFinset : Set (Sigma α))) →
      (T.subst ζ.toSubst).subst μ
        = T.subst fun υ x => if (⟨υ, x⟩ : Sigma α) ∈ Zs then μ υ (ζ υ x) else .var x := by
    intro T hT
    rw [Term.subst_subst]
    refine Specification.subst_congr_of_vars fun υ y hy => ?_
    simp only [Ren.toSubst_apply, Term.subst_var]
    split
    · rfl
    · rename_i hyZ
      have hfree : (⟨υ, y⟩ : Sigma α) ∈ eqnFree Zs M N := ⟨hT (Finset.mem_coe.mpr hy), hyZ⟩
      rw [hfix _ hfree]
      refine hμ υ y fun hc => ?_
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hc
      have hye : (⟨υ, ζ υ y⟩ : Sigma α) = ⟨υ, y⟩ := by simp only [hfix _ hfree]
      have hqy : q = ⟨υ, y⟩ := Ren.sigma_injective hinv.injective (hqe.trans hye.symm)
      exact hyZ (hqy ▸ hq)
  rw [key M (fun p hp => Or.inl hp), key N (fun p hp => Or.inr hp)]
  exact XEqv.step hit _ fun υ y hy => by simp only [hy, ↓reduceIte]

/-- **The congruence of a system with α-variants of some of its equations is the system's.** -/
theorem XEqv.of_alpha {Γ Δ : XSystem S α ι}
    (h : ∀ it ∈ Δ, XItem.IsEqn it → it ∈ Γ ∨ ∃ e ∈ Γ, AlphaEqn e it)
    {τ : S.Srt} {M N : Term S α τ} (hM : XEqv Δ M N) : XEqv Γ M N := by
  induction hM with
  | @step Zs' τ A' B' hit μ hμ =>
    rcases h _ hit trivial with hΓ | ⟨e, he, Zs, τ₀, M₀, N₀, ζ, ζ', rfl, hinv, hfix, heq⟩
    · exact .step hΓ μ hμ
    · simp only [XItem.ren, XItem.eqn.injEq] at heq
      obtain ⟨hZ, hτ, hA, hB⟩ := heq
      subst hτ
      subst hZ
      obtain rfl := eq_of_heq hA
      obtain rfl := eq_of_heq hB
      exact xEqv_of_alpha_step he hinv hfix μ hμ
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

/-- **Substituting the recipes commutes with renaming the binders**, when the assignment avoids both
binder lists and the renaming fixes the free variables and the recipes they are sent to. -/
theorem substSo_ren_eqn {Zs : List (Sigma α)} {τ : S.Srt} {M N : Term S α τ} {ζ : Ren S α}
    {rc : Subst S α α} (hfix : ∀ p ∈ eqnFree Zs M N, ζ p.1 p.2 = p.2)
    (havoid : SoAvoids rc Zs)
    (havoid' : SoAvoids rc (Zs.map fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α)))
    (hrcfix : ∀ p ∈ eqnFree Zs M N, ∀ q ∈ (rc p.1 p.2).varFinset, ζ q.1 q.2 = q.2) :
    XItem.substSo rc (XItem.ren ζ (XItem.eqn Zs M N : XItem S α ι))
      = XItem.ren ζ (XItem.substSo rc (XItem.eqn Zs M N : XItem S α ι)) := by
  have key : ∀ T : Term S α τ, (↑T.varFinset ⊆ (↑M.varFinset ∪ ↑N.varFinset : Set (Sigma α))) →
      (T.subst ζ.toSubst).subst rc = (T.subst rc).subst ζ.toSubst := by
    intro T hT
    rw [Term.subst_subst, Term.subst_subst]
    refine Specification.subst_congr_of_vars fun υ y hy => ?_
    simp only [Ren.toSubst_apply, Term.subst_var]
    by_cases hyZ : (⟨υ, y⟩ : Sigma α) ∈ Zs
    · rw [havoid.1 _ hyZ, Term.subst_var, Ren.toSubst_apply,
        havoid'.1 _ (List.mem_map.mpr ⟨⟨υ, y⟩, hyZ, rfl⟩)]
    · have hfree : (⟨υ, y⟩ : Sigma α) ∈ eqnFree Zs M N := ⟨hT (Finset.mem_coe.mpr hy), hyZ⟩
      rw [hfix _ hfree, (Term.subst_eq_self_of_eq_var fun q hq => ?_ :
        (rc υ y).subst ζ.toSubst = rc υ y)]
      rw [Ren.toSubst_apply, hrcfix _ hfree q hq]
  change XItem.eqn (Zs.map fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α))
      ((M.subst ζ.toSubst).subst rc) ((N.subst ζ.toSubst).subst rc)
    = XItem.eqn (Zs.map fun p : Sigma α => (⟨p.1, ζ p.1 p.2⟩ : Sigma α))
      ((M.subst rc).subst ζ.toSubst) ((N.subst rc).subst ζ.toSubst)
  rw [key M fun p hp => Or.inl hp, key N fun p hp => Or.inr hp]

end Alpha

/-! ## Fresh names -/

section Fresh

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **A name of a sort outside a finite set.** -/
theorem exists_fresh_name (τ : S.Srt) (G : Finset (Sigma α)) :
    ∃ x : α τ, (⟨τ, x⟩ : Sigma α) ∉ G := by
  have hfin : {x : α τ | (⟨τ, x⟩ : Sigma α) ∈ G}.Finite :=
    Set.Finite.preimage (f := fun x : α τ => (⟨τ, x⟩ : Sigma α))
      (fun x _ y _ hxy => eq_of_heq (Sigma.mk.inj hxy).2) (Finset.finite_toSet G)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  exact ⟨x, hx⟩

/-- **A family of fresh names**, one per element of a finite set, pairwise distinct and outside a
finite set. -/
theorem exists_fresh_fam (W F : Finset (Sigma α)) :
    ∃ v : (b : Sigma α) → α b.1, (∀ b ∈ W, (⟨b.1, v b⟩ : Sigma α) ∉ F) ∧
      ∀ b ∈ W, ∀ c ∈ W, (⟨b.1, v b⟩ : Sigma α) = ⟨c.1, v c⟩ → b = c := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨fun b => b.2, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨v, hvF, hvinj⟩ := ih
    obtain ⟨x, hx⟩ := exists_fresh_name a.1
      (F ∪ s.image fun b : Sigma α => (⟨b.1, v b⟩ : Sigma α))
    refine ⟨fun b => if h : b = a then cast (congrArg (fun p : Sigma α => α p.1) h.symm) x
      else v b, ?_, ?_⟩
    · intro b hb
      by_cases h : b = a
      · subst h
        simp only [↓reduceDIte, cast_eq]
        exact fun hc => hx (Finset.mem_union_left _ hc)
      · simp only [h, ↓reduceDIte]
        exact hvF b ((Finset.mem_insert.mp hb).resolve_left h)
    · intro b hb c hc hbc
      by_cases h : b = a
      · subst h
        by_cases h' : c = b
        · exact h'.symm
        · simp only [h', ↓reduceDIte, cast_eq] at hbc
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨c, (Finset.mem_insert.mp hc).resolve_left h', hbc.symm⟩)) hx
      · by_cases h' : c = a
        · subst h'
          simp only [h, ↓reduceDIte, cast_eq] at hbc
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨b, (Finset.mem_insert.mp hb).resolve_left h, hbc⟩)) hx
        · simp only [h, h', ↓reduceDIte] at hbc
          exact hvinj b ((Finset.mem_insert.mp hb).resolve_left h) c
            ((Finset.mem_insert.mp hc).resolve_left h') hbc

end Fresh

section FreshRen

variable [∀ τ : S.Srt, Infinite (α τ)]

/-- **An invertible renaming sending a list of names out of a finite set and fixing a given finite
set the list avoids.** -/
theorem exists_ren_fresh (Zs : List (Sigma α)) (K F : Finset (Sigma α)) :
    ∃ ζ ζ' : Ren S α, RenInv ζ ζ' ∧ (∀ p ∈ K, p ∉ Zs → ζ p.1 p.2 = p.2) ∧
      ∀ p ∈ Zs, (⟨p.1, ζ p.1 p.2⟩ : Sigma α) ∉ F ∧ (⟨p.1, ζ p.1 p.2⟩ : Sigma α) ∉ K := by
  classical
  obtain ⟨v, hvF, hvinj⟩ := exists_fresh_fam Zs.toFinset (F ∪ K)
  obtain ⟨ζ, ζ', hinv, hfix, hmatch⟩ := exists_renInv_match Zs.toFinset (fun b => b.1)
    (fun b => b.2) v {p | p ∈ K ∧ p ∉ Zs}
    (fun b _ c _ h => h) (fun b hb c hc h => hvinj b hb c hc h)
    (fun b hb hc => hc.2 (List.mem_toFinset.mp hb))
    (fun b hb hc => hvF b hb (Finset.mem_union_right _ hc.1))
  refine ⟨ζ, ζ', hinv, fun p hp hpZ => hfix p ⟨hp, hpZ⟩, fun p hp => ?_⟩
  rw [hmatch p (List.mem_toFinset.mpr hp)]
  exact ⟨fun hc => hvF p (List.mem_toFinset.mpr hp) (Finset.mem_union_left _ hc),
    fun hc => hvF p (List.mem_toFinset.mpr hp) (Finset.mem_union_right _ hc)⟩

end FreshRen

end Procedure
