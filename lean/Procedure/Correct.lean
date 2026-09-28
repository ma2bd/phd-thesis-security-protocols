import Procedure.Main
import Procedure.Equations

/-!
# Soundness of the rules, for solutions (§4.2)

`Extended.lean` and `Main.lean` prove the *assignment* half of soundness: a weak solution's
assignment, read through a rule, satisfies the items of the system the rule started from. A weak
solution of Definition 4.9 is more than that — it carries the substitution `θ` of the initial
problem, related to the assignment's recipes by the equations of `Ψ` (`XLinked`). This file adds
that half, for the five rules Proposition 4.12 proves sound *locally*:

> "Nous traitons tout d'abord le cas des règles n'ajoutant pas de règles ni d'équations au système,
> à savoir Project, Imitate, Coalesce, Narrowing et Constrain. Pour toutes ces règles, on vérifie
> que `θ, λ' ⊨♯ Σ'` implique `θ, λ ⊨♯ Σ`."

What makes the `θ` half work for exactly these five rules is that none of them adds an equation:
the equations of the transformed system are those of the original, substituted, and the assignment
already respects that substitution (`SoClosed`, which the resolution record states). So the
congruence `≐_{Ψλ}` is literally the same relation on both sides (`xLinked_substSo`), and the link
transfers item by item.

The remaining five rules are `Fail`, which produces no system, and `Relate`, `Discard`,
`Context-1` and `Context-2`, which add equations to `Ψ` — for those the thesis goes through the
global invariant of Proposition 4.12 (the `Φ₀`-correctness of Definition 4.10 and Lemma 4.11),
which this file does not have yet.
-/

namespace Procedure

open Preliminaires Specification

variable {S : Signature} {α : S.Srt → Type} {ι : Type}

/-! ## The equations of a system -/

/-- An item that is an equation of `Ψ`. -/
def XItem.IsEqn : XItem S α ι → Prop
  | .eqn .. => True
  | _ => False

/-- The congruence only reads the equations, so only they need be transported. -/
theorem XEqv.mono_eqn {Γ Δ : XSystem S α ι} (hsub : ∀ it ∈ Γ, XItem.IsEqn it → it ∈ Δ)
    {τ : S.Srt} {M N : Term S α τ} (h : XEqv Γ M N) : XEqv Δ M N := by
  induction h with
  | step hit σ hσ => exact .step (hsub _ hit trivial) σ hσ
  | refl M => exact .refl M
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | app hf Ms Ns _ ih => exact .app hf Ms Ns ih

section Link

variable {Y : Set (Sigma α)} {θ rc ρ : Subst S α α}

/-- An assignment respecting a substitution reads the substituted system as the original. -/
theorem xSubstSo_substSo (h : SoClosed ρ rc) (Γ : XSystem S α ι) :
    xSubstSo rc (xSubstSo ρ Γ) = xSubstSo rc Γ := by
  rw [xSubstSo, xSubstSo, xSubstSo, List.map_map]
  refine List.map_congr_left fun it _ => ?_
  cases it with
  | know M t => simp only [Function.comp_apply, XItem.substSo, subst_substSo h]
  | eqn Zs M N => simp only [Function.comp_apply, XItem.substSo, subst_substSo h]
  | solSo X M => simp only [Function.comp_apply, XItem.substSo, subst_substSo h]
  | _ => rfl

/-- Hence the link is the same on both sides of a rule that resolves a second-order variable. -/
theorem xLinked_substSo (h : SoClosed ρ rc) (Γ : XSystem S α ι) :
    XLinked Y θ rc (xSubstSo ρ Γ) ↔ XLinked Y θ rc Γ := by
  unfold XLinked
  rw [xSubstSo_substSo h]

/-- Transferring the link: it is enough that every equation of one system is an equation of the
other. -/
theorem xLinked_mono {Γ Δ : XSystem S α ι} (hsub : ∀ it ∈ Δ, XItem.IsEqn it → it ∈ Γ)
    (h : XLinked Y θ rc Δ) : XLinked Y θ rc Γ := fun p hp =>
  XEqv.mono_eqn (fun it hit hEqn => by
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    have hEqn₀ : XItem.IsEqn it₀ := by
      cases it₀ <;> simp_all [XItem.substSo, XItem.IsEqn]
    exact List.mem_map.mpr ⟨it₀, hsub it₀ hit₀ hEqn₀, rfl⟩) (h p hp)

/-- A first-order substitution does not touch the equations at all. -/
theorem xLinked_of_substFo {μ : Subst S α α} {Γ : XSystem S α ι}
    (h : XLinked Y θ rc (xSubstFo μ Γ)) : XLinked Y θ rc Γ :=
  xLinked_mono (fun it hit hEqn => by
    obtain ⟨it₀, hit₀, rfl⟩ := List.mem_map.mp hit
    have hEqn₀ : XItem.IsEqn it₀ := by
      cases it₀ <;> simp_all [XItem.substFo, XItem.IsEqn]
    have heq : XItem.substFo μ it₀ = it₀ := by
      cases it₀ <;> simp_all [XItem.substFo, XItem.IsEqn]
    rw [heq]
    exact hit₀) h

end Link

/-! ## Reading a resolution record -/

section Record

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool} {rc : Subst S α α}
  {lv : ∀ τ : S.Srt, α τ → Val S α ι τ}

/-- The record `X ↦ M` a rule leaves behind says that the assignment already respects the
substitution the rule applied — provided the recipe it records is itself fixed by it. -/
theorem solSo_rc {Θ Θ' : XSystem S α ι} {ρ : Subst S α α} {τ : S.Srt} {X : α τ}
    {M : Term S α τ} (hMρ : M.subst ρ = M)
    (h : XSatBy E R weak rc lv (xSubstSo ρ (Θ ++ XItem.solSo X M :: Θ'))) :
    rc τ X = M.subst rc := by
  have hdec : xSubstSo ρ (Θ ++ XItem.solSo X M :: Θ')
      = xSubstSo ρ Θ ++ XItem.substSo ρ (XItem.solSo X M) :: xSubstSo ρ Θ' := by
    simp [xSubstSo]
  have hit := h.ok_of_eq hdec
  rw [XItem.substSo, XItemOk, hMρ] at hit
  exact hit

end Record

/-! ## Well-formed solutions

Definition 4.3 asks `θ` and `λ` to be *closed* substitutions of domain `𝒴` and `var(Σ)`: the
parameters of a system are constants, so no assignment touches them. In this encoding they are
variables, so that convention has to be said — it is `RcOk`, which the soundness of `Project`
needs, and which the rules preserve because none of them publishes a parameter. -/

/-- A weak solution of Definition 4.9 whose recipes leave the parameters alone. -/
def XSolWF [Kinds S] [DecidableEq (Sigma α)] (E R : Rules S α) (weak : Bool)
    (Y : Set (Sigma α)) (θ : Subst S α α) (Γ : XSystem S α ι) : Prop :=
  ∃ (rc : Subst S α α) (lv : ∀ τ : S.Srt, α τ → Val S α ι τ),
    RcOk rc Γ ∧ XSatBy E R weak rc lv Γ ∧ XLinked Y θ rc Γ

section WF

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {weak : Bool}
  {Y : Set (Sigma α)} {θ rc : Subst S α α}

theorem XSolWF.toSol {Γ : XSystem S α ι} (h : XSolWF E R weak Y θ Γ) :
    XSol E R weak Y θ Γ := by
  obtain ⟨rc, lv, -, hsat, hlink⟩ := h
  exact ⟨rc, lv, hsat, hlink⟩

end WF

/-- Fewer parameters, fewer conditions. -/
theorem RcOk.mono {rc : Subst S α α} {Γ Δ : XSystem S α ι} (hsub : xPars Γ ⊆ xPars Δ)
    (h : RcOk rc Δ) : RcOk rc Γ := fun p hp => h p (hsub hp)

/-- The parameters of a system are those of its `pub` items, so surgery on other items leaves
them alone. -/
theorem xPars_subset_of_pub {Γ Δ : XSystem S α ι}
    (h : ∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ), XItem.pub w t ∈ Γ →
      ∃ t' : Val S α ι τ, XItem.pub w t' ∈ Δ) : xPars Γ ⊆ xPars Δ := by
  intro p hp
  obtain ⟨τ, w⟩ := p
  obtain ⟨t, ht⟩ := mem_xPars_iff.mp hp
  exact mem_xPars_iff.mpr (h τ w t ht)

/-! ## What the replacement of `Narrowing` preserves -/

/-- It leaves the equations alone, so an equation of the system it produces is an equation of the
system it started from. -/
theorem forall₂_narrows_eqn {ρ : ElemRepl S α} : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' → ∀ it ∈ Γ', XItem.IsEqn it → it ∈ Γ
  | _, _, .nil, it, hit, _ => absurd hit (by simp)
  | _, _, .cons hhd htl, it, hit, hEqn => by
    rcases List.mem_cons.mp hit with rfl | hit
    · cases hhd with
      | eqn Zs M N => exact List.mem_cons_self ..
      | _ => exact absurd hEqn (by simp [XItem.IsEqn])
    · exact List.mem_cons_of_mem _ (forall₂_narrows_eqn htl it hit hEqn)

/-- And it publishes the same parameters. -/
theorem forall₂_narrows_pub {ρ : ElemRepl S α} : ∀ {Γ Γ' : XSystem S α ι},
    List.Forall₂ (XItem.Narrows ρ) Γ Γ' → ∀ (τ : S.Srt) (w : α τ) (t : Val S α ι τ),
      XItem.pub w t ∈ Γ → ∃ t' : Val S α ι τ, XItem.pub w t' ∈ Γ'
  | _, _, .nil, _, _, _, hit => absurd hit (by simp)
  | _, _, .cons hhd htl, τ, w, t, hit => by
    rcases List.mem_cons.mp hit with rfl | hit
    · cases hhd with
      | pub w' h => exact ⟨_, List.mem_cons_self ..⟩
    · obtain ⟨t', ht'⟩ := forall₂_narrows_pub htl τ w t hit
      exact ⟨t', List.mem_cons_of_mem _ ht'⟩

/-! ## The five locally sound rules -/

section Sound

variable [Kinds S] [DecidableEq (Sigma α)] {E R : Rules S α} {Y : Set (Sigma α)}
  {θ : Subst S α α}

/-- **Coalesce is sound for weak solutions.** -/
theorem coalesce_sol {Γ₁ Γ₂ Γ₃ : XSystem S α ι} {τ : S.Srt} {X₁ X₂ : α τ} {t : Val S α ι τ}
    (hne : (⟨τ, X₁⟩ : Sigma α) ≠ ⟨τ, X₂⟩)
    (h : XSolWF E R true Y θ (xSubstSo (oneSubst X₂ (Term.var X₁))
      (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)))) :
    XSolWF E R true Y θ (Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.ded X₂ t :: Γ₃)) := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  have hS0 : Γ₁ ++ XItem.ded X₁ t :: (Γ₂ ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃)
      = (Γ₁ ++ XItem.ded X₁ t :: Γ₂) ++ XItem.solSo X₂ (Term.var X₁) :: Γ₃ := by simp
  have hMρ : (Term.var X₁).subst (oneSubst X₂ (Term.var X₁)) = Term.var X₁ := by
    rw [Term.subst_var, oneSubst_of_ne _ _ _ hne]
  have hX : rc τ X₂ = (Term.var X₁).subst rc := solSo_rc hMρ (by rw [← hS0]; exact hsat)
  refine ⟨rc, lv, RcOk.mono (xPars_subset_of_pub fun υ w tw hw => ?_) hrc,
    coalesce_sound hne hsat, ?_⟩
  · refine ⟨tw, List.mem_map.mpr ⟨XItem.pub w tw, ?_, rfl⟩⟩
    rcases List.mem_append.mp hw with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · rcases List.mem_append.mp h2 with h3 | h3
        · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
            (List.mem_append.mpr (Or.inl h3))))
        · rcases List.mem_cons.mp h3 with h4 | h4
          · exact absurd h4 (by simp)
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
              (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h4)))))
  · rw [xLinked_substSo (soClosed_oneSubst hX)] at hlink
    rw [hS0] at hlink
    refine xLinked_mono (fun it hit hEqn => ?_) hlink
    rcases List.mem_append.mp hit with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · exact List.mem_append.mpr (Or.inr (by
          rcases List.mem_cons.mp h2 with rfl | h2
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl h2))))
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hEqn (by simp [XItem.IsEqn])
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _
          (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1)))))

/-- **Imitate is sound for weak solutions.** -/
theorem imitate_sol {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {f : S.Op}
    {hf : S.resSort f = τ} (hpub : Kinds.Pub f) {Xs : (i : Fin (S.arity f)) → α (S.argSort f i)}
    {ts : (i : Fin (S.arity f)) → Val S α ι (S.argSort f i)}
    (hXs : ∀ i, (⟨S.argSort f i, Xs i⟩ : Sigma α) ≠ ⟨τ, X⟩)
    (h : XSolWF E R true Y θ (xSubstSo (oneSubst X (.app f hf fun i => .var (Xs i)))
      (Γ₁ ++ (List.ofFn fun i => XItem.ded (Xs i) (ts i)) ++
        XItem.solSo X (.app f hf fun i => .var (Xs i)) :: Γ₂))) :
    XSolWF E R true Y θ (Γ₁ ++ XItem.ded X (fun j => .app f hf fun i => ts i j) :: Γ₂) := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  set M : Term S α τ := .app f hf fun i => .var (Xs i) with hM
  have hMρ : M.subst (oneSubst X M) = M := by
    rw [hM, Term.subst_app]
    exact congrArg _ (funext fun i => by
      rw [Term.subst_var, oneSubst_of_ne _ _ _ (hXs i)])
  have hX : rc τ X = M.subst rc := solSo_rc hMρ hsat
  refine ⟨rc, lv, RcOk.mono (xPars_subset_of_pub fun υ w tw hw => ?_) hrc,
    imitate_sound hpub hXs hsat, ?_⟩
  · refine ⟨tw, List.mem_map.mpr ⟨XItem.pub w tw, ?_, rfl⟩⟩
    rcases List.mem_append.mp hw with h1 | h1
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
  · rw [xLinked_substSo (soClosed_oneSubst hX)] at hlink
    refine xLinked_mono (fun it hit hEqn => ?_) hlink
    rcases List.mem_append.mp hit with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h2
        exact absurd hEqn (by simp [XItem.IsEqn])
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hEqn (by simp [XItem.IsEqn])
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))

/-- **Project is sound for weak solutions.** -/
theorem project_sol {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {X : α τ} {t v : Val S α ι τ}
    {M : Term S α τ} {μ : Subst S α α}
    (hrule : XRule (Γ₁ ++ XItem.solSo X M :: Γ₂) M t)
    (hleg : XRecipeOpen Γ₁ M) (hXM : (⟨τ, X⟩ : Sigma α) ∉ M.varFinset)
    (hunif : Val.isubst (diag μ) t = Val.isubst (diag μ) v)
    (hμ : FoOk μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))
    (h : XSolWF E R true Y θ
      (xSubstFo μ (xSubstSo (oneSubst X M) (Γ₁ ++ XItem.solSo X M :: Γ₂)))) :
    XSolWF E R true Y θ (Γ₁ ++ XItem.ded X v :: Γ₂) := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  have hMρ : M.subst (oneSubst X M) = M :=
    Term.subst_eq_self_of_varFinset fun p hp => oneSubst_of_ne _ _ _ fun hc => hXM (hc ▸ hp)
  have hX : rc τ X = M.subst rc := solSo_rc hMρ ((XSatBy_substFo hμ).mp hsat)
  have hrc' : RcOk rc (Γ₁ ++ XItem.ded X v :: Γ₂) :=
    RcOk.mono (xPars_subset_of_pub fun υ w tw hw => ?_) hrc
  · refine ⟨rc, compFo μ lv, hrc', project_sound hrule hleg hXM hunif hμ hrc' hsat, ?_⟩
    have hl1 : XLinked Y θ rc (Γ₁ ++ XItem.solSo X M :: Γ₂) :=
      (xLinked_substSo (soClosed_oneSubst hX) _).mp (xLinked_of_substFo hlink)
    refine xLinked_mono (fun it hit hEqn => ?_) hl1
    rcases List.mem_append.mp hit with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hEqn (by simp [XItem.IsEqn])
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h1))
  · refine ⟨Val.isubst (diag μ) tw, List.mem_map.mpr
      ⟨XItem.substSo (oneSubst X M) (XItem.pub w tw), List.mem_map.mpr ⟨XItem.pub w tw, ?_, rfl⟩,
        rfl⟩⟩
    rcases List.mem_append.mp hw with h1 | h1
    · exact List.mem_append.mpr (Or.inl h1)
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))

/-- **Narrowing is sound for weak solutions.** -/
theorem narrowing_sol {Γ Γ' : XSystem S α ι} {ρ : ElemRepl S α}
    {l : Term S α (S.resSort ρ.head)} {μ : Subst S α α}
    (hRE : ∀ p ∈ R, Conv E p.lhs p.rhs)
    (hR : (⟨S.resSort ρ.head, l, ρ.target⟩ : Rule S α) ∈ R)
    (hunif : (Term.app ρ.head rfl ρ.args).subst μ = l.subst μ)
    (hnar : List.Forall₂ (XItem.Narrows ρ) Γ Γ') (hμ : FoOk μ (Γ' ++ xNorms ρ))
    (h : XSolWF E R true Y θ (xSubstFo μ (Γ' ++ xNorms (ι := ι) ρ))) :
    XSolWF E R true Y θ Γ := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  refine ⟨rc, compFo μ lv, RcOk.mono (xPars_subset_of_pub fun υ w tw hw => ?_) hrc,
    narrowing_sound hRE hR hunif hnar hμ hsat, ?_⟩
  · obtain ⟨t', ht'⟩ := forall₂_narrows_pub hnar υ w tw hw
    exact ⟨Val.isubst (diag μ) t', List.mem_map.mpr ⟨XItem.pub w t',
      List.mem_append.mpr (Or.inl ht'), rfl⟩⟩
  · refine xLinked_mono (fun it hit hEqn => ?_) (xLinked_of_substFo hlink)
    rcases List.mem_append.mp hit with h1 | h1
    · exact forall₂_narrows_eqn hnar it h1 hEqn
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h1
      exact absurd hEqn (by simp [XItem.IsEqn])

/-- **Constrain is sound for weak solutions.** -/
theorem constrain_sol {Γ₁ Γ₂ : XSystem S α ι} {τ : S.Srt} {u v : Val S α ι τ}
    {μ : Subst S α α} (hunif : Val.isubst (diag μ) u = Val.isubst (diag μ) v)
    (hμ : FoOk μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))
    (h : XSolWF E R true Y θ (xSubstFo μ (Γ₁ ++ Γ₂ ++ [XItem.norm u]))) :
    XSolWF E R true Y θ (Γ₁ ++ XItem.eq u v :: Γ₂) := by
  obtain ⟨rc, lv, hrc, hsat, hlink⟩ := h
  refine ⟨rc, compFo μ lv, RcOk.mono (xPars_subset_of_pub fun υ w tw hw => ?_) hrc,
    constrain_sound hunif hμ hsat, ?_⟩
  · refine ⟨Val.isubst (diag μ) tw, List.mem_map.mpr ⟨XItem.pub w tw, ?_, rfl⟩⟩
    rcases List.mem_append.mp hw with h1 | h1
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact absurd h2 (by simp)
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h2)))
  · refine xLinked_mono (fun it hit hEqn => ?_) (xLinked_of_substFo hlink)
    rcases List.mem_append.mp hit with h1 | h1
    · rcases List.mem_append.mp h1 with h2 | h2
      · exact List.mem_append.mpr (Or.inl h2)
      · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ h2))
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact absurd hEqn (by simp [XItem.IsEqn])
      · exact absurd h1 (by simp)

end Sound

end Procedure
